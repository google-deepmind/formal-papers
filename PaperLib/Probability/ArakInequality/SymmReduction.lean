module

public import PaperLib.Probability.ArakInequality.Concentration

import PaperLib.Probability.ArakInequality.Esseen
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Symmetrized Compound Poisson Reductions for Weighted Sums

Proves the symmetrized compound Poisson reductions of Eliseeva--Götze--Zaitsev and
Götze--Zaitsev for weighted sums of i.i.d. random variables, strictly in Lean with standard axioms.

## Main declarations

* `ProbabilityTheory.concFunc_weightedSumLaw_le_companion_tail`: tail-probability reduction
  $Q(F_a, \tau) \le C_d\,Q(H^{p(\tau/\varkappa)}, \varkappa)$ (Eliseeva--Götze--Zaitsev).
* `ProbabilityTheory.concFunc_weightedSumLaw_le_companion_tail_delta`: shifted-scale corollary
  $Q(F_a, \tau) \le C_d\,(1 + \lfloor \varkappa / \delta \rfloor)^d\,Q(H^{p(\tau/\varkappa)},
  \delta)$.
* `ProbabilityTheory.concFunc_weightedSumLaw_le_companion_lambda`: weighted-integral reduction
  $Q(F_a, \tau) \le C_d\,\lambda^{-1}\,Q(H^{\lambda}, \varkappa)$ for
  $\lambda = \lambda_d(\tau/\varkappa) > 0$ (Götze--Zaitsev).
* `ProbabilityTheory.concFunc_weightedSumLawReal_le_companion_tail`,
  `ProbabilityTheory.concFunc_weightedSumLawReal_le_companion_lambda`: 1D specializations.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Weighted Symmetrization Reductions -/

section SymmReduction

/-- Scaling a ball integral on `Euc d` by `s ≠ 0`:
`∫ t in closedBall 0 r, f (s • t) = |s|⁻¹ ^ d * ∫ u in closedBall 0 (|s| * r), f u`. -/
private lemma setIntegral_closedBall_smul {d : ℕ} {s r : ℝ} (hs : s ≠ 0) (f : Euc d → ℝ) :
    ∫ t in Metric.closedBall (0 : Euc d) r, f (s • t) =
      (|s|⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) (|s| * r), f u := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have h1 := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Euc d))
    ((Metric.closedBall (0 : Euc d) (|s| * r)).indicator f) s
  simp only [finrank_euclideanSpace_fin, abs_inv, abs_pow, smul_eq_mul] at h1
  have hind_eq : (fun x : Euc d ↦
      (Metric.closedBall (0 : Euc d) (|s| * r)).indicator f (s • x)) =
      (Metric.closedBall (0 : Euc d) r).indicator (fun x ↦ f (s • x)) := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) r
    · have hsx : s • x ∈ Metric.closedBall (0 : Euc d) (|s| * r) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx hs_abs.le
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hsx]
    · have hsx : s • x ∉ Metric.closedBall (0 : Euc d) (|s| * r) := by
        intro h
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] at h
        exact hx (Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact le_of_mul_le_mul_left h hs_abs))
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hsx]
  rw [hind_eq, integral_indicator Metric.isClosed_closedBall.measurableSet,
    integral_indicator Metric.isClosed_closedBall.measurableSet] at h1
  simpa [inv_pow] using h1

/-- Pointwise characteristic-function upper bound for weighted sums:
`‖charFun (weightedSumLaw μ a) t‖ ≤ exp (-1/2 * ∫ z, ∑ k, (1 - cos(z * ⟨t, a k⟩)) ∂(symmLaw μ))`. -/
private lemma norm_charFun_weightedSumLaw_le {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → Euc d) (t : Euc d) :
    ‖charFun (weightedSumLaw μ a) t‖ ≤
      Real.exp (-(1 / 2 : ℝ) *
        ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))) ∂(symmLaw μ)) := by
  rw [charFun_weightedSumLaw, norm_prod]
  have hterm : ∀ k : Fin n, ‖charFun μ (inner ℝ (a k) t)‖ ≤
      Real.exp (-(1 / 2 : ℝ) * ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
    intro k
    have hsq : ‖charFun μ (inner ℝ (a k) t)‖ ^ 2 =
        ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) := by
      have h1 := charFun_symmLaw μ (inner ℝ (a k) t)
      have h2 := charFun_symmLaw_eq_integral_cos μ (inner ℝ (a k) t)
      exact_mod_cast h1.symm.trans h2
    have hcos_eq : ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) =
        1 - ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ) := by
      have hint_cos : Integrable (fun z : ℝ ↦ Real.cos (inner ℝ (z • t) (a k))) (symmLaw μ) :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      rw [integral_sub (integrable_const 1) hint_cos, integral_const, probReal_univ, one_smul]
      have hcongr : ∫ z : ℝ, Real.cos (inner ℝ (a k) t * z) ∂(symmLaw μ) =
          ∫ z : ℝ, Real.cos (inner ℝ (z • t) (a k)) ∂(symmLaw μ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [real_inner_smul_left, real_inner_comm t (a k), mul_comm]
      linarith
    have hexp_sq : ‖charFun μ (inner ℝ (a k) t)‖ ^ 2 ≤
        Real.exp (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
      rw [hsq, hcos_eq]
      linarith [Real.add_one_le_exp (-∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ))]
    have hsqrt := Real.sqrt_le_sqrt hexp_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at hsqrt
    exact hsqrt.trans_eq (by congr 1; ring)
  calc ∏ k : Fin n, ‖charFun μ (inner ℝ (a k) t)‖
      ≤ ∏ k : Fin n, Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hterm k
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∑ k : Fin n, ∫ z : ℝ, (1 - Real.cos (inner ℝ (z • t) (a k))) ∂(symmLaw μ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ = Real.exp (-(1 / 2 : ℝ) *
          ∫ z : ℝ, (∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))) ∂(symmLaw μ)) := by
        congr 2
        refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
        exact (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (inner ℝ (z • t) (a k))])]
          linarith [Real.neg_one_le_cos (inner ℝ (z • t) (a k))])

/-- Exact covering form of the ball integral of `charFun (companionInfDivLaw a b)`: for
`R, ϰ > 0`, `R⁻¹ ^ d * ∫_{‖t‖ ≤ R} exp(-(b/2) ∑ (1 - cos ⟨t, a_k⟩)) dt ≤
C_d * (1 + ⌊(R*ϰ)⁻¹⌋)^d * Q(H^b, ϰ)`. -/
private lemma inv_pow_mul_setIntegral_charFun_companion_le {d n : ℕ} (a : Fin n → Euc d) (b : ℝ≥0)
    {R ϰ : ℝ} (hR : 0 < R) (hϰ : 0 < ϰ) :
    R⁻¹ ^ d * ∫ t in Metric.closedBall (0 : Euc d) R,
        Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k)))) ≤
      (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊(R * ϰ)⁻¹⌋₊ : ℝ))) ^ d *
          concFunc (companionInfDivLaw a b) ϰ := by
  have hchar_eq : ∀ t : Euc d,
      (charFun (companionInfDivLaw a b) t).re =
        Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k)))) := fun t ↦ by
    rw [charFun_companionInfDivLaw, Complex.ofReal_re]
  have hchar_nn : ∀ t : Euc d, 0 ≤ (charFun (companionInfDivLaw a b) t).re := fun t ↦ by
    rw [hchar_eq]; positivity
  have hrev := integral_charFun_le_concFunc_euclidean (companionInfDivLaw a b) hchar_nn
    (inv_pos.mpr hR)
  have hinv_inv : 1 / R⁻¹ = R := by simp
  simp_rw [hinv_inv, hchar_eq] at hrev
  have hcov := concFunc_le_mul_euclidean_ceil (companionInfDivLaw a b) (inv_pos.mpr hR) hϰ
  have hdiv_eq : R⁻¹ / ϰ = (R * ϰ)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  rw [hdiv_eq] at hcov
  calc R⁻¹ ^ d * ∫ t in Metric.closedBall (0 : Euc d) R,
          Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k))))
      ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d * concFunc (companionInfDivLaw a b) R⁻¹ := hrev
    _ ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊(R * ϰ)⁻¹⌋₊ : ℝ))) ^ d *
            concFunc (companionInfDivLaw a b) ϰ) :=
        mul_le_mul_of_nonneg_left hcov (by positivity)
    _ = _ := by ring

/-- Weighted Jensen inequality for `Real.exp` on a finite measure space with positive total mass:
for any measurable nonnegative `w, g` with `w ≤ 1`, `g ≤ M`, and `0 < W = ∫ w ∂G`,
`exp (- ∫ w z * g z ∂G) ≤ W⁻¹ * ∫ w z * exp (-W * g z) ∂G`. -/
private lemma exp_neg_integral_le_of_nonneg_weight {G : Measure ℝ} [IsFiniteMeasure G]
    {w g : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ z, 0 ≤ w z) (hw_le : ∀ z, w z ≤ 1)
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) (hg_bdd : ∃ M : ℝ, ∀ z, g z ≤ M)
    (hW : 0 < ∫ z, w z ∂G) :
    Real.exp (-∫ z, w z * g z ∂G) ≤
      (∫ z, w z ∂G)⁻¹ * ∫ z, w z * Real.exp (-(∫ x, w x ∂G) * g z) ∂G := by
  set W : ℝ := ∫ z, w z ∂G
  have hw_int : Integrable w G :=
    (integrable_const (1 : ℝ)).mono' hw_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hw_nn z)]; exact hw_le z)
  let μw : Measure ℝ := G.withDensity fun z ↦ ENNReal.ofReal (W⁻¹ * w z)
  have hμw_univ : μw Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int.const_mul W⁻¹)
        (ae_of_all _ fun z ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hw_nn z)),
      integral_const_mul, inv_mul_cancel₀ hW.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure μw := ⟨hμw_univ⟩
  obtain ⟨M, hM⟩ := hg_bdd
  have hf_int : Integrable (fun z ↦ -W * g z) μw := by
    refine (integrable_const (W * M)).mono' (measurable_const.mul hg_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hW, abs_of_nonneg (hg_nn z)]
    exact mul_le_mul_of_nonneg_left (hM z) hW.le
  have hexp_int : Integrable (fun z ↦ Real.exp (-W * g z)) μw := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW.le) (hg_nn z))
  have hjensen := convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hf_int hexp_int
  have hdens_meas : Measurable (fun z : ℝ ↦ ENNReal.ofReal (W⁻¹ * w z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hw_meas)
  have hlhs_eq : ∫ z, -W * g z ∂μw = -∫ z, w z * g z ∂G := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ z, (ENNReal.ofReal (W⁻¹ * w z)).toReal • (-W * g z) ∂G =
        ∫ z, -(w z * g z) ∂G := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hW.le) (hw_nn z)), smul_eq_mul]
      field_simp [hW.ne']
    rw [hcongr, integral_neg]
  have hrhs_eq : ∫ z, Real.exp (-W * g z) ∂μw =
      W⁻¹ * ∫ z, w z * Real.exp (-W * g z) ∂G := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hW.le) (hw_nn z)), smul_eq_mul, mul_assoc]
  rwa [hlhs_eq, hrhs_eq] at hjensen

/-- Core weighted reduction: given any measurable weight `0 ≤ w ≤ 1` supported on `{z ≠ 0}` with
`W = ∫ w ∂(symmLaw μ) > 0`, we bound `concFunc (weightedSumLaw μ a) τ` by `W⁻¹` times an integral
against `w z` of `(1 + ⌊τ / (ϰ * |z|)⌋)^d * Q(H^W, ϰ)`. -/
private lemma concFunc_weightedSumLaw_le_of_weight {d n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → Euc d) {τ ϰ : ℝ} (hτ : 0 < τ) (hϰ : 0 < ϰ)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ z, 0 ≤ w z) (hw_le : ∀ z, w z ≤ 1)
    (hw0 : w 0 = 0) (hW : 0 < ∫ z, w z ∂(symmLaw μ))
    (hint_w : Integrable (fun z : ℝ ↦ w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d) (symmLaw μ)) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (∫ z, w z ∂(symmLaw μ))⁻¹ *
            (∫ z, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d ∂(symmLaw μ)) *
              concFunc (companionInfDivLaw a ⟨∫ z, w z ∂(symmLaw μ), hW.le⟩) ϰ := by
  let G : Measure ℝ := symmLaw μ
  set W : ℝ := ∫ z, w z ∂G
  let bW : ℝ≥0 := ⟨W, hW.le⟩
  let B : Set (Euc d) := Metric.closedBall (0 : Euc d) (1 / τ)
  have hB_comp : IsCompact B := isCompact_closedBall 0 (1 / τ)
  have hB_fin : volume B < ⊤ := hB_comp.measure_lt_top
  let νB : Measure (Euc d) := volume.restrict B
  have : IsFiniteMeasure νB := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
  have hesseen := concFunc_le_integral_charFun_euclidean (weightedSumLaw μ a) hτ
  let φ : Euc d → ℝ → ℝ := fun t z ↦
    (1 / 2 : ℝ) * ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))
  have hφ_nn : ∀ t z, 0 ≤ φ t z := fun t z ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ by
      linarith [Real.cos_le_one (inner ℝ (z • t) (a k))])
  have hφ_le : ∀ t z, φ t z ≤ (n : ℝ) := fun t z ↦ by
    unfold φ
    have hsum : ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k))) ≤ 2 * (n : ℝ) := by
      calc ∑ k : Fin n, (1 - Real.cos (inner ℝ (z • t) (a k)))
          ≤ ∑ _k : Fin n, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              linarith [Real.neg_one_le_cos (inner ℝ (z • t) (a k))]
        _ = 2 * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hφ_meas : Measurable (uncurry φ) := by
    unfold uncurry φ
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      measurable_const.sub (Real.continuous_cos.measurable.comp ?_))
    exact continuous_inner.measurable.comp
      (((continuous_snd.smul continuous_fst).measurable).prodMk measurable_const)
  have hpt : ∀ t : Euc d, ‖charFun (weightedSumLaw μ a) t‖ ≤
      W⁻¹ * ∫ z, w z * Real.exp (-W * φ t z) ∂G := fun t ↦ by
    have h1 := norm_charFun_weightedSumLaw_le μ a t
    have h1' : ‖charFun (weightedSumLaw μ a) t‖ ≤ Real.exp (-∫ z, φ t z ∂G) := by
      refine h1.trans_eq ?_
      congr 1
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [φ]
    have hmono_int : ∫ z, w z * φ t z ∂G ≤ ∫ z, φ t z ∂G := by
      have hint_φ : Integrable (fun z ↦ φ t z) G :=
        (integrable_const (n : ℝ)).mono'
          (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hφ_nn t z)]; exact hφ_le t z)
      have hint_wφ : Integrable (fun z ↦ w z * φ t z) G :=
        (integrable_const (n : ℝ)).mono'
          (hw_meas.mul (hφ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hw_nn z) (hφ_nn t z))]
            exact (mul_le_of_le_one_left (hφ_nn t z) (hw_le z)).trans (hφ_le t z))
      exact integral_mono hint_wφ hint_φ fun z ↦ mul_le_of_le_one_left (hφ_nn t z) (hw_le z)
    have h2 : Real.exp (-∫ z, φ t z ∂G) ≤ Real.exp (-∫ z, w z * φ t z ∂G) :=
      Real.exp_le_exp.mpr (neg_le_neg hmono_int)
    have h3 := exp_neg_integral_le_of_nonneg_weight (G := G) hw_meas hw_nn hw_le
      (hφ_meas.comp (measurable_const.prodMk measurable_id)) (hφ_nn t) ⟨n, hφ_le t⟩ hW
    exact h1'.trans (h2.trans h3)
  let F2 : Euc d → ℝ → ℝ := fun t z ↦ w z * Real.exp (-W * φ t z)
  have hF2_meas : Measurable (uncurry F2) :=
    (hw_meas.comp measurable_snd).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hφ_meas))
  have hF2_int : Integrable (uncurry F2) (νB.prod G) :=
    (integrable_const (1 : ℝ)).mono' hF2_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      dsimp only [uncurry, F2]
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn p.2) (Real.exp_pos _).le)]
      have hexp1 : Real.exp (-W * φ p.1 p.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW.le) (hφ_nn _ _))
      exact (mul_le_of_le_one_right (hw_nn p.2) hexp1).trans (hw_le p.2))
  have hint_norm : Integrable (fun t : Euc d ↦ ‖charFun (weightedSumLaw μ a) t‖) νB :=
    continuous_charFun.norm.continuousOn.integrableOn_compact hB_comp
  have hint_rhs : Integrable (fun t : Euc d ↦ W⁻¹ * ∫ z, F2 t z ∂G) νB :=
    hF2_int.integral_prod_left.const_mul W⁻¹
  have hint_mono : ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖ ≤
      W⁻¹ * ∫ z, w z * (∫ t in B, Real.exp (-W * φ t z)) ∂G := by
    calc ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖
        ≤ ∫ t, W⁻¹ * ∫ z, F2 t z ∂G ∂νB := integral_mono hint_norm hint_rhs hpt
      _ = W⁻¹ * ∫ t, (∫ z, F2 t z ∂G) ∂νB := integral_const_mul _ _
      _ = W⁻¹ * ∫ z, (∫ t, F2 t z ∂νB) ∂G := by rw [integral_integral_swap hF2_int]
      _ = W⁻¹ * ∫ z, w z * (∫ t in B, Real.exp (-W * φ t z)) ∂G := by
          congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [F2]; rw [integral_const_mul]
  have hinner_le : ∀ z : ℝ,
      τ ^ d * (w z * ∫ t in B, Real.exp (-W * φ t z)) ≤
        (12 * Real.pi * (1 + (d : ℝ))) ^ d * (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          concFunc (companionInfDivLaw a bW) ϰ * (w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [hw0]
    · have hz_abs : 0 < |z| := abs_pos.mpr hz
      set R : ℝ := |z| / τ
      have hR : 0 < R := div_pos hz_abs hτ
      have hsmul : ∫ t in B, Real.exp (-W * φ t z) =
          (|z|⁻¹) ^ d * ∫ u in Metric.closedBall (0 : Euc d) R,
            Real.exp (-((bW : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ u (a k)))) := by
        have h1 := setIntegral_closedBall_smul (d := d) (s := z) (r := 1 / τ) hz
          (fun u : Euc d ↦
            Real.exp (-((bW : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ u (a k)))))
        have hmul_r : |z| * (1 / τ) = R := by dsimp only [R]; ring
        rw [hmul_r] at h1
        rw [← h1]
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun t _ ↦ ?_
        congr 1; dsimp only [φ]
        rw [show (bW : ℝ) = W from rfl]; ring
      have htau_R : τ ^ d * (|z|⁻¹) ^ d = R⁻¹ ^ d := by
        rw [← mul_pow]; congr 1; dsimp only [R]; field_simp [hz_abs.ne', hτ.ne']
      have hrev := inv_pow_mul_setIntegral_charFun_companion_le a bW hR hϰ
      have hRϰ : (R * ϰ)⁻¹ = τ / (ϰ * |z|) := by
        dsimp only [R]; field_simp [hz_abs.ne', hτ.ne', hϰ.ne']
      rw [hRϰ] at hrev
      calc τ ^ d * (w z * ∫ t in B, Real.exp (-W * φ t z))
          = w z * (R⁻¹ ^ d * ∫ u in Metric.closedBall (0 : Euc d) R,
              Real.exp (-((bW : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ u (a k))))) := by
            rw [hsmul, ← mul_assoc, mul_comm (τ ^ d) (w z), mul_assoc, ← mul_assoc (τ ^ d), htau_R]
        _ ≤ w z * ((12 * Real.pi * (1 + (d : ℝ))) ^ d *
              ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ))) ^ d *
              concFunc (companionInfDivLaw a bW) ϰ) :=
            mul_le_mul_of_nonneg_left hrev (hw_nn z)
        _ = _ := by rw [mul_pow (max 1 (Nat.ceil (Real.sqrt d)) : ℝ)]; ring
  have hint_inner : Integrable (fun z : ℝ ↦ τ ^ d * (w z * ∫ t in B, Real.exp (-W * φ t z))) G :=
    ((hF2_int.integral_prod_right).congr (ae_of_all _ fun z ↦ by
      dsimp only [F2]; exact integral_const_mul (w z) _)).const_mul (τ ^ d)
  have hbound_int := integral_mono hint_inner
    (hint_w.const_mul ((12 * Real.pi * (1 + (d : ℝ))) ^ d *
      (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * concFunc (companionInfDivLaw a bW) ϰ))
    hinner_le
  rw [integral_const_mul, integral_const_mul] at hbound_int
  have hesseen' : concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (τ ^ d * ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖) := by
    calc concFunc (weightedSumLaw μ a) τ
        ≤ (4 * max 1 (Real.sqrt d)) ^ d * τ ^ d *
            ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun (weightedSumLaw μ a) t‖ :=
          hesseen
      _ = (4 * max 1 (Real.sqrt d)) ^ d * (τ ^ d * ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖) := by
          dsimp only [B]; ring
  calc concFunc (weightedSumLaw μ a) τ
      ≤ (4 * max 1 (Real.sqrt d)) ^ d *
          (τ ^ d * ∫ t in B, ‖charFun (weightedSumLaw μ a) t‖) := hesseen'
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d *
          (τ ^ d * (W⁻¹ * ∫ z, w z * (∫ t in B, Real.exp (-W * φ t z)) ∂G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_mono (by positivity))
          (by positivity)
    _ = (4 * max 1 (Real.sqrt d)) ^ d * W⁻¹ *
          (τ ^ d * ∫ z, w z * (∫ t in B, Real.exp (-W * φ t z)) ∂G) := by ring
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d * W⁻¹ *
          ((12 * Real.pi * (1 + (d : ℝ))) ^ d * (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
            concFunc (companionInfDivLaw a bW) ϰ *
            ∫ z, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d ∂G) :=
        mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = _ := by ring

/-- **Tail-probability symmetrization reduction (Eliseeva--Götze--Zaitsev, Lemma 2)**:
for any probability measure `μ` on `ℝ`, weights `a : Fin n → ℝ^d`, and `ϰ, τ > 0`,
$Q(F_a, \tau) \le C_d\,Q(H^{p(\tau/\varkappa)}, \varkappa)$. -/
theorem concFunc_weightedSumLaw_le_companion_tail {d n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → EuclideanSpace ℝ (Fin d)) {ϰ τ : ℝ} (hϰ : 0 < ϰ)
    (hτ : 0 < τ) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          concFunc (companionInfDivLaw a
            (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) ϰ := by
  set p : ℝ := symmTailProb (symmLaw μ) (τ / ϰ)
  let bp : ℝ≥0 := ⟨p, symmTailProb_nonneg _ _⟩
  rcases eq_or_lt_of_le (symmTailProb_nonneg (symmLaw μ) (τ / ϰ)) with hp0 | hp_pos
  · have hb0 : bp = 0 := NNReal.eq hp0.symm
    change concFunc (weightedSumLaw μ a) τ ≤ _ * concFunc (companionInfDivLaw a bp) ϰ
    rw [hb0, companionInfDivLaw_zero_rate, concFunc_dirac 0 hϰ.le, mul_one]
    have hC1 : (1 : ℝ) ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (4 * max 1 (Real.sqrt d)) ^ d :=
        one_le_pow₀ (by linarith [le_max_left (1 : ℝ) (Real.sqrt d)])
      have h2 : (1 : ℝ) ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d :=
        one_le_pow₀ (by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) d])
      have h3 : (1 : ℝ) ≤ (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast le_max_left 1 (Nat.ceil (Real.sqrt d)))
      simpa using mul_le_mul (mul_le_mul h1 h2 zero_le_one (by positivity))
        h3 zero_le_one (by positivity)
    exact (concFunc_le_one _ _).trans hC1
  · let S : Set ℝ := {z : ℝ | τ / ϰ < |z|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
    let w : ℝ → ℝ := S.indicator (1 : ℝ → ℝ)
    have hw_meas : Measurable w := measurable_one.indicator hS
    have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have hw_le : ∀ z, w z ≤ 1 := fun z ↦ by
      by_cases hz : z ∈ S <;> simp [w, hz]
    have hw0 : w 0 = 0 := by
      have h0 : (0 : ℝ) ∉ S := by simp [S, not_lt.mpr (div_pos hτ hϰ).le]
      simp [w, h0]
    have hW_eq : ∫ z, w z ∂(symmLaw μ) = p := by
      simpa [w, S, p, symmTailProb_def] using integral_indicator_one (μ := symmLaw μ) hS
    have hprod_eq : ∀ z : ℝ, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d = w z := fun z ↦ by
      by_cases hz : z ∈ S
      · have hz_abs : 0 < |z| := (div_pos hτ hϰ).trans hz
        have hlt : τ / (ϰ * |z|) < 1 := by
          rw [div_lt_one (mul_pos hϰ hz_abs)]
          exact (div_lt_iff₀ hϰ).mp hz |>.trans_eq (mul_comm _ _)
        simp [w, hz, Nat.floor_eq_zero.mpr hlt]
      · simp [w, hz]
    have hint_w : Integrable (fun z : ℝ ↦ w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d) (symmLaw μ) := by
      simp_rw [hprod_eq]
      exact (integrable_const (1 : ℝ)).indicator hS
    have hmain := concFunc_weightedSumLaw_le_of_weight μ a hτ hϰ hw_meas hw_nn hw_le hw0
      (hW_eq ▸ hp_pos) hint_w
    simp_rw [hprod_eq, hW_eq] at hmain
    have hcancel : p⁻¹ * p = 1 := inv_mul_cancel₀ hp_pos.ne'
    have hclean : (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * p⁻¹ * p =
        (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d := by
      rw [mul_assoc _ p⁻¹ p, hcancel, mul_one]
    rwa [hclean] at hmain

/-- **Shifted-scale tail-probability reduction (Corollary 2)**:
for any probability measure `μ` on `ℝ`, weights `a : Fin n → ℝ^d`, and `ϰ, δ, τ > 0`,
$Q(F_a, \tau) \le C_d (1 + \lfloor \varkappa / \delta \rfloor)^d
Q(H^{p(\tau/\varkappa)}, \delta)$. -/
theorem concFunc_weightedSumLaw_le_companion_tail_delta {d n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → EuclideanSpace ℝ (Fin d)) {ϰ δ τ : ℝ}
    (hϰ : 0 < ϰ) (hδ : 0 < δ) (hτ : 0 < τ) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ (2 * d) *
          (1 + (⌊ϰ / δ⌋₊ : ℝ)) ^ d *
            concFunc (companionInfDivLaw a
              (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) δ := by
  let bp : ℝ≥0 := ⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩
  have h1 := concFunc_weightedSumLaw_le_companion_tail μ a hϰ hτ
  have h2 := concFunc_le_mul_euclidean_ceil (companionInfDivLaw a bp) hϰ hδ
  rw [mul_pow] at h2
  calc concFunc (weightedSumLaw μ a) τ
      ≤ _ := h1
    _ ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d * (1 + (⌊ϰ / δ⌋₊ : ℝ)) ^ d *
            concFunc (companionInfDivLaw a bp) δ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [two_mul, pow_add]; ring

/-- **Weighted-integral symmetrization reduction (Götze--Zaitsev, Lemma 3)**:
for any probability measure `μ` on `ℝ`, weights `a : Fin n → ℝ^d`, and `ϰ, τ > 0`, writing
$\lambda = \lambda_d(\tau / \varkappa)$, whenever $\lambda > 0$ we have
$Q(F_a, \tau) \le C_d\,\lambda^{-1}\,Q(H^{\lambda}, \varkappa)$. -/
theorem concFunc_weightedSumLaw_le_companion_lambda {d n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → EuclideanSpace ℝ (Fin d)) {ϰ τ : ℝ}
    (hϰ : 0 < ϰ) (hτ : 0 < τ) (hlam : 0 < symmLambda d (symmLaw μ) (τ / ϰ)) :
    concFunc (weightedSumLaw μ a) τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
        (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ / ϰ))⁻¹ *
            concFunc (companionInfDivLaw a
              (⟨symmLambda d (symmLaw μ) (τ / ϰ), hlam.le⟩ : ℝ≥0)) ϰ := by
  let w : ℝ → ℝ := symmLambdaIntegrand d (τ / ϰ)
  have hw_meas : Measurable w := measurable_symmLambdaIntegrand d (τ / ϰ)
  have hw_nn : ∀ z, 0 ≤ w z := symmLambdaIntegrand_nonneg d (τ / ϰ)
  have hw_le : ∀ z, w z ≤ 1 := symmLambdaIntegrand_le_one d (τ / ϰ)
  have hw0 : w 0 = 0 := by simp [w, symmLambdaIntegrand_def]
  have hprod_le : ∀ z : ℝ, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d ≤ 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [hw0]
    · simp only [w, symmLambdaIntegrand_def, hz, ↓reduceIte]
      have hdiv : τ / ϰ / |z| = τ / (ϰ * |z|) := by rw [div_div]
      rw [hdiv, inv_mul_cancel₀ (by positivity)]
  have hmeas_p : Measurable fun z : ℝ ↦ w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d := by
    have h1 : Measurable fun z : ℝ ↦ τ / (ϰ * |z|) :=
      measurable_const.div (measurable_const.mul continuous_abs.measurable)
    exact hw_meas.mul ((measurable_const.add
      (measurable_from_nat.comp (Nat.measurable_floor.comp h1))).pow_const d)
  have hint_p : Integrable (fun z : ℝ ↦ w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d) (symmLaw μ) :=
    (integrable_const (1 : ℝ)).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn z) (by positivity))]
        exact hprod_le z)
  have hmain := concFunc_weightedSumLaw_le_of_weight μ a hτ hϰ hw_meas hw_nn hw_le hw0 hlam hint_p
  have hint_prod : ∫ z, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d ∂(symmLaw μ) ≤ 1 :=
    (integral_mono hint_p (integrable_const 1) hprod_le).trans_eq (by simp)
  refine hmain.trans ?_
  calc (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ / ϰ))⁻¹ *
          (∫ z, w z * (1 + (⌊τ / (ϰ * |z|)⌋₊ : ℝ)) ^ d ∂(symmLaw μ)) *
          concFunc (companionInfDivLaw a ⟨symmLambda d (symmLaw μ) (τ / ϰ), hlam.le⟩) ϰ
      ≤ (4 * max 1 (Real.sqrt d)) ^ d * (12 * Real.pi * (1 + (d : ℝ))) ^ d *
          (max 1 (Nat.ceil (Real.sqrt d)) : ℝ) ^ d *
          (symmLambda d (symmLaw μ) (τ / ϰ))⁻¹ * 1 *
          concFunc (companionInfDivLaw a ⟨symmLambda d (symmLaw μ) (τ / ϰ), hlam.le⟩) ϰ := by
        refine mul_le_mul_of_nonneg_right ?_ (concFunc_nonneg _ _)
        gcongr
    _ = _ := by ring

private def realToEucOne : ℝ ≃ₗᵢ[ℝ] Euc 1 where
  toFun := fun x ↦ WithLp.toLp 2 fun _ ↦ x
  invFun := fun v ↦ v 0
  map_add' := fun x y ↦ by ext i; simp
  map_smul' := fun c x ↦ by ext i; simp
  left_inv := fun x ↦ rfl
  right_inv := fun v ↦ by ext i; obtain rfl := Fin.eq_zero i; rfl
  norm_map' := fun x ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma concFunc_map_realToEucOne (F : Measure ℝ) (r : ℝ) :
    concFunc (F.map realToEucOne) r = concFunc F r := by
  have hset : ∀ x : Euc 1,
      realToEucOne ⁻¹' Metric.closedBall x (r / 2) =
        Metric.closedBall (realToEucOne.symm x) (r / 2) := fun x ↦ by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rw [show y - realToEucOne.symm x = realToEucOne.symm (realToEucOne y - x) by simp [map_sub],
      realToEucOne.symm.norm_map]
  simp_rw [concFunc_def, measureReal_def,
    Measure.map_apply realToEucOne.continuous.measurable Metric.isClosed_closedBall.measurableSet,
    hset, ← measureReal_def]
  exact realToEucOne.toEquiv.symm.iSup_comp (g := fun y : ℝ ↦ F.real (Metric.closedBall y (r / 2)))

private lemma weightedSumLawReal_map_realToEucOne {n : ℕ} (μ : Measure ℝ) (a : Fin n → ℝ) :
    (weightedSumLawReal μ a).map realToEucOne =
      weightedSumLaw μ (fun k ↦ realToEucOne (a k)) := by
  rw [weightedSumLawReal_def, weightedSumLaw_def,
    Measure.map_map realToEucOne.continuous.measurable (by fun_prop)]
  congr 1; ext x i; simp [realToEucOne, smul_eq_mul]

private lemma companionInfDivLaw_map_realToEucOne {n : ℕ} (a : Fin n → ℝ) (b : ℝ≥0) :
    (companionInfDivLaw a b).map realToEucOne =
      companionInfDivLaw (fun k ↦ realToEucOne (a k)) b := by
  rw [companionInfDivLaw_def, companionInfDivLaw_def]
  split_ifs with hn
  · rw [Measure.map_dirac' realToEucOne.continuous.measurable, map_zero]
  · have : IsProbabilityMeasure (symmSpectralMeasure a) :=
      isProbabilityMeasure_symmSpectralMeasure (Nat.pos_of_ne_zero hn) a
    have hmap := TauCeti.Probability.map_compoundPoissonMeasure (((n : ℝ≥0) * b) / 2)
      (symmSpectralMeasure a) realToEucOne.toLinearEquiv.toAddMonoidHom
      realToEucOne.continuous.measurable
    have hcoe : (realToEucOne.toLinearEquiv.toAddMonoidHom : ℝ → Euc 1) = realToEucOne := rfl
    rw [hcoe] at hmap
    rw [hmap]
    congr 1
    rw [symmSpectralMeasure_def, symmSpectralMeasure_def]
    ext s hs
    rw [Measure.map_apply realToEucOne.continuous.measurable hs, _root_.smul_apply,
      _root_.smul_apply, ← Measure.map_apply realToEucOne.continuous.measurable hs]
    congr 1
    have hmap_sum : ∀ (t : Finset (Fin n)) (f : Fin n → Measure ℝ),
        (∑ k ∈ t, f k).map realToEucOne = ∑ k ∈ t, (f k).map realToEucOne := by
      intro t f; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert k t hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk,
          Measure.map_add _ _ realToEucOne.continuous.measurable, ih]
    have hsum_eq : (∑ k : Fin n, (Measure.dirac (a k) + Measure.dirac (-a k))).map realToEucOne =
        ∑ k : Fin n, (Measure.dirac (realToEucOne (a k)) +
          Measure.dirac (-realToEucOne (a k))) := by
      rw [hmap_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Measure.map_add _ _ realToEucOne.continuous.measurable,
        Measure.map_dirac' realToEucOne.continuous.measurable,
        Measure.map_dirac' realToEucOne.continuous.measurable, map_neg]
    rw [hsum_eq]

/-- One-dimensional specialization of `concFunc_weightedSumLaw_le_companion_tail`. -/
theorem concFunc_weightedSumLawReal_le_companion_tail {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → ℝ) {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ) :
    concFunc (weightedSumLawReal μ a) τ ≤
      96 * Real.pi *
        concFunc (companionInfDivLaw a
          (⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩ : ℝ≥0)) ϰ := by
  let bp : ℝ≥0 := ⟨symmTailProb (symmLaw μ) (τ / ϰ), symmTailProb_nonneg _ _⟩
  have h1 := concFunc_weightedSumLaw_le_companion_tail μ (fun k ↦ realToEucOne (a k)) hϰ hτ
  have h2 : concFunc (companionInfDivLaw (fun k ↦ realToEucOne (a k)) bp) ϰ =
      concFunc (companionInfDivLaw a bp) ϰ := by
    rw [← companionInfDivLaw_map_realToEucOne, concFunc_map_realToEucOne]
  have h3 : concFunc (weightedSumLaw μ fun k ↦ realToEucOne (a k)) τ =
      concFunc (weightedSumLawReal μ a) τ := by
    rw [← weightedSumLawReal_map_realToEucOne, concFunc_map_realToEucOne]
  change concFunc (weightedSumLaw μ fun k ↦ realToEucOne (a k)) τ ≤
    _ * concFunc (companionInfDivLaw (fun k ↦ realToEucOne (a k)) bp) ϰ at h1
  rw [h2, h3] at h1
  refine h1.trans_eq ?_
  have hconst : (4 * max 1 (Real.sqrt (1 : ℕ))) ^ 1 * (12 * Real.pi * (1 + ((1 : ℕ) : ℝ))) ^ 1 *
      (max 1 (Nat.ceil (Real.sqrt (1 : ℕ))) : ℝ) ^ 1 = 96 * Real.pi := by
    norm_num; ring
  rw [hconst]

/-- One-dimensional specialization of `concFunc_weightedSumLaw_le_companion_lambda`. -/
theorem concFunc_weightedSumLawReal_le_companion_lambda {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (a : Fin n → ℝ) {ϰ τ : ℝ} (hϰ : 0 < ϰ) (hτ : 0 < τ)
    (hlam : 0 < symmLambda 1 (symmLaw μ) (τ / ϰ)) :
    concFunc (weightedSumLawReal μ a) τ ≤
      96 * Real.pi * (symmLambda 1 (symmLaw μ) (τ / ϰ))⁻¹ *
        concFunc (companionInfDivLaw a
          (⟨symmLambda 1 (symmLaw μ) (τ / ϰ), hlam.le⟩ : ℝ≥0)) ϰ := by
  let bl : ℝ≥0 := ⟨symmLambda 1 (symmLaw μ) (τ / ϰ), hlam.le⟩
  have h1 := concFunc_weightedSumLaw_le_companion_lambda μ (fun k ↦ realToEucOne (a k)) hϰ hτ hlam
  have h2 : concFunc (companionInfDivLaw (fun k ↦ realToEucOne (a k)) bl) ϰ =
      concFunc (companionInfDivLaw a bl) ϰ := by
    rw [← companionInfDivLaw_map_realToEucOne, concFunc_map_realToEucOne]
  have h3 : concFunc (weightedSumLaw μ fun k ↦ realToEucOne (a k)) τ =
      concFunc (weightedSumLawReal μ a) τ := by
    rw [← weightedSumLawReal_map_realToEucOne, concFunc_map_realToEucOne]
  change concFunc (weightedSumLaw μ fun k ↦ realToEucOne (a k)) τ ≤
    _ * concFunc (companionInfDivLaw (fun k ↦ realToEucOne (a k)) bl) ϰ at h1
  rw [h2, h3] at h1
  refine h1.trans_eq ?_
  have hconst : (4 * max 1 (Real.sqrt (1 : ℕ))) ^ 1 * (12 * Real.pi * (1 + ((1 : ℕ) : ℝ))) ^ 1 *
      (max 1 (Nat.ceil (Real.sqrt (1 : ℕ))) : ℝ) ^ 1 = 96 * Real.pi := by
    norm_num; ring
  rw [hconst]

end SymmReduction

end ProbabilityTheory
