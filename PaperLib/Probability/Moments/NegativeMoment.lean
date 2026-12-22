module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Negative Moments via Gamma–Laplace Representation and Asymptotics for Independent Sums

Gamma–Laplace integral representations of negative powers and negative moments of positive random
variables, a product-Laplace integrability criterion for finite sums of independent random
variables, and the exact asymptotic limit for negative moments of partial sums of independent
nonnegative random variables.

## Main declarations

* `ProbabilityTheory.rpow_neg_eq_inv_Gamma_mul_integral_exp`,
  `ProbabilityTheory.lintegral_rpow_neg_eq_mul_lintegral_exp`,
  `ProbabilityTheory.integrable_rpow_neg_of_integrableOn_laplace`,
  `ProbabilityTheory.integral_rpow_neg_eq_inv_Gamma_mul_integral_laplace`: deterministic,
  extended-real Tonelli, and Bochner Gamma–Laplace negative-moment identities.
* `ProbabilityTheory.integral_exp_neg_mul_sum_eq_prod`,
  `ProbabilityTheory.integrableOn_Ioi_rpow_mul_prod_one_add_mul_rpow_neg`,
  `ProbabilityTheory.integrable_sum_rpow_neg_of_iIndepFun_laplace_le`,
  `ProbabilityTheory.integral_sum_rpow_neg_le_of_iIndepFun_laplace_le`: Laplace factorization
  and polynomial-decay negative-moment criterion for finite independent sums.
* `ProbabilityTheory.rpow_neg_integral_le_integral_rpow_neg`,
  `ProbabilityTheory.integrable_sum_rpow_neg_of_ge`: Jensen inequality and monotonicity of
  negative-moment integrability for partial sums.
* `ProbabilityTheory.tendsto_rpow_mul_integral_sum_rpow_neg`,
  `ProbabilityTheory.tendsto_rpow_mul_integral_sum_rpow_neg_one`,
  `ProbabilityTheory.exists_integral_sum_rpow_neg_le_mul_rpow_neg`: exact asymptotic limit
  `n ^ α * 𝔼[(∑_{k < n} Y_k) ^ (-α)] → μ ^ (-α)`, unit-mean case, and uniform `O(n ^ (-α))` bound.
* `ProbabilityTheory.integral_sum_const_rpow_neg`,
  `ProbabilityTheory.tendsto_rpow_mul_integral_sum_const_rpow_neg`,
  `ProbabilityTheory.exists_iIndepFun_tendsto_rpow_mul_integral_sum_rpow_neg`,
  `ProbabilityTheory.exists_iIndepFun_laplace_sum_rpow_neg`: deterministic and nontrivial
  two-point examples.

## References

* Nguyen Tien Dung, *Rates of Fisher information convergence in the central limit theorem for
  nonlinear statistics*, arXiv:2205.14446 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Gamma–Laplace representation of negative powers and negative moments -/

section GammaLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t * a)) (Set.Ioi 0) volume := by
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (α - 1))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 1)) (c := (0 : ℝ)) ha).mpr
      (by simpa using Real.GammaIntegral_convergent hα)
  refine IntegrableOn.congr_fun (hcomp.const_mul (a ^ (1 - α))) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow ha.le (le_of_lt ht)]
  have hpow : a ^ (1 - α) * a ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ha]; ring_nf; exact Real.rpow_zero a
  calc
    a ^ (1 - α) * (Real.exp (-(a * t)) * (a ^ (α - 1) * t ^ (α - 1)))
        = (a ^ (1 - α) * a ^ (α - 1)) * (t ^ (α - 1) * Real.exp (-(a * t))) := by ring
    _ = t ^ (α - 1) * Real.exp (-t * a) := by rw [hpow, one_mul]; congr 2; ring

/-- Deterministic Gamma–Laplace representation of negative real powers:
for `0 < a` and `0 < α`,
`a ^ (-α) = (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi 0, t ^ (α - 1) * Real.exp (-t * a)`. -/
theorem rpow_neg_eq_inv_Gamma_mul_integral_exp {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    a ^ (-α) = (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-t * a) := by
  have h_eq : (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-t * a)) =
      fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-(a * t)) := by ext t; congr 2; ring
  rw [h_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi hα ha, one_div, Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le]
  field_simp [(Real.Gamma_pos_of_pos hα).ne']

/-- Extended-real Tonelli identity expressing the `lintegral` of `Y ^ (-α)` in terms of the
Gamma–Laplace kernel for any `SFinite` measure `P` and `P`-a.e. positive measurable `Y`. -/
theorem lintegral_rpow_neg_eq_mul_lintegral_exp [SFinite P] {Y : Ω → ℝ} {α : ℝ}
    (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-α)) ∂P =
      ENNReal.ofReal (Real.Gamma α)⁻¹ *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (α - 1)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (-t * Y ω)) ∂P := by
  have hGinv_nn : 0 ≤ (Real.Gamma α)⁻¹ := (inv_pos.mpr (Real.Gamma_pos_of_pos hα)).le
  have hstep1 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-α)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.Gamma α)⁻¹ *
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (α - 1)) * ENNReal.ofReal (Real.exp (-t * Y ω))) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    dsimp only
    rw [rpow_neg_eq_inv_Gamma_mul_integral_exp hω hα, ENNReal.ofReal_mul hGinv_nn]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_mul_exp_neg_mul hω hα)]
    · exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  rw [hstep1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun ω (t : ℝ) ↦
        ENNReal.ofReal (t ^ (α - 1)) * ENNReal.ofReal (Real.exp (-t * Y ω)))
      (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (measurable_snd.aemeasurable.pow_const (α - 1))).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable (measurable_snd.aemeasurable.neg.mul hY.comp_fst)))
  rw [lintegral_lintegral_swap hmeas_prod]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma lintegral_rpow_neg_eq_ofReal_laplace [IsFiniteMeasure P] {Y : Ω → ℝ} {α : ℝ}
    (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α)
    (hL : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P)
      (Set.Ioi 0) volume) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-α)) ∂P =
      ENNReal.ofReal ((Real.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P) := by
  have hL_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [lintegral_rpow_neg_eq_mul_lintegral_exp hY hpos hα,
    ENNReal.ofReal_mul (inv_pos.mpr (Real.Gamma_pos_of_pos hα)).le]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hL hL_nn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hint_exp : Integrable (fun ω ↦ Real.exp (-t * Y ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp_aemeasurable (hY.const_mul (-t))).aestronglyMeasurable
      (hpos.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < t from ht]))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all P fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)]

/-- Bochner integrability of `Y ^ (-α)` from integrability on `(0, ∞)` of the Gamma-weighted
Laplace transform `t ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P`. -/
theorem integrable_rpow_neg_of_integrableOn_laplace [IsFiniteMeasure P] {Y : Ω → ℝ} {α : ℝ}
    (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α)
    (hL : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P)
      (Set.Ioi 0) volume) :
    Integrable (fun ω ↦ Y ω ^ (-α)) P := by
  refine ⟨(hY.pow_const (-α)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hpos.mono fun _ h ↦ Real.rpow_nonneg h.le _)).mpr ?_⟩
  rw [lintegral_rpow_neg_eq_ofReal_laplace hY hpos hα hL]
  exact ENNReal.ofReal_lt_top

/-- Bochner Gamma–Laplace identity for the negative moment of a positive random variable:
`∫ ω, Y ω ^ (-α) ∂P = (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi 0, t ^ (α - 1) * ∫ ω, exp (-t * Y ω) ∂P`.
-/
theorem integral_rpow_neg_eq_inv_Gamma_mul_integral_laplace [IsFiniteMeasure P] {Y : Ω → ℝ}
    {α : ℝ} (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α)
    (hL : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P)
      (Set.Ioi 0) volume) :
    ∫ ω, Y ω ^ (-α) ∂P =
      (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P := by
  have h_rpow_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω ^ (-α) := hpos.mono fun _ h ↦ Real.rpow_nonneg h.le _
  have hL_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ t ^ (α - 1) * ∫ ω, Real.exp (-t * Y ω) ∂P :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae h_rpow_nn)
    (mul_nonneg (inv_pos.mpr (Real.Gamma_pos_of_pos hα)).le (integral_nonneg_of_ae hL_nn))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_rpow_neg_of_integrableOn_laplace hY hpos hα hL) h_rpow_nn,
    lintegral_rpow_neg_eq_ofReal_laplace hY hpos hα hL]

/-- Factorization of the Laplace transform of a finite sum of independent random variables. -/
theorem integral_exp_neg_mul_sum_eq_prod {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P) (t : ℝ) :
    ∫ ω, Real.exp (-t * ∑ k, Y k ω) ∂P = ∏ k, ∫ ω, Real.exp (-t * Y k ω) ∂P := by
  have h_eq : (fun ω ↦ Real.exp (-t * ∑ k, Y k ω)) = fun ω ↦ ∏ k, Real.exp (-t * Y k ω) := by
    ext ω; rw [Finset.mul_sum, Real.exp_sum]
  rw [h_eq]
  exact hindep.integral_fun_prod_comp hmeas fun _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable

/-- Integrability on `(0, ∞)` of the Gamma-weighted product of polynomial-decay Laplace upper
bounds `t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k)` whenever `0 < α < ∑ k, b k`. -/
theorem integrableOn_Ioi_rpow_mul_prod_one_add_mul_rpow_neg {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {α : ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hα : 0 < α) (hαb : α < ∑ k, b k) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k)) (Set.Ioi 0) volume := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hαb; linarith
  set aMin : ℝ := Finset.univ.inf' hne a
  have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ ha k
  set B : ℝ := ∑ k, b k
  have hprod_le : ∀ t : ℝ, 0 < t → ∏ k, (1 + t * a k) ^ (-b k) ≤ (1 + t * aMin) ^ (-B) := by
    intro t ht
    have h1 : ∏ k, (1 + t * a k) ^ (-b k) ≤ ∏ k, (1 + t * aMin) ^ (-b k) :=
      Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (by nlinarith [ha k]) _) fun k _ ↦
        Real.rpow_le_rpow_of_nonpos (by nlinarith [haMin_pos])
          (by nlinarith [Finset.inf'_le a (Finset.mem_univ k)]) (neg_nonpos.mpr (hb k).le)
    exact h1.trans_eq <| by
      rw [← Real.rpow_sum_of_pos (by nlinarith [haMin_pos]), Finset.sum_neg_distrib]
  have hnn : ∀ t : ℝ, 0 < t → 0 ≤ t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k) := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _)
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (by nlinarith [ha k]) _)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k))
      (Set.Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul <|
      continuousOn_finsetProd Finset.univ fun k _ ↦
        ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun t ht ↦ Or.inl (ne_of_gt (by nlinarith [ha k, show (0 : ℝ) < t from ht]))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' (hcont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hnn t ht.1)]
    calc
      t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k)
          ≤ t ^ (α - 1) * (1 + t * aMin) ^ (-B) :=
        mul_le_mul_of_nonneg_left (hprod_le t ht.1) (Real.rpow_nonneg ht.1.le _)
      _ ≤ t ^ (α - 1) * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [haMin_pos, ht.1]) (by linarith))
        (Real.rpow_nonneg ht.1.le _)
      _ = t ^ (α - 1) := mul_one _
  · have hdom : IntegrableOn (fun t : ℝ ↦ aMin ^ (-B) * t ^ (α - B - 1)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - B - 1 < -1) zero_lt_one).const_mul _
    refine hdom.mono' (hcont.mono (Set.Ioi_subset_Ioi zero_le_one)
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (hnn t ht0)]
    calc
      t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k)
          ≤ t ^ (α - 1) * (1 + t * aMin) ^ (-B) :=
        mul_le_mul_of_nonneg_left (hprod_le t ht0) (Real.rpow_nonneg ht0.le _)
      _ ≤ t ^ (α - 1) * (t * aMin) ^ (-B) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos ht0 haMin_pos) (by linarith) (by linarith))
        (Real.rpow_nonneg ht0.le _)
      _ = aMin ^ (-B) * t ^ (α - B - 1) := by
        rw [Real.mul_rpow ht0.le haMin_pos.le]
        have hpow : t ^ (α - 1) * t ^ (-B) = t ^ (α - B - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        rw [← hpow]; ring

private lemma integrableOn_laplace_of_iIndepFun_laplace_le {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ι → ℝ} {α : ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ k, Y k ω)
    (hα : 0 < α) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hαb : α < ∑ k, b k)
    (hlap : ∀ k, ∀ t ≥ 0, ∫ ω, Real.exp (-t * Y k ω) ∂P ≤ (1 + t * a k) ^ (-b k)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * ∑ k, Y k ω) ∂P)
      (Set.Ioi 0) volume := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ k, Y k ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmeas k
  have hcont_lap : ContinuousOn (fun t : ℝ ↦ ∫ ω, Real.exp (-t * ∑ k, Y k ω) ∂P) (Set.Ioi 0) := by
    intro t₀ ht₀
    refine (continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦
        (Real.measurable_exp.comp_aemeasurable (hsum_meas.const_mul (-t))).aestronglyMeasurable)
      (eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun t ht ↦ by
        filter_upwards [hpos] with ω hω
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < t from ht]), isOpen_Ioi, ht₀⟩)
      (integrable_const 1)
      (ae_of_all P fun _ ↦
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt)
      ).continuousWithinAt
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (α - 1) * ∫ ω, Real.exp (-t * ∑ k, Y k ω) ∂P)
      (volume.restrict (Set.Ioi 0)) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul hcont_lap
      ).aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_Ioi_rpow_mul_prod_one_add_mul_rpow_neg ha hb hα hαb).mono' hmeas_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)),
    integral_exp_neg_mul_sum_eq_prod hindep hmeas t]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun k _ ↦ hlap k t ht0.le)
    (Real.rpow_nonneg ht0.le _)

/-- Polynomial-decay Laplace criterion for integrability of the negative moment `(∑ k, Y k) ^ (-α)`
of a finite sum of independent random variables. -/
theorem integrable_sum_rpow_neg_of_iIndepFun_laplace_le {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ι → ℝ} {α : ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ k, Y k ω)
    (hα : 0 < α) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hαb : α < ∑ k, b k)
    (hlap : ∀ k, ∀ t ≥ 0, ∫ ω, Real.exp (-t * Y k ω) ∂P ≤ (1 + t * a k) ^ (-b k)) :
    Integrable (fun ω ↦ (∑ k, Y k ω) ^ (-α)) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact integrable_rpow_neg_of_integrableOn_laplace
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmeas k) hpos hα
    (integrableOn_laplace_of_iIndepFun_laplace_le hindep hmeas hpos hα ha hb hαb hlap)

/-- Polynomial-decay Laplace upper bound for the negative moment `∫ ω, (∑ k, Y k ω) ^ (-α) ∂P`
of a finite sum of independent random variables. -/
theorem integral_sum_rpow_neg_le_of_iIndepFun_laplace_le {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ι → ℝ} {α : ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ k, Y k ω)
    (hα : 0 < α) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hαb : α < ∑ k, b k)
    (hlap : ∀ k, ∀ t ≥ 0, ∫ ω, Real.exp (-t * Y k ω) ∂P ≤ (1 + t * a k) ^ (-b k)) :
    ∫ ω, (∑ k, Y k ω) ^ (-α) ∂P ≤
      (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL := integrableOn_laplace_of_iIndepFun_laplace_le hindep hmeas hpos hα ha hb hαb hlap
  rw [integral_rpow_neg_eq_inv_Gamma_mul_integral_laplace
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmeas k) hpos hα hL]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (Real.Gamma_pos_of_pos hα)).le
  refine setIntegral_mono_on hL
    (integrableOn_Ioi_rpow_mul_prod_one_add_mul_rpow_neg ha hb hα hαb) measurableSet_Ioi
    fun t ht ↦ ?_
  rw [integral_exp_neg_mul_sum_eq_prod hindep hmeas t]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun k _ ↦ hlap k t (le_of_lt ht))
    (Real.rpow_nonneg (le_of_lt ht) _)

end GammaLaplace

/-! ### Jensen inequality and monotonicity of negative moments -/

section JensenAndMonotonicity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Jensen's inequality for the negative power `x ↦ x ^ (-α)` (`0 < α`) on a probability space:
`(∫ ω, Y ω ∂P) ^ (-α) ≤ ∫ ω, Y ω ^ (-α) ∂P` whenever `0 < Y` a.e. and both `Y` and `Y ^ (-α)` are
integrable. -/
theorem rpow_neg_integral_le_integral_rpow_neg [IsProbabilityMeasure P] {Y : Ω → ℝ} {α : ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hα : 0 < α)
    (hY : Integrable Y P) (hY_neg : Integrable (fun ω ↦ Y ω ^ (-α)) P) :
    (∫ ω, Y ω ∂P) ^ (-α) ≤ ∫ ω, Y ω ^ (-α) ∂P := by
  set m : ℝ := ∫ ω, Y ω ∂P
  have hm_pos : 0 < m :=
    (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hY).mpr <| by
      have h_eq : Function.support Y =ᵐ[P] (Set.univ : Set Ω) :=
        hpos.mono fun _ hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω.ne'⟩
      rw [measure_congr h_eq, measure_univ]; exact zero_lt_one
  have hmul_int : Integrable (fun ω ↦ α * (Y ω / m - 1)) P :=
    ((hY.div_const m).sub (integrable_const (1 : ℝ))).const_mul α
  have hlin_int : Integrable (fun ω ↦ m ^ (-α) * (1 - α * (Y ω / m - 1))) P :=
    ((integrable_const (1 : ℝ)).sub hmul_int).const_mul (m ^ (-α))
  have hlin_eval : ∫ ω, m ^ (-α) * (1 - α * (Y ω / m - 1)) ∂P = m ^ (-α) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) hmul_int,
      integral_const_mul, integral_sub (hY.div_const m) (integrable_const 1),
      integral_div, integral_const, probReal_univ, one_smul]
    change m ^ (-α) * (1 - α * (m / m - 1)) = m ^ (-α)
    rw [div_self hm_pos.ne', sub_self, mul_zero, sub_zero, mul_one]
  rw [← hlin_eval]
  refine integral_mono_ae hlin_int hY_neg ?_
  filter_upwards [hpos] with ω hω
  set u : ℝ := Y ω / m
  have hu : 0 < u := div_pos hω hm_pos
  have hexp : 1 - α * (u - 1) ≤ u ^ (-α) := by
    have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    calc
      1 - α * (u - 1) = -α * (u - 1) + 1 := by ring
      _ ≤ Real.exp (-α * (u - 1)) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log u * (-α)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = u ^ (-α) := (Real.rpow_def_of_pos hu (-α)).symm
  calc
    m ^ (-α) * (1 - α * (u - 1))
        ≤ m ^ (-α) * u ^ (-α) := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hm_pos.le _)
    _ = (m * u) ^ (-α) := (Real.mul_rpow hm_pos.le hu.le).symm
    _ = Y ω ^ (-α) := by congr 1; exact mul_div_cancel₀ (Y ω) hm_pos.ne'

/-- Monotonicity of negative-moment integrability for partial sums of nonnegative random variables:
if `(∑ k ∈ Finset.range n₀, Y k) ^ (-α)` is integrable and a.e. positive, then the same holds for
every `n ≥ n₀`. -/
theorem integrable_sum_rpow_neg_of_ge {Y : ℕ → Ω → ℝ} {α : ℝ} {n₀ n : ℕ}
    (hmeas : ∀ k < n, AEMeasurable (Y k) P)
    (hnonneg : ∀ k < n, ∀ᵐ ω ∂P, 0 ≤ Y k ω)
    (hα : 0 < α) (hn : n₀ ≤ n)
    (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P) :
    Integrable (fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) ^ (-α)) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun k hk ↦ hmeas k (Finset.mem_range.mp hk)
  have hall_nn : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, 0 ≤ Y k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hnonneg k (Finset.mem_range.mp hk)
  refine hint.mono' (hsum_meas.pow_const (-α)).aestronglyMeasurable ?_
  filter_upwards [hpos, hall_nn] with ω hω_pos hω_nn
  have hle : ∑ k ∈ Finset.range n₀, Y k ω ≤ ∑ k ∈ Finset.range n, Y k ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k hk _ ↦ hω_nn k hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hω_pos hle).le _)]
  exact Real.rpow_le_rpow_of_nonpos hω_pos hle (neg_nonpos.mpr hα.le)

end JensenAndMonotonicity

/-! ### Asymptotics of negative moments of sums of independent nonnegative variables -/

section Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_of_integrable_sq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) :
    Integrable X P := by
  refine ((integrable_const (1 : ℝ)).add hX2).mono' hX.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]; change |X ω| ≤ 1 + X ω ^ 2
  nlinarith [sq_abs (X ω), sq_nonneg (|X ω| - 1)]

private lemma sub_min_le_sq_div {y M : ℝ} (hy : 0 ≤ y) (hM : 0 < M) :
    y - min y M ≤ y ^ 2 / M := by
  by_cases h : y ≤ M
  · rw [min_eq_left h, sub_self]; positivity
  · push Not at h; rw [min_eq_right h.le, le_div_iff₀ hM]; nlinarith

private lemma setIntegral_compl_sum_rpow_neg_le {Y : ℕ → Ω → ℝ} {α M u : ℝ} {n₀ n : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, Measurable (Y k))
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hα : 0 < α) (hn_le : n₀ ≤ n)
    (hpos₀ : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint₀ : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P)
    (hSn_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) ^ (-α)) P) :
    let A : Set Ω := {ω | u * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, min (Y k ω) M}
    ∫ ω in Aᶜ, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
      (∫ ω, (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α) ∂P) * P.real Aᶜ := by
  intro A
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun k _ ↦ (hmeas k).min measurable_const)
  have hall_nn : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, 0 ≤ Y k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hnonneg k
  have h_le_I0 : ∫ ω in Aᶜ, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
      ∫ ω in Aᶜ, (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α) ∂P := by
    refine setIntegral_mono_ae_restrict hSn_int.integrableOn hint₀.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hpos₀, ae_restrict_of_ae hall_nn] with ω hω₀ hω_nn
    exact Real.rpow_le_rpow_of_nonpos hω₀
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) fun k hk _ ↦ hω_nn k hk)
      (neg_nonpos.mpr hα.le)
  have hbase := hindep.indepFun_finset (Finset.range n₀) (Finset.Ico n₀ n)
    (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega) hmeas
  let φ : (Finset.range n₀ → ℝ) → ℝ := fun x ↦ (∑ i, x i) ^ (-α)
  let S_bad : Set (Finset.Ico n₀ n → ℝ) := {x | ∑ j, min (x j) M < u * (n : ℝ)}
  let ψ : (Finset.Ico n₀ n → ℝ) → ℝ := S_bad.indicator (1 : (Finset.Ico n₀ n → ℝ) → ℝ)
  have hφ : Measurable φ :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).pow_const (-α)
  have hψ : Measurable ψ := measurable_const.indicator <| measurableSet_lt
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).min measurable_const)
    measurable_const
  have h_indep_split : IndepFun
      (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) (Aᶜ.indicator (1 : Ω → ℝ)) P := by
    convert hbase.comp hφ hψ using 1
    · ext ω; dsimp only [Function.comp_apply, φ]
      congr 1; exact (Finset.sum_attach (Finset.range n₀) (fun k ↦ Y k ω)).symm
    · ext ω; dsimp only [Function.comp_apply, ψ]
      have hsum_eq : (∑ j : Finset.Ico n₀ n, min (Y j.val ω) M) =
          ∑ k ∈ Finset.Ico n₀ n, min (Y k ω) M :=
        Finset.sum_attach (Finset.Ico n₀ n) (fun k ↦ min (Y k ω) M)
      by_cases hω : ω ∈ Aᶜ
      · have hω' : (fun j : Finset.Ico n₀ n ↦ Y j.val ω) ∈ S_bad := by
          simp only [S_bad, Set.mem_ofPred_eq, hsum_eq]; simpa [A] using hω
        simp [hω, hω']
      · have hω' : (fun j : Finset.Ico n₀ n ↦ Y j.val ω) ∉ S_bad := by
          simp only [S_bad, Set.mem_ofPred_eq, not_lt, hsum_eq]; simpa [A] using hω
        simp [hω, hω']
  refine h_le_I0.trans_eq ?_
  rw [← integral_indicator hA_meas.compl]
  have heq : Aᶜ.indicator (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) =
      fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α) * Aᶜ.indicator (1 : Ω → ℝ) ω := by
    ext ω; by_cases hω : ω ∈ Aᶜ <;> simp [hω]
  rw [heq, h_indep_split.integral_fun_mul_eq_mul_integral
    ((Finset.measurable_sum _ fun k _ ↦ hmeas k).pow_const (-α)).aestronglyMeasurable
    (measurable_const.indicator hA_meas.compl).aestronglyMeasurable,
    integral_indicator_one hA_meas.compl]

private lemma measureReal_compl_trunc_sum_le {Y : ℕ → Ω → ℝ} {M u v : ℝ} {n₀ n : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, Measurable (Y k))
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hM_pos : 0 < M) (hu_lt_v : u < v) (hn_gt : n₀ < n)
    (hm_ge : v * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, ∫ ω, min (Y k ω) M ∂P) :
    P.real {ω | u * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, min (Y k ω) M}ᶜ ≤
      Real.exp (-((v - u) ^ 2 / (2 * (((‖M - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) * (n : ℝ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z : ℕ → Ω → ℝ := fun k ω ↦ min (Y k ω) M
  let W : ℕ → Ω → ℝ := fun k ω ↦ (∫ ω', Z k ω' ∂P) - Z k ω
  let c₀ : ℝ≥0 := (‖M - 0‖₊ / 2) ^ 2
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by
    simp only [c₀, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hM_pos.le]; positivity
  have hW_indep : iIndepFun W P := hindep.comp (fun k x ↦ (∫ ω', Z k ω' ∂P) - min x M)
    fun _ ↦ measurable_const.sub (measurable_id.min measurable_const)
  have hW_subG : ∀ k, HasSubgaussianMGF (W k) c₀ P := fun k ↦
    ((hasSubgaussianMGF_of_mem_Icc ((hmeas k).min measurable_const).aemeasurable
      ((hnonneg k).mono fun ω hω ↦ ⟨le_min hω hM_pos.le, min_le_right _ _⟩)).neg).congr
      (ae_of_all P fun ω ↦ by simp [W, Z])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le n₀) hn_gt)
  have hAc_sub : {ω | u * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, Z k ω}ᶜ ⊆
      {ω | (v - u) * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, W k ω} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq, W, Finset.sum_sub_distrib]; linarith
  refine ((measureReal_mono hAc_sub).trans <|
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.Ico n₀ n)
      (c := fun _ ↦ c₀) (fun k _ ↦ hW_subG k)
      (mul_nonneg (sub_pos.mpr hu_lt_v).le hn_pos.le)).trans ?_
  rw [Real.exp_le_exp]
  have hsum_c' : ((∑ _k ∈ Finset.Ico n₀ n, c₀ : ℝ≥0) : ℝ) = ((n - n₀ : ℕ) : ℝ) * (c₀ : ℝ) := by
    push_cast; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsum_c']
  have hsub_pos : (0 : ℝ) < ((n - n₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn_gt)
  have hsub_le : ((n - n₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n n₀
  have hfrac := div_le_div_of_nonneg_left (sq_nonneg ((v - u) * (n : ℝ)))
    (by positivity : 0 < 2 * (((n - n₀ : ℕ) : ℝ) * (c₀ : ℝ)))
    (by nlinarith : 2 * (((n - n₀ : ℕ) : ℝ) * (c₀ : ℝ)) ≤ 2 * ((n : ℝ) * (c₀ : ℝ)))
  have hκ_eq : ((v - u) * (n : ℝ)) ^ 2 / (2 * ((n : ℝ) * (c₀ : ℝ))) =
      ((v - u) ^ 2 / (2 * (c₀ : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne', hc₀_pos.ne']
  linarith [show -((v - u) * (n : ℝ)) ^ 2 / (2 * (((n - n₀ : ℕ) : ℝ) * (c₀ : ℝ))) =
    -(((v - u) * (n : ℝ)) ^ 2 / (2 * (((n - n₀ : ℕ) : ℝ) * (c₀ : ℝ)))) by ring]

private lemma eventually_lt_rpow_mul_integral_sum_rpow_neg {Y : ℕ → Ω → ℝ} {α μ b : ℝ} {n₀ : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, Measurable (Y k))
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hα : 0 < α) (hμ : 0 < μ) (hb : μ ^ (-α) < b)
    (hL2 : ∃ c : ℝ, ∀ k, n₀ ≤ k → Integrable (fun ω ↦ Y k ω ^ 2) P ∧ ∫ ω, Y k ω ^ 2 ∂P ≤ c)
    (hmean : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P)
      atTop (𝓝 μ))
    (hn₀_pos : 0 < n₀) (hpos₀ : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint₀ : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P < b := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨c, hc⟩ := hL2
  have hY_int : ∀ k, n₀ ≤ k → Integrable (Y k) P := fun k hk ↦
    integrable_of_integrable_sq (hmeas k).aemeasurable (hc k hk).1
  have hSn_int : ∀ n, n₀ ≤ n → Integrable (fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) ^ (-α)) P :=
    fun n hn ↦ integrable_sum_rpow_neg_of_ge (fun k _ ↦ (hmeas k).aemeasurable)
      (fun k _ ↦ hnonneg k) hα hn hpos₀ hint₀
  let C₂ : ℝ := max c 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.mp (continuousAt_id.rpow_const (Or.inl hμ.ne')).tendsto).2 b hb)
  let u : ℝ := μ - min (ε / 2) (μ / 2)
  have hu_pos : 0 < u := by dsimp only [u]; linarith [min_le_right (ε / 2) (μ / 2)]
  have hu_lt_μ : u < μ := by dsimp only [u]; linarith [lt_min (half_pos hε_pos) (half_pos hμ)]
  have hu_rpow_lt : u ^ (-α) < b :=
    hε_ball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (ε / 2) (μ / 2)])
  let v : ℝ := (u + μ) / 2
  let w : ℝ := (v + μ) / 2
  have hu_lt_v : u < v := by dsimp only [v]; linarith
  have hv_lt_w : v < w := by dsimp only [w, v]; linarith
  have hw_lt_μ : w < μ := by dsimp only [w, v]; linarith
  let M : ℝ := C₂ / (μ - w) + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [div_pos hC₂_pos (sub_pos.mpr hw_lt_μ)]
  have hCM_lt : C₂ / M < μ - w := by
    rw [div_lt_iff₀ hM_pos]
    have h1 := div_mul_cancel₀ C₂ (sub_pos.mpr hw_lt_μ).ne'
    dsimp only [M]; nlinarith [sub_pos.mpr hw_lt_μ]
  let Z : ℕ → Ω → ℝ := fun k ω ↦ min (Y k ω) M
  have hZ_mean_ge : ∀ k, n₀ ≤ k → ∫ ω, Y k ω ∂P - C₂ / M ≤ ∫ ω, Z k ω ∂P := fun k hk ↦ by
    have hZ_int : Integrable (Z k) P :=
      Integrable.of_mem_Icc 0 M ((hmeas k).min measurable_const).aemeasurable
        ((hnonneg k).mono fun ω hω ↦ ⟨le_min hω hM_pos.le, min_le_right _ _⟩)
    have hdiff : ∫ ω, Y k ω ∂P - ∫ ω, Z k ω ∂P ≤ C₂ / M := by
      rw [← integral_sub (hY_int k hk) hZ_int]
      exact (integral_mono_ae ((hY_int k hk).sub hZ_int) ((hc k hk).1.div_const M)
        ((hnonneg k).mono fun ω hω ↦ sub_min_le_sq_div hω hM_pos)).trans
        ((integral_div M _).trans_le (div_le_div_of_nonneg_right
          ((hc k hk).2.trans (le_max_left c 1)) hM_pos.le))
    linarith
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      v < (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P -
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n₀, ∫ ω, Y k ω ∂P - C₂ / M :=
    (tendsto_order.mp <| (hmean.sub (by simpa using (tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop).mul_const (∑ k ∈ Finset.range n₀, ∫ ω, Y k ω ∂P))).sub
      tendsto_const_nhds).1 v (by linarith)
  let c₀ : ℝ≥0 := (‖M - 0‖₊ / 2) ^ 2
  let κ : ℝ := (v - u) ^ 2 / (2 * (c₀ : ℝ))
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by
    simp only [c₀, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hM_pos.le]; positivity
  have hκ_pos : 0 < κ := div_pos (sq_pos_of_pos (sub_pos.mpr hu_lt_v)) (by positivity)
  let I₀ : ℝ := ∫ ω, (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α) ∂P
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg_of_ae (hpos₀.mono fun _ h ↦ Real.rpow_nonneg h.le _)
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ u ^ (-α) + I₀ * ((n : ℝ) ^ α * Real.exp (-κ * (n : ℝ))))
      atTop (𝓝 (u ^ (-α))) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α κ hκ_pos).comp
        tendsto_natCast_atTop_atTop).const_mul I₀)
  filter_upwards [htail_ev, (tendsto_order.mp hexp_lim).2 b hu_rpow_lt, eventually_gt_atTop n₀]
    with n htail_n hexp_n hn_gt
  have hn_le : n₀ ≤ n := hn_gt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hn₀_pos hn_gt)
  let A : Set Ω := {ω | u * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, Z k ω}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
      (hmeas k).min measurable_const)
  have h_on_A : ∫ ω in A, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
      u ^ (-α) * (n : ℝ) ^ (-α) := by
    have hall_nn : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, 0 ≤ Y k ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hnonneg k
    have hle_on_A : ∫ ω in A, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
        ∫ _ in A, (u * (n : ℝ)) ^ (-α) ∂P := by
      refine setIntegral_mono_ae_restrict (hSn_int n hn_le).integrableOn (integrable_const _) ?_
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hall_nn] with ω hωA hω_nn
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hu_pos hn_pos)
        (le_trans hωA <| (Finset.sum_le_sum fun k _ ↦ min_le_left _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (Finset.mem_Ico.mp hk).2) fun k hk _ ↦ hω_nn k hk))
        (neg_nonpos.mpr hα.le)
    refine hle_on_A.trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.mul_rpow hu_pos.le hn_pos.le]
    exact mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hn_pos.le _))
      ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
  have hm_ge : v * (n : ℝ) ≤ ∑ k ∈ Finset.Ico n₀ n, ∫ ω, Z k ω ∂P := by
    have hsub_sum : ∑ k ∈ Finset.Ico n₀ n, ∫ ω, Y k ω ∂P =
        (∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P) - ∑ k ∈ Finset.range n₀, ∫ ω, Y k ω ∂P := by
      rw [eq_sub_iff_add_eq, add_comm]; exact Finset.sum_range_add_sum_Ico _ hn_le
    have h1 := Finset.sum_le_sum (s := Finset.Ico n₀ n) fun k hk ↦
      hZ_mean_ge k (Finset.mem_Ico.mp hk).1
    rw [Finset.sum_sub_distrib, hsub_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hcard_le : ((n - n₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n n₀
    have hmul : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P -
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n₀, ∫ ω, Y k ω ∂P - C₂ / M) * (n : ℝ) =
        (∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P) -
          (∑ k ∈ Finset.range n₀, ∫ ω, Y k ω ∂P) - (n : ℝ) * (C₂ / M) := by field_simp [hn_pos.ne']
    linarith [mul_lt_mul_of_pos_right htail_n hn_pos,
      mul_le_mul_of_nonneg_right hcard_le (div_pos hC₂_pos hM_pos).le]
  have h_on_Ac : ∫ ω in Aᶜ, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
      I₀ * Real.exp (-κ * (n : ℝ)) :=
    (setIntegral_compl_sum_rpow_neg_le hindep hmeas hnonneg hα hn_le hpos₀ hint₀
      (hSn_int n hn_le)).trans (mul_le_mul_of_nonneg_left
        (measureReal_compl_trunc_sum_le hindep hmeas hnonneg hM_pos hu_lt_v hn_gt hm_ge) hI₀_nn)
  have hcomb : (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
      u ^ (-α) + I₀ * ((n : ℝ) ^ α * Real.exp (-κ * (n : ℝ))) := by
    rw [← integral_add_compl hA_meas (hSn_int n hn_le), mul_add]
    have h1 : (n : ℝ) ^ α * ∫ ω in A, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤ u ^ (-α) :=
      (mul_le_mul_of_nonneg_left h_on_A (Real.rpow_nonneg hn_pos.le _)).trans_eq <| by
        calc
          (n : ℝ) ^ α * (u ^ (-α) * (n : ℝ) ^ (-α))
              = u ^ (-α) * ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) := by ring
          _ = u ^ (-α) := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have h2 : (n : ℝ) ^ α * ∫ ω in Aᶜ, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤
        I₀ * ((n : ℝ) ^ α * Real.exp (-κ * (n : ℝ))) :=
      (mul_le_mul_of_nonneg_left h_on_Ac (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring)
    linarith
  exact lt_of_le_of_lt hcomb hexp_n

/-- Exact asymptotic limit for negative moments of partial sums of independent nonnegative
random variables with integrable initial terms `Y_k` (`k < n₀`), uniformly bounded tail second
moments (`k ≥ n₀`), Cesàro mean `μ > 0`, and a finite initial negative moment at index `n₀ > 0`:
`(n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P → μ ^ (-α)` as `n → ∞`. -/
theorem tendsto_rpow_mul_integral_sum_rpow_neg {Y : ℕ → Ω → ℝ} {α μ : ℝ} {n₀ : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hα : 0 < α) (hμ : 0 < μ)
    (hY1 : ∀ k < n₀, Integrable (Y k) P)
    (hL2 : ∃ c : ℝ, ∀ k, n₀ ≤ k → Integrable (fun ω ↦ Y k ω ^ 2) P ∧ ∫ ω, Y k ω ^ 2 ∂P ≤ c)
    (hmean : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P)
      atTop (𝓝 μ))
    (hn₀ : 0 < n₀) (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P)
      atTop (𝓝 (μ ^ (-α))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨c, hc⟩ := hL2
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hY_int : ∀ k, Integrable (Y k) P := fun k ↦
      if hk : k < n₀ then hY1 k hk
      else integrable_of_integrable_sq (hmeas k) (hc k (not_lt.mp hk)).1
    have hlim : Tendsto
        (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P) ^ (-α))
        atTop (𝓝 (μ ^ (-α))) :=
      (continuousAt_id.rpow_const (Or.inl hμ.ne')).tendsto.comp hmean
    filter_upwards [(tendsto_order.mp hlim).1 a ha, eventually_ge_atTop n₀] with n hn_lt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ hn)
    have hSn_pos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n, Y k ω := by
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, 0 ≤ Y k ω :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hnonneg k
      filter_upwards [hpos, hall] with ω hω₀ hω_nn
      exact lt_of_lt_of_le hω₀
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k hk _ ↦ hω_nn k hk)
    have hjensen := rpow_neg_integral_le_integral_rpow_neg hSn_pos hα
      (integrable_finsetSum _ fun k _ ↦ hY_int k)
      (integrable_sum_rpow_neg_of_ge (fun k _ ↦ hmeas k) (fun k _ ↦ hnonneg k) hα hn hpos hint)
    rw [integral_finsetSum _ fun k _ ↦ hY_int k] at hjensen
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P :=
      Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae (hnonneg k)
    have h_eq : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P) ^ (-α) =
        (n : ℝ) ^ α * (∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P) ^ (-α) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hn_pos.le) hsum_nn, Real.inv_rpow hn_pos.le,
        Real.rpow_neg hn_pos.le, inv_inv]
    exact lt_of_lt_of_le hn_lt
      (h_eq ▸ mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hn_pos.le _))
  · intro b hb
    let Y' : ℕ → Ω → ℝ := fun k ↦ (hmeas k).mk (Y k)
    have hY'_eq : ∀ k, Y k =ᵐ[P] Y' k := fun k ↦ (hmeas k).ae_eq_mk
    have hsum_eq : ∀ n, (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) =ᵐ[P]
        (fun ω ↦ ∑ k ∈ Finset.range n, Y' k ω) := fun n ↦
      ((ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hY'_eq k).mono fun _ hω ↦
        Finset.sum_congr rfl hω
    have hpos₀' : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y' k ω := by
      filter_upwards [hpos, hsum_eq n₀] with ω hω heq; exact heq ▸ hω
    have hev' := eventually_lt_rpow_mul_integral_sum_rpow_neg (hindep.congr hY'_eq)
      (fun k ↦ (hmeas k).measurable_mk)
      (fun k ↦ (hnonneg k).mp ((hY'_eq k).mono fun _ heq h ↦ heq ▸ h)) hα hμ hb
      ⟨c, fun k hk ↦ by
        have hsq : (fun ω ↦ Y k ω ^ 2) =ᵐ[P] (fun ω ↦ Y' k ω ^ 2) :=
          (hY'_eq k).mono fun _ h ↦ by dsimp only; rw [h]
        exact ⟨(hc k hk).1.congr hsq, (integral_congr_ae hsq).symm ▸ (hc k hk).2⟩⟩
      (hmean.congr fun n ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (hY'_eq k)))
      hn₀ hpos₀' (hint.congr ((hsum_eq n₀).mono fun _ heq ↦ congrArg (· ^ (-α)) heq))
    refine hev'.mono fun n hn ↦ ?_
    have hint_eq : ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P =
        ∫ ω, (∑ k ∈ Finset.range n, Y' k ω) ^ (-α) ∂P :=
      integral_congr_ae ((hsum_eq n).mono fun _ heq ↦ congrArg (· ^ (-α)) heq)
    rwa [hint_eq]

/-- Unit-mean specialization of `tendsto_rpow_mul_integral_sum_rpow_neg`: when the Cesàro mean
converges to `1`, `(n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P → 1`. -/
theorem tendsto_rpow_mul_integral_sum_rpow_neg_one {Y : ℕ → Ω → ℝ} {α : ℝ} {n₀ : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hα : 0 < α)
    (hY1 : ∀ k < n₀, Integrable (Y k) P)
    (hL2 : ∃ c : ℝ, ∀ k, n₀ ≤ k → Integrable (fun ω ↦ Y k ω ^ 2) P ∧ ∫ ω, Y k ω ^ 2 ∂P ≤ c)
    (hmean : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P)
      atTop (𝓝 1))
    (hn₀ : 0 < n₀) (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P)
      atTop (𝓝 1) := by
  simpa using tendsto_rpow_mul_integral_sum_rpow_neg hindep hmeas hnonneg hα zero_lt_one
    hY1 hL2 hmean hn₀ hpos hint

/-- Uniform `O(n ^ (-α))` upper bound on negative moments of partial sums of independent
nonnegative random variables for all `n ≥ n₀`. -/
theorem exists_integral_sum_rpow_neg_le_mul_rpow_neg {Y : ℕ → Ω → ℝ} {α μ : ℝ} {n₀ : ℕ}
    (hindep : iIndepFun Y P) (hmeas : ∀ k, AEMeasurable (Y k) P)
    (hnonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ Y k ω) (hα : 0 < α) (hμ : 0 < μ)
    (hY1 : ∀ k < n₀, Integrable (Y k) P)
    (hL2 : ∃ c : ℝ, ∀ k, n₀ ≤ k → Integrable (fun ω ↦ Y k ω ^ 2) P ∧ ∫ ω, Y k ω ^ 2 ∂P ≤ c)
    (hmean : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ ω, Y k ω ∂P)
      atTop (𝓝 μ))
    (hn₀ : 0 < n₀) (hpos : ∀ᵐ ω ∂P, 0 < ∑ k ∈ Finset.range n₀, Y k ω)
    (hint : Integrable (fun ω ↦ (∑ k ∈ Finset.range n₀, Y k ω) ^ (-α)) P) :
    ∃ C > 0, ∀ n, n₀ ≤ n →
      ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P ≤ C * (n : ℝ) ^ (-α) := by
  have hlim := tendsto_rpow_mul_integral_sum_rpow_neg hindep hmeas hnonneg hα hμ hY1 hL2 hmean
    hn₀ hpos hint
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim).2 (μ ^ (-α) + 1) (lt_add_one _))
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P
  let M₀ : ℝ := ∑ k ∈ Finset.range N, |f k|
  refine ⟨max (μ ^ (-α) + 1) (max M₀ 1),
    lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans (le_max_right _ _)), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ hn)
  have hf_le : f n ≤ max (μ ^ (-α) + 1) (max M₀ 1) := by
    by_cases hlt : n < N
    · exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |f k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt))).trans
        ((le_max_left M₀ 1).trans (le_max_right _ _))
    · push Not at hlt; exact (hN n hlt).le.trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hf_le (Real.rpow_nonneg hn_pos.le (-α))
  have hcancel : f n * (n : ℝ) ^ (-α) = ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P := by
    dsimp only [f]
    rw [mul_comm, ← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

end Asymptotics

/-! ### Special cases and examples -/

section Witnesses

/-- Exact negative-moment identity for the deterministic constant sequence `Y_k ≡ μ > 0`. -/
theorem integral_sum_const_rpow_neg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {α μ : ℝ} {n : ℕ} (hμ : 0 < μ) (hn : 0 < n) :
    ∫ _ω, (∑ _k ∈ Finset.range n, μ) ^ (-α) ∂P = (n : ℝ) ^ (-α) * μ ^ (-α) := by
  rw [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.mul_rpow (Nat.cast_pos.mpr hn).le hμ.le]

/-- Deterministic constant special case `Y_k ≡ μ > 0` satisfying the exact asymptotic limit
`(n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, μ) ^ (-α) ∂P → μ ^ (-α)`. -/
theorem tendsto_rpow_mul_integral_sum_const_rpow_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * ∫ _ω, (∑ _k ∈ Finset.range n, μ) ^ (-α) ∂P)
      atTop (𝓝 (μ ^ (-α))) := by
  have hindep : iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ μ) P :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ by
      by_cases h : ∀ i ∈ s, μ ∈ sets i
      · have heq : (⋂ i ∈ s, (fun _ : Ω ↦ μ) ⁻¹' sets i) = Set.univ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact h
        have hprod : ∏ i ∈ s, P ((fun _ : Ω ↦ μ) ⁻¹' sets i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have : (fun _ : Ω ↦ μ) ⁻¹' sets i = Set.univ := by ext ω; simp [h i hi]
            rw [this, measure_univ]
        rw [heq, measure_univ, hprod]
      · push Not at h
        obtain ⟨i₀, hi₀, hnot⟩ := h
        have hempty : (fun _ : Ω ↦ μ) ⁻¹' sets i₀ = ∅ := by ext ω; simp [hnot]
        have hLHS : (⋂ i ∈ s, (fun _ : Ω ↦ μ) ⁻¹' sets i) = ∅ :=
          Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hi₀).trans hempty.subset)
        rw [hLHS, measure_empty, Finset.prod_eq_zero hi₀ (by rw [hempty, measure_empty])]
  refine tendsto_rpow_mul_integral_sum_rpow_neg (n₀ := 1) hindep (fun _ ↦ aemeasurable_const)
    (fun _ ↦ ae_of_all P fun _ ↦ hμ.le) hα hμ (fun _ _ ↦ integrable_const _)
    ⟨μ ^ 2, fun _ _ ↦ ⟨integrable_const _, by simp⟩⟩
    (tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ by
      simp [(Nat.cast_pos.mpr hn).ne'])
    zero_lt_one (ae_of_all P fun _ ↦ by simpa using hμ) (integrable_const _)

private def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private def fairBoolPi : Measure (ℕ → Bool) :=
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure

private lemma measurePreserving_eval_fairBoolPi (k : ℕ) :
    MeasurePreserving (Function.eval k) fairBoolPi fairBoolMeasure :=
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairBoolMeasure) k

private lemma integral_eval_fairBoolPi (k : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (ω k) ∂fairBoolPi = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have heq : ∫ ω, f (ω k) ∂fairBoolPi = ∫ b, f b ∂fairBoolMeasure := by
    rw [← (measurePreserving_eval_fairBoolPi k).map_eq, integral_map
      (measurable_pi_apply k).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
  rw [heq, fairBoolMeasure, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

private lemma iIndepFun_eval_fairBoolPi :
    iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) fairBoolPi := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure fairBoolPi := by
    dsimp only [fairBoolPi]; infer_instance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]
  have hmap : fairBoolPi.map (fun ω k ↦ ω k) = fairBoolPi := Measure.map_id
  rw [hmap]
  dsimp only [fairBoolPi]
  congr 1; funext k
  exact (measurePreserving_eval_fairBoolPi k).map_eq.symm

private def twoPointVal (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

/-- Nontrivial random example for `tendsto_rpow_mul_integral_sum_rpow_neg`: on the nontrivial
product space `ℕ → Bool` equipped with the fair product measure, the i.i.d. two-point random
variables taking values `1 / 2` and `3 / 2` with equal probability satisfy all hypotheses and the
exact unit-mean negative-moment asymptotic limit for every `α > 0`. -/
theorem exists_iIndepFun_tendsto_rpow_mul_integral_sum_rpow_neg {α : ℝ} (hα : 0 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧ (∀ k, ∀ᵐ ω ∂P, 0 < Y k ω) ∧
        (∀ k, P {ω | Y k ω = 1 / 2} = 1 / 2 ∧ P {ω | Y k ω = 3 / 2} = 1 / 2) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂P)
          atTop (𝓝 1) := by
  let Y : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointVal (ω k)
  have hindep : iIndepFun Y fairBoolPi :=
    iIndepFun_eval_fairBoolPi.comp (fun _ ↦ twoPointVal) (fun _ ↦ by fun_prop)
  have : IsProbabilityMeasure fairBoolPi := hindep.isProbabilityMeasure
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_of_countable twoPointVal).comp (measurable_pi_apply k)
  have hY_pos : ∀ k ω, 0 < Y k ω := fun k ω ↦ by dsimp only [Y, twoPointVal]; split_ifs <;> norm_num
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂fairBoolPi = 1 := fun k ↦ by
    rw [integral_eval_fairBoolPi k twoPointVal]; norm_num [twoPointVal]
  have hY_sq : ∀ k, ∫ ω, Y k ω ^ 2 ∂fairBoolPi = 5 / 4 := fun k ↦ by
    rw [integral_eval_fairBoolPi k (fun b ↦ twoPointVal b ^ 2)]; norm_num [twoPointVal]
  have hY_sq_int : ∀ k, Integrable (fun ω ↦ Y k ω ^ 2) fairBoolPi := fun k ↦
    (integrable_const ((3 / 2 : ℝ) ^ 2)).mono' ((hY_meas k).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hY_pos k ω])
          (by dsimp only [Y, twoPointVal]; split_ifs <;> norm_num))
  have hY0_neg_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range 1, Y k ω) ^ (-α)) fairBoolPi :=
    (integrable_const ((1 / 2 : ℝ) ^ (-α))).mono'
      ((Finset.measurable_sum _ fun k _ ↦ hY_meas k).pow_const (-α)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Finset.range_one, Finset.sum_singleton]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY_pos 0 ω).le _)]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num)
          (by dsimp only [Y, twoPointVal]; split_ifs <;> norm_num) (neg_nonpos.mpr hα.le))
  have hlim : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ α * ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ (-α) ∂fairBoolPi)
      atTop (𝓝 1) :=
    tendsto_rpow_mul_integral_sum_rpow_neg_one (n₀ := 1) hindep (fun k ↦ (hY_meas k).aemeasurable)
      (fun k ↦ ae_of_all _ fun ω ↦ (hY_pos k ω).le) hα
      (fun k _ ↦ integrable_of_integrable_sq (hY_meas k).aemeasurable (hY_sq_int k))
      ⟨5 / 4, fun k _ ↦ ⟨hY_sq_int k, (hY_sq k).le⟩⟩
      (tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ by
        simp [hY_mean, (Nat.cast_pos.mpr hn).ne'])
      zero_lt_one (ae_of_all _ fun ω ↦ by simpa using hY_pos 0 ω) hY0_neg_int
  have hvals : ∀ k, fairBoolPi {ω | Y k ω = 1 / 2} = 1 / 2 ∧
      fairBoolPi {ω | Y k ω = 3 / 2} = 1 / 2 := fun k ↦ by
    have h1 : {ω : ℕ → Bool | Y k ω = 1 / 2} = Function.eval k ⁻¹' ({false} : Set Bool) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval,
        Y, twoPointVal]; cases h : ω k <;> simp; norm_num
    have h2 : {ω : ℕ → Bool | Y k ω = 3 / 2} = Function.eval k ⁻¹' ({true} : Set Bool) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Function.eval,
        Y, twoPointVal]; cases h : ω k <;> simp; norm_num
    rw [h1, h2, (measurePreserving_eval_fairBoolPi k).measure_preimage
      (MeasurableSet.singleton false).nullMeasurableSet,
      (measurePreserving_eval_fairBoolPi k).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet]
    simp [fairBoolMeasure]
  exact ⟨ℕ → Bool, inferInstance, inferInstance, fairBoolPi, Y, hindep, hY_meas,
    fun k ↦ ae_of_all _ fun ω ↦ hY_pos k ω, hvals, hlim⟩

/-- Nontrivial random example for `integrable_sum_rpow_neg_of_iIndepFun_laplace_le` and
`integral_sum_rpow_neg_le_of_iIndepFun_laplace_le`: for any `α > 0` and `n ≥ 1`, there exist
independent two-point random variables on a nontrivial probability space satisfying the
polynomial-decay Laplace criterion and hence negative-moment integrability and upper bound. -/
theorem exists_iIndepFun_laplace_sum_rpow_neg {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : 0 < n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (Y : Fin n → Ω → ℝ) (a b : Fin n → ℝ),
      iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧ (∀ᵐ ω ∂P, 0 < ∑ k, Y k ω) ∧
        (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) ∧ α < ∑ k, b k ∧
        (∀ k, ∀ t ≥ 0, ∫ ω, Real.exp (-t * Y k ω) ∂P ≤ (1 + t * a k) ^ (-b k)) ∧
        Integrable (fun ω ↦ (∑ k, Y k ω) ^ (-α)) P ∧
        ∫ ω, (∑ k, Y k ω) ^ (-α) ∂P ≤
          (Real.Gamma α)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * ∏ k, (1 + t * a k) ^ (-b k)
    := by
  let Y : Fin n → (ℕ → Bool) → ℝ := fun k ω ↦ twoPointVal (ω k.val)
  let b : Fin n → ℝ := fun _ ↦ α + 1
  let a : Fin n → ℝ := fun _ ↦ 1 / (2 * (α + 1))
  have hindep : iIndepFun Y fairBoolPi :=
    (iIndepFun_eval_fairBoolPi.precomp Fin.val_injective).comp (fun _ ↦ twoPointVal)
      (fun _ ↦ by fun_prop)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (measurable_of_countable twoPointVal).comp (measurable_pi_apply k.val)
  have hpos : ∀ᵐ ω ∂fairBoolPi, 0 < ∑ k, Y k ω := ae_of_all _ fun ω ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun k _ ↦ by dsimp only [Y, twoPointVal]; split_ifs <;> norm_num)
      Finset.univ_nonempty
  have ha : ∀ k, 0 < a k := fun _ ↦ by dsimp only [a]; positivity
  have hb : ∀ k, 0 < b k := fun _ ↦ by dsimp only [b]; linarith
  have hαb : α < ∑ k, b k := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hlap : ∀ k, ∀ t ≥ 0, ∫ ω, Real.exp (-t * Y k ω) ∂fairBoolPi ≤ (1 + t * a k) ^ (-b k) := by
    intro k t ht
    rw [integral_eval_fairBoolPi k.val (fun x ↦ Real.exp (-t * twoPointVal x))]
    have hle_exp : (1 / 2 : ℝ) * Real.exp (-t * twoPointVal false) +
        (1 / 2 : ℝ) * Real.exp (-t * twoPointVal true) ≤ Real.exp (-t / 2) := by
      simp only [twoPointVal, Bool.false_eq_true, ↓reduceIte]
      have h1 : Real.exp (-t * (3 / 2)) ≤ Real.exp (-t * (1 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : -t * (1 / 2 : ℝ) = -t / 2 := by ring
      rw [h2] at h1 ⊢; linarith
    have h1 : 1 + t * a k ≤ Real.exp (t * a k) := by linarith [Real.add_one_le_exp (t * a k)]
    have h2 : (Real.exp (t * a k)) ^ (-b k) ≤ (1 + t * a k) ^ (-b k) :=
      Real.rpow_le_rpow_of_nonpos (by nlinarith [ha k]) h1 (neg_nonpos.mpr (hb k).le)
    refine hle_exp.trans <| le_trans (le_of_eq ?_) h2
    rw [← Real.exp_mul]; congr 1; dsimp only [a, b]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp [hα1]
  exact ⟨ℕ → Bool, inferInstance, inferInstance, fairBoolPi, Y, a, b, hindep, hY_meas, hpos, ha,
    hb, hαb, hlap,
    integrable_sum_rpow_neg_of_iIndepFun_laplace_le hindep (fun k ↦ (hY_meas k).aemeasurable)
      hpos hα ha hb hαb hlap,
    integral_sum_rpow_neg_le_of_iIndepFun_laplace_le hindep (fun k ↦ (hY_meas k).aemeasurable)
      hpos hα ha hb hαb hlap⟩

end Witnesses

end ProbabilityTheory
