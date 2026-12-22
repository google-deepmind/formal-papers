module

public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Convex Euclidean-Lipschitz Concentration for Independent Sub-Gaussian Vectors

This module establishes dimension-logarithmic Gaussian concentration inequalities for convex
Euclidean-Lipschitz functions of mutually independent sub-Gaussian random variables, around both
the expectation and any median.

The proof truncates each coordinate to the symmetric interval $[-M, M]$ at scale
$M = \kappa \sqrt{2 \log(2 d)}$, controls the $\ell^2$ truncation remainder via a layer-cake
exponential-moment bound and independence, applies Talagrand's convex-distance concentration
inequality (`ProbabilityTheory.talagrand_convex_lipschitz_median_two_sided`) on the bounded
product cube $[-M, M]^\iota$, and transfers concentration to the expectation and every median of
the untruncated function.

## Main declarations

* `ProbabilityTheory.integrable_of_subgaussian_lipschitz`: integrability of any Euclidean
  $L$-Lipschitz function ($L \ge 0$) of sub-Gaussian coordinates.
* `ProbabilityTheory.subgaussian_convex_lipschitz_mean_two_sided`: explicit-constant two-sided
  Gaussian concentration around the expectation for convex Euclidean $L$-Lipschitz functions of
  $d \ge 2$ mutually independent $\kappa^2$-sub-Gaussian coordinates.
* `ProbabilityTheory.subgaussian_convex_lipschitz_median_two_sided`: explicit-constant two-sided
  Gaussian concentration around any median `M` (`ProbabilityTheory.IsMedian`).
* `ProbabilityTheory.exists_subgaussian_convex_lipschitz_const`: universe-polymorphic universal
  constant form simultaneously yielding the mean and median concentration bounds.
* `ProbabilityTheory.exists_subgaussian_convex_lipschitz_witness`: concrete example on `Fin 2 → ℝ`
  with i.i.d. Rademacher coordinates and `f x = max (x 0) (x 1)`.
* `ProbabilityTheory.subgaussian_convex_lipschitz_tail_decay`: asymptotic decay of the
  concentration tail upper bound.

## References

* Wei-Kuo Chen, Arnab Sen, Qiang Wu, *Joint parameter estimations for spin glasses*,
  arXiv:2406.10760 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Truncation, Integrability, and Exponential Moments -/

section TruncationAndIntegrability

private def clamp (M u : ℝ) : ℝ := max (-M) (min M u)

private lemma clamp_mem_Icc {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : clamp M u ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clamp_eq {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    |u - clamp M u| = max (|u| - M) 0 := by
  unfold clamp
  rcases le_total u (-M) with hlo | hge
  · have hmin : min M u = u := min_eq_right (by linarith)
    have hmax : max (-M) u = -M := max_eq_left hlo
    rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_total u M with hhi | hgt
    · have hmin : min M u = u := min_eq_right hhi
      have hmax : max (-M) u = u := max_eq_right hge
      rw [hmin, hmax, sub_self, abs_zero, max_eq_right]
      have habs : |u| ≤ M := abs_le.mpr ⟨hge, hhi⟩
      linarith
    · have hmin : min M u = M := min_eq_left hgt
      have hmax : max (-M) M = M := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        max_eq_left (by linarith)]

private lemma continuous_clamp (M : ℝ) : Continuous (clamp M) := by
  unfold clamp; fun_prop

private lemma continuous_of_euclid_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Continuous f := by
  let e := EuclideanSpace.equiv ι ℝ
  have hlip : LipschitzWith (Real.toNNReal L) (f ∘ e) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Function.comp_apply, Function.comp_apply, Real.dist_eq, Real.coe_toNNReal _ hL,
        dist_eq_norm, EuclideanSpace.norm_eq]
      refine (hf (e u) (e v)).trans_eq ?_
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  simpa [Function.comp_def] using hlip.continuous.comp e.symm.continuous

private lemma sqrt_sum_sq_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    Real.sqrt (∑ i, (x i) ^ 2) ≤ ∑ i, |x i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul_sum]
  calc ∑ i, (x i) ^ 2 = ∑ i, |x i| * |x i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ i, ∑ j, |x i| * |x j| :=
        Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
            (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

/-- **Integrability of Euclidean-Lipschitz functions of sub-Gaussian vectors**: if each coordinate
`X i` (`i : ι`, finite) is measurable and `c`-sub-Gaussian under a probability measure `P`, and
`f : (ι → ℝ) → ℝ` is Euclidean `L`-Lipschitz (`0 ≤ L`), then `ω ↦ f (fun i ↦ X i ω)` is
`P`-integrable. -/
theorem integrable_of_subgaussian_lipschitz
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    {c : ℝ≥0} (hsg : ∀ i, HasSubgaussianMGF (X i) c P)
    {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    Integrable (fun ω ↦ f (fun i ↦ X i ω)) P := by
  have hf_meas : Measurable f := (continuous_of_euclid_lipschitz hL hf_lip).measurable
  have hcomp_meas : Measurable (fun ω ↦ f (fun i ↦ X i ω)) :=
    hf_meas.comp (Measurable.of_eval hX_meas)
  have hdom_int : Integrable (fun ω ↦ |f 0| + L * ∑ i, |X i ω|) P :=
    (integrable_const |f 0|).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ (hsg i).integrable.abs).const_mul L)
  refine hdom_int.mono' hcomp_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |f (fun i ↦ X i ω) - f 0| ≤ L * ∑ i, |X i ω| := by
    have hlip := hf_lip (fun i ↦ X i ω) 0
    simp only [Pi.zero_apply, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs fun i ↦ X i ω) hL)
  have htri : |f (fun i ↦ X i ω)| - |f 0| ≤ |f (fun i ↦ X i ω) - f 0| :=
    abs_sub_abs_le_abs_sub _ _
  linarith

private lemma measureReal_abs_ge_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : HasSubgaussianMGF X (κ ^ 2) P)
    {d M t : ℝ} (hd : 0 < d) (hM_nn : 0 ≤ M) (hM_sq : M ^ 2 = 2 * (κ : ℝ) ^ 2 * Real.log (2 * d))
    (ht : 0 ≤ t) :
    P.real {ω | M + t ≤ |X ω|} ≤ (1 / d) * Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2)) := by
  have hpos := hsg.measure_ge_le (add_nonneg hM_nn ht)
  have hneg := hsg.neg.measure_ge_le (add_nonneg hM_nn ht)
  have hsub : {ω | M + t ≤ |X ω|} ⊆ {ω | M + t ≤ X ω} ∪ {ω | M + t ≤ (-X) ω} := fun ω hω ↦
    le_abs.mp (show M + t ≤ |X ω| from hω)
  have hunion : P.real {ω | M + t ≤ |X ω|} ≤
      2 * Real.exp (-((M + t) ^ 2) / (2 * (κ : ℝ) ^ 2)) := by
    have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    push_cast at hpos hneg
    linarith
  have hsq : M ^ 2 + t ^ 2 ≤ (M + t) ^ 2 := by nlinarith
  have hexp_le : Real.exp (-((M + t) ^ 2) / (2 * (κ : ℝ) ^ 2)) ≤
      Real.exp (-(M ^ 2) / (2 * (κ : ℝ) ^ 2)) * Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hM_exp : Real.exp (-(M ^ 2) / (2 * (κ : ℝ) ^ 2)) = (2 * d)⁻¹ := by
    rw [hM_sq, show -(2 * (κ : ℝ) ^ 2 * Real.log (2 * d)) / (2 * (κ : ℝ) ^ 2) =
        -Real.log (2 * d) by field_simp [hκ.ne'],
      Real.exp_neg, Real.exp_log (by positivity)]
  calc P.real {ω | M + t ≤ |X ω|}
      ≤ 2 * Real.exp (-((M + t) ^ 2) / (2 * (κ : ℝ) ^ 2)) := hunion
    _ ≤ 2 * (Real.exp (-(M ^ 2) / (2 * (κ : ℝ) ^ 2)) *
          Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = (1 / d) * Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2)) := by
        rw [hM_exp]; field_simp [hd.ne']

private lemma lintegral_exp_trunc_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : HasSubgaussianMGF X (κ ^ 2) P)
    {d M : ℝ} (hd : 0 < d) (hM_nn : 0 ≤ M)
    (hM_sq : M ^ 2 = 2 * (κ : ℝ) ^ 2 * Real.log (2 * d)) :
    ∫⁻ ω, ENNReal.ofReal
        (Real.exp ((1 / (8 * (κ : ℝ) ^ 2)) * (max (|X ω| - M) 0) ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (1 / (3 * d))) := by
  set lam : ℝ := 1 / (8 * (κ : ℝ) ^ 2)
  have hlam : 0 < lam := by positivity
  set T : Ω → ℝ := fun ω ↦ max (|X ω| - M) 0
  have hT_meas : Measurable T :=
    ((continuous_abs.measurable.comp hX_meas).sub measurable_const).max measurable_const
  have hT_nn : ∀ ω, 0 ≤ T ω := fun _ ↦ le_max_right _ _
  let g : ℝ → ℝ := fun t ↦ 2 * lam * t * Real.exp (lam * t ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ ω, ∫ t in (0 : ℝ)..T ω, g t = Real.exp (lam * (T ω) ^ 2) - 1 := fun ω ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (T ω),
        HasDerivAt (fun t ↦ Real.exp (lam * t ^ 2)) (g x) x := fun x _ ↦ by
      have hd1 := ((hasDerivAt_pow 2 x).const_mul lam).exp
      convert hd1 using 1; simp only [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    simp
  have hsplit : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (T ω) ^ 2)) ∂P =
      1 + ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..T ω, g t) ∂P := by
    have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (lam * (T ω) ^ 2))) =
        fun ω ↦ 1 + ENNReal.ofReal (∫ t in (0 : ℝ)..T ω, g t) := funext fun ω ↦ by
      rw [hg_int ω, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
      ring_nf
    rw [hpt, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hlc : ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..T ω, g t) ∂P =
      ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ T ω} * ENNReal.ofReal (g t) :=
    lintegral_comp_eq_lintegral_meas_le_mul P (Filter.Eventually.of_forall hT_nn)
      hT_meas.aemeasurable (fun t _ ↦ hg_cont.intervalIntegrable 0 t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have : 0 < t := ht; positivity)
  let h : ℝ → ℝ := fun t ↦ (1 / d) * (2 * lam * t * Real.exp (-(3 / (8 * (κ : ℝ) ^ 2)) * t ^ 2))
  let H : ℝ → ℝ := fun t ↦ -(1 / (3 * d)) * Real.exp (-(3 / (8 * (κ : ℝ) ^ 2)) * t ^ 2)
  have hH_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt H (h t) t := fun t _ ↦ by
    have hd1 := (((hasDerivAt_pow 2 t).const_mul (-(3 / (8 * (κ : ℝ) ^ 2)))).exp).const_mul
      (-(1 / (3 * d)))
    convert hd1 using 1
    simp only [h, lam]
    field_simp [hκ.ne', hd.ne']
    ring
  have hh_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ h t := fun t ht ↦ by
    have : 0 < t := ht; simp only [h]; positivity
  have hH_lim : Filter.Tendsto H Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -(3 / (8 * (κ : ℝ) ^ 2)) * t ^ 2)
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) hpow
    simpa [H] using (Real.tendsto_exp_atBot.comp hmul).const_mul (-(1 / (3 * d)))
  have hh_intOn : IntegrableOn h (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hH_deriv hh_nn hH_lim
  have hh_integral : ∫ t in Set.Ioi (0 : ℝ), h t = 1 / (3 * d) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hH_deriv hh_nn hH_lim]
    simp [H]
  have hlin_bound : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ T ω} * ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (1 / (3 * d)) := by
    rw [← hh_integral, ofReal_integral_eq_lintegral_ofReal hh_intOn
      (ae_restrict_of_forall_mem measurableSet_Ioi hh_nn)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hset : {ω | t ≤ T ω} = {ω | M + t ≤ |X ω|} := by
      ext ω; simp only [Set.mem_ofPred_eq, T, le_max_iff]
      exact ⟨fun h1 ↦ by linarith [h1.resolve_right (not_le.mpr ht_pos)],
        fun h1 ↦ Or.inl (by linarith)⟩
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htail := measureReal_abs_ge_le_of_hasSubgaussianMGF hκ hsg hd hM_nn hM_sq ht_pos.le
    calc P.real {ω | M + t ≤ |X ω|} * g t
        ≤ ((1 / d) * Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2))) * g t :=
          mul_le_mul_of_nonneg_right htail (by simp only [g]; positivity)
      _ = h t := by
          simp only [g, h, lam]
          rw [show (1 / d) * Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2)) *
              (2 * (1 / (8 * (κ : ℝ) ^ 2)) * t * Real.exp (1 / (8 * (κ : ℝ) ^ 2) * t ^ 2)) =
              (1 / d) * (2 * (1 / (8 * (κ : ℝ) ^ 2)) * t *
                (Real.exp (-(t ^ 2) / (2 * (κ : ℝ) ^ 2)) *
                  Real.exp (1 / (8 * (κ : ℝ) ^ 2) * t ^ 2))) by ring,
            ← Real.exp_add]
          congr 3; field_simp [hκ.ne']; ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (T ω) ^ 2)) ∂P
      = 1 + ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ T ω} * ENNReal.ofReal (g t) := by rw [hsplit, hlc]
    _ ≤ 1 + ENNReal.ofReal (1 / (3 * d)) := add_le_add_right hlin_bound 1
    _ = ENNReal.ofReal (1 + 1 / (3 * d)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (1 / (3 * d))) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 / (3 * d))])

private lemma exp_one_third_le_two : Real.exp (1 / 3) ≤ 2 := by
  have hcub : (Real.exp (1 / 3)) ^ 3 ≤ 2 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3) - 2)]

private lemma lintegral_exp_sum_trunc_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : ∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_sq : M ^ 2 = 2 * (κ : ℝ) ^ 2 * Real.log (2 * (Fintype.card ι : ℝ))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / (8 * (κ : ℝ) ^ 2)) *
        ∑ i, (X i ω - clamp M (X i ω)) ^ 2)) ∂P ≤ ENNReal.ofReal 2 := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := by positivity
  set lam : ℝ := 1 / (8 * (κ : ℝ) ^ 2)
  let φ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (lam * (max (|u| - M) 0) ^ 2))
  have hφ_meas : Measurable φ :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          ((((continuous_abs.measurable.sub measurable_const).max measurable_const).pow_const 2))))
  let W : ι → Ω → ℝ≥0∞ := fun i ω ↦ φ (X i ω)
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ hφ_meas.comp (hX_meas i)
  have hW_indep : iIndepFun W P :=
    Kernel.iIndepFun.comp hX_indep (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hprod_eq : (fun ω ↦ ENNReal.ofReal
      (Real.exp (lam * ∑ i, (X i ω - clamp M (X i ω)) ^ 2))) = fun ω ↦ ∏ i, W i ω := by
    ext ω
    have hsq : ∀ i, (X i ω - clamp M (X i ω)) ^ 2 = (max (|X i ω| - M) 0) ^ 2 := fun i ↦ by
      rw [← sq_abs, abs_sub_clamp_eq hM_nn]
    simp_rw [hsq, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
    rfl
  rw [hprod_eq, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ W hW_indep hW_meas]
  calc ∏ i : ι, ∫⁻ ω, W i ω ∂P
      ≤ ∏ _i : ι, ENNReal.ofReal (Real.exp (1 / (3 * d))) :=
        Finset.prod_le_prod fun i _ ↦
          lintegral_exp_trunc_sq_le (hX_meas i) hκ (hsg i) hd_pos hM_nn hM_sq
    _ = ENNReal.ofReal (∏ _i : ι, Real.exp (1 / (3 * d))) :=
        (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
    _ = ENNReal.ofReal (Real.exp (1 / 3)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
        congr 2; simp only [d]; field_simp [hd_pos.ne']
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal exp_one_third_le_two

private lemma truncation_tail_and_expectation
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : ∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_sq : M ^ 2 = 2 * (κ : ℝ) ^ 2 * Real.log (2 * (Fintype.card ι : ℝ))) :
    (∀ r ≥ 0, P.real {ω | r ≤ Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2)} ≤
      2 * Real.exp (-(r ^ 2) / (8 * (κ : ℝ) ^ 2))) ∧
    Integrable (fun ω ↦ Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2)) P ∧
    ∫ ω, Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2) ∂P ≤ 3 * (κ : ℝ) := by
  set lam : ℝ := 1 / (8 * (κ : ℝ) ^ 2)
  have hlam : 0 < lam := by positivity
  set S : Ω → ℝ := fun ω ↦ ∑ i, (X i ω - clamp M (X i ω)) ^ 2
  have hS_nn : ∀ ω, 0 ≤ S ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hX_meas i).sub ((continuous_clamp M).measurable.comp (hX_meas i))).pow_const 2
  have hR_meas : Measurable (fun ω ↦ Real.sqrt (S ω)) :=
    Real.continuous_sqrt.measurable.comp hS_meas
  have hexp_meas : Measurable (fun ω ↦ Real.exp (lam * S ω)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)
  have hlin := lintegral_exp_sum_trunc_sq_le hd hX_meas hX_indep hκ hsg hM_nn hM_sq
  have htail : ∀ r ≥ 0, P.real {ω | r ≤ Real.sqrt (S ω)} ≤
      2 * Real.exp (-(r ^ 2) / (8 * (κ : ℝ) ^ 2)) := fun r hr ↦ by
    have hsub : {ω | r ≤ Real.sqrt (S ω)} ⊆
        {ω | ENNReal.ofReal (Real.exp (lam * r ^ 2)) ≤ ENNReal.ofReal (Real.exp (lam * S ω))} := by
      intro ω hω
      have hsq : r ^ 2 ≤ S ω := by
        have h1 := pow_le_pow_left₀ hr (show r ≤ Real.sqrt (S ω) from hω) 2
        rwa [Real.sq_sqrt (hS_nn ω)] at h1
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hlam.le))
    have hmarkov : ENNReal.ofReal (Real.exp (lam * r ^ 2)) * P {ω | r ≤ Real.sqrt (S ω)} ≤
        ENNReal.ofReal 2 :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        ((mul_meas_ge_le_lintegral (ENNReal.continuous_ofReal.measurable.comp hexp_meas) _).trans
          hlin)
    have hreal : Real.exp (lam * r ^ 2) * P.real {ω | r ≤ Real.sqrt (S ω)} ≤ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (by norm_num)] at h1
    calc P.real {ω | r ≤ Real.sqrt (S ω)}
        ≤ 2 / Real.exp (lam * r ^ 2) := (le_div_iff₀' (Real.exp_pos _)).mpr hreal
      _ = 2 * Real.exp (-(r ^ 2) / (8 * (κ : ℝ) ^ 2)) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; simp only [lam]; ring
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * S ω)) P :=
    ⟨hexp_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp (lam * S ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (Real.exp (lam * S ω)) from
          funext fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le]
      exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
  have hS_int : Integrable S P := by
    have hdom : Integrable (fun ω ↦ (1 / lam) * Real.exp (lam * S ω)) P :=
      hexp_int.const_mul (1 / lam)
    refine hdom.mono' hS_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hS_nn ω), one_div, le_inv_mul_iff₀ hlam]
    linarith [Real.add_one_le_exp (lam * S ω)]
  have hexp_eval : ∫ ω, Real.exp (lam * S ω) ∂P ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hexp_meas.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hS_eval : ∫ ω, S ω ∂P ≤ 8 * (κ : ℝ) ^ 2 := by
    have hmono : ∫ ω, (lam * S ω + 1) ∂P ≤ ∫ ω, Real.exp (lam * S ω) ∂P :=
      integral_mono ((hS_int.const_mul lam).add (integrable_const 1)) hexp_int
        fun ω ↦ Real.add_one_le_exp (lam * S ω)
    rw [integral_add (hS_int.const_mul lam) (integrable_const 1), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have h1 : lam * ∫ ω, S ω ∂P ≤ 1 := by linarith
    have h2 : ∫ ω, S ω ∂P ≤ 1 / lam := (le_div_iff₀' hlam).mpr h1
    simpa [lam] using h2
  have hR_bound : ∀ ω, Real.sqrt (S ω) ≤ S ω / (6 * (κ : ℝ)) + 3 * (κ : ℝ) / 2 := fun ω ↦ by
    have hsq : 0 ≤ (Real.sqrt (S ω) - 3 * (κ : ℝ)) ^ 2 := sq_nonneg _
    have hsq' : (Real.sqrt (S ω)) ^ 2 = S ω := Real.sq_sqrt (hS_nn ω)
    have h6 : 0 < 6 * (κ : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ h6]
    field_simp [hκ.ne']
    nlinarith
  have hR_dom_int : Integrable (fun ω ↦ S ω / (6 * (κ : ℝ)) + 3 * (κ : ℝ) / 2) P :=
    (hS_int.div_const (6 * (κ : ℝ))).add (integrable_const _)
  have hR_int : Integrable (fun ω ↦ Real.sqrt (S ω)) P :=
    hR_dom_int.mono' hR_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hR_bound ω)
  have hR_eval : ∫ ω, Real.sqrt (S ω) ∂P ≤ 3 * (κ : ℝ) := by
    have h1 := integral_mono hR_int hR_dom_int hR_bound
    rw [integral_add (hS_int.div_const _) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul] at h1
    have hdiv : (∫ ω, S ω ∂P) / (6 * (κ : ℝ)) ≤ 8 * (κ : ℝ) ^ 2 / (6 * (κ : ℝ)) :=
      div_le_div_of_nonneg_right hS_eval (by positivity)
    have hsimp : 8 * (κ : ℝ) ^ 2 / (6 * (κ : ℝ)) = 4 * (κ : ℝ) / 3 := by
      field_simp [hκ.ne']; ring
    linarith
  exact ⟨htail, hR_int, hR_eval⟩

end TruncationAndIntegrability

/-! ### Convex Euclidean-Lipschitz Concentration Around Mean and Median -/

section ConvexConcentration

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt zero_lt_two]
  have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  nlinarith

private lemma six_mul_exp_neg_three_lt_half : 6 * Real.exp (-3) < 1 / 2 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (12 : ℝ) < Real.exp 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [he3]; nlinarith [sq_nonneg (Real.exp 1)]
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 3 := Real.exp_pos 3
  rw [mul_inv_lt_iff₀ hpos]; linarith

private lemma center_shift_two_sided_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {M₀ c V s : ℝ} (hV : 0 < V)
    (hgap : |c - M₀| ≤ 28 * Real.sqrt V)
    (htail : ∀ t ≥ 0, P.real {ω | t ≤ |Z ω - M₀|} ≤ 6 * Real.exp (-(t ^ 2) / (256 * V)))
    (hs : 0 ≤ s) :
    P.real {ω | s ≤ |Z ω - c|} ≤ 2 * Real.exp (-(s ^ 2) / (10000 * V)) := by
  set x : ℝ := s ^ 2 / V
  have hx_nn : 0 ≤ x := by positivity
  by_cases hsmall : x / 10000 ≤ Real.log 2
  · have h1 : (1 : ℝ) ≤ 2 * Real.exp (-(s ^ 2) / (10000 * V)) := by
      rw [show -(s ^ 2) / (10000 * V) = -(x / 10000) by simp only [x]; ring]
      have hle : Real.exp (x / 10000) ≤ 2 :=
        (Real.exp_le_exp.mpr hsmall).trans_eq (Real.exp_log zero_lt_two)
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact hle
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h1
  · push Not at hsmall
    have hx_gt : 5000 < x := by linarith [half_lt_log_two]
    have hs_ge : 56 * Real.sqrt V ≤ s := by
      have hsq : (56 * Real.sqrt V) ^ 2 ≤ s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hV.le]
        have hxv : s ^ 2 = x * V := by simp only [x]; field_simp [hV.ne']
        nlinarith
      nlinarith [Real.sqrt_nonneg V]
    have hsub : {ω | s ≤ |Z ω - c|} ⊆ {ω | s / 2 ≤ |Z ω - M₀|} := fun ω hω ↦ by
      have htri := abs_sub_le (Z ω) c M₀
      have hcomm : |c - M₀| = |M₀ - c| := abs_sub_comm c M₀
      change s / 2 ≤ |Z ω - M₀|
      have htri2 := abs_sub_le (Z ω) M₀ c
      rw [abs_sub_comm M₀ c] at htri2
      linarith [show s ≤ |Z ω - c| from hω]
    have hexp_diff : 3 ≤ Real.exp ((1 / 1024 - 1 / 10000) * x) := by
      have hgt : Real.log 3 < (1 / 1024 - 1 / 10000) * x := by
        linarith [log_three_lt_two]
      exact (Real.exp_log (by norm_num : (0 : ℝ) < 3)).symm.trans_le
        (Real.exp_le_exp.mpr hgt.le)
    calc P.real {ω | s ≤ |Z ω - c|}
        ≤ P.real {ω | s / 2 ≤ |Z ω - M₀|} := measureReal_mono hsub
      _ ≤ 6 * Real.exp (-((s / 2) ^ 2) / (256 * V)) := htail (s / 2) (by linarith)
      _ = 2 * (3 * Real.exp (-(x / 1024))) := by
          rw [show -((s / 2) ^ 2) / (256 * V) = -(x / 1024) by simp only [x]; ring]
          ring
      _ ≤ 2 * Real.exp (-(s ^ 2) / (10000 * V)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [show -(s ^ 2) / (10000 * V) = -(x / 10000) by simp only [x]; ring]
          calc 3 * Real.exp (-(x / 1024))
              ≤ Real.exp ((1 / 1024 - 1 / 10000) * x) * Real.exp (-(x / 1024)) :=
                mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le
            _ = Real.exp (-(x / 10000)) := by rw [← Real.exp_add]; congr 1; ring

private lemma subgaussian_convex_lipschitz_truncated_median_bridge
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : ∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P)
    {f : (ι → ℝ) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ} (hL : 0 < L)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) :
    let V : ℝ := L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ)
    0 < V ∧ ∃ M₀ : ℝ,
      (∀ t ≥ 0, P.real {ω | t ≤ |f (fun i ↦ X i ω) - M₀|} ≤ 6 * Real.exp (-(t ^ 2) / (256 * V))) ∧
      |∫ ω, f (fun i ↦ X i ω) ∂P - M₀| ≤ 28 * Real.sqrt V ∧
      (∀ M, IsMedian P (fun ω ↦ f (fun i ↦ X i ω)) M → |M - M₀| ≤ 28 * Real.sqrt V) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_ge2 : (2 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
  have hlog_d_gt : (1 / 2 : ℝ) < Real.log d :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hd_ge2)
  have hlog_d_pos : 0 < Real.log d := by linarith
  have hlog_2d_le : Real.log (2 * d) ≤ 2 * Real.log d := by
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith [Real.log_le_log zero_lt_two hd_ge2]
  have hlog_2d_pos : 0 < Real.log (2 * d) := Real.log_pos (by linarith)
  set V : ℝ := L ^ 2 * (κ : ℝ) ^ 2 * Real.log d
  have hV_pos : 0 < V := by positivity
  have hLκ_le : L ^ 2 * (κ : ℝ) ^ 2 ≤ 2 * V := by
    simp only [V]; nlinarith [show 0 < L ^ 2 * (κ : ℝ) ^ 2 by positivity]
  set M : ℝ := (κ : ℝ) * Real.sqrt (2 * Real.log (2 * d))
  have hM_pos : 0 < M := mul_pos hκ (Real.sqrt_pos.mpr (by positivity))
  have hM_sq : M ^ 2 = 2 * (κ : ℝ) ^ 2 * Real.log (2 * d) := by
    simp only [M, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (2 * d))]; ring
  have hf_cont : Continuous f := continuous_of_euclid_lipschitz hL.le hf_lip
  have hf_meas : Measurable f := hf_cont.measurable
  set Y : ι → Ω → ℝ := fun i ω ↦ clamp M (X i ω)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (continuous_clamp M).measurable.comp (hX_meas i)
  have hY_indep : iIndepFun Y P :=
    Kernel.iIndepFun.comp hX_indep (fun _ ↦ clamp M) (fun _ ↦ (continuous_clamp M).measurable)
  set Yvec : Ω → (ι → ℝ) := fun ω i ↦ Y i ω
  have hYvec_meas : Measurable Yvec := Measurable.of_eval hY_meas
  set μ : ι → Measure ℝ := fun i ↦ P.map (Y i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hY_meas i).aemeasurable).mpr inferInstance
  have hmap_eq : P.map Yvec = Measure.pi μ :=
    hY_indep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable
  have hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (-M) M := fun i ↦
    (ae_map_iff (hY_meas i).aemeasurable measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun ω ↦ clamp_mem_Icc hM_pos.le (X i ω))
  have hconv_box : ConvexOn ℝ (Set.univ.pi fun _ : ι ↦ Set.Icc (-M) M) f :=
    hf_conv.subset (Set.subset_univ _) (convex_pi fun _ _ ↦ convex_Icc _ _)
  obtain ⟨M₀, hM₀⟩ := exists_isMedian (Measure.pi μ) hf_meas
  obtain ⟨hM₀_le, hM₀_ge⟩ := (isMedian_iff _ _ _).mp hM₀
  obtain ⟨hR_tail, hR_int, hR_eval⟩ :=
    truncation_tail_and_expectation hd hX_meas hX_indep hκ hsg hM_pos.le hM_sq
  have hY_tail : ∀ u ≥ 0, P.real {ω | u ≤ |f (Yvec ω) - M₀|} ≤
      4 * Real.exp (-(u ^ 2) / (64 * V)) := fun u hu ↦ by
    have hset_meas : MeasurableSet {x : ι → ℝ | u ≤ |f x - M₀|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hf_meas.sub_const M₀))
    have hmap_real : P.real {ω | u ≤ |f (Yvec ω) - M₀|} =
        (Measure.pi μ).real {x | u ≤ |f x - M₀|} := by
      rw [← hmap_eq, Measure.real_def, Measure.real_def, Measure.map_apply hYvec_meas hset_meas]
      rfl
    rw [hmap_real]
    have htal := talagrand_convex_lipschitz_median_two_sided μ hsupp (D := 2 * M) (by positivity)
      (fun _ ↦ by linarith) hf_meas hconv_box (fun x _ y _ ↦ hf_lip x y) hL hM₀_le hM₀_ge hu
    refine htal.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hden : 4 * L ^ 2 * (2 * M) ^ 2 ≤ 64 * V := by
      have h1 : 4 * L ^ 2 * (2 * M) ^ 2 = 32 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (2 * d) := by
        rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring, hM_sq]; ring
      rw [h1]; simp only [V]
      nlinarith [show 0 < L ^ 2 * (κ : ℝ) ^ 2 by positivity]
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden
  have hXY_tail : ∀ u ≥ 0, P.real {ω | u ≤ |f (fun i ↦ X i ω) - f (Yvec ω)|} ≤
      2 * Real.exp (-(u ^ 2) / (64 * V)) := fun u hu ↦ by
    have hsub : {ω | u ≤ |f (fun i ↦ X i ω) - f (Yvec ω)|} ⊆
        {ω | u / L ≤ Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2)} := fun ω hω ↦ by
      change u / L ≤ Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2)
      rw [div_le_iff₀' hL]
      exact (show u ≤ |f (fun i ↦ X i ω) - f (Yvec ω)| from hω).trans
        (hf_lip (fun i ↦ X i ω) (Yvec ω))
    calc P.real {ω | u ≤ |f (fun i ↦ X i ω) - f (Yvec ω)|}
        ≤ P.real {ω | u / L ≤ Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2)} :=
          measureReal_mono hsub
      _ ≤ 2 * Real.exp (-((u / L) ^ 2) / (8 * (κ : ℝ) ^ 2)) :=
          hR_tail (u / L) (div_nonneg hu hL.le)
      _ ≤ 2 * Real.exp (-(u ^ 2) / (64 * V)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [show -((u / L) ^ 2) / (8 * (κ : ℝ) ^ 2) = -(u ^ 2) / (8 * L ^ 2 * (κ : ℝ) ^ 2) by
            field_simp [hL.ne', hκ.ne'], neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  have hM₀_tail : ∀ t ≥ 0, P.real {ω | t ≤ |f (fun i ↦ X i ω) - M₀|} ≤
      6 * Real.exp (-(t ^ 2) / (256 * V)) := fun t ht ↦ by
    have hsub : {ω | t ≤ |f (fun i ↦ X i ω) - M₀|} ⊆
        {ω | t / 2 ≤ |f (fun i ↦ X i ω) - f (Yvec ω)|} ∪ {ω | t / 2 ≤ |f (Yvec ω) - M₀|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri := abs_sub_le (f (fun i ↦ X i ω)) (f (Yvec ω)) M₀
      linarith [show t ≤ |f (fun i ↦ X i ω) - M₀| from hω]
    have hcomb := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    have h1 := hXY_tail (t / 2) (by linarith)
    have h2 := hY_tail (t / 2) (by linarith)
    have hrew : -((t / 2) ^ 2) / (64 * V) = -(t ^ 2) / (256 * V) := by ring
    rw [hrew] at h1 h2
    linarith
  have hY_int : Integrable (fun ω ↦ f (Yvec ω)) P := by
    have hbound : ∀ ω, ‖f (Yvec ω)‖ ≤ |f 0| + L * Real.sqrt (d * M ^ 2) := fun ω ↦ by
      rw [Real.norm_eq_abs]
      have hlip := hf_lip (Yvec ω) 0
      simp only [Pi.zero_apply, sub_zero] at hlip
      have hsum_le : ∑ i : ι, (Y i ω) ^ 2 ≤ d * M ^ 2 := by
        calc ∑ i : ι, (Y i ω) ^ 2 ≤ ∑ _i : ι, M ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                have hc := clamp_mem_Icc hM_pos.le (X i ω)
                nlinarith [hc.1, hc.2]
          _ = d * M ^ 2 := by simp [d]
      have htri : |f (Yvec ω)| - |f 0| ≤ |f (Yvec ω) - f 0| := abs_sub_abs_le_abs_sub _ _
      linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) hL.le]
    exact (integrable_const _).mono' (hf_meas.comp hYvec_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hX_int : Integrable (fun ω ↦ f (fun i ↦ X i ω)) P :=
    integrable_of_subgaussian_lipschitz hX_meas hsg hL.le hf_lip
  have hmean_gap : |∫ ω, f (fun i ↦ X i ω) ∂P - M₀| ≤ 28 * Real.sqrt V := by
    have hEY_eq : ∫ x, f x ∂(Measure.pi μ) = ∫ ω, f (Yvec ω) ∂P := by
      rw [← hmap_eq, integral_map hYvec_meas.aemeasurable hf_cont.aestronglyMeasurable]
    have hEY_M₀ : |∫ ω, f (Yvec ω) ∂P - M₀| ≤ 16 * Real.sqrt V := by
      rw [← hEY_eq]
      have h1 := talagrand_convex_lipschitz_abs_integral_sub_median_le μ hsupp (D := 2 * M)
        (by positivity) (fun _ ↦ by linarith) hf_meas hconv_box (fun x _ y _ ↦ hf_lip x y) hL hM₀
      refine h1.trans ?_
      have hsq : (2 * L * (2 * M) * Real.sqrt Real.pi) ^ 2 ≤ (16 * Real.sqrt V) ^ 2 := by
        rw [show (2 * L * (2 * M) * Real.sqrt Real.pi) ^ 2 =
            16 * L ^ 2 * M ^ 2 * (Real.sqrt Real.pi) ^ 2 by ring,
          Real.sq_sqrt Real.pi_pos.le, hM_sq, mul_pow, Real.sq_sqrt hV_pos.le]
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hpos : 0 < L ^ 2 * (κ : ℝ) ^ 2 := by positivity
        have hprod : L ^ 2 * (κ : ℝ) ^ 2 * Real.log (2 * d) * Real.pi ≤ 8 * V := by
          simp only [V]
          have h2 : Real.log (2 * d) * Real.pi ≤ 8 * Real.log d := by nlinarith
          nlinarith
        linarith
      nlinarith [show 0 ≤ 2 * L * (2 * M) * Real.sqrt Real.pi by positivity,
        show 0 ≤ 16 * Real.sqrt V by positivity]
    have hEX_EY : |∫ ω, f (fun i ↦ X i ω) ∂P - ∫ ω, f (Yvec ω) ∂P| ≤ 5 * Real.sqrt V := by
      have h1 : |∫ ω, f (fun i ↦ X i ω) ∂P - ∫ ω, f (Yvec ω) ∂P| ≤ 3 * L * (κ : ℝ) := by
        calc |∫ ω, f (fun i ↦ X i ω) ∂P - ∫ ω, f (Yvec ω) ∂P|
            = |∫ ω, (f (fun i ↦ X i ω) - f (Yvec ω)) ∂P| := by rw [integral_sub hX_int hY_int]
          _ ≤ ∫ ω, |f (fun i ↦ X i ω) - f (Yvec ω)| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ ω, L * Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2) ∂P :=
              integral_mono (hX_int.sub hY_int).abs (hR_int.const_mul L) fun ω ↦
                hf_lip (fun i ↦ X i ω) (Yvec ω)
          _ = L * ∫ ω, Real.sqrt (∑ i, (X i ω - clamp M (X i ω)) ^ 2) ∂P :=
              integral_const_mul L _
          _ ≤ 3 * L * (κ : ℝ) := by nlinarith
      refine h1.trans ?_
      have hsq : (3 * L * (κ : ℝ)) ^ 2 ≤ (5 * Real.sqrt V) ^ 2 := by
        rw [show (3 * L * (κ : ℝ)) ^ 2 = 9 * (L ^ 2 * (κ : ℝ) ^ 2) by ring,
          mul_pow, Real.sq_sqrt hV_pos.le]
        nlinarith
      nlinarith [show 0 ≤ 3 * L * (κ : ℝ) by positivity, show 0 ≤ 5 * Real.sqrt V by positivity]
    have htri := abs_sub_le (∫ ω, f (fun i ↦ X i ω) ∂P) (∫ ω, f (Yvec ω) ∂P) M₀
    linarith [Real.sqrt_nonneg V]
  have hmed_gap : ∀ M_f, IsMedian P (fun ω ↦ f (fun i ↦ X i ω)) M_f →
      |M_f - M₀| ≤ 28 * Real.sqrt V := fun M_f hMf ↦ by
    obtain ⟨hMf_le, hMf_ge⟩ := (isMedian_iff _ _ _).mp hMf
    set t₀ : ℝ := Real.sqrt (768 * V)
    have ht₀_nn : 0 ≤ t₀ := Real.sqrt_nonneg _
    have ht₀_le : t₀ ≤ 28 * Real.sqrt V := by
      have hsq : t₀ ^ 2 ≤ (28 * Real.sqrt V) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hV_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg V]
    have hprob_lt : P.real {ω | t₀ ≤ |f (fun i ↦ X i ω) - M₀|} < 1 / 2 := by
      have h1 := hM₀_tail t₀ ht₀_nn
      rw [show -(t₀ ^ 2) / (256 * V) = -3 by
        rw [Real.sq_sqrt (by positivity)]; field_simp [hV_pos.ne']; ring] at h1
      linarith [six_mul_exp_neg_three_lt_half]
    have hle_t₀ : |M_f - M₀| ≤ t₀ := by
      by_contra hgt; push Not at hgt
      rcases lt_or_ge M₀ M_f with hlt | hge
      · have hsub : {ω | M_f ≤ f (fun i ↦ X i ω)} ⊆ {ω | t₀ ≤ |f (fun i ↦ X i ω) - M₀|} := by
          intro ω hω
          have h1 : M_f - M₀ = |M_f - M₀| := (abs_of_pos (sub_pos.mpr hlt)).symm
          change t₀ ≤ |f (fun i ↦ X i ω) - M₀|
          rw [abs_of_nonneg (by linarith [show M_f ≤ f (fun i ↦ X i ω) from hω])]
          linarith [show M_f ≤ f (fun i ↦ X i ω) from hω]
        linarith [hMf_ge, measureReal_mono (μ := P) hsub]
      · have hsub : {ω | f (fun i ↦ X i ω) ≤ M_f} ⊆ {ω | t₀ ≤ |f (fun i ↦ X i ω) - M₀|} := by
          intro ω hω
          have h1 : M₀ - M_f = |M_f - M₀| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hge)]; ring
          change t₀ ≤ |f (fun i ↦ X i ω) - M₀|
          rw [abs_of_nonpos (by linarith [show f (fun i ↦ X i ω) ≤ M_f from hω])]
          linarith [show f (fun i ↦ X i ω) ≤ M_f from hω]
        linarith [hMf_le, measureReal_mono (μ := P) hsub]
    exact hle_t₀.trans ht₀_le
  exact ⟨hV_pos, M₀, hM₀_tail, hmean_gap, hmed_gap⟩

/-- **Convex Euclidean-Lipschitz concentration around the expectation for independent sub-Gaussian
vectors**: if `X : ι → Ω → ℝ` are mutually independent measurable `κ ^ 2`-sub-Gaussian random
variables (`0 < κ`, `2 ≤ Fintype.card ι`) and `f : (ι → ℝ) → ℝ` is convex and Euclidean
`L`-Lipschitz (`0 < L`), then for every `s ≥ 0`,
`P.real {ω | s ≤ |f (X ω) - E[f(X)]|} ≤ 2 * exp (-(s ^ 2) / (10000 * L ^ 2 * κ ^ 2 * log |ι|))`. -/
theorem subgaussian_convex_lipschitz_mean_two_sided
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : ∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P)
    {f : (ι → ℝ) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ} (hL : 0 < L)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-(s ^ 2) / (10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ))) := by
  obtain ⟨hV, M₀, htail, hmean, _⟩ :=
    subgaussian_convex_lipschitz_truncated_median_bridge hd hX_meas hX_indep hκ hsg hf_conv
      hL hf_lip
  simpa [mul_assoc] using center_shift_two_sided_tail hV hmean htail hs

/-- **Convex Euclidean-Lipschitz concentration around any median for independent sub-Gaussian
vectors**: under the hypotheses of `subgaussian_convex_lipschitz_mean_two_sided`, every median `M`
of `ω ↦ f (fun i ↦ X i ω)` satisfies
`P.real {ω | s ≤ |f (X ω) - M|} ≤ 2 * exp (-(s ^ 2) / (10000 * L ^ 2 * κ ^ 2 * log |ι|))`
for all `s ≥ 0`. -/
theorem subgaussian_convex_lipschitz_median_two_sided
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 2 ≤ Fintype.card ι)
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) (hsg : ∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P)
    {f : (ι → ℝ) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ} (hL : 0 < L)
    (hf_lip : ∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {M : ℝ} (hM : IsMedian P (fun ω ↦ f (fun i ↦ X i ω)) M)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ |f (fun i ↦ X i ω) - M|} ≤
      2 * Real.exp (-(s ^ 2) / (10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ))) := by
  obtain ⟨hV, M₀, htail, _, hmed⟩ :=
    subgaussian_convex_lipschitz_truncated_median_bridge hd hX_meas hX_indep hκ hsg hf_conv
      hL hf_lip
  simpa [mul_assoc] using center_shift_two_sided_tail hV (hmed M hM) htail hs

/-- **Universal-constant form of sub-Gaussian convex Euclidean-Lipschitz concentration**: there
exists a universal constant `c > 0` (witnessed by `c = 1 / 10000`) such that for every probability
space, finite index set of cardinality at least `2`, mutually independent `κ ^ 2`-sub-Gaussian
coordinates, convex Euclidean `L`-Lipschitz function `f`, and deviation `s ≥ 0`, two-sided
concentration holds simultaneously around both the expectation and every median of `f ∘ X`. -/
theorem exists_subgaussian_convex_lipschitz_const.{u, v} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype ι]
        {P : Measure Ω} [IsProbabilityMeasure P],
        2 ≤ Fintype.card ι →
        ∀ {X : ι → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        ∀ {κ : ℝ≥0}, 0 < (κ : ℝ) → (∀ i, HasSubgaussianMGF (X i) (κ ^ 2) P) →
        ∀ {f : (ι → ℝ) → ℝ}, ConvexOn ℝ Set.univ f →
        ∀ {L : ℝ}, 0 < L →
          (∀ x y, |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) →
        ∀ {s : ℝ}, 0 ≤ s →
          P.real {ω | s ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
            2 * Real.exp (-(c * s ^ 2) /
              (L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ))) ∧
          ∀ {M : ℝ}, IsMedian P (fun ω ↦ f (fun i ↦ X i ω)) M →
            P.real {ω | s ≤ |f (fun i ↦ X i ω) - M|} ≤
              2 * Real.exp (-(c * s ^ 2) /
                (L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ))) := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  intro Ω ι _ _ P _ hd X hX_meas hX_indep κ hκ hsg f hf_conv L hL hf_lip s hs
  have heq : -((1 / 10000 : ℝ) * s ^ 2) / (L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ)) =
      -(s ^ 2) / (10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (Fintype.card ι : ℝ)) := by ring
  rw [heq]
  exact ⟨subgaussian_convex_lipschitz_mean_two_sided hd hX_meas hX_indep hκ hsg hf_conv
      hL hf_lip hs,
    fun hM ↦ subgaussian_convex_lipschitz_median_two_sided hd hX_meas hX_indep hκ hsg hf_conv hL
      hf_lip hM hs⟩

end ConvexConcentration

/-! ### Concrete Example and Tail Decay -/

section WitnessesAndSharpness

private lemma hasSubgaussianMGF_id_rademacher :
    HasSubgaussianMGF (id : ℝ → ℝ) ((1 : ℝ≥0) ^ 2) TauCeti.Probability.rademacherMeasure := by
  have hsupp : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 1} ⊆ ({(-1 : ℝ), 1} : Set ℝ)ᶜ := fun x hx hmem ↦ by
      rcases hmem with rfl | rfl <;> exact hx (by norm_num)
    have hcompl : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
      have hpair : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ) = 1 := by
        rw [Set.insert_eq, measure_union (by simp; norm_num) (measurableSet_singleton _),
          TauCeti.Probability.rademacherMeasure_singleton (-1),
          TauCeti.Probability.rademacherMeasure_singleton 1]
        simp only [or_true, true_or, ↓reduceIte, one_div]
        exact ENNReal.inv_two_add_inv_two
      rw [measure_compl (by measurability) (measure_ne_top _ _), measure_univ, hpair, tsub_self]
    exact measure_mono_null hsub hcompl
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hsupp
    TauCeti.Probability.integral_id_rademacherMeasure
  have h1 : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) ^ 2 := by
    ext; simp [NNReal.coe_div]; norm_num
  rwa [h1] at hsg

/-- Concrete example on `Fin 2 → ℝ` equipped with the product of two i.i.d. Rademacher laws
(`κ = 1`): the convex Euclidean `1`-Lipschitz function `f x = max (x 0) (x 1)` satisfies all
hypotheses of `subgaussian_convex_lipschitz_mean_two_sided` and
`subgaussian_convex_lipschitz_median_two_sided`, has mean `1 / 2` and median `1`, exhibits
deviation probabilities `P(|f - 1 / 2| ≥ 1) = 1 / 4` and `P(|f - 1| ≥ 2) = 1 / 4`, and satisfies
both concentration bounds with upper bound `< 1` at `s = 100`. -/
theorem exists_subgaussian_convex_lipschitz_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
      (f : (Fin 2 → ℝ) → ℝ) (M : ℝ),
      (∀ i : Fin 2, Measurable (fun ω : Fin 2 → ℝ ↦ ω i)) ∧
      iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) P ∧
      (∀ i : Fin 2, HasSubgaussianMGF (fun ω : Fin 2 → ℝ ↦ ω i) ((1 : ℝ≥0) ^ 2) P) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x y : Fin 2 → ℝ, |f x - f y| ≤ 1 * Real.sqrt (∑ i : Fin 2, (x i - y i) ^ 2)) ∧
      ∫ ω, f ω ∂P = 1 / 2 ∧
      IsMedian P f M ∧
      M = 1 ∧
      P.real {ω | 1 ≤ |f ω - 1 / 2|} = 1 / 4 ∧
      P.real {ω | 2 ≤ |f ω - M|} = 1 / 4 ∧
      (∀ s ≥ 0, P.real {ω | s ≤ |f ω - ∫ ω', f ω' ∂P|} ≤
        2 * Real.exp (-(s ^ 2) /
          (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log (Fintype.card (Fin 2) : ℝ)))) ∧
      (∀ s ≥ 0, P.real {ω | s ≤ |f ω - M|} ≤
        2 * Real.exp (-(s ^ 2) /
          (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log (Fintype.card (Fin 2) : ℝ)))) ∧
      2 * Real.exp (-(100 ^ 2) /
        (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log (Fintype.card (Fin 2) : ℝ))) < 1 := by
  classical
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 0) (x 1)
  have hX_meas : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → ℝ ↦ ω i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hsg : ∀ i : Fin 2,
      HasSubgaussianMGF (fun ω : Fin 2 → ℝ ↦ ω i) ((1 : ℝ≥0) ^ 2) P := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i
    have hmap : HasSubgaussianMGF (id : ℝ → ℝ) ((1 : ℝ≥0) ^ 2) (P.map fun ω : Fin 2 → ℝ ↦ ω i) := by
      simpa [P, hmp.map_eq] using hasSubgaussianMGF_id_rademacher
    simpa [Function.comp_def] using hmap.of_map (hX_meas i).aemeasurable
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ((LinearMap.proj (R := ℝ) (0 : Fin 2)).convexOn convex_univ).sup
      ((LinearMap.proj (R := ℝ) (1 : Fin 2)).convexOn convex_univ)
  have hf_lip : ∀ x y : Fin 2 → ℝ,
      |f x - f y| ≤ 1 * Real.sqrt (∑ i : Fin 2, (x i - y i) ^ 2) := fun x y ↦ by
    rw [one_mul, Fin.sum_univ_two]
    refine (abs_max_sub_max_le_max (x 0) (x 1) (y 0) (y 1)).trans (max_le ?_ ?_)
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (x 0 - y 0), sq_nonneg (x 1 - y 1)])
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (x 1 - y 1), sq_nonneg (x 0 - y 0)])
  let p00 : Fin 2 → ℝ := ![-1, -1]
  let p01 : Fin 2 → ℝ := ![-1, 1]
  let p10 : Fin 2 → ℝ := ![1, -1]
  let p11 : Fin 2 → ℝ := ![1, 1]
  let S4 : Finset (Fin 2 → ℝ) := {p00, p01, p10, p11}
  have hP_pt : ∀ a b : ℝ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) → P {![a, b]} = 1 / 4 := by
    intro a b ha hb
    have hpi : ({![a, b]} : Set (Fin 2 → ℝ)) = Set.univ.pi (fun i : Fin 2 ↦ {![a, b] i}) := by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_univ_pi]
      exact ⟨fun h i ↦ h ▸ rfl, fun h ↦ funext fun i ↦ h i⟩
    rw [hpi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      TauCeti.Probability.rademacherMeasure_singleton, ha, hb, ↓reduceIte]
    norm_num
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hS4_card : S4.card = 4 := by
    have h01 : p00 ≠ p01 := fun h ↦ by have := congrFun h 1; norm_num [p00, p01] at this
    have h02 : p00 ≠ p10 := fun h ↦ by have := congrFun h 0; norm_num [p00, p10] at this
    have h03 : p00 ≠ p11 := fun h ↦ by have := congrFun h 0; norm_num [p00, p11] at this
    have h12 : p01 ≠ p10 := fun h ↦ by have := congrFun h 0; norm_num [p01, p10] at this
    have h13 : p01 ≠ p11 := fun h ↦ by have := congrFun h 0; norm_num [p01, p11] at this
    have h23 : p10 ≠ p11 := fun h ↦ by have := congrFun h 1; norm_num [p10, p11] at this
    simp [S4, h01, h02, h03, h12, h13, h23]
  have hP_S4_pt : ∀ x ∈ S4, P {x} = 1 / 4 := by
    intro x hx
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hP_pt _ _ (by simp) (by simp)
  have hcoe_biUnion : ∀ T : Finset (Fin 2 → ℝ), (T : Set (Fin 2 → ℝ)) = ⋃ x ∈ T, ({x} : Set _) :=
    fun T ↦ by ext x; simp
  have hP_S4 : P (S4 : Set (Fin 2 → ℝ)) = 1 := by
    rw [hcoe_biUnion S4,
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _),
      Finset.sum_congr rfl hP_S4_pt, Finset.sum_const, hS4_card, nsmul_eq_mul]
    rw [Nat.cast_ofNat, mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
  have hP_S4c : P (S4 : Set (Fin 2 → ℝ))ᶜ = 0 := by
    rw [measure_compl S4.measurableSet (measure_ne_top _ _), measure_univ, hP_S4, tsub_self]
  have hP_set : ∀ A : Set (Fin 2 → ℝ), MeasurableSet A →
      P.real A = ∑ x ∈ S4, if x ∈ A then (1 / 4 : ℝ) else 0 := by
    intro A hA
    have h1 : P A = P (A ∩ (S4 : Set (Fin 2 → ℝ))) := by
      have hsub : A ⊆ (A ∩ (S4 : Set _)) ∪ (S4 : Set _)ᶜ := fun x hx ↦ by
        by_cases h : x ∈ (S4 : Set _); exacts [Or.inl ⟨hx, h⟩, Or.inr h]
      exact le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hP_S4c, add_zero])))
        (measure_mono Set.inter_subset_left)
    have h2 : A ∩ (S4 : Set (Fin 2 → ℝ)) = (S4.filter (· ∈ A) : Set (Fin 2 → ℝ)) := by
      ext x; simp [and_comm]
    rw [Measure.real_def, h1, h2, hcoe_biUnion (S4.filter (· ∈ A)),
      measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _)]
    rw [Finset.sum_congr rfl fun x hx ↦ hP_S4_pt x (Finset.mem_of_mem_filter x hx),
      Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      show ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 by simp, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
  have hsum4 : ∀ g : (Fin 2 → ℝ) → ℝ,
      ∑ x ∈ S4, g x = g p00 + g p01 + g p10 + g p11 := by
    intro g
    have h01 : p00 ≠ p01 := fun h ↦ by have := congrFun h 1; norm_num [p00, p01] at this
    have h02 : p00 ≠ p10 := fun h ↦ by have := congrFun h 0; norm_num [p00, p10] at this
    have h03 : p00 ≠ p11 := fun h ↦ by have := congrFun h 0; norm_num [p00, p11] at this
    have h12 : p01 ≠ p10 := fun h ↦ by have := congrFun h 0; norm_num [p01, p10] at this
    have h13 : p01 ≠ p11 := fun h ↦ by have := congrFun h 0; norm_num [p01, p11] at this
    have h23 : p10 ≠ p11 := fun h ↦ by have := congrFun h 1; norm_num [p10, p11] at this
    simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
      h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]; ring
  have hf_vals : f p00 = -1 ∧ f p01 = 1 ∧ f p10 = 1 ∧ f p11 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f, p00, p01, p10, p11]
  have hf_meas : Measurable f := (continuous_of_euclid_lipschitz zero_le_one hf_lip).measurable
  have hmean_val : ∫ ω, f ω ∂P = 1 / 2 := by
    have hae_mem : ∀ᵐ x ∂P, x ∈ (S4 : Set (Fin 2 → ℝ)) := by
      rw [ae_iff]
      exact hP_S4c
    have hae : P.restrict (S4 : Set (Fin 2 → ℝ)) = P := Measure.restrict_eq_self_of_ae_mem hae_mem
    rw [← hae, hcoe_biUnion S4, integral_biUnion_finset S4
      (fun _ _ ↦ measurableSet_singleton _)
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ integrableOn_singleton)]
    simp_rw [integral_singleton, Measure.real_def]
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [hP_S4_pt x hx, show ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 by simp],
      hsum4, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    norm_num
  have hmed_val : IsMedian P f 1 := by
    rw [isMedian_iff, hP_set _ (measurableSet_le hf_meas measurable_const),
      hP_set _ (measurableSet_le measurable_const hf_meas), hsum4, hsum4]
    simp only [Set.mem_ofPred_eq, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    norm_num
  have hdev_mean : P.real {ω | 1 ≤ |f ω - 1 / 2|} = 1 / 4 := by
    have hmeasA : MeasurableSet {ω | (1 : ℝ) ≤ |f ω - 1 / 2|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hf_meas.sub_const _))
    rw [hP_set _ hmeasA, hsum4]
    simp only [Set.mem_ofPred_eq, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    norm_num
  have hdev_med : P.real {ω | 2 ≤ |f ω - 1|} = 1 / 4 := by
    have hmeasA : MeasurableSet {ω | (2 : ℝ) ≤ |f ω - 1|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hf_meas.sub_const _))
    rw [hP_set _ hmeasA, hsum4]
    simp only [Set.mem_ofPred_eq, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2]
    norm_num
  have hrhs_lt : 2 * Real.exp (-(100 ^ 2) /
      (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log (Fintype.card (Fin 2) : ℝ))) < 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
    have hinv : (1 : ℝ) < (Real.log 2)⁻¹ := (one_lt_inv₀ hlog2_pos).mpr hlog2_lt
    have hexp_lt : Real.exp (-(100 ^ 2) / (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log 2)) <
        Real.exp (-1) := by
      refine Real.exp_lt_exp.mpr ?_
      rw [show -(100 ^ 2) / (10000 * 1 ^ 2 * (1 : ℝ) ^ 2 * Real.log 2) = -(Real.log 2)⁻¹ by
        field_simp [hlog2_pos.ne']; ring]
      linarith
    have h2e : 2 * Real.exp (-1) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_d9]
    linarith
  refine ⟨P, inferInstance, f, 1, hX_meas, hX_indep, hsg, hf_conv, hf_lip, hmean_val, hmed_val,
    rfl, hdev_mean, hdev_med, fun s hs ↦ ?_, fun s hs ↦ ?_, hrhs_lt⟩
  · simpa using subgaussian_convex_lipschitz_mean_two_sided (by simp : 2 ≤ Fintype.card (Fin 2))
      hX_meas hX_indep (κ := 1) (by norm_num) hsg hf_conv zero_lt_one hf_lip hs
  · simpa using subgaussian_convex_lipschitz_median_two_sided (by simp : 2 ≤ Fintype.card (Fin 2))
      hX_meas hX_indep (κ := 1) (by norm_num) hsg hf_conv zero_lt_one hf_lip hmed_val hs

/-- **Non-vacuity and asymptotic decay of the concentration bound**: for any dimension `d ≥ 2`,
Lipschitz constant `L > 0`, and sub-Gaussian scale `κ > 0`, the upper bound
`B(s) = 2 * exp (-(s ^ 2) / (10000 * L ^ 2 * κ ^ 2 * log d))` satisfies `B(0) = 2`,
`B(100 * L * κ * √(log d)) < 1`, and `B(s) → 0` as `s → +∞`. -/
theorem subgaussian_convex_lipschitz_tail_decay {d : ℕ} (hd : 2 ≤ d)
    {L : ℝ} (hL : 0 < L) {κ : ℝ≥0} (hκ : 0 < (κ : ℝ)) :
    let B : ℝ → ℝ :=
      fun s ↦ 2 * Real.exp (-(s ^ 2) / (10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (d : ℝ)))
    B 0 = 2 ∧
    B (100 * L * (κ : ℝ) * Real.sqrt (Real.log (d : ℝ))) < 1 ∧
    Filter.Tendsto B Filter.atTop (nhds 0) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  set D : ℝ := 10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (d : ℝ)
  have hD_pos : 0 < D := by positivity
  refine ⟨by simp, ?_, ?_⟩
  · dsimp only
    have harg : -((100 * L * (κ : ℝ) * Real.sqrt (Real.log (d : ℝ))) ^ 2) / D = -1 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
      simp only [D]; field_simp [hL.ne', hκ.ne', hlog_pos.ne']; ring
    rw [harg, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  · have hpow : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Filter.Tendsto (fun s : ℝ ↦ (-D⁻¹) * s ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hD_pos)) hpow
    have hrew : (fun s : ℝ ↦ 2 * Real.exp (-(s ^ 2) / D)) =
        fun s ↦ 2 * Real.exp ((-D⁻¹) * s ^ 2) := funext fun s ↦ by ring_nf
    rw [show (fun s : ℝ ↦ 2 * Real.exp (-(s ^ 2) /
      (10000 * L ^ 2 * (κ : ℝ) ^ 2 * Real.log (d : ℝ)))) = fun s ↦ 2 * Real.exp (-(s ^ 2) / D)
      from rfl, hrew]
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul 2

end WitnessesAndSharpness

end ProbabilityTheory
