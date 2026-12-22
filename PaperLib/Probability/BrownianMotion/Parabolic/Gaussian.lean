module

public import PaperLib.Probability.BrownianMotion.Parabolic.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Gaussian Structure and Covariance Calculus for Parabolic Brownian Coefficients

This module establishes the joint Gaussian distribution, exact covariance structure, and mutual
independence of the normalized parabolic Brownian coefficients `parabolicStdInc` and
`parabolicStdTilt` for real Brownian motion `IsBrownianReal`:

1. **Joint Gaussianity of `(B, integratedBrownian B, parabolicTilt B)`**:
   `IsBrownianReal.isGaussianProcess_sum_elim_integratedBrownian`,
   `IsBrownianReal.covariance_eval_integratedBrownian`, and
   `IsBrownianReal.isGaussianProcess_sum_elim_parabolicTilt`.
2. **Parabolic tilt covariance calculus**:
   `IsBrownianReal.memLp_parabolicTilt`, `IsBrownianReal.integral_parabolicTilt`,
   `IsBrownianReal.covariance_sub_parabolicTilt_of_le_le`,
   `IsBrownianReal.covariance_sub_parabolicTilt_of_le_ge`,
   `IsPreBrownianReal.covariance_sub_left_of_le`,
   `IsBrownianReal.covariance_sub_parabolicTilt_of_mem_Icc`,
   `IsBrownianReal.covariance_sub_parabolicTilt_self`,
   `IsBrownianReal.covariance_parabolicTilt_self`, and
   `IsBrownianReal.covariance_parabolicTilt_of_le`.
3. **Normalized standard Gaussian family**:
   `ProbabilityTheory.isGaussianProcess_parabolicStdCoeffs`,
   `ProbabilityTheory.covariance_parabolicStdCoeffs`, and
   `IsBrownianReal.iIndepFun_parabolicStdCoeffs` (mutual independence and `gaussianReal 0 1` law
   of `(parabolicStdInc B T N i, parabolicStdTilt B T N i)` for `i : Fin N`).

## Main declarations

* `ProbabilityTheory.IsBrownianReal.isGaussianProcess_sum_elim_integratedBrownian`
* `ProbabilityTheory.IsBrownianReal.covariance_eval_integratedBrownian`
* `ProbabilityTheory.IsBrownianReal.isGaussianProcess_sum_elim_parabolicTilt`
* `ProbabilityTheory.IsBrownianReal.memLp_parabolicTilt`
* `ProbabilityTheory.IsBrownianReal.integral_parabolicTilt`
* `ProbabilityTheory.IsBrownianReal.covariance_sub_parabolicTilt_of_le_le`
* `ProbabilityTheory.IsBrownianReal.covariance_sub_parabolicTilt_of_le_ge`
* `ProbabilityTheory.IsPreBrownianReal.covariance_sub_left_of_le`
* `ProbabilityTheory.IsBrownianReal.covariance_sub_parabolicTilt_of_mem_Icc`
* `ProbabilityTheory.IsBrownianReal.covariance_sub_parabolicTilt_self`
* `ProbabilityTheory.IsBrownianReal.covariance_parabolicTilt_self`
* `ProbabilityTheory.IsBrownianReal.covariance_parabolicTilt_of_le`
* `ProbabilityTheory.IsBrownianReal.iIndepFun_parabolicStdCoeffs`

## References

* Josselin Garnier, Laurent Mertz, *A control variate method based on polynomial approximation
  of Brownian path*, arXiv:2511.08021 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace Complex

namespace ProbabilityTheory

section Helpers

/-- Uniform left Riemann sums of a continuous function on `[0, t]` converge to its interval
integral. -/
private lemma tendsto_leftRiemannSum_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
        ((t : ℝ) / (n + 1 : ℝ)) * f ((i : ℝ) * (t : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), f s)) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Icc (0 : ℝ) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (t : ℝ))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = (t : ℝ) := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    field_simp
  have hstep (i : ℕ) : a (i + 1) - a i = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  have hint_split : ∫ s in (0 : ℝ)..(t : ℝ), f s =
      ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), f s := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ ↦ hf.intervalIntegrable (a i) (a (i + 1)))).symm
  have hsum_int : ∑ i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a i) =
      ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), f (a i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep i]
  rw [Real.dist_eq, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      |(∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ai : a i ≤ a (i + 1) := by
      have : 0 ≤ (t : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith [hstep i]
    have hbd : ∀ s ∈ Icc (a i) (a (i + 1)), ‖f (a i) - f s‖ ≤ ε / (2 * (t : ℝ)) := by
      intro s hs
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      have hai_mem : a i ∈ Icc (0 : ℝ) t := by
        refine ⟨by dsimp [a]; positivity, ?_⟩
        dsimp [a]
        rw [div_le_iff₀ hn1]
        have : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi_lt.le
        nlinarith
      have hs_mem : s ∈ Icc (0 : ℝ) t := by
        refine ⟨hai_mem.1.trans hs.1, hs.2.trans ?_⟩
        dsimp [a]
        rw [div_le_iff₀ hn1]
        have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi_lt
        nlinarith
      have hdist : dist (a i) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1)]
        have : s - a i ≤ a (i + 1) - a i := sub_le_sub_right hs.2 (a i)
        linarith [hstep i, hstep_lt]
      exact (hδ (a i) hai_mem s hs_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (C := ε / (2 * (t : ℝ))) (fun s hs ↦ by
        rw [uIoc_of_le hle_ai] at hs
        exact hbd s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ai), hstep i] at hnorm
    linarith
  calc
    |∑ i ∈ Finset.range (n + 1),
        ((∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s)|
        ≤ ∑ i ∈ Finset.range (n + 1),
            |(∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) :=
      Finset.sum_le_sum hcell
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ < ε := half_lt_self hε

/-- A pointwise almost-sure limit of centered Gaussian real random variables whose variances
converge to `v ≥ 0` has law `gaussianReal 0 v.toNNReal`. -/
private lemma map_eq_gaussianReal_of_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hG : ∀ n, HasGaussianLaw (Z_seq n) P) (hmean : ∀ n, P[Z_seq n] = 0)
    (hvar : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 v))
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω))) :
    P.map Z = gaussianReal 0 v.toNNReal := by
  have hZ_aemeas : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hG n).aemeasurable) htend
  have : IsProbabilityMeasure (P.map Z) := inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hchar_seq (n : ℕ) :
      charFun (P.map (Z_seq n)) u = cexp (-(Var[Z_seq n; P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hlaw : P.map (Z_seq n) = gaussianReal 0 (Var[Z_seq n; P]).toNNReal := by
      have h := (hG n).isGaussian_map.eq_gaussianReal
      have hm : (P.map (Z_seq n))[id] = 0 := by
        rw [integral_map (hG n).aemeasurable measurable_id.aestronglyMeasurable]
        exact hmean n
      have hvn : Var[id; P.map (Z_seq n)] = Var[Z_seq n; P] := by
        rw [variance_map measurable_id.aemeasurable (hG n).aemeasurable]
        rfl
      rwa [hm, hvn] at h
    rw [hlaw, charFun_gaussianReal]
    have hnn : (((Var[Z_seq n; P]).toNNReal : ℝ≥0) : ℝ) = Var[Z_seq n; P] :=
      Real.coe_toNNReal _ (variance_nonneg _ _)
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hnn]
    congr 1
    ring
  have hchar_lim_rhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v.toNNReal) u)) := by
    simp_rw [hchar_seq]
    rw [charFun_gaussianReal]
    have hv_coe : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv
    have hcont : Continuous (fun r : ℝ ↦ cexp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)) := by fun_prop
    have hlim : Tendsto (fun n ↦ cexp (-(Var[Z_seq n; P] : ℂ) * (u : ℂ) ^ 2 / 2)) atTop
        (𝓝 (cexp (-(v : ℂ) * (u : ℂ) ^ 2 / 2))) := (hcont.tendsto v).comp hvar
    have hlim_eq :
        cexp ((u : ℂ) * (0 : ℝ) * Complex.I - ((v.toNNReal : ℝ≥0) : ℂ) * (u : ℂ) ^ 2 / 2) =
          cexp (-(v : ℂ) * (u : ℂ) ^ 2 / 2) := by
      congr 1
      have hv_c : ((v.toNNReal : ℝ≥0) : ℂ) = (v : ℂ) := by exact_mod_cast hv_coe
      rw [hv_c]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      ring
    rwa [hlim_eq]
  have hchar_lim_lhs : Tendsto (fun n ↦ charFun (P.map (Z_seq n)) u) atTop
      (𝓝 (charFun (P.map Z) u)) := by
    have hc : Continuous (fun x : ℝ ↦ cexp ((u : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
    have hrewrite (n : ℕ) : charFun (P.map (Z_seq n)) u =
        ∫ ω, cexp ((u : ℂ) * (Z_seq n ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map (hG n).aemeasurable hc.aestronglyMeasurable]
    have hrewrite_Z : charFun (P.map Z) u = ∫ ω, cexp ((u : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hZ_aemeas hc.aestronglyMeasurable]
    simp_rw [hrewrite, hrewrite_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hc.measurable.comp_aemeasurable (hG n).aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        have harg : (u : ℂ) * (Z_seq n ω : ℂ) * Complex.I =
            ((u * Z_seq n ω : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [htend] with ω hω
    exact (hc.tendsto (Z ω)).comp hω
  exact tendsto_nhds_unique hchar_lim_lhs hchar_lim_rhs

private def riemannApprox {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) * B ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω

private def riemannApproxL2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) : Lp ℝ 2 P :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) • hB.toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))

private lemma lp_coeFn_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ⇑(f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (congrArg (⇑(f a) ω + ·) hih)

private lemma riemannApproxL2_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) :
    ⇑(riemannApproxL2 hB t n) =ᵐ[P] riemannApprox B t n := by
  have hsum := lp_coeFn_sum (Finset.range (n + 1))
    (fun i ↦ ((t : ℝ) / ((n : ℝ) + 1)) • hB.toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)))
  have hterm (i : ℕ) :
      ⇑(((t : ℝ) / ((n : ℝ) + 1)) • hB.toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))) =ᵐ[P]
        fun ω ↦ ((t : ℝ) / ((n : ℝ) + 1)) * B ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω := by
    filter_upwards [Lp.coeFn_smul ((t : ℝ) / ((n : ℝ) + 1))
      (hB.toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))),
      hB.coeFn_toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))] with ω h1 h2
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hω_sum hω_term
  dsimp only [riemannApproxL2, riemannApprox]
  rw [hω_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hω_term i

private lemma tendsto_riemannApproxL2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Tendsto (riemannApproxL2 hB t) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq (n : ℕ) :
      ‖riemannApproxL2 hB t n - ∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal‖ ^ 2 =
        (t : ℝ) ^ 3 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    let grid : ℕ → ℝ≥0 := fun i ↦ (i : ℝ≥0) * t / (n + 1 : ℕ)
    have hsum_err := hB.sum_leftRiemannError_eq grid (n + 1)
    have hgrid0 : grid 0 = 0 := by simp [grid]
    have hgridN : grid (n + 1) = t := by
      dsimp only [grid]
      exact mul_div_cancel_left₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hstep (i : ℕ) : (grid (i + 1) : ℝ) - (grid i : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by
      simp only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
        Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
      ring
    have hdiff : riemannApproxL2 hB t n - ∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal =
        ∑ i ∈ Finset.range (n + 1), hB.leftRiemannError (grid i) (grid (i + 1)) := by
      rw [hsum_err, hgrid0, hgridN]
      simp only [NNReal.coe_zero, riemannApproxL2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgrid_eq : (i : ℝ≥0) * t / ((n : ℝ≥0) + 1) = grid i := by
        dsimp only [grid]; norm_cast
      rw [hstep i, hgrid_eq]
    rw [hdiff]
    exact hB.norm_sum_leftRiemannError_sq_equidistant t (n + 1)
  have hsq_lim : Tendsto
      (fun n : ℕ ↦ ‖riemannApproxL2 hB t n - ∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have hden : Tendsto (fun n : ℕ ↦ 3 * ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h1
      exact Tendsto.const_mul_atTop (by norm_num) h2
    exact tendsto_const_nhds.div_atTop hden
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt

end Helpers

section GaussianCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Joint Gaussian process theorem for Brownian motion and integrated Brownian motion**:
under `IsBrownianReal B P`, the combined process `Sum.elim B (integratedBrownian B)` is a
canonical `IsGaussianProcess` under `P`. -/
theorem IsBrownianReal.isGaussianProcess_sum_elim_integratedBrownian (hB : IsBrownianReal B P) :
    IsGaussianProcess (Sum.elim B (integratedBrownian B)) P where
  hasGaussianLaw I := by
    have := (hB.hasLaw_eval 0).isProbabilityMeasure
    let X_I : Ω → (I → ℝ) := fun ω ↦ I.restrict (Sum.elim B (integratedBrownian B) · ω)
    have hX_I_aemeas : AEMeasurable X_I P :=
      aemeasurable_pi_iff.mpr fun p ↦ by
        rcases p with ⟨s | s, hs⟩
        · exact hB.toIsPreBrownianReal.aemeasurable s
        · exact (hB.memLp_integratedBrownian s).aestronglyMeasurable.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun p ↦ L (Pi.single p 1)
    have hL_eq (x : I → ℝ) : L x = ∑ p : I, c p * x p := by
      have hx : x = ∑ p : I, x p • Pi.single p (1 : ℝ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let approx : (ℝ≥0 ⊕ ℝ≥0) → ℕ → Ω → ℝ :=
      Sum.elim (fun s _ ↦ B s) (fun s n ↦ riemannApprox B s n)
    let approxL2 : (ℝ≥0 ⊕ ℝ≥0) → ℕ → Lp ℝ 2 P :=
      Sum.elim (fun s _ ↦ hB.toIsPreBrownianReal.toL2 s)
        (fun s n ↦ riemannApproxL2 hB.toIsPreBrownianReal s n)
    let targetL2 : (ℝ≥0 ⊕ ℝ≥0) → Lp ℝ 2 P :=
      Sum.elim (fun s ↦ hB.toIsPreBrownianReal.toL2 s)
        (fun s ↦ ∫ u in (0 : ℝ)..(s : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal)
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ ∑ p : I, c p * approx p.val n ω
    let Z_seq_L2 : ℕ → Lp ℝ 2 P := fun n ↦ ∑ p : I, c p • approxL2 p.val n
    let Z_L2 : Lp ℝ 2 P := ∑ p : I, c p • targetL2 p.val
    have hG_approx (n : ℕ) : IsGaussianProcess (fun q : ℝ≥0 ⊕ ℝ≥0 ↦ approx q n) P := by
      refine hB.isGaussianProcess.of_isGaussianProcess fun q ↦ ?_
      rcases q with s | s
      · exact ⟨{s},
          { toFun x := x ⟨s, by simp⟩
            map_add' := by simp
            map_smul' := by simp },
          fun ω ↦ by simp [approx]⟩
      · let J : Finset ℝ≥0 := (Finset.range (n + 1)).image
          (fun j : ℕ ↦ (j : ℝ≥0) * s / ((n : ℝ≥0) + 1))
        let K : (J → ℝ) →L[ℝ] ℝ :=
          { toFun x := ∑ j ∈ (Finset.range (n + 1)).attach,
              ((s : ℝ) / ((n : ℝ) + 1)) *
                x ⟨(j.val : ℝ≥0) * s / ((n : ℝ≥0) + 1), Finset.mem_image_of_mem _ j.property⟩
            map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' r x := by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring }
        refine ⟨J, K, fun ω ↦ ?_⟩
        dsimp only [K, approx, riemannApprox, Finset.restrict_def]
        exact (Finset.sum_attach (Finset.range (n + 1))
          (fun j ↦ ((s : ℝ) / ((n : ℝ) + 1)) * B ((j : ℝ≥0) * s / ((n : ℝ≥0) + 1)) ω)).symm
    have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
      have hscaled : IsGaussianProcess (fun (p : I) ω ↦ c p * approx p.val n ω) P :=
        ((hG_approx n).comp_right (fun p : I ↦ p.val)).smul c
      simpa only [Z_seq] using hscaled.hasGaussianLaw_fun_sum (I := Finset.univ)
    have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
      have hint_p (p : I) : Integrable (fun ω ↦ c p * approx p.val n ω) P := by
        rcases p with ⟨s | s, _⟩
        · exact (hB.toIsPreBrownianReal.integrable_eval s).const_mul _
        · refine Integrable.const_mul ?_ _
          dsimp only [approx, Sum.elim_inr, riemannApprox]
          exact integrable_finsetSum _ fun j _ ↦
            (hB.toIsPreBrownianReal.integrable_eval _).const_mul _
      rw [integral_finsetSum _ fun p _ ↦ hint_p p]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul]
      rcases p with ⟨s | s, _⟩
      · simp [approx, hB.toIsPreBrownianReal.integral_eval s]
      · dsimp only [approx, Sum.elim_inr, riemannApprox]
        rw [integral_finsetSum _ fun j _ ↦
          (hB.toIsPreBrownianReal.integrable_eval _).const_mul _]
        simp [integral_const_mul, hB.toIsPreBrownianReal.integral_eval]
    have hZ_coe_seq (n : ℕ) : ⇑(Z_seq_L2 n) =ᵐ[P] Z_seq n := by
      have hsum := lp_coeFn_sum (Finset.univ : Finset I) (fun p ↦ c p • approxL2 p.val n)
      have hterm (p : I) : ⇑(c p • approxL2 p.val n) =ᵐ[P] fun ω ↦ c p * approx p.val n ω := by
        have hcoe : ⇑(approxL2 p.val n) =ᵐ[P] approx p.val n := by
          rcases p with ⟨s | s, _⟩
          · exact hB.toIsPreBrownianReal.coeFn_toL2 s
          · exact riemannApproxL2_coeFn hB.toIsPreBrownianReal s n
        filter_upwards [Lp.coeFn_smul (c p) (approxL2 p.val n), hcoe] with ω h1 h2
        simp [h1, h2]
      filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hωs hωt
      dsimp only [Z_seq_L2, Z_seq]
      rw [hωs]
      exact Finset.sum_congr rfl fun p _ ↦ hωt p
    have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
      rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]
      simp only [sub_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZ_coe_seq n] with ω hω
      simp [hω, pow_two]
    have hlim_L2 : Tendsto Z_seq_L2 atTop (𝓝 Z_L2) := by
      refine tendsto_finsetSum _ fun p _ ↦ tendsto_const_nhds.smul ?_
      rcases p with ⟨s | s, _⟩
      · exact tendsto_const_nhds
      · exact tendsto_riemannApproxL2 hB.toIsPreBrownianReal s
    have hvar_lim : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 (‖Z_L2‖ ^ 2)) := by
      simp_rw [hvar_seq]; exact (hlim_L2.norm).pow 2
    have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (L (X_I ω))) := by
      filter_upwards [hB.cont] with ω hcont
      rw [hL_eq (X_I ω)]
      refine tendsto_finsetSum _ fun p _ ↦ tendsto_const_nhds.mul ?_
      rcases p with ⟨s | s, hs⟩
      · exact tendsto_const_nhds
      · have h := tendsto_leftRiemannSum_of_continuous (hcont.comp continuous_real_toNNReal) s
        have hfun : (fun n ↦ riemannApprox B s n ω) = fun n ↦
            ∑ j ∈ Finset.range (n + 1),
              ((s : ℝ) / ((n : ℝ) + 1)) *
                ((fun x ↦ B x ω) ∘ Real.toNNReal) ((j : ℝ) * (s : ℝ) / ((n : ℝ) + 1)) := by
          ext n
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
          have hnn : (0 : ℝ) ≤ (j : ℝ) * (s : ℝ) / ((n : ℝ) + 1) := by positivity
          apply NNReal.eq
          rw [Real.coe_toNNReal _ hnn]
          simp
        dsimp only [X_I, Finset.restrict_def, Sum.elim_inr, integratedBrownian_apply]
        have h' : Tendsto (fun n ↦ riemannApprox B s n ω) atTop
            (𝓝 (∫ u in (0 : ℝ)..(s : ℝ), B u.toNNReal ω)) := by
          simpa only [hfun, Function.comp_apply] using h
        simpa only [approx, Sum.elim_inr] using h'
    refine ⟨0, (‖Z_L2‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas]
    exact map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) hG_seq hmean_seq hvar_lim htend_ae

/-- Exact cross-covariance `cov[B s, integratedBrownian B t; P] = min s t * (t - min s t / 2)` for
all `s, t : ℝ≥0`. -/
theorem IsBrownianReal.covariance_eval_integratedBrownian (hB : IsBrownianReal B P)
    (s t : ℝ≥0) :
    cov[B s, integratedBrownian B t; P] =
      min (s : ℝ) t * ((t : ℝ) - min (s : ℝ) t / 2) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let BsL2 : Lp ℝ 2 P := hB.toIsPreBrownianReal.toL2 s
  let ItL2 : Lp ℝ 2 P := ∫ v in (0 : ℝ)..(t : ℝ), hB.toIsPreBrownianReal.toL2 v.toNNReal
  have hcov_inner : cov[B s, integratedBrownian B t; P] = ⟪BsL2, ItL2⟫_ℝ := by
    rw [covariance, hB.toIsPreBrownianReal.integral_eval s, hB.integral_integratedBrownian t]
    simp only [sub_zero]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB.toIsPreBrownianReal.coeFn_toL2 s,
      hB.integratedBrownian_ae_eq_toL2_integral t] with ω hs ht
    dsimp only [BsL2, ItL2]
    rw [hs, ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcov_int : cov[B s, integratedBrownian B t; P] =
      ∫ v in (0 : ℝ)..(t : ℝ), min (s : ℝ) v := by
    rw [hcov_inner]
    change (innerSL ℝ BsL2) ItL2 = _
    rw [← (innerSL ℝ BsL2).intervalIntegral_comp_comm
      (hB.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hv
    change ⟪BsL2, hB.toIsPreBrownianReal.toL2 v.toNNReal⟫_ℝ = _
    rw [hB.toIsPreBrownianReal.inner_toL2, NNReal.coe_min, Real.coe_toNNReal _ hv.1]
  rw [hcov_int]
  rcases le_total (s : ℝ) t with hst | hts
  · have hcont : Continuous (fun v : ℝ ↦ min (s : ℝ) v) := continuous_const.min continuous_id
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t)]
    have h1 : (∫ v in (0 : ℝ)..(s : ℝ), min (s : ℝ) v) = ∫ v in (0 : ℝ)..(s : ℝ), v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (NNReal.coe_nonneg s)] at hv
      exact min_eq_right hv.2
    have h2 : (∫ v in (s : ℝ)..(t : ℝ), min (s : ℝ) v) = ∫ _ in (s : ℝ)..(t : ℝ), (s : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hst] at hv
      exact min_eq_left hv.1
    rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul, min_eq_left hst]
    ring
  · have h1 : (∫ v in (0 : ℝ)..(t : ℝ), min (s : ℝ) v) = ∫ v in (0 : ℝ)..(t : ℝ), v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hv
      exact min_eq_right (hv.2.trans hts)
    rw [h1, integral_id, min_eq_right hts]
    ring

/-- Joint Gaussianity of `(B, integratedBrownian B, parabolicTilt B)`. -/
theorem IsBrownianReal.isGaussianProcess_sum_elim_parabolicTilt (hB : IsBrownianReal B P) :
    IsGaussianProcess
      (Sum.elim B (Sum.elim (integratedBrownian B)
        (fun p : ℝ≥0 × ℝ≥0 ↦ parabolicTilt B p.1 p.2))) P := by
  let lin : (ℝ≥0 ⊕ (ℝ≥0 ⊕ (ℝ≥0 × ℝ≥0))) → Ω → ℝ :=
    Sum.elim B (Sum.elim (integratedBrownian B) (fun p ↦ parabolicTiltLin B p.1 p.2))
  have hlin : IsGaussianProcess lin P := by
    refine hB.isGaussianProcess_sum_elim_integratedBrownian.of_isGaussianProcess fun q ↦ ?_
    rcases q with s | (s | ⟨s, t⟩)
    · exact ⟨{Sum.inl s},
        { toFun x := x ⟨Sum.inl s, by simp⟩
          map_add' := by simp
          map_smul' := by simp },
        fun ω ↦ by simp [lin]⟩
    · exact ⟨{Sum.inr s},
        { toFun x := x ⟨Sum.inr s, by simp⟩
          map_add' := by simp
          map_smul' := by simp },
        fun ω ↦ by simp [lin]⟩
    · classical
      exact ⟨{Sum.inl s, Sum.inl t, Sum.inr s, Sum.inr t},
        { toFun x := -((x ⟨Sum.inl t, by simp⟩ - x ⟨Sum.inl s, by simp⟩) / 2) +
            ((x ⟨Sum.inr t, by simp⟩ - x ⟨Sum.inr s, by simp⟩) -
              ((t : ℝ) - s) * x ⟨Sum.inl s, by simp⟩) / ((t : ℝ) - s)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring },
        fun ω ↦ by simp [lin, parabolicTiltLin_apply]⟩
  refine hlin.congr fun q ↦ ?_
  rcases q with s | (s | ⟨s, t⟩)
  · rfl
  · rfl
  · filter_upwards [hB.cont] with ω hcont
    exact (parabolicTilt_eq_parabolicTiltLin_of_continuous hcont s t).symm

/-- `parabolicTilt B s t` belongs to `Lᵖ(P)` for every `p ≠ ∞`. -/
theorem IsBrownianReal.memLp_parabolicTilt (hB : IsBrownianReal B P) (s t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (parabolicTilt B s t) p P :=
  (hB.isGaussianProcess_sum_elim_parabolicTilt.hasGaussianLaw_eval (.inr (.inr (s, t)))).memLp hp

private lemma parabolicTiltLin_eq_smul (B : ℝ≥0 → Ω → ℝ) (c d : ℝ≥0) :
    parabolicTiltLin B c d =
      (-(1 / 2 : ℝ) • (B d - B c)) +
        ((1 / ((d : ℝ) - c)) •
          ((integratedBrownian B d - integratedBrownian B c) - ((d : ℝ) - c) • B c)) := by
  ext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, parabolicTiltLin_apply]
  ring

/-- Every parabolic tilt `parabolicTilt B s t` has expectation `0`. -/
theorem IsBrownianReal.integral_parabolicTilt (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    P[parabolicTilt B s t] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hae : parabolicTilt B s t =ᵐ[P] parabolicTiltLin B s t := by
    filter_upwards [hB.cont] with ω hcont
    exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont s t
  rw [integral_congr_ae hae, parabolicTiltLin_eq_smul]
  have h1 : Integrable (B s) P := hB.toIsPreBrownianReal.integrable_eval s
  have h2 : Integrable (B t) P := hB.toIsPreBrownianReal.integrable_eval t
  have h3 : Integrable (integratedBrownian B s) P :=
    (hB.memLp_integratedBrownian s).integrable one_le_two
  have h4 : Integrable (integratedBrownian B t) P :=
    (hB.memLp_integratedBrownian t).integrable one_le_two
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [integral_add (by exact (h2.sub h1).const_mul _)
      (by exact ((h4.sub h3).sub (h1.const_mul _)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (by exact h2) (by exact h1),
    integral_sub (by exact h4.sub h3) (by exact h1.const_mul _),
    integral_sub (by exact h4) (by exact h3), integral_const_mul,
    hB.toIsPreBrownianReal.integral_eval s, hB.toIsPreBrownianReal.integral_eval t,
    hB.integral_integratedBrownian s, hB.integral_integratedBrownian t]
  simp

private lemma cov_parabolicTilt_congr_right (hB : IsBrownianReal B P) (X : Ω → ℝ) (c d : ℝ≥0) :
    cov[X, parabolicTilt B c d; P] = cov[X, parabolicTiltLin B c d; P] := by
  refine TauCeti.covariance_congr_ae EventuallyEq.rfl ?_
  filter_upwards [hB.cont] with ω hcont
  exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont c d

private lemma covariance_eval_parabolicTiltLin (hB : IsBrownianReal B P) (u c d : ℝ≥0) :
    cov[B u, parabolicTiltLin B c d; P] =
      -((cov[B u, B d; P] - cov[B u, B c; P]) / 2) +
        ((cov[B u, integratedBrownian B d; P] - cov[B u, integratedBrownian B c; P]) -
          ((d : ℝ) - c) * cov[B u, B c; P]) / ((d : ℝ) - c) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm_u : MemLp (B u) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hm_c : MemLp (B c) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval c).memLp (memLp_id_gaussianReal 2)
  have hm_d : MemLp (B d) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval d).memLp (memLp_id_gaussianReal 2)
  have hm_Ic : MemLp (integratedBrownian B c) 2 P := hB.memLp_integratedBrownian c
  have hm_Id : MemLp (integratedBrownian B d) 2 P := hB.memLp_integratedBrownian d
  rw [parabolicTiltLin_eq_smul, covariance_add_right hm_u ((hm_d.sub hm_c).const_smul _)
      (((hm_Id.sub hm_Ic).sub (hm_c.const_smul _)).const_smul _),
    covariance_smul_right, covariance_smul_right,
    covariance_sub_right hm_u hm_d hm_c,
    covariance_sub_right hm_u (hm_Id.sub hm_Ic) (hm_c.const_smul _),
    covariance_sub_right hm_u hm_Id hm_Ic, covariance_smul_right]
  ring

private lemma covariance_integrated_parabolicTiltLin (hB : IsBrownianReal B P) (u c d : ℝ≥0) :
    cov[integratedBrownian B u, parabolicTiltLin B c d; P] =
      -((cov[B d, integratedBrownian B u; P] - cov[B c, integratedBrownian B u; P]) / 2) +
        ((cov[integratedBrownian B u, integratedBrownian B d; P] -
            cov[integratedBrownian B u, integratedBrownian B c; P]) -
          ((d : ℝ) - c) * cov[B c, integratedBrownian B u; P]) / ((d : ℝ) - c) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm_Iu : MemLp (integratedBrownian B u) 2 P := hB.memLp_integratedBrownian u
  have hm_c : MemLp (B c) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval c).memLp (memLp_id_gaussianReal 2)
  have hm_d : MemLp (B d) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval d).memLp (memLp_id_gaussianReal 2)
  have hm_Ic : MemLp (integratedBrownian B c) 2 P := hB.memLp_integratedBrownian c
  have hm_Id : MemLp (integratedBrownian B d) 2 P := hB.memLp_integratedBrownian d
  rw [parabolicTiltLin_eq_smul, covariance_add_right hm_Iu ((hm_d.sub hm_c).const_smul _)
      (((hm_Id.sub hm_Ic).sub (hm_c.const_smul _)).const_smul _),
    covariance_smul_right, covariance_smul_right,
    covariance_sub_right hm_Iu hm_d hm_c,
    covariance_sub_right hm_Iu (hm_Id.sub hm_Ic) (hm_c.const_smul _),
    covariance_sub_right hm_Iu hm_Id hm_Ic, covariance_smul_right,
    covariance_comm (integratedBrownian B u) (B d),
    covariance_comm (integratedBrownian B u) (B c)]
  ring

/-- For `a ≤ b ≤ c ≤ d`, `B b - B a` and `parabolicTilt B c d` have zero covariance. -/
theorem IsBrownianReal.covariance_sub_parabolicTilt_of_le_le (hB : IsBrownianReal B P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun ω ↦ B b ω - B a ω, parabolicTilt B c d; P] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases hcd.eq_or_lt with rfl | hlt
  · have h0 : parabolicTilt B c c = 0 := by ext ω; simp
    rw [h0, covariance_zero_right]
  have hdc : (d : ℝ) - c ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hlt).ne'
  have hm_a : MemLp (B a) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval a).memLp (memLp_id_gaussianReal 2)
  have hm_b : MemLp (B b) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval b).memLp (memLp_id_gaussianReal 2)
  have hm_T : MemLp (parabolicTiltLin B c d) 2 P :=
    (hB.memLp_parabolicTilt c d (by simp)).ae_eq (by
      filter_upwards [hB.cont] with ω hcont
      exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont c d)
  rw [cov_parabolicTilt_congr_right hB _ c d]
  change cov[B b - B a, parabolicTiltLin B c d; P] = 0
  rw [covariance_sub_left hm_b hm_a hm_T,
    covariance_eval_parabolicTiltLin hB b c d, covariance_eval_parabolicTiltLin hB a c d]
  have hac : a ≤ c := hab.trans hbc
  have had : a ≤ d := hac.trans hlt.le
  have hbd : b ≤ d := hbc.trans hlt.le
  simp only [hB.toIsPreBrownianReal.covariance_eval, hB.covariance_eval_integratedBrownian,
    NNReal.coe_min, min_eq_left (NNReal.coe_le_coe.mpr hbc),
    min_eq_left (NNReal.coe_le_coe.mpr hbd),
    min_eq_left (NNReal.coe_le_coe.mpr hac), min_eq_left (NNReal.coe_le_coe.mpr had)]
  field_simp [hdc]
  ring

/-- For `c ≤ d ≤ a ≤ b`, `B b - B a` and `parabolicTilt B c d` have zero covariance. -/
theorem IsBrownianReal.covariance_sub_parabolicTilt_of_le_ge (hB : IsBrownianReal B P)
    {a b c d : ℝ≥0} (hcd : c ≤ d) (hda : d ≤ a) (hab : a ≤ b) :
    cov[fun ω ↦ B b ω - B a ω, parabolicTilt B c d; P] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases hcd.eq_or_lt with rfl | hlt
  · have h0 : parabolicTilt B c c = 0 := by ext ω; simp
    rw [h0, covariance_zero_right]
  have hdc : (d : ℝ) - c ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hlt).ne'
  have hm_a : MemLp (B a) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval a).memLp (memLp_id_gaussianReal 2)
  have hm_b : MemLp (B b) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval b).memLp (memLp_id_gaussianReal 2)
  have hm_T : MemLp (parabolicTiltLin B c d) 2 P :=
    (hB.memLp_parabolicTilt c d (by simp)).ae_eq (by
      filter_upwards [hB.cont] with ω hcont
      exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont c d)
  rw [cov_parabolicTilt_congr_right hB _ c d]
  change cov[B b - B a, parabolicTiltLin B c d; P] = 0
  rw [covariance_sub_left hm_b hm_a hm_T,
    covariance_eval_parabolicTiltLin hB b c d, covariance_eval_parabolicTiltLin hB a c d]
  have hcb : c ≤ b := hlt.le.trans (hda.trans hab)
  have hca : c ≤ a := hlt.le.trans hda
  have hdb : d ≤ b := hda.trans hab
  simp only [hB.toIsPreBrownianReal.covariance_eval, hB.covariance_eval_integratedBrownian,
    NNReal.coe_min, min_eq_right (NNReal.coe_le_coe.mpr hcb),
    min_eq_right (NNReal.coe_le_coe.mpr hdb),
    min_eq_right (NNReal.coe_le_coe.mpr hca), min_eq_right (NNReal.coe_le_coe.mpr hda)]
  field_simp [hdc]
  ring

/-- For `a ≤ r ≤ b`, `cov[B r - B a, B b - B a; P] = r - a`. -/
theorem IsPreBrownianReal.covariance_sub_left_of_le (hB : IsPreBrownianReal B P)
    {a r b : ℝ≥0} (har : a ≤ r) (hrb : r ≤ b) :
    cov[fun ω ↦ B r ω - B a ω, fun ω ↦ B b ω - B a ω; P] = (r : ℝ) - a := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm (u : ℝ≥0) : MemLp (B u) 2 P := (hB.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  change cov[B r - B a, B b - B a; P] = (r : ℝ) - a
  rw [covariance_sub_left (hm r) (hm a) ((hm b).sub (hm a)),
    covariance_sub_right (hm r) (hm b) (hm a),
    covariance_sub_right (hm a) (hm b) (hm a),
    hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
    min_eq_left (har.trans hrb), min_eq_left hrb, min_eq_right har, min_self]
  ring

/-- On the same interval `[a, b]` (`a ≤ r ≤ b`),
`cov[B r - B a, parabolicTilt B a b; P] = (r - a) * (b - r) / (2 * (b - a))`. -/
theorem IsBrownianReal.covariance_sub_parabolicTilt_of_mem_Icc (hB : IsBrownianReal B P)
    {a r b : ℝ≥0} (har : a ≤ r) (hrb : r ≤ b) :
    cov[fun ω ↦ B r ω - B a ω, parabolicTilt B a b; P] =
      ((r : ℝ) - a) * ((b : ℝ) - r) / (2 * ((b : ℝ) - a)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases (har.trans hrb).eq_or_lt with hba | hlt
  · have har_eq : a = r := le_antisymm har (hba ▸ hrb)
    subst hba; subst har_eq
    have h0 : parabolicTilt B a a = 0 := by ext ω; simp
    rw [h0, covariance_zero_right]
    simp
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hlt).ne'
  have hm (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hm_T : MemLp (parabolicTiltLin B a b) 2 P :=
    (hB.memLp_parabolicTilt a b (by simp)).ae_eq (by
      filter_upwards [hB.cont] with ω hcont
      exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont a b)
  rw [cov_parabolicTilt_congr_right hB _ a b]
  change cov[B r - B a, parabolicTiltLin B a b; P] = _
  rw [covariance_sub_left (hm r) (hm a) hm_T,
    covariance_eval_parabolicTiltLin hB r a b, covariance_eval_parabolicTiltLin hB a a b]
  simp only [hB.toIsPreBrownianReal.covariance_eval, hB.covariance_eval_integratedBrownian,
    NNReal.coe_min, min_eq_left (NNReal.coe_le_coe.mpr hlt.le),
    min_eq_right (NNReal.coe_le_coe.mpr har),
    min_eq_left (NNReal.coe_le_coe.mpr hrb), min_self]
  field_simp [hba]
  ring

/-- On the same interval `[a, b]` (`a ≤ b`), `B b - B a` and `parabolicTilt B a b` are
uncorrelated (`cov = 0`). -/
theorem IsBrownianReal.covariance_sub_parabolicTilt_self (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    cov[fun ω ↦ B b ω - B a ω, parabolicTilt B a b; P] = 0 := by
  simpa using hB.covariance_sub_parabolicTilt_of_mem_Icc hab le_rfl

/-- Variance of `parabolicTilt B a b` for `a ≤ b`: `Var[parabolicTilt B a b; P] = (b - a) / 12`.
-/
theorem IsBrownianReal.covariance_parabolicTilt_self (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    cov[parabolicTilt B a b, parabolicTilt B a b; P] = ((b : ℝ) - a) / 12 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hlt
  · have h0 : parabolicTilt B a a = 0 := by ext ω; simp
    rw [h0, covariance_zero_left]
    simp
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hlt).ne'
  have hae : parabolicTilt B a b =ᵐ[P] parabolicTiltLin B a b := by
    filter_upwards [hB.cont] with ω hcont
    exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont a b
  rw [TauCeti.covariance_congr_ae hae hae]
  have hm (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hm_I (u : ℝ≥0) : MemLp (integratedBrownian B u) 2 P := hB.memLp_integratedBrownian u
  have hm_T : MemLp (parabolicTiltLin B a b) 2 P :=
    (hB.memLp_parabolicTilt a b (by simp)).ae_eq hae
  rw [show cov[parabolicTiltLin B a b, parabolicTiltLin B a b; P] =
      cov[(-(1 / 2 : ℝ) • (B b - B a)) +
        ((1 / ((b : ℝ) - a)) •
          ((integratedBrownian B b - integratedBrownian B a) - ((b : ℝ) - a) • B a)),
        parabolicTiltLin B a b; P] by rw [← parabolicTiltLin_eq_smul]]
  rw [covariance_add_left ((hm b).sub (hm a) |>.const_smul _)
      (((hm_I b).sub (hm_I a) |>.sub ((hm a).const_smul _)).const_smul _) hm_T,
    covariance_smul_left, covariance_smul_left,
    covariance_sub_left (hm b) (hm a) hm_T,
    covariance_sub_left ((hm_I b).sub (hm_I a)) ((hm a).const_smul _) hm_T,
    covariance_sub_left (hm_I b) (hm_I a) hm_T, covariance_smul_left,
    covariance_eval_parabolicTiltLin hB b a b, covariance_eval_parabolicTiltLin hB a a b,
    covariance_integrated_parabolicTiltLin hB b a b,
    covariance_integrated_parabolicTiltLin hB a a b]
  simp only [hB.toIsPreBrownianReal.covariance_eval, hB.covariance_eval_integratedBrownian,
    hB.covariance_integratedBrownian, NNReal.coe_min,
    min_eq_left (NNReal.coe_le_coe.mpr hlt.le), min_eq_right (NNReal.coe_le_coe.mpr hlt.le),
    max_eq_right (NNReal.coe_le_coe.mpr hlt.le), max_eq_left (NNReal.coe_le_coe.mpr hlt.le),
    min_self, max_self]
  field_simp [hba]
  ring

/-- Disjoint intervals `[a, b]` and `[c, d]` (`b ≤ c`) have uncorrelated parabolic tilts. -/
theorem IsBrownianReal.covariance_parabolicTilt_of_le (hB : IsBrownianReal B P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[parabolicTilt B a b, parabolicTilt B c d; P] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rcases hab.eq_or_lt with rfl | hab_lt
  · have h0 : parabolicTilt B a a = 0 := by ext ω; simp
    rw [h0, covariance_zero_left]
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · have h0 : parabolicTilt B c c = 0 := by ext ω; simp
    rw [h0, covariance_zero_right]
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hab_lt).ne'
  have hdc : (d : ℝ) - c ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hcd_lt).ne'
  have hae1 : parabolicTilt B a b =ᵐ[P] parabolicTiltLin B a b := by
    filter_upwards [hB.cont] with ω hcont
    exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont a b
  have hae2 : parabolicTilt B c d =ᵐ[P] parabolicTiltLin B c d := by
    filter_upwards [hB.cont] with ω hcont
    exact parabolicTilt_eq_parabolicTiltLin_of_continuous hcont c d
  rw [TauCeti.covariance_congr_ae hae1 hae2]
  have hm (u : ℝ≥0) : MemLp (B u) 2 P :=
    (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
  have hm_I (u : ℝ≥0) : MemLp (integratedBrownian B u) 2 P := hB.memLp_integratedBrownian u
  have hm_T : MemLp (parabolicTiltLin B c d) 2 P :=
    (hB.memLp_parabolicTilt c d (by simp)).ae_eq hae2
  conv_lhs => rw [parabolicTiltLin_eq_smul]
  rw [covariance_add_left ((hm b).sub (hm a) |>.const_smul _)
      (((hm_I b).sub (hm_I a) |>.sub ((hm a).const_smul _)).const_smul _) hm_T,
    covariance_smul_left, covariance_smul_left,
    covariance_sub_left (hm b) (hm a) hm_T,
    covariance_sub_left ((hm_I b).sub (hm_I a)) ((hm a).const_smul _) hm_T,
    covariance_sub_left (hm_I b) (hm_I a) hm_T, covariance_smul_left,
    covariance_eval_parabolicTiltLin hB b c d, covariance_eval_parabolicTiltLin hB a c d,
    covariance_integrated_parabolicTiltLin hB b c d,
    covariance_integrated_parabolicTiltLin hB a c d]
  have hac : a ≤ c := hab_lt.le.trans hbc
  have had : a ≤ d := hac.trans hcd_lt.le
  have hbd : b ≤ d := hbc.trans hcd_lt.le
  simp only [hB.toIsPreBrownianReal.covariance_eval, hB.covariance_eval_integratedBrownian,
    hB.covariance_integratedBrownian, NNReal.coe_min,
    min_eq_left (NNReal.coe_le_coe.mpr hbc), min_eq_left (NNReal.coe_le_coe.mpr hbd),
    min_eq_left (NNReal.coe_le_coe.mpr hac), min_eq_left (NNReal.coe_le_coe.mpr had),
    max_eq_right (NNReal.coe_le_coe.mpr hbc), max_eq_right (NNReal.coe_le_coe.mpr hbd),
    max_eq_right (NNReal.coe_le_coe.mpr hac), max_eq_right (NNReal.coe_le_coe.mpr had),
    min_eq_right (NNReal.coe_le_coe.mpr hbc), min_eq_right (NNReal.coe_le_coe.mpr hbd),
    min_eq_right (NNReal.coe_le_coe.mpr hac), min_eq_right (NNReal.coe_le_coe.mpr had)]
  field_simp [hba, hdc]
  ring

/-- The family of normalized parabolic increments and normalized parabolic tilts
`p : Fin N × Bool ↦ if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1`
is a canonical `IsGaussianProcess` under `P`. -/
theorem isGaussianProcess_parabolicStdCoeffs (hB : IsBrownianReal B P) (T : ℝ≥0) (N : ℕ) :
    IsGaussianProcess (fun p : Fin N × Bool ↦
      if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1) P := by
  refine hB.isGaussianProcess_sum_elim_parabolicTilt.of_isGaussianProcess fun p ↦ ?_
  let t₀ := parabolicGridPt T N p.1
  let t₁ := parabolicGridPt T N (p.1 + 1)
  by_cases hp : p.2
  · classical
    refine ⟨{Sum.inl t₀, Sum.inl t₁},
      { toFun x := (x ⟨Sum.inl t₁, by simp⟩ - x ⟨Sum.inl t₀, by simp⟩) /
          Real.sqrt ((T : ℝ) / N)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },
      fun ω ↦ ?_⟩
    simp [hp, parabolicStdInc_def, t₀, t₁]
  · refine ⟨{Sum.inr (.inr (t₀, t₁))},
      { toFun x := Real.sqrt 12 * x ⟨Sum.inr (.inr (t₀, t₁)), by simp⟩ /
          Real.sqrt ((T : ℝ) / N)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },
      fun ω ↦ ?_⟩
    simp [hp, parabolicStdTilt_def, t₀, t₁]

/-- Exact covariance matrix of the normalized parabolic coefficients:
`cov[F p, F q; P] = if p = q then 1 else 0` for all `p, q : Fin N × Bool`. -/
theorem covariance_parabolicStdCoeffs (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (p q : Fin N × Bool) :
    cov[if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1,
      if q.2 then parabolicStdInc B T N q.1 else parabolicStdTilt B T N q.1; P] =
      if p = q then 1 else 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh : 0 < (T : ℝ) / N := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hN)
  have hsqrt : Real.sqrt ((T : ℝ) / N) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hsq : Real.sqrt ((T : ℝ) / N) ^ 2 = (T : ℝ) / N := Real.sq_sqrt hh.le
  rcases p with ⟨i, b1⟩
  rcases q with ⟨j, b2⟩
  have hi_le : parabolicGridPt T N i ≤ parabolicGridPt T N (i + 1) :=
    parabolicGridPt_mono T N (Nat.le_succ i)
  have hj_le : parabolicGridPt T N j ≤ parabolicGridPt T N (j + 1) :=
    parabolicGridPt_mono T N (Nat.le_succ j)
  have hstep_i : (parabolicGridPt T N (i + 1) : ℝ) - (parabolicGridPt T N i : ℝ) =
      (T : ℝ) / N := coe_parabolicGridPt_sub T hN.ne' i
  have hft : ∀ (a b : Fin N),
      cov[parabolicStdTilt B T N a, parabolicStdInc B T N b; P] = 0 := by
    intro a b
    have ha_le : parabolicGridPt T N a ≤ parabolicGridPt T N (a + 1) :=
      parabolicGridPt_mono T N (Nat.le_succ a)
    have hb_le : parabolicGridPt T N b ≤ parabolicGridPt T N (b + 1) :=
      parabolicGridPt_mono T N (Nat.le_succ b)
    simp only [parabolicStdTilt_def, parabolicStdInc_def]
    rw [covariance_fun_div_left, covariance_fun_div_right, covariance_const_mul_left,
      covariance_comm]
    rcases lt_trichotomy (a : ℕ) b with hab | hab | hba
    · rw [hB.covariance_sub_parabolicTilt_of_le_ge ha_le (parabolicGridPt_mono T N hab) hb_le]
      simp
    · obtain rfl : a = b := Fin.ext hab
      rw [hB.covariance_sub_parabolicTilt_self ha_le]
      simp
    · rw [hB.covariance_sub_parabolicTilt_of_le_le hb_le (parabolicGridPt_mono T N hba) ha_le]
      simp
  cases b1 <;> cases b2
  · by_cases hij : (i : ℕ) = j
    · obtain rfl : i = j := Fin.ext hij
      simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
      rw [covariance_fun_div_left, covariance_fun_div_right, covariance_const_mul_left,
        covariance_const_mul_right, hB.covariance_parabolicTilt_self hi_le, hstep_i]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt]
      rw [h12, hsq]
      field_simp [hh.ne']
    · have hne : ((i, false) : Fin N × Bool) ≠ (j, false) := by simp [Fin.ext_iff, hij]
      simp only [Bool.false_eq_true, ↓reduceIte, parabolicStdTilt_def]
      split_ifs with heq
      · exact absurd heq hne
      rw [covariance_fun_div_left, covariance_fun_div_right, covariance_const_mul_left,
        covariance_const_mul_right]
      rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
      · rw [hB.covariance_parabolicTilt_of_le hi_le (parabolicGridPt_mono T N hij_lt) hj_le]
        simp
      · rw [covariance_comm,
          hB.covariance_parabolicTilt_of_le hj_le (parabolicGridPt_mono T N hji_lt) hi_le]
        simp
  · have hne : ((i, false) : Fin N × Bool) ≠ (j, true) := by simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with heq
    · exact absurd heq hne
    exact hft i j
  · have hne : ((i, true) : Fin N × Bool) ≠ (j, false) := by simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with heq
    · exact absurd heq hne
    rw [covariance_comm]
    exact hft j i
  · by_cases hij : (i : ℕ) = j
    · obtain rfl : i = j := Fin.ext hij
      simp only [↓reduceIte, parabolicStdInc_def]
      rw [covariance_fun_div_left, covariance_fun_div_right,
        hB.toIsPreBrownianReal.covariance_sub_left_of_le hi_le le_rfl, hstep_i, div_div,
        ← pow_two, hsq, div_self hh.ne']
    · have hne : ((i, true) : Fin N × Bool) ≠ (j, true) := by simp [Fin.ext_iff, hij]
      simp only [↓reduceIte, parabolicStdInc_def]
      split_ifs with heq
      · exact absurd heq hne
      rw [covariance_fun_div_left, covariance_fun_div_right]
      have hm (u : ℝ≥0) : MemLp (B u) 2 P :=
        (hB.toIsPreBrownianReal.hasLaw_eval u).memLp (memLp_id_gaussianReal 2)
      rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
        hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
        hB.toIsPreBrownianReal.covariance_eval, hB.toIsPreBrownianReal.covariance_eval,
        NNReal.coe_min, NNReal.coe_min, NNReal.coe_min, NNReal.coe_min]
      rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
      · have h1 : parabolicGridPt T N (i + 1) ≤ parabolicGridPt T N j :=
          parabolicGridPt_mono T N hij_lt
        have h2 : parabolicGridPt T N (i + 1) ≤ parabolicGridPt T N (j + 1) := h1.trans hj_le
        have h3 : parabolicGridPt T N i ≤ parabolicGridPt T N j := hi_le.trans h1
        have h4 : parabolicGridPt T N i ≤ parabolicGridPt T N (j + 1) := hi_le.trans h2
        simp only [min_eq_left (NNReal.coe_le_coe.mpr h1), min_eq_left (NNReal.coe_le_coe.mpr h2),
          min_eq_left (NNReal.coe_le_coe.mpr h3), min_eq_left (NNReal.coe_le_coe.mpr h4)]
        ring
      · have h1 : parabolicGridPt T N (j + 1) ≤ parabolicGridPt T N i :=
          parabolicGridPt_mono T N hji_lt
        have h2 : parabolicGridPt T N (j + 1) ≤ parabolicGridPt T N (i + 1) := h1.trans hi_le
        have h3 : parabolicGridPt T N j ≤ parabolicGridPt T N i := hj_le.trans h1
        have h4 : parabolicGridPt T N j ≤ parabolicGridPt T N (i + 1) := hj_le.trans h2
        simp only [min_eq_right (NNReal.coe_le_coe.mpr h1),
          min_eq_right (NNReal.coe_le_coe.mpr h2),
          min_eq_right (NNReal.coe_le_coe.mpr h3), min_eq_right (NNReal.coe_le_coe.mpr h4)]
        ring

/-- Normalized coefficients `(parabolicStdInc B T N i, parabolicStdTilt B T N i)` across all
`i : Fin N` and `b : Bool` form a mutually independent i.i.d. standard Gaussian family. -/
theorem IsBrownianReal.iIndepFun_parabolicStdCoeffs (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    iIndepFun (fun p : Fin N × Bool ↦
      if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1) P ∧
      ∀ p : Fin N × Bool,
        HasLaw (if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1)
          (gaussianReal 0 1) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let F : (Fin N × Bool) → Ω → ℝ := fun p ↦
    if p.2 then parabolicStdInc B T N p.1 else parabolicStdTilt B T N p.1
  have hgp : IsGaussianProcess F P := isGaussianProcess_parabolicStdCoeffs hB T N
  have hF_law : HasGaussianLaw (fun ω p ↦ F p ω) P :=
    (hgp.hasGaussianLaw Finset.univ).map
      { toFun x p := x ⟨p, Finset.mem_univ p⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hind : iIndepFun F P :=
    hF_law.iIndepFun_of_covariance_eq_zero fun p q hpq ↦ by
      simpa only [F, hpq, ↓reduceIte] using covariance_parabolicStdCoeffs hB hT hN p q
  refine ⟨hind, fun p ↦ ?_⟩
  have hp_gauss : HasGaussianLaw (F p) P := hgp.hasGaussianLaw_eval p
  have hmean : P[F p] = 0 := by
    rcases p with ⟨i, false | true⟩
    · change P[parabolicStdTilt B T N i] = 0
      simp only [parabolicStdTilt_def]
      rw [integral_div, integral_const_mul, hB.integral_parabolicTilt]
      ring
    · change P[parabolicStdInc B T N i] = 0
      simp only [parabolicStdInc_def]
      rw [integral_div, integral_sub (hB.toIsPreBrownianReal.integrable_eval _)
        (hB.toIsPreBrownianReal.integrable_eval _),
        hB.toIsPreBrownianReal.integral_eval, hB.toIsPreBrownianReal.integral_eval]
      ring
  have hvar : Var[F p; P] = 1 := by
    rw [← covariance_self hp_gauss.aemeasurable]
    simpa only [F, ↓reduceIte] using covariance_parabolicStdCoeffs hB hT hN p p
  refine ⟨hp_gauss.aemeasurable, ?_⟩
  rw [hp_gauss.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_one]

end GaussianCalculus

end ProbabilityTheory
