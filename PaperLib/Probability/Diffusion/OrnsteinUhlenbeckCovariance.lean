module

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Pathwise Ornstein–Uhlenbeck Process: Wiener Integral, Covariance, Gaussianity, and Markov Law

This module bridges Doob's pathwise Langevin process `ProbabilityTheory.ornsteinUhlenbeckPathwise`
(from `PaperLib.Probability.Diffusion.BakryEmery`) to the Paley–Wiener–Zygmund `L²` integral
`IsPreBrownianReal.wienerIntegralL2` and establishes its Gaussian process law, exact covariance,
strict upper-tail monotonicity, and Markovian conditional-residual independence.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_restriction_eq`: cross-horizon consistency.
* `ProbabilityTheory.IsBrownianReal.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2`,
  `ProbabilityTheory.IsBrownianReal.memLp_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.integral_ornsteinUhlenbeckPathwise`.
* `ProbabilityTheory.IsBrownianReal.covariance_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.covariance_ornsteinUhlenbeckPathwise_std`,
  `ProbabilityTheory.IsBrownianReal.variance_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.strictMono_variance_ornsteinUhlenbeckPathwise`.
* `ProbabilityTheory.IsBrownianReal.isGaussianProcess_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.strictMono_probReal_Ioi_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.strictMonoOn_probReal_Ioi_ornsteinUhlenbeckPathwise`.
* `ProbabilityTheory.IsBrownianReal.indepFun_sub_mean_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.IsBrownianReal.indepFun_sub_mean_ornsteinUhlenbeckPathwise_eval`,
  `ProbabilityTheory.IsBrownianReal.hasLaw_sub_mean_ornsteinUhlenbeckPathwise`.
* `ProbabilityTheory.exists_gluedWiener_ornsteinUhlenbeckCovariance_witness`,
  `ProbabilityTheory.not_integral_gluedWiener_ornsteinUhlenbeckPathwise_drift_eq_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Cross-horizon Wiener consistency and pathwise integral identification -/

section Helpers

private lemma indicator_ae_eq_of_restrict {α E : Type*} [MeasurableSpace α] [Zero E]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f g : α → E}
    (h : f =ᵐ[μ.restrict s] g) : s.indicator f =ᵐ[μ] s.indicator g :=
  ((ae_restrict_iff' hs).mp h).mono fun x hx ↦ by by_cases hxs : x ∈ s <;> simp [hxs, hx]

private lemma tendsto_leftRiemannSum_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) • f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) • f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) :=
      by linarith [hstep k, show 0 ≤ (t : ℝ) / ((n : ℝ) + 1) by positivity]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)),
        ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr
          (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by
    field_simp]
  exact half_lt_self hε

private lemma lp_coeFn_finsetSum_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_smul_toL2_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (t : ℝ≥0) :
    ⇑(∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ u * B u.toNNReal ω := by
  let w (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    have hcont_L2 : Continuous fun u : ℝ ↦ ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal :=
      hψ.smul hB.toIsPreBrownianReal.continuous_toL2_toNNReal
    simpa only [w, pt, smul_smul] using tendsto_leftRiemannSum_normed hcont_L2 t
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n * (ψ (pt n k) * B (pt n k).toNNReal ω) := by
    filter_upwards [lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (fun k ↦ w n * ψ (pt n k))
      (fun k ↦ hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal),
      ae_all_iff.mpr fun k ↦ hB.toIsPreBrownianReal.coeFn_toL2 (pt n k).toNNReal] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, mul_assoc]
  filter_upwards [hB.cont, hφ_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hpath := (tendsto_leftRiemannSum_normed
    (by fun_prop : Continuous fun u : ℝ ↦ ψ u * B u.toNNReal ω) t).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2)
    (by simpa only [Function.comp_def, smul_eq_mul] using hpath)

private lemma integral_timeMeasure_eq_intervalIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  rw [integral_timeMeasure T (fun s : ℝ≥0 ↦ f (s : ℝ))]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le T.coe_nonneg] at hu
  rw [Real.coe_toNNReal u hu.1]

end Helpers

section WienerRepresentation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Cross-horizon consistency of the Paley–Wiener–Zygmund integral**: if `s ≤ T` and
`g : Lp ℝ 2 (timeMeasure T)` agrees a.e. under `timeMeasure T` with `(Ioc 0 s).indicator ⇑f`,
then `hB.wienerIntegralL2 T g = hB.wienerIntegralL2 s f` in `Lp ℝ 2 P`. -/
theorem IsPreBrownianReal.wienerIntegralL2_restriction_eq (hB : IsPreBrownianReal B P)
    {s T : ℝ≥0} (hsT : s ≤ T) (f : Lp ℝ 2 (timeMeasure s)) {g : Lp ℝ 2 (timeMeasure T)}
    (hg : ⇑g =ᵐ[timeMeasure T] (Ioc 0 s).indicator ⇑f) :
    hB.wienerIntegralL2 T g = hB.wienerIntegralL2 s f := by
  let L : Lp ℝ 2 (timeMeasure s) →L[ℝ] Lp ℝ 2 P :=
    (hB.wienerIntegralL2 T).toContinuousLinearMap.comp
      (timeMeasureExtendLp ℝ hsT).toContinuousLinearMap
  have hL_eq : L = (hB.wienerIntegralL2 s).toContinuousLinearMap := by
    refine hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc s L fun a b hab ↦ ?_
    change hB.wienerIntegralL2 T
      (timeMeasureExtendLp ℝ hsT (indicatorConstLp 2 (s := Ioc a b)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ))) = _
    rw [timeMeasureExtendLp_indicatorConstLp_Ioc, hB.wienerIntegralL2_indicatorConstLp_Ioc]
    split_ifs with h
    · rw [one_smul, min_eq_left ((min_le_right b s).trans hsT),
        min_eq_left (h.trans ((min_le_right b s).trans hsT)),
        min_eq_left (h.trans (min_le_right b s))]
    · have hsa : s ≤ a := le_of_not_ge (fun has ↦ h (le_min hab has))
      rw [min_eq_right (hsa.trans hab), min_eq_right hsa, sub_self]
  have hg_eq : g = timeMeasureExtendLp ℝ hsT f := Lp.ext <| by
    filter_upwards [hg, coeFn_timeMeasureExtendLp (𝕜 := ℝ) hsT f] with x hx1 hx2
    exact hx1.trans hx2.symm
  rw [hg_eq]; exact congrArg (· f) hL_eq

/-- **Wiener-integral representation of Doob's pathwise Ornstein–Uhlenbeck process**: for any
Brownian motion `B` under `P`, `γ, μ, σ, x₀ : ℝ`, `t : ℝ≥0`, and
`kLp : Lp ℝ 2 (timeMeasure t)` representing `s ↦ exp (-γ * (t - s))`,
`ornsteinUhlenbeckPathwise γ μ σ x₀ B t` agrees a.s. with
`ornsteinUhlenbeckMean γ μ t x₀ + σ * hB.toIsPreBrownianReal.wienerIntegralL2 t kLp`. -/
theorem IsBrownianReal.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2
    (hB : IsBrownianReal B P) (γ μ σ x₀ : ℝ) (t : ℝ≥0) {kLp : Lp ℝ 2 (timeMeasure t)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s))) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ B t =ᵐ[P]
      fun ω ↦ ornsteinUhlenbeckMean γ μ t x₀ +
        σ * (hB.toIsPreBrownianReal.wienerIntegralL2 t kLp ω) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-γ * ((t : ℝ) - u))
  have hφ : ContDiff ℝ 1 φ := by dsimp only [φ]; fun_prop
  have hderiv : deriv φ = fun u ↦ γ * φ u := by
    ext u
    have hlin : HasDerivAt (fun x : ℝ ↦ -γ * ((t : ℝ) - x)) γ u := by
      simpa using (((hasDerivAt_id u).const_sub (t : ℝ)).const_mul (-γ)).congr_deriv (by ring)
    exact (by simpa only [φ, mul_comm] using hlin.exp : HasDerivAt φ (γ * φ u) u).deriv
  have hibp := hB.toIsPreBrownianReal.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ hkLp
  have hint_smul :
      (∫ u in (0 : ℝ)..(t : ℝ), deriv φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =
        γ • ∫ u in (0 : ℝ)..(t : ℝ), φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal := by
    rw [hderiv, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun u _ ↦ (smul_smul γ (φ u) _).symm
  rw [show φ (t : ℝ) = 1 by simp [φ], one_smul, hint_smul] at hibp
  have hibp_coe : ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 t kLp) =ᵐ[P]
      fun ω ↦ B t ω - γ * ∫ u in (0 : ℝ)..(t : ℝ), φ u * B u.toNNReal ω := by
    let I_L2 := ∫ u in (0 : ℝ)..(t : ℝ), φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal
    filter_upwards [Lp.coeFn_sub (hB.toIsPreBrownianReal.toL2 t) (γ • I_L2),
      Lp.coeFn_smul γ I_L2, hB.toIsPreBrownianReal.coeFn_toL2 t,
      intervalIntegral_smul_toL2_ae_eq hB hφ.continuous t] with ω hω_sub hω_smul hω_B hω_int
    rw [hibp, hω_sub, Pi.sub_apply, hω_smul, Pi.smul_apply, smul_eq_mul, hω_B, hω_int]
  filter_upwards [hibp_coe, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω_w hω_0
  have hint_zero : (∫ u in (0 : ℝ)..(t : ℝ), φ u * (B u.toNNReal ω - B 0 ω)) =
      ∫ u in (0 : ℝ)..(t : ℝ), φ u * B u.toNNReal ω := by
    refine intervalIntegral.integral_congr fun u _ ↦ by rw [hω_0, sub_zero]
  rw [ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckMean_apply, hω_w]
  dsimp only [φ] at hint_zero ⊢; rw [hint_zero, hω_0, sub_zero]; ring

end WienerRepresentation

/-! ### Exact moments, covariance, Gaussian process law, and Markov independence -/

section MomentsCovarianceAndGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma memLp_ouKernel (γ : ℝ) (t T : ℝ≥0) :
    MemLp ((Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s))) 2
      (timeMeasure T) :=
  ((by fun_prop : Continuous fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s))).memLp_timeMeasure
    2 T).indicator measurableSet_Ioc.nullMeasurableSet

private noncomputable def ouKernelLp (γ : ℝ) (t T : ℝ≥0) : Lp ℝ 2 (timeMeasure T) :=
  (memLp_ouKernel γ t T).toLp
    ((Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s)))

private lemma ouKernelLp_coeFn (γ : ℝ) (t T : ℝ≥0) :
    ⇑(ouKernelLp γ t T) =ᵐ[timeMeasure T]
      (Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s)) :=
  (memLp_ouKernel γ t T).coeFn_toLp

private lemma ouKernelLp_coeFn_self (γ : ℝ) (t : ℝ≥0) :
    ⇑(ouKernelLp γ t t) =ᵐ[timeMeasure t]
      fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s)) := by
  filter_upwards [ouKernelLp_coeFn γ t t, ae_mem_Ioc_timeMeasure t] with s hs hmem
  exact hs.trans (Set.indicator_of_mem hmem _)

private lemma ouKernelLp_coeFn_indicator (γ : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ⇑(ouKernelLp γ t T) =ᵐ[timeMeasure T] (Ioc 0 t).indicator ⇑(ouKernelLp γ t t) := by
  have hres : (fun s : ℝ≥0 ↦ Real.exp (-γ * ((t : ℝ) - s))) =ᵐ[(timeMeasure T).restrict
      (Ioc 0 t)] ⇑(ouKernelLp γ t t) := by
    rw [timeMeasure_restrict, min_eq_left htT]; exact (ouKernelLp_coeFn_self γ t).symm
  exact (ouKernelLp_coeFn γ t T).trans (indicator_ae_eq_of_restrict measurableSet_Ioc hres)

private lemma ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ B t =ᵐ[P]
      fun ω ↦ ornsteinUhlenbeckMean γ μ t x₀ +
        σ * (hB.toIsPreBrownianReal.wienerIntegralL2 T (ouKernelLp γ t T) ω) := by
  rw [hB.toIsPreBrownianReal.wienerIntegralL2_restriction_eq htT (ouKernelLp γ t t)
    (ouKernelLp_coeFn_indicator γ htT)]
  exact hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 γ μ σ x₀ t
    (ouKernelLp_coeFn_self γ t)

private lemma inner_ouKernelLp_of_le {γ : ℝ} (hγ : γ ≠ 0) {s t T : ℝ≥0} (hst : s ≤ t)
    (htT : t ≤ T) :
    ⟪ouKernelLp γ s T, ouKernelLp γ t T⟫_ℝ =
      (1 / (2 * γ)) * (Real.exp (-γ * ((t : ℝ) - s)) - Real.exp (-γ * ((t : ℝ) + s))) := by
  have hae : (fun r ↦ ⟪ouKernelLp γ s T r, ouKernelLp γ t T r⟫_ℝ) =ᵐ[timeMeasure T]
      (Ioc 0 s).indicator
        (fun r : ℝ≥0 ↦ Real.exp (-γ * ((s : ℝ) + t)) * Real.exp (2 * γ * (r : ℝ))) := by
    filter_upwards [ouKernelLp_coeFn γ s T, ouKernelLp_coeFn γ t T] with r hrs hrt
    rw [RCLike.inner_apply, conj_trivial, hrs, hrt]
    by_cases hrs_mem : r ∈ Ioc 0 s
    · have hrt_mem : r ∈ Ioc 0 t := ⟨hrs_mem.1, hrs_mem.2.trans hst⟩
      simp only [Set.indicator_of_mem hrs_mem, Set.indicator_of_mem hrt_mem, ← Real.exp_add]
      congr 1; ring
    · simp [hrs_mem]
  rw [L2.inner_def, integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    timeMeasure_restrict, min_eq_left (hst.trans htT),
    integral_timeMeasure_eq_intervalIntegral s
      (fun u : ℝ ↦ Real.exp (-γ * ((s : ℝ) + t)) * Real.exp (2 * γ * u)),
    intervalIntegral.integral_const_mul]
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ ↦ Real.exp (2 * γ * x) / (2 * γ)) (Real.exp (2 * γ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * γ * x) (2 * γ) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * γ)
    simpa [mul_div_cancel_right₀ _ h2γ] using hlin.exp.div_const (2 * γ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]
  have hexp_mul : Real.exp (-γ * ((s : ℝ) + t)) * Real.exp (2 * γ * (s : ℝ)) =
      Real.exp (-γ * ((t : ℝ) - s)) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-γ * ((s : ℝ) + t)) * (Real.exp (2 * γ * (s : ℝ)) / (2 * γ) - 1 / (2 * γ))
      = (1 / (2 * γ)) * (Real.exp (-γ * ((s : ℝ) + t)) * Real.exp (2 * γ * (s : ℝ)) -
          Real.exp (-γ * ((s : ℝ) + t))) := by ring
    _ = (1 / (2 * γ)) * (Real.exp (-γ * ((t : ℝ) - s)) - Real.exp (-γ * ((t : ℝ) + s))) := by
        rw [hexp_mul, add_comm (s : ℝ) t]

/-- Every coordinate `ornsteinUhlenbeckPathwise γ μ σ x₀ B t` belongs to `L²(P)`. -/
theorem IsBrownianReal.memLp_ornsteinUhlenbeckPathwise
    (hB : IsBrownianReal B P) (γ μ σ x₀ : ℝ) (t : ℝ≥0) :
    MemLp (ornsteinUhlenbeckPathwise γ μ σ x₀ B t) 2 P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact ((memLp_const _).add ((Lp.memLp _).const_mul σ)).ae_eq
    (ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ le_rfl).symm

/-- **Exact expectation of Doob's pathwise Ornstein–Uhlenbeck process**:
`P[ornsteinUhlenbeckPathwise γ μ σ x₀ B t] = ornsteinUhlenbeckMean γ μ t x₀`. -/
theorem IsBrownianReal.integral_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) (t : ℝ≥0) :
    P[ornsteinUhlenbeckPathwise γ μ σ x₀ B t] = ornsteinUhlenbeckMean γ μ t x₀ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_congr_ae (ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ le_rfl),
    integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two |>.const_mul σ),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    hB.toIsPreBrownianReal.integral_wienerIntegralL2_eq_zero, mul_zero, add_zero]

/-- **Exact covariance of Doob's pathwise Ornstein–Uhlenbeck process**: for any `γ ≠ 0` and
`s, t : ℝ≥0`, `cov[X s, X t; P] = (σ² / (2γ)) * (exp (-γ |t - s|) - exp (-γ (t + s)))`. -/
theorem IsBrownianReal.covariance_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    {γ : ℝ} (hγ : γ ≠ 0) (μ σ x₀ : ℝ) (s t : ℝ≥0) :
    cov[ornsteinUhlenbeckPathwise γ μ σ x₀ B s,
      ornsteinUhlenbeckPathwise γ μ σ x₀ B t; P] =
      (σ ^ 2 / (2 * γ)) *
        (Real.exp (-γ * |(t : ℝ) - s|) - Real.exp (-γ * ((t : ℝ) + s))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let T : ℝ≥0 := max s t
  have hcov_inner (a b : ℝ≥0) (haT : a ≤ T) (hbT : b ≤ T) :
      cov[ornsteinUhlenbeckPathwise γ μ σ x₀ B a,
        ornsteinUhlenbeckPathwise γ μ σ x₀ B b; P] =
        σ ^ 2 * ⟪ouKernelLp γ a T, ouKernelLp γ b T⟫_ℝ := by
    rw [TauCeti.covariance_congr_ae (ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ haT)
        (ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ hbT),
      covariance_const_add_left ((Lp.memLp _).integrable one_le_two |>.const_mul σ),
      covariance_const_add_right ((Lp.memLp _).integrable one_le_two |>.const_mul σ),
      covariance_const_mul_left, covariance_const_mul_right,
      hB.toIsPreBrownianReal.covariance_wienerIntegralL2]; ring
  rcases le_total s t with hst | hts
  · rw [hcov_inner s t (le_max_left s t) (le_max_right s t),
      inner_ouKernelLp_of_le hγ hst (le_max_right s t),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]; ring
  · rw [covariance_comm, hcov_inner t s (le_max_right s t) (le_max_left s t),
      inner_ouKernelLp_of_le hγ hts (le_max_left s t), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts)), add_comm (t : ℝ) s]; ring

/-- Exact covariance specialization for the standard pathwise Ornstein–Uhlenbeck process at
parameters `(γ, μ, σ, x₀) = (1, 0, 1, 0)`. -/
theorem IsBrownianReal.covariance_ornsteinUhlenbeckPathwise_std (hB : IsBrownianReal B P)
    (s t : ℝ≥0) :
    cov[ornsteinUhlenbeckPathwise 1 0 1 0 B s, ornsteinUhlenbeckPathwise 1 0 1 0 B t; P] =
      (1 / 2 : ℝ) * (Real.exp (-|(t : ℝ) - s|) - Real.exp (-((t : ℝ) + s))) := by
  simpa [neg_one_mul] using hB.covariance_ornsteinUhlenbeckPathwise one_ne_zero 0 1 0 s t

/-- **Exact variance of Doob's pathwise Ornstein–Uhlenbeck process**: for `γ > 0`,
`Var[ornsteinUhlenbeckPathwise γ μ σ x₀ B t; P] = ornsteinUhlenbeckVar γ σ t`. -/
theorem IsBrownianReal.variance_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    {γ : ℝ} (hγ : 0 < γ) (μ σ x₀ : ℝ) (t : ℝ≥0) :
    Var[ornsteinUhlenbeckPathwise γ μ σ x₀ B t; P] = ornsteinUhlenbeckVar γ σ t := by
  rw [← covariance_self (hB.memLp_ornsteinUhlenbeckPathwise γ μ σ x₀ t).aemeasurable,
    hB.covariance_ornsteinUhlenbeckPathwise hγ.ne', coe_ornsteinUhlenbeckVar hγ t.coe_nonneg σ]
  simp only [sub_self, abs_zero, mul_zero, Real.exp_zero]; ring_nf

/-- For `γ > 0` and `σ ≠ 0`, `t ↦ Var[ornsteinUhlenbeckPathwise γ μ σ x₀ B t; P]`
is strictly increasing on `ℝ≥0`. -/
theorem IsBrownianReal.strictMono_variance_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ : ℝ) :
    StrictMono fun t : ℝ≥0 ↦ Var[ornsteinUhlenbeckPathwise γ μ σ x₀ B t; P] := by
  intro s t hst; dsimp only
  rw [hB.variance_ornsteinUhlenbeckPathwise hγ, hB.variance_ornsteinUhlenbeckPathwise hγ,
    coe_ornsteinUhlenbeckVar hγ s.coe_nonneg σ, coe_ornsteinUhlenbeckVar hγ t.coe_nonneg σ]
  have hcoef : 0 < σ ^ 2 / (2 * γ) := div_pos (sq_pos_of_ne_zero hσ) (by positivity)
  have hexp : Real.exp (-2 * γ * t) < Real.exp (-2 * γ * s) :=
    Real.exp_lt_exp.mpr (by nlinarith [NNReal.coe_lt_coe.mpr hst])
  nlinarith

/-- **Gaussian process theorem for Doob's pathwise Ornstein–Uhlenbeck process**:
`ornsteinUhlenbeckPathwise γ μ σ x₀ B` is a Mathlib `IsGaussianProcess` under `P` for all
parameters `γ, μ, σ, x₀ : ℝ`. -/
theorem IsBrownianReal.isGaussianProcess_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) : IsGaussianProcess (ornsteinUhlenbeckPathwise γ μ σ x₀ B) P where
  hasGaussianLaw I := by
    have := (hB.hasLaw_eval 0).isProbabilityMeasure
    let T : ℝ≥0 := I.sup id
    let X_I : Ω → (I → ℝ) :=
      fun ω ↦ I.restrict (ornsteinUhlenbeckPathwise γ μ σ x₀ B · ω)
    have hX_I_aemeas : AEMeasurable X_I P := AEMeasurable.of_eval fun i ↦
      (hB.memLp_ornsteinUhlenbeckPathwise γ μ σ x₀ i.val).aestronglyMeasurable.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let m : ℝ := ∑ i : I, c i * ornsteinUhlenbeckMean γ μ i.val x₀
    let g : Lp ℝ 2 (timeMeasure T) := ∑ i : I, (c i * σ) • ouKernelLp γ i.val T
    have hae_coord : ∀ᵐ ω ∂P, ∀ i : I, ornsteinUhlenbeckPathwise γ μ σ x₀ B i.val ω =
        ornsteinUhlenbeckMean γ μ i.val x₀ +
          σ * (hB.toIsPreBrownianReal.wienerIntegralL2 T (ouKernelLp γ i.val T) ω) :=
      ae_all_iff.mpr fun i ↦
        ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ (Finset.le_sup (f := id) i.property)
    have hae_g : ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 T g) =ᵐ[P] fun ω ↦ ∑ i : I,
        (c i * σ) * (hB.toIsPreBrownianReal.wienerIntegralL2 T (ouKernelLp γ i.val T) ω) := by
      rw [show hB.toIsPreBrownianReal.wienerIntegralL2 T g = ∑ i : I,
        (c i * σ) • hB.toIsPreBrownianReal.wienerIntegralL2 T (ouKernelLp γ i.val T) by
        simp [g, map_sum, map_smul]]
      exact lp_coeFn_finsetSum_smul Finset.univ (fun i ↦ c i * σ)
        (fun i ↦ hB.toIsPreBrownianReal.wienerIntegralL2 T (ouKernelLp γ i.val T))
    have hae_L : L ∘ X_I =ᵐ[P]
        fun ω ↦ m + hB.toIsPreBrownianReal.wienerIntegralL2 T g ω := by
      filter_upwards [hae_coord, hae_g] with ω hω_c hω_g
      simp only [Function.comp_apply, X_I, Finset.restrict_def, hL_eq, hω_c, hω_g, m,
        mul_add, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine ⟨m, ‖g‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas,
      Measure.map_congr hae_L]
    simpa only [zero_add] using
      (gaussianReal_const_add (hB.toIsPreBrownianReal.hasLaw_wienerIntegralL2 T g) m).map_eq

/-- **Marginal Gaussian law of Doob's pathwise Ornstein–Uhlenbeck process**: for `γ > 0` and
`t : ℝ≥0`, `ornsteinUhlenbeckPathwise γ μ σ x₀ B t` has distribution
`gaussianReal (ornsteinUhlenbeckMean γ μ t x₀) (ornsteinUhlenbeckVar γ σ t)` under `P`. -/
theorem IsBrownianReal.hasLaw_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    {γ : ℝ} (hγ : 0 < γ) (μ σ x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (ornsteinUhlenbeckPathwise γ μ σ x₀ B t)
      (gaussianReal (ornsteinUhlenbeckMean γ μ t x₀) (ornsteinUhlenbeckVar γ σ t)) P := by
  have hG := (hB.isGaussianProcess_ornsteinUhlenbeckPathwise γ μ σ x₀).hasGaussianLaw_eval t
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hB.integral_ornsteinUhlenbeckPathwise,
    hB.variance_ornsteinUhlenbeckPathwise hγ, Real.toNNReal_coe]

/-- **Strict upper-tail monotonicity**: for `γ > 0`, `σ ≠ 0`, and `b > 0`, the tail
`t ↦ P.real {ω | b < ornsteinUhlenbeckPathwise γ 0 σ 0 B t ω}` is strictly increasing on
`ℝ≥0`. -/
theorem IsBrownianReal.strictMono_probReal_Ioi_ornsteinUhlenbeckPathwise
    (hB : IsBrownianReal B P) {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : σ ≠ 0) {b : ℝ}
    (hb : 0 < b) :
    StrictMono fun t : ℝ≥0 ↦
      P.real {ω | b < ornsteinUhlenbeckPathwise γ 0 σ 0 B t ω} := by
  intro s t hst; dsimp only
  have htail (r : ℝ≥0) : P.real {ω | b < ornsteinUhlenbeckPathwise γ 0 σ 0 B r ω} =
      (gaussianReal 0 (ornsteinUhlenbeckVar γ σ r)).real (Ioi b) := by
    have hlaw := hB.hasLaw_ornsteinUhlenbeckPathwise hγ 0 σ 0 r
    rw [show ornsteinUhlenbeckMean γ 0 r 0 = 0 by simp [ornsteinUhlenbeckMean_apply]] at hlaw
    rw [hlaw.measureReal_eq (p := fun y : ℝ ↦ b < y) measurableSet_Ioi]; rfl
  have hvar_pos (r : ℝ≥0) (hr : 0 < r) : 0 < (ornsteinUhlenbeckVar γ σ r : ℝ) := by
    rw [coe_ornsteinUhlenbeckVar hγ r.coe_nonneg σ]
    have hcoef : 0 < σ ^ 2 / (2 * γ) := div_pos (sq_pos_of_ne_zero hσ) (by positivity)
    have hexp : Real.exp (-2 * γ * r) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [NNReal.coe_pos.mpr hr])
    nlinarith
  have hvt : ornsteinUhlenbeckVar γ σ t ≠ 0 := NNReal.coe_ne_zero.mp (hvar_pos t hst.bot_lt).ne'
  rw [htail s, htail t, measureReal_Ioi_gaussianReal_eq_cdf 0 hvt b]
  rcases eq_or_ne s 0 with rfl | hs_ne
  · rw [NNReal.coe_zero, ornsteinUhlenbeckVar_zero, gaussianReal_zero_var, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (notMem_Ioi.mpr hb.le),
      ENNReal.toReal_zero]
    exact cdf_gaussianReal_pos 0 one_ne_zero _
  · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs_ne
    have hvs : ornsteinUhlenbeckVar γ σ s ≠ 0 := NNReal.coe_ne_zero.mp (hvar_pos s hs_pos).ne'
    have hvar_lt : (ornsteinUhlenbeckVar γ σ s : ℝ) < ornsteinUhlenbeckVar γ σ t := by
      rw [← hB.variance_ornsteinUhlenbeckPathwise hγ 0 σ 0 s,
        ← hB.variance_ornsteinUhlenbeckPathwise hγ 0 σ 0 t]
      exact hB.strictMono_variance_ornsteinUhlenbeckPathwise hγ 0 hσ 0 hst
    have harg_lt : (0 - b) / √(ornsteinUhlenbeckVar γ σ s : ℝ) <
        (0 - b) / √(ornsteinUhlenbeckVar γ σ t : ℝ) := by
      rw [zero_sub, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hb (Real.sqrt_pos.mpr (hvar_pos s hs_pos))
        (Real.sqrt_lt_sqrt (NNReal.coe_nonneg _) hvar_lt)
    rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hvs b]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero harg_lt

/-- Real-time (`Ici (0 : ℝ)`) version of strict upper-tail monotonicity for
`ornsteinUhlenbeckPathwise γ 0 σ 0 B`:
`t ↦ P.real {ω | b < ornsteinUhlenbeckPathwise γ 0 σ 0 B t.toNNReal ω}` is strictly increasing
on `[0, ∞)` when `γ > 0`, `σ ≠ 0`, and `b > 0`. -/
theorem IsBrownianReal.strictMonoOn_probReal_Ioi_ornsteinUhlenbeckPathwise
    (hB : IsBrownianReal B P) {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : σ ≠ 0) {b : ℝ}
    (hb : 0 < b) :
    StrictMonoOn
      (fun t : ℝ ↦ P.real {ω | b < ornsteinUhlenbeckPathwise γ 0 σ 0 B t.toNNReal ω})
      (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  refine hB.strictMono_probReal_Ioi_ornsteinUhlenbeckPathwise hγ hσ hb ?_
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]; exact hst

end MomentsCovarianceAndGaussian

/-! ### Markovian conditional-residual independence and canonical Wiener witness -/

section MarkovAndWitness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma isGaussianProcess_sub_det {T : Type*} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (m : T → ℝ) :
    IsGaussianProcess (fun t ω ↦ X t ω - m t) P where
  hasGaussianLaw I := by
    let c : I → ℝ := fun i ↦ m i.val
    have hmeas : AEMeasurable (fun ω ↦ I.restrict (fun t ↦ X t ω - m t)) P :=
      AEMeasurable.of_eval fun i ↦ (hX.aemeasurable i.val).sub aemeasurable_const
    refine ⟨hmeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    have hG : HasGaussianLaw (fun ω ↦ L (I.restrict (X · ω))) P := (hX.hasGaussianLaw I).map L
    have hsub := gaussianReal_sub_const ⟨hG.aemeasurable, hG.map_eq_gaussianReal⟩ (L c)
    have hcomp : L ∘ (fun ω ↦ I.restrict (fun t ↦ X t ω - m t)) =
        fun ω ↦ L (I.restrict (X · ω)) - L c :=
      funext fun ω ↦ map_sub L (I.restrict (X · ω)) c
    refine ⟨P[fun ω ↦ L (I.restrict (X · ω))] - L c,
      Var[fun ω ↦ L (I.restrict (X · ω)); P].toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmeas, hcomp]
    exact hsub.map_eq

omit [MeasurableSpace Ω] in
private lemma pathwise_sub_mean_eq_centered (γ μ σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (s t : ℝ≥0) (ω : Ω) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω - ornsteinUhlenbeckMean γ μ ((t : ℝ) - s)
        (ornsteinUhlenbeckPathwise γ μ σ x₀ W s ω) =
      (ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω - ornsteinUhlenbeckMean γ μ t x₀) -
        Real.exp (-γ * ((t : ℝ) - s)) * (ornsteinUhlenbeckPathwise γ μ σ x₀ W s ω -
          ornsteinUhlenbeckMean γ μ s x₀) := by
  simp only [ornsteinUhlenbeckMean_apply]
  have hexp : Real.exp (-γ * (t : ℝ)) =
      Real.exp (-γ * ((t : ℝ) - s)) * Real.exp (-γ * (s : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma residual_ae_eq_wienerIntegralL2 (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B t ω -
      ornsteinUhlenbeckMean γ μ ((t : ℝ) - s)
        (ornsteinUhlenbeckPathwise γ μ σ x₀ B s ω)) =ᵐ[P]
      ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 t
        (σ • (ouKernelLp γ t t - Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t))) := by
  let W_t := hB.toIsPreBrownianReal.wienerIntegralL2 t (ouKernelLp γ t t)
  let W_s := hB.toIsPreBrownianReal.wienerIntegralL2 t (ouKernelLp γ s t)
  have hlin : hB.toIsPreBrownianReal.wienerIntegralL2 t
      (σ • (ouKernelLp γ t t - Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t)) =
      σ • (W_t - Real.exp (-γ * ((t : ℝ) - s)) • W_s) := by rw [map_smul, map_sub, map_smul]
  filter_upwards [ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ le_rfl,
    ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ hst,
    Lp.coeFn_smul σ (W_t - Real.exp (-γ * ((t : ℝ) - s)) • W_s),
    Lp.coeFn_sub W_t (Real.exp (-γ * ((t : ℝ) - s)) • W_s),
    Lp.coeFn_smul (Real.exp (-γ * ((t : ℝ) - s))) W_s] with ω hωt hωs h0 h1 h2
  rw [pathwise_sub_mean_eq_centered, hωt, hωs, hlin, h0, Pi.smul_apply, smul_eq_mul, h1,
    Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]; ring

private lemma inner_ouKernelLp_residual_eq_zero (γ : ℝ) {u s t : ℝ≥0} (hus : u ≤ s)
    (hst : s ≤ t) :
    ⟪ouKernelLp γ t t - Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t,
      ouKernelLp γ u t⟫_ℝ = 0 := by
  let k_res := ouKernelLp γ t t - Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t
  have hae : (fun r ↦ ⟪k_res r, ouKernelLp γ u t r⟫_ℝ) =ᵐ[timeMeasure t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [
      Lp.coeFn_sub (ouKernelLp γ t t) (Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t),
      Lp.coeFn_smul (Real.exp (-γ * ((t : ℝ) - s))) (ouKernelLp γ s t),
      ouKernelLp_coeFn γ t t, ouKernelLp_coeFn γ s t, ouKernelLp_coeFn γ u t] with
      r hsub hsmul hr_t hr_s hr_u
    rw [RCLike.inner_apply, conj_trivial, show k_res r = _ from hsub, Pi.sub_apply, hsmul,
      Pi.smul_apply, smul_eq_mul, hr_t, hr_s, hr_u]
    by_cases hru : r ∈ Ioc 0 u
    · have hrs : r ∈ Ioc 0 s := ⟨hru.1, hru.2.trans hus⟩
      have hrt : r ∈ Ioc 0 t := ⟨hru.1, hru.2.trans (hus.trans hst)⟩
      simp only [Set.indicator_of_mem hrs, Set.indicator_of_mem hrt, Set.indicator_of_mem hru]
      have hexp : Real.exp (-γ * ((t : ℝ) - s)) * Real.exp (-γ * ((s : ℝ) - r)) =
          Real.exp (-γ * ((t : ℝ) - r)) := by rw [← Real.exp_add]; congr 1; ring
      rw [hexp, sub_self, mul_zero]
    · simp [hru]
  rw [L2.inner_def, integral_congr_ae hae, integral_zero]

/-- **Markovian conditional-residual independence for Doob's pathwise Ornstein–Uhlenbeck**:
for any Brownian motion `B`, parameters `γ, μ, σ, x₀ : ℝ`, and `s ≤ t`, the conditional
residual `X t - ornsteinUhlenbeckMean γ μ (t - s) (X s)` is stochastically independent of the
entire past trajectory `(X u)_{u ≤ s}` under `P`. -/
theorem IsBrownianReal.indepFun_sub_mean_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun
      (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B t ω - ornsteinUhlenbeckMean γ μ
        ((t : ℝ) - s) (ornsteinUhlenbeckPathwise γ μ σ x₀ B s ω))
      (fun ω (u : Set.Iic s) ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B u.val ω) P := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := ornsteinUhlenbeckPathwise γ μ σ x₀ B
  let X₀ : ℝ≥0 → Ω → ℝ := fun r ω ↦ X r ω - ornsteinUhlenbeckMean γ μ r x₀
  let R : Ω → ℝ := fun ω ↦ X₀ t ω - Real.exp (-γ * ((t : ℝ) - s)) * X₀ s ω
  have hGX₀ : IsGaussianProcess X₀ P :=
    isGaussianProcess_sub_det (hB.isGaussianProcess_ornsteinUhlenbeckPathwise γ μ σ x₀)
      (fun r ↦ ornsteinUhlenbeckMean γ μ r x₀)
  have hG_joint : IsGaussianProcess
      (Sum.elim (fun (_ : Unit) ω ↦ R ω) (fun (u : Set.Iic s) ω ↦ X₀ u.val ω)) P := by
    refine hGX₀.of_isGaussianProcess ?_
    rintro (_ | ⟨u, _⟩)
    · refine ⟨{s, t},
        { toFun x := x ⟨t, by simp⟩ - Real.exp (-γ * ((t : ℝ) - s)) * x ⟨s, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun ω ↦ by simp [R, Finset.restrict_def]⟩
    · refine ⟨{u}, { toFun x := x ⟨u, by simp⟩, map_add' := by simp, map_smul' := by simp },
        fun ω ↦ by simp [Finset.restrict_def]⟩
  have hX₀_ae (r : ℝ≥0) (hrt : r ≤ t) :
      X₀ r =ᵐ[P] ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 t (σ • ouKernelLp γ r t)) := by
    filter_upwards [ornsteinUhlenbeckPathwise_ae_eq_ouKernelLp hB γ μ σ x₀ hrt,
      Lp.coeFn_smul σ (hB.toIsPreBrownianReal.wienerIntegralL2 t (ouKernelLp γ r t))] with
      ω hω hsmul
    dsimp only [X₀, X]
    rw [hω, add_sub_cancel_left, map_smul, hsmul, Pi.smul_apply, smul_eq_mul]
  have hR_ae : R =ᵐ[P] ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 t
      (σ • (ouKernelLp γ t t - Real.exp (-γ * ((t : ℝ) - s)) • ouKernelLp γ s t))) := by
    filter_upwards [residual_ae_eq_wienerIntegralL2 hB γ μ σ x₀ hst] with ω hω
    exact (pathwise_sub_mean_eq_centered γ μ σ x₀ B s t ω).symm.trans hω
  have hind₀ :
      IndepFun (fun ω (_ : Unit) ↦ R ω) (fun ω (u : Set.Iic s) ↦ X₀ u.val ω) P := by
    refine hG_joint.indepFun_of_covariance_eq_zero (fun _ ↦ hGX₀.aemeasurable _ |>.sub
      ((hGX₀.aemeasurable _).const_mul _)) (fun u ↦ hGX₀.aemeasurable u.val) ?_
    rintro _ ⟨u, hu : u ≤ s⟩
    rw [TauCeti.covariance_congr_ae hR_ae (hX₀_ae u (hu.trans hst)),
      hB.toIsPreBrownianReal.covariance_wienerIntegralL2, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, inner_ouKernelLp_residual_eq_zero γ hu hst, mul_zero,
      mul_zero]
  have hind₁ := hind₀.comp (measurable_pi_apply ()) (Measurable.of_eval fun u : Set.Iic s ↦
    (measurable_pi_apply u).add_const (ornsteinUhlenbeckMean γ μ u.val x₀))
  have heq1 : (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B t ω -
      ornsteinUhlenbeckMean γ μ ((t : ℝ) - s)
        (ornsteinUhlenbeckPathwise γ μ σ x₀ B s ω)) =
      (fun g : Unit → ℝ ↦ g ()) ∘ (fun ω (_ : Unit) ↦ R ω) :=
    funext fun ω ↦ pathwise_sub_mean_eq_centered γ μ σ x₀ B s t ω
  have heq2 : (fun ω (u : Set.Iic s) ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B u.val ω) =
      (fun g (u : Set.Iic s) ↦ g u + ornsteinUhlenbeckMean γ μ u.val x₀) ∘
        (fun ω (u : Set.Iic s) ↦ X₀ u.val ω) := by
    ext ω u; simp [X₀, X]
  rw [heq1, heq2]; exact hind₁

/-- Pointwise evaluation corollary of Markovian conditional-residual independence: for `s ≤ t`,
`X t - ornsteinUhlenbeckMean γ μ (t - s) (X s)` is independent of `X s` under `P`. -/
theorem IsBrownianReal.indepFun_sub_mean_ornsteinUhlenbeckPathwise_eval (hB : IsBrownianReal B P)
    (γ μ σ x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun
      (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B t ω - ornsteinUhlenbeckMean γ μ
        ((t : ℝ) - s) (ornsteinUhlenbeckPathwise γ μ σ x₀ B s ω))
      (ornsteinUhlenbeckPathwise γ μ σ x₀ B s) P := by
  have hcomp := (hB.indepFun_sub_mean_ornsteinUhlenbeckPathwise γ μ σ x₀ hst).comp
    (measurable_id' : Measurable (id : ℝ → ℝ))
    (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))
  simpa only [Function.comp_def, id_eq] using hcomp

/-- **Gaussian law of the Markov conditional residual**: for `γ > 0` and `s ≤ t`,
`X t - ornsteinUhlenbeckMean γ μ (t - s) (X s)` has distribution
`gaussianReal 0 (ornsteinUhlenbeckVar γ σ (t - s))` under `P`. -/
theorem IsBrownianReal.hasLaw_sub_mean_ornsteinUhlenbeckPathwise (hB : IsBrownianReal B P)
    {γ : ℝ} (hγ : 0 < γ) (μ σ x₀ : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw
      (fun ω ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ B t ω - ornsteinUhlenbeckMean γ μ
        ((t : ℝ) - s) (ornsteinUhlenbeckPathwise γ μ σ x₀ B s ω))
      (gaussianReal 0 (ornsteinUhlenbeckVar γ σ ((t : ℝ) - s))) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let c : ℝ := Real.exp (-γ * ((t : ℝ) - s))
  let k_res : Lp ℝ 2 (timeMeasure t) := ouKernelLp γ t t - c • ouKernelLp γ s t
  have hvar :
      (‖σ • k_res‖₊ ^ 2 : ℝ≥0) = ornsteinUhlenbeckVar γ σ ((t : ℝ) - s) := by
    apply NNReal.coe_injective
    have hdiag (r : ℝ≥0) (hrt : r ≤ t) : ⟪ouKernelLp γ r t, ouKernelLp γ r t⟫_ℝ =
        (1 / (2 * γ)) * (1 - Real.exp (-2 * γ * (r : ℝ))) := by
      rw [inner_ouKernelLp_of_le hγ.ne' (le_rfl : r ≤ r) hrt, sub_self, mul_zero,
        Real.exp_zero, show -γ * ((r : ℝ) + r) = -2 * γ * (r : ℝ) by ring]
    have hkr_sq : ‖k_res‖ ^ 2 =
        (1 / (2 * γ)) * (1 - Real.exp (-2 * γ * ((t : ℝ) - s))) := by
      rw [← real_inner_self_eq_norm_sq]
      have he1 : c ^ 2 = Real.exp (-2 * γ * ((t : ℝ) - s)) := by
        dsimp only [c]; rw [pow_two, ← Real.exp_add]; congr 1; ring
      have he2 : c * Real.exp (-γ * ((t : ℝ) + s)) = Real.exp (-2 * γ * (t : ℝ)) := by
        dsimp only [c]; rw [← Real.exp_add]; congr 1; ring
      have he3 : c ^ 2 * Real.exp (-2 * γ * (s : ℝ)) = Real.exp (-2 * γ * (t : ℝ)) := by
        dsimp only [c]; rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simp only [k_res, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      rw [real_inner_comm (ouKernelLp γ s t) (ouKernelLp γ t t), hdiag t le_rfl,
        inner_ouKernelLp_of_le hγ.ne' hst le_rfl, hdiag s hst,
        show Real.exp (-γ * ((t : ℝ) - s)) = c from rfl]
      linear_combination (1 / (2 * γ)) * (-he1 + 2 * he2 - he3)
    rw [NNReal.coe_pow, coe_nnNorm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hkr_sq,
      coe_ornsteinUhlenbeckVar hγ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)) σ]
    ring
  rw [← hvar]
  exact (hB.toIsPreBrownianReal.hasLaw_wienerIntegralL2 t (σ • k_res)).congr
    (residual_ae_eq_wienerIntegralL2 hB γ μ σ x₀ hst)

/-- **Domain-authentic `[Nontrivial]` Wiener-space witness for the pathwise Ornstein–Uhlenbeck
process**: there exist a nontrivial probability space `(Ω, P)`, a standard Brownian motion `B`,
and the standard `(1, 0, 1, 0)` pathwise Ornstein–Uhlenbeck process `X` realizing centered
Gaussianity, exact covariance `(1 / 2) * (exp (-|t - s|) - exp (-(t + s)))`, marginal law
`gaussianReal 0 (ornsteinUhlenbeckVar 1 1 t)`, strictly increasing variance and upper-tail
probabilities for `b > 0`, and Markov conditional-residual independence. -/
theorem exists_gluedWiener_ornsteinUhlenbeckCovariance_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧ IsBrownianReal B P ∧
      X = ornsteinUhlenbeckPathwise 1 0 1 0 B ∧ IsGaussianProcess X P ∧
      (∀ t : ℝ≥0, P[X t] = 0) ∧
      (∀ s t : ℝ≥0, cov[X s, X t; P] =
        (1 / 2 : ℝ) * (Real.exp (-|(t : ℝ) - s|) - Real.exp (-((t : ℝ) + s)))) ∧
      (∀ t : ℝ≥0, HasLaw (X t) (gaussianReal 0 (ornsteinUhlenbeckVar 1 1 t)) P) ∧
      StrictMono (fun t : ℝ≥0 ↦ Var[X t; P]) ∧
      (∀ ⦃b : ℝ⦄, 0 < b → StrictMono fun t : ℝ≥0 ↦ P.real {ω | b < X t ω}) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        IndepFun (fun ω ↦ X t ω - ornsteinUhlenbeckMean 1 0 ((t : ℝ) - s) (X s ω))
          (fun ω (u : Set.Iic s) ↦ X u.val ω) P) :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, gluedWienerProcess,
    ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess, inferInstance, inferInstance,
    isBrownianReal_gluedWienerProcess, rfl,
    isBrownianReal_gluedWienerProcess.isGaussianProcess_ornsteinUhlenbeckPathwise 1 0 1 0,
    fun t ↦ by simpa [ornsteinUhlenbeckMean_apply] using
      isBrownianReal_gluedWienerProcess.integral_ornsteinUhlenbeckPathwise 1 0 1 0 t,
    isBrownianReal_gluedWienerProcess.covariance_ornsteinUhlenbeckPathwise_std,
    fun t ↦ by simpa [ornsteinUhlenbeckMean_apply] using
      isBrownianReal_gluedWienerProcess.hasLaw_ornsteinUhlenbeckPathwise one_pos 0 1 0 t,
    isBrownianReal_gluedWienerProcess.strictMono_variance_ornsteinUhlenbeckPathwise
      one_pos 0 one_ne_zero 0,
    fun _ hb ↦ isBrownianReal_gluedWienerProcess.strictMono_probReal_Ioi_ornsteinUhlenbeckPathwise
      one_pos one_ne_zero hb,
    fun _ _ hst ↦ isBrownianReal_gluedWienerProcess.indepFun_sub_mean_ornsteinUhlenbeckPathwise
      1 0 1 0 hst⟩

/-- **Negative zero-mean witness**: on `stdWienerInfinitePi` driven by `gluedWienerProcess`,
shifting the long-run drift to `μ = 1` violates the zero-mean property at `t = 1`. -/
theorem not_integral_gluedWiener_ornsteinUhlenbeckPathwise_drift_eq_zero :
    stdWienerInfinitePi[ornsteinUhlenbeckPathwise 1 1 1 0 gluedWienerProcess 1] ≠ 0 := by
  rw [isBrownianReal_gluedWienerProcess.integral_ornsteinUhlenbeckPathwise 1 1 1 0 1,
    ornsteinUhlenbeckMean_apply]
  simp only [NNReal.coe_one, zero_sub, mul_neg, mul_one, ← sub_eq_add_neg, sub_ne_zero]
  exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

end MarkovAndWitness

end ProbabilityTheory
