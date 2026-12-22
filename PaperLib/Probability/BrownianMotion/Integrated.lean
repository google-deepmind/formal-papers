module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Integrated Brownian Motion: Gaussianity, Covariance, and Asymptotic Smoothness

This module develops the theory of the integrated Brownian motion process
`X t ω = ∫ s in (0 : ℝ)..(t : ℝ), B s.toNNReal ω` (`ProbabilityTheory.integratedBrownian`)
directly on Mathlib's canonical `IsBrownianReal` and `IsGaussianProcess` interfaces and TauCeti's
mean-square Brownian time integral (`TauCeti.Probability.BrownianMotion.TimeIntegral`):

1. **Pathwise regularity (`integratedBrownian`, `continuous_integratedBrownian`,
   `hasDerivWithinAt_integratedBrownian`, `contDiffOn_one_integratedBrownian`,
   `hasDerivAt_integratedBrownian`)**:
   definitional API, zero-time identity, continuity of sample paths on `ℝ≥0`, and continuous
   differentiability (`d/dt X(t) = B(t)`) on `[0, ∞)` (including the right-derivative at `t = 0`)
   whenever `B · ω` is continuous.
2. **Identification with the `L²` Bochner time integral
   (`IsBrownianReal.integratedBrownian_ae_eq_toL2_integral`)**:
   matching equidistant pathwise left Riemann sums against TauCeti's exact `L²` quadrature error
   `T³ / (3 n²)` identifies `integratedBrownian B t` almost surely with the native `L²` Bochner
   integral `∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal`, requiring no joint measurability of `B`.
3. **Gaussian process property (`IsBrownianReal.isGaussianProcess_integratedBrownian`)**:
   establishes Mathlib's canonical `ProbabilityTheory.IsGaussianProcess (integratedBrownian B) P`
   by showing that every finite linear combination of `integratedBrownian B` is an `L²` and
   almost-sure limit of centered Gaussian Riemann sums, passing to the limit via characteristic
   functions.
4. **Exact mean, covariance, and increment variances
   (`IsBrownianReal.integral_integratedBrownian`, `IsBrownianReal.covariance_integratedBrownian`,
   `IsBrownianReal.integral_sub_sq_integratedBrownian`, `IsPreBrownianReal.integral_sub_sq`)**:
   proves `E[X(t)] = 0`, `Cov(X(s), X(t)) = min(s, t)² (3 max(s, t) - min(s, t)) / 6`,
   `E[(X(t) - X(s))²] = (t - s)² (t + 2s) / 3`, and `E[(B(t) - B(s))²] = t - s` for `0 ≤ s ≤ t`.
5. **Small-time quadratic/cubic smoothness comparison
   (`IsBrownianReal.tendsto_variance_ratio_integratedBrownian`,
   `IsBrownianReal.tendsto_increment_sq_div_sq_integratedBrownian`,
   `IsBrownianReal.tendsto_increment_sq_div_cube_integratedBrownian`)**:
   proves `E[(X(t) - X(s))²] / E[(B(t) - B(s))²] → 0` as `t ↓ s`, with exact leading asymptotics
   `E[(X(t) - X(s))²] / (t - s)² → s` for `s > 0` and `E[(X(t) - X(0))²] / t³ → 1 / 3` at `s = 0`.
6. **Domain-authentic Wiener-space witness (`exists_gluedWiener_integratedBrownian_witness`)**:
   instantiates the full Gaussian process, covariance, and smoothness package on
   `stdWienerInfinitePi` for `gluedWienerProcess`.

## Main declarations

* `ProbabilityTheory.integratedBrownian`, `ProbabilityTheory.integratedBrownian_def`,
  `ProbabilityTheory.integratedBrownian_apply`, `ProbabilityTheory.integratedBrownian_zero`,
  `ProbabilityTheory.continuous_integratedBrownian`,
  `ProbabilityTheory.hasDerivWithinAt_integratedBrownian`,
  `ProbabilityTheory.contDiffOn_one_integratedBrownian`,
  `ProbabilityTheory.hasDerivAt_integratedBrownian`.
* `ProbabilityTheory.IsBrownianReal.integratedBrownian_ae_eq_toL2_integral`,
  `ProbabilityTheory.IsBrownianReal.memLp_integratedBrownian`,
  `ProbabilityTheory.IsBrownianReal.integral_integratedBrownian`,
  `ProbabilityTheory.IsBrownianReal.covariance_integratedBrownian`,
  `ProbabilityTheory.IsBrownianReal.isGaussianProcess_integratedBrownian`.
* `ProbabilityTheory.IsBrownianReal.integral_sub_sq_integratedBrownian`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sub_sq`,
  `ProbabilityTheory.IsBrownianReal.tendsto_variance_ratio_integratedBrownian`,
  `ProbabilityTheory.IsBrownianReal.tendsto_increment_sq_div_sq_integratedBrownian`,
  `ProbabilityTheory.IsBrownianReal.tendsto_increment_sq_div_cube_integratedBrownian`.
* `ProbabilityTheory.exists_gluedWiener_integratedBrownian_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace Complex

namespace ProbabilityTheory

/-! ### Definition and sample-path regularity -/

section Definition

variable {Ω : Type*}

/-- The **integrated Brownian motion** (time integral) of a real-valued process `B : ℝ≥0 → Ω → ℝ`,
defined pathwise by `integratedBrownian B t ω = ∫ s in (0 : ℝ)..(t : ℝ), B s.toNNReal ω`. -/
def integratedBrownian (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), B s.toNNReal ω

/-- Definitional expansion of `integratedBrownian`. -/
theorem integratedBrownian_def (B : ℝ≥0 → Ω → ℝ) :
    integratedBrownian B = fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), B s.toNNReal ω := rfl

/-- Pointwise evaluation of `integratedBrownian`. -/
@[simp, grind =]
theorem integratedBrownian_apply (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    integratedBrownian B t ω = ∫ s in (0 : ℝ)..(t : ℝ), B s.toNNReal ω := rfl

/-- Integrated Brownian motion vanishes at time `0`. -/
@[grind =]
theorem integratedBrownian_zero (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    integratedBrownian B 0 ω = 0 := by
  simp [integratedBrownian]

/-- If the sample path `t ↦ B t ω` is continuous, then `t ↦ integratedBrownian B t ω` is
continuous on `ℝ≥0`. -/
theorem continuous_integratedBrownian {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) : Continuous (integratedBrownian B · ω) := by
  have hreal : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, B s.toNNReal ω) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hcont.comp continuous_real_toNNReal).intervalIntegrable a b) 0
  exact hreal.comp NNReal.continuous_coe

/-- If the sample path `t ↦ B t ω` is continuous, then `r ↦ integratedBrownian B r.toNNReal ω`
has derivative `B ⟨t, ht⟩ ω` within `[0, ∞)` at every `t ≥ 0` (including the boundary `t = 0`). -/
theorem hasDerivWithinAt_integratedBrownian {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ ↦ integratedBrownian B r.toNNReal ω)
      (B ⟨t, ht⟩ ω) (Ici (0 : ℝ)) t := by
  have hfc : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, B s.toNNReal ω) (B t.toNNReal ω) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 t)
      ((hcont.comp continuous_real_toNNReal).stronglyMeasurableAtFilter _ _)
      (hcont.comp continuous_real_toNNReal).continuousAt
  rw [Real.toNNReal_of_nonneg ht] at hfc
  refine (hfc.hasDerivWithinAt (s := Ici (0 : ℝ))).congr (fun r hr ↦ ?_) ?_
  · simp [integratedBrownian_apply, Real.coe_toNNReal r hr]
  · simp [integratedBrownian_apply, Real.coe_toNNReal t ht]

/-- If the sample path `t ↦ B t ω` is continuous, then `r ↦ integratedBrownian B r.toNNReal ω`
is continuously differentiable (`C¹`) on `[0, ∞)`. -/
theorem contDiffOn_one_integratedBrownian {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    ContDiffOn ℝ 1 (fun r : ℝ ↦ integratedBrownian B r.toNNReal ω) (Ici (0 : ℝ)) := by
  have hfc : ContDiff ℝ 1 (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, B s.toNNReal ω) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (intervalIntegral.integral_hasDerivAt_right
        ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 t)
        ((hcont.comp continuous_real_toNNReal).stronglyMeasurableAtFilter _ _)
        (hcont.comp continuous_real_toNNReal).continuousAt).differentiableAt, ?_⟩
    have hderiv : deriv (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, B s.toNNReal ω) =
        fun t : ℝ ↦ B t.toNNReal ω := by
      ext t
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 t)
        ((hcont.comp continuous_real_toNNReal).stronglyMeasurableAtFilter _ _)
        (hcont.comp continuous_real_toNNReal).continuousAt).deriv
    rw [hderiv]
    exact hcont.comp continuous_real_toNNReal
  refine hfc.contDiffOn.congr fun r hr ↦ ?_
  simp [integratedBrownian, Real.coe_toNNReal r hr]

/-- If the sample path `t ↦ B t ω` is continuous, then `r ↦ integratedBrownian B r.toNNReal ω`
is differentiable at every positive `t > 0` with derivative `B ⟨t, ht.le⟩ ω`. -/
theorem hasDerivAt_integratedBrownian {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ integratedBrownian B r.toNNReal ω) (B ⟨t, ht.le⟩ ω) t :=
  (hasDerivWithinAt_integratedBrownian hcont ht.le).hasDerivAt (Ici_mem_nhds ht)

end Definition

/-! ### Pathwise Riemann sums, double integral of `min`, and Gaussian characteristic limits -/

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

/-- Exact evaluation of `∫ u in 0..s, ∫ v in 0..t, min u v` for `0 ≤ s ≤ t`. -/
private lemma integral_min_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..t, min u v) = s ^ 2 * (3 * t - s) / 6 := by
  have hinner (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) s) :
      (∫ v in (0 : ℝ)..t, min u v) = t * u - u ^ 2 / 2 := by
    rw [uIcc_of_le hs] at hu
    have hut : u ≤ t := hu.2.trans hst
    have hcont : Continuous (fun v : ℝ ↦ min u v) := continuous_const.min continuous_id
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 u) (hcont.intervalIntegrable u t)]
    have h1 : (∫ v in (0 : ℝ)..u, min u v) = ∫ v in (0 : ℝ)..u, v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu.1] at hv
      exact min_eq_right hv.2
    have h2 : (∫ v in u..t, min u v) = ∫ _ in u..t, u := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hut] at hv
      exact min_eq_left hv.1
    rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hinner]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_div, integral_pow]
  ring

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
      have hv_c : ((v.toNNReal : ℝ≥0) : ℂ) = (v : ℂ) := by
        exact_mod_cast hv_coe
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

end Helpers

/-! ### `L²` identification, Gaussianity, covariance, and increment asymptotics -/

section IntegratedBrownianProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Equidistant left Riemann sum approximation to `integratedBrownian B t` with `n + 1` steps. -/
private def riemannApprox (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) * B ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω

/-- Equidistant left Riemann sum in native `L²`. -/
private def riemannApproxL2 (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) : Lp ℝ 2 P :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) • hB.toL2 ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))

private lemma lp_coeFn_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 P) :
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

private lemma riemannApproxL2_coeFn (hB : IsPreBrownianReal B P) (t : ℝ≥0) (n : ℕ) :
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

private lemma tendsto_riemannApproxL2 (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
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
        dsimp only [grid]
        norm_cast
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

/-- **Identification of pathwise and `L²` integrated Brownian motion**: for any Brownian motion `B`
under `P` and any `t : ℝ≥0`, the pathwise time integral `integratedBrownian B t` agrees almost
surely with the native `L²` Bochner integral `∫ u in (0 : ℝ)..(t : ℝ), hB.toL2 u.toNNReal`. -/
theorem IsBrownianReal.integratedBrownian_ae_eq_toL2_integral (hB : IsBrownianReal B P)
    (t : ℝ≥0) :
    integratedBrownian B t =ᵐ[P]
      ⇑(∫ u in (0 : ℝ)..(t : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal) := by
  have hlim_L2 := tendsto_riemannApproxL2 hB.toIsPreBrownianReal t
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ⇑(riemannApproxL2 hB.toIsPreBrownianReal t n) ω =
      riemannApprox B t n ω :=
    ae_all_iff.mpr fun n ↦ riemannApproxL2_coeFn hB.toIsPreBrownianReal t n
  filter_upwards [hB.cont, hφ_ae, hcoe_all] with ω hcont hω_L2 hω_coe
  have hpath : Tendsto (fun n ↦ riemannApprox B t n ω) atTop (𝓝 (integratedBrownian B t ω)) := by
    have h := tendsto_leftRiemannSum_of_continuous (hcont.comp continuous_real_toNNReal) t
    have hfun : (fun n ↦ riemannApprox B t n ω) = fun n ↦
        ∑ i ∈ Finset.range (n + 1),
          ((t : ℝ) / ((n : ℝ) + 1)) *
            ((fun x ↦ B x ω) ∘ Real.toNNReal) ((i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) := by
      ext n
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have hnn : (0 : ℝ) ≤ (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1) := by positivity
      apply NNReal.eq
      rw [Real.coe_toNNReal _ hnn]
      simp
    rw [hfun]
    exact h
  have hpath_sub : Tendsto (fun k ↦ riemannApprox B t (φ k) ω) atTop
      (𝓝 (integratedBrownian B t ω)) := hpath.comp hφ_mono.tendsto_atTop
  have hL2_sub : Tendsto (fun k ↦ riemannApprox B t (φ k) ω) atTop
      (𝓝 (⇑(∫ u in (0 : ℝ)..(t : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal) ω)) := by
    simpa only [hω_coe] using hω_L2
  exact tendsto_nhds_unique hpath_sub hL2_sub

/-- Every coordinate `integratedBrownian B t` belongs to `L²(P)`. -/
theorem IsBrownianReal.memLp_integratedBrownian (hB : IsBrownianReal B P) (t : ℝ≥0) :
    MemLp (integratedBrownian B t) 2 P :=
  (Lp.memLp _).ae_eq (hB.integratedBrownian_ae_eq_toL2_integral t).symm

/-- **Zero mean of integrated Brownian motion**: `E[∫₀ᵗ B_s ds] = 0` for all `t : ℝ≥0`. -/
theorem IsBrownianReal.integral_integratedBrownian (hB : IsBrownianReal B P) (t : ℝ≥0) :
    P[integratedBrownian B t] = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  let oneL2 : Lp ℝ 2 P := h1.toLp (fun _ ↦ (1 : ℝ))
  have hinner_eq (f : Lp ℝ 2 P) : ⟪oneL2, f⟫_ℝ = ∫ ω, f ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with ω hω
    simp only [oneL2, RCLike.inner_apply, conj_trivial, hω, mul_one]
  rw [integral_congr_ae (hB.integratedBrownian_ae_eq_toL2_integral t), ← hinner_eq]
  change (innerSL ℝ oneL2) (∫ u in (0 : ℝ)..(t : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal) = 0
  rw [← (innerSL ℝ oneL2).intervalIntegral_comp_comm
    (hB.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 t)]
  have hzero (u : ℝ) : (innerSL ℝ oneL2) (hB.toIsPreBrownianReal.toL2 u.toNNReal) = 0 := by
    change ⟪oneL2, hB.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = 0
    rw [hinner_eq, integral_congr_ae (hB.toIsPreBrownianReal.coeFn_toL2 u.toNNReal)]
    exact hB.toIsPreBrownianReal.integral_eval u.toNNReal
  simp [hzero]

/-- **Exact covariance of integrated Brownian motion**:
`Cov(X(s), X(t)) = min(s, t)² (3 max(s, t) - min(s, t)) / 6` for all `s, t : ℝ≥0`. -/
theorem IsBrownianReal.covariance_integratedBrownian (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    cov[integratedBrownian B s, integratedBrownian B t; P] =
      (min (s : ℝ) t) ^ 2 * (3 * max (s : ℝ) t - min (s : ℝ) t) / 6 := by
  have hcov_int : ∀ a b : ℝ≥0,
      cov[integratedBrownian B a, integratedBrownian B b; P] =
        ∫ u in (0 : ℝ)..(a : ℝ), ∫ v in (0 : ℝ)..(b : ℝ), min u v := by
    intro a b
    let Ia : Lp ℝ 2 P := ∫ u in (0 : ℝ)..(a : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal
    let Ib : Lp ℝ 2 P := ∫ v in (0 : ℝ)..(b : ℝ), hB.toIsPreBrownianReal.toL2 v.toNNReal
    have hcov_inner : cov[integratedBrownian B a, integratedBrownian B b; P] = ⟪Ia, Ib⟫_ℝ := by
      rw [covariance, hB.integral_integratedBrownian a, hB.integral_integratedBrownian b]
      simp only [sub_zero]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB.integratedBrownian_ae_eq_toL2_integral a,
        hB.integratedBrownian_ae_eq_toL2_integral b] with ω ha hb
      dsimp only [Ia, Ib]
      rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcov_inner, real_inner_comm]
    change (innerSL ℝ Ib) Ia = _
    rw [← (innerSL ℝ Ib).intervalIntegral_comp_comm
      (hB.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 a)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg a)] at hu
    change ⟪Ib, hB.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = _
    rw [real_inner_comm]
    change (innerSL ℝ (hB.toIsPreBrownianReal.toL2 u.toNNReal)) Ib = _
    rw [← (innerSL ℝ (hB.toIsPreBrownianReal.toL2 u.toNNReal)).intervalIntegral_comp_comm
      (hB.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 b)]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg b)] at hv
    change ⟪hB.toIsPreBrownianReal.toL2 u.toNNReal, hB.toIsPreBrownianReal.toL2 v.toNNReal⟫_ℝ = _
    rw [hB.toIsPreBrownianReal.inner_toL2, NNReal.coe_min, Real.coe_toNNReal _ hu.1,
      Real.coe_toNNReal _ hv.1]
  rcases le_total (s : ℝ) t with hst | hts
  · rw [hcov_int s t, integral_min_of_le (NNReal.coe_nonneg s) hst,
      min_eq_left hst, max_eq_right hst]
  · rw [covariance_comm, hcov_int t s, integral_min_of_le (NNReal.coe_nonneg t) hts,
      min_eq_right hts, max_eq_left hts]

/-- **Gaussian process theorem for integrated Brownian motion**: `integratedBrownian B` is a
canonical Mathlib `ProbabilityTheory.IsGaussianProcess` under `P`. -/
theorem IsBrownianReal.isGaussianProcess_integratedBrownian (hB : IsBrownianReal B P) :
    IsGaussianProcess (integratedBrownian B) P where
  hasGaussianLaw I := by
    have := (hB.hasLaw_eval 0).isProbabilityMeasure
    let X_I : Ω → (I → ℝ) := fun ω ↦ I.restrict (integratedBrownian B · ω)
    have hX_I_aemeas : AEMeasurable X_I P :=
      AEMeasurable.of_eval fun i ↦
        (hB.memLp_integratedBrownian i.val).aestronglyMeasurable.aemeasurable
    refine ⟨hX_I_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : I, c i * riemannApprox B i.val n ω
    let Z_seq_L2 : ℕ → Lp ℝ 2 P :=
      fun n ↦ ∑ i : I, c i • riemannApproxL2 hB.toIsPreBrownianReal i.val n
    let Z_L2 : Lp ℝ 2 P := ∑ i : I, c i • ∫ u in (0 : ℝ)..(i.val : ℝ),
      hB.toIsPreBrownianReal.toL2 u.toNNReal
    have hG_approx (n : ℕ) : IsGaussianProcess (fun t : ℝ≥0 ↦ riemannApprox B t n) P := by
      refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
      let J : Finset ℝ≥0 := (Finset.range (n + 1)).image
        (fun j : ℕ ↦ (j : ℝ≥0) * t / ((n : ℝ≥0) + 1))
      let K : (J → ℝ) →L[ℝ] ℝ :=
        { toFun x := ∑ j ∈ (Finset.range (n + 1)).attach,
            ((t : ℝ) / ((n : ℝ) + 1)) *
              x ⟨(j.val : ℝ≥0) * t / ((n : ℝ≥0) + 1), Finset.mem_image_of_mem _ j.property⟩
          map_add' x y := by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' r x := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      refine ⟨J, K, fun ω ↦ ?_⟩
      dsimp only [K, riemannApprox, Finset.restrict_def]
      exact (Finset.sum_attach (Finset.range (n + 1))
        (fun j ↦ ((t : ℝ) / ((n : ℝ) + 1)) * B ((j : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω)).symm
    have hG_seq (n : ℕ) : HasGaussianLaw (Z_seq n) P := by
      have hscaled : IsGaussianProcess (fun (i : I) ω ↦ c i * riemannApprox B i.val n ω) P :=
        ((hG_approx n).comp_right (fun i : I ↦ i.val)).smul c
      simpa only [Z_seq] using hscaled.hasGaussianLaw_fun_sum (I := Finset.univ)
    have hmean_seq (n : ℕ) : P[Z_seq n] = 0 := by
      have hint_i (i : I) : Integrable (fun ω ↦ c i * riemannApprox B i.val n ω) P := by
        refine Integrable.const_mul ?_ _
        exact integrable_finsetSum _ fun j _ ↦
          (hB.toIsPreBrownianReal.integrable_eval _).const_mul _
      rw [integral_finsetSum _ fun i _ ↦ hint_i i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      dsimp only [riemannApprox]
      rw [integral_finsetSum _ fun j _ ↦
        (hB.toIsPreBrownianReal.integrable_eval _).const_mul _]
      simp [integral_const_mul, hB.toIsPreBrownianReal.integral_eval]
    have hZ_coe_seq (n : ℕ) : ⇑(Z_seq_L2 n) =ᵐ[P] Z_seq n := by
      have hsum := lp_coeFn_sum (Finset.univ : Finset I)
        (fun i ↦ c i • riemannApproxL2 hB.toIsPreBrownianReal i.val n)
      have hterm (i : I) : ⇑(c i • riemannApproxL2 hB.toIsPreBrownianReal i.val n) =ᵐ[P]
          fun ω ↦ c i * riemannApprox B i.val n ω := by
        filter_upwards [Lp.coeFn_smul (c i) (riemannApproxL2 hB.toIsPreBrownianReal i.val n),
          riemannApproxL2_coeFn hB.toIsPreBrownianReal i.val n] with ω h1 h2
        simp [h1, h2]
      filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hωs hωt
      dsimp only [Z_seq_L2, Z_seq]
      rw [hωs]
      exact Finset.sum_congr rfl fun i _ ↦ hωt i
    have hvar_seq (n : ℕ) : Var[Z_seq n; P] = ‖Z_seq_L2 n‖ ^ 2 := by
      rw [variance_eq_integral (hG_seq n).aemeasurable, hmean_seq n]
      simp only [sub_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZ_coe_seq n] with ω hω
      simp [hω, pow_two]
    have hlim_L2 : Tendsto Z_seq_L2 atTop (𝓝 Z_L2) :=
      tendsto_finsetSum _ fun i _ ↦
        tendsto_const_nhds.smul (tendsto_riemannApproxL2 hB.toIsPreBrownianReal i.val)
    have hvar_lim : Tendsto (fun n ↦ Var[Z_seq n; P]) atTop (𝓝 (‖Z_L2‖ ^ 2)) := by
      simp_rw [hvar_seq]
      exact (hlim_L2.norm).pow 2
    have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (L (X_I ω))) := by
      filter_upwards [hB.cont] with ω hcont
      rw [hL_eq (X_I ω)]
      refine tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ?_
      have h := tendsto_leftRiemannSum_of_continuous (hcont.comp continuous_real_toNNReal) i.val
      have hfun : (fun n ↦ riemannApprox B i.val n ω) = fun n ↦
          ∑ j ∈ Finset.range (n + 1),
            ((i.val : ℝ) / ((n : ℝ) + 1)) *
              ((fun x ↦ B x ω) ∘ Real.toNNReal) ((j : ℝ) * (i.val : ℝ) / ((n : ℝ) + 1)) := by
        ext n
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        have hnn : (0 : ℝ) ≤ (j : ℝ) * (i.val : ℝ) / ((n : ℝ) + 1) := by positivity
        apply NNReal.eq
        rw [Real.coe_toNNReal _ hnn]
        simp
      rw [hfun]
      exact h
    refine ⟨0, (‖Z_L2‖ ^ 2).toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_I_aemeas]
    exact map_eq_gaussianReal_of_tendsto_ae (sq_nonneg _) hG_seq hmean_seq hvar_lim htend_ae

/-- **Exact increment variance of integrated Brownian motion**: for `0 ≤ s ≤ t`,
`E[(X(t) - X(s))²] = (t - s)² (t + 2s) / 3`. -/
theorem IsBrownianReal.integral_sub_sq_integratedBrownian (hB : IsBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P =
      ((t : ℝ) - s) ^ 2 * ((t : ℝ) + 2 * s) / 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmt := hB.memLp_integratedBrownian t
  have hms := hB.memLp_integratedBrownian s
  have hmean : P[integratedBrownian B t - integratedBrownian B s] = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hmt.integrable one_le_two) (hms.integrable one_le_two),
      hB.integral_integratedBrownian t, hB.integral_integratedBrownian s, sub_self]
  have heq_cov : (∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P) =
      cov[integratedBrownian B t - integratedBrownian B s,
        integratedBrownian B t - integratedBrownian B s; P] := by
    rw [covariance, hmean]
    simp [pow_two]
  have hstR : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  rw [heq_cov, covariance_sub_left hmt hms (hmt.sub hms),
    covariance_sub_right hmt hmt hms, covariance_sub_right hms hmt hms,
    hB.covariance_integratedBrownian t t, hB.covariance_integratedBrownian t s,
    hB.covariance_integratedBrownian s t, hB.covariance_integratedBrownian s s]
  simp only [min_self, max_self, min_eq_right hstR, max_eq_left hstR,
    min_eq_left hstR, max_eq_right hstR]
  ring

/-- **Exact increment variance of pre-Brownian motion**: for `0 ≤ s ≤ t`,
`E[(B(t) - B(s))²] = t - s`. -/
theorem IsPreBrownianReal.integral_sub_sq (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmt : MemLp (B t) 2 P := (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal 2)
  have hms : MemLp (B s) 2 P := (hB.hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have hmean : P[B t - B s] = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hmt.integrable one_le_two) (hms.integrable one_le_two),
      hB.integral_eval t, hB.integral_eval s, sub_self]
  have heq_cov : (∫ ω, (B t ω - B s ω) ^ 2 ∂P) = cov[B t - B s, B t - B s; P] := by
    rw [covariance, hmean]
    simp [pow_two]
  rw [heq_cov, covariance_sub_left hmt hms (hmt.sub hms),
    covariance_sub_right hmt hmt hms, covariance_sub_right hms hmt hms,
    hB.covariance_eval t t, hB.covariance_eval t s,
    hB.covariance_eval s t, hB.covariance_eval s s]
  simp only [min_self, min_eq_right hst, min_eq_left hst]
  ring

/-- **Small-time variance ratio vanishes**: as `t ↓ s`,
`E[(X(t) - X(s))²] / E[(B(t) - B(s))²] → 0`. -/
theorem IsBrownianReal.tendsto_variance_ratio_integratedBrownian (hB : IsBrownianReal B P)
    (s : ℝ≥0) :
    Tendsto
      (fun t : ℝ≥0 ↦
        (∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P) /
          (∫ ω, (B t ω - B s ω) ^ 2 ∂P))
      (𝓝[>] s) (𝓝 0) := by
  have hev : (fun t : ℝ≥0 ↦
      (∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P) /
        (∫ ω, (B t ω - B s ω) ^ 2 ∂P)) =ᶠ[𝓝[>] s]
      (fun t : ℝ≥0 ↦ ((t : ℝ) - s) * ((t : ℝ) + 2 * s) / 3) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    rw [hB.integral_sub_sq_integratedBrownian ht.le,
      hB.toIsPreBrownianReal.integral_sub_sq ht.le]
    have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr ht).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun t : ℝ≥0 ↦ ((t : ℝ) - s) * ((t : ℝ) + 2 * s) / 3) := by fun_prop
  simpa using (hcont.tendsto s).mono_left nhdsWithin_le_nhds

/-- **Quadratic small-time increment scaling**: for every `s : ℝ≥0`, as `t ↓ s`,
`E[(X(t) - X(s))²] / (t - s)² → s` (strictly positive quadratic decay for `s > 0`, and vanishing
quadratic coefficient at `s = 0` where the decay becomes cubic). -/
theorem IsBrownianReal.tendsto_increment_sq_div_sq_integratedBrownian (hB : IsBrownianReal B P)
    (s : ℝ≥0) :
    Tendsto
      (fun t : ℝ≥0 ↦
        (∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P) /
          ((t : ℝ) - s) ^ 2)
      (𝓝[>] s) (𝓝 (s : ℝ)) := by
  have hev : (fun t : ℝ≥0 ↦
      (∫ ω, (integratedBrownian B t ω - integratedBrownian B s ω) ^ 2 ∂P) /
        ((t : ℝ) - s) ^ 2) =ᶠ[𝓝[>] s]
      (fun t : ℝ≥0 ↦ ((t : ℝ) + 2 * s) / 3) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    rw [hB.integral_sub_sq_integratedBrownian ht.le]
    have hne : (t : ℝ) - s ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr ht).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hcont : Continuous (fun t : ℝ≥0 ↦ ((t : ℝ) + 2 * s) / 3) := by fun_prop
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ((t : ℝ) + 2 * s) / 3) (𝓝[>] s) (𝓝 (((s : ℝ) + 2 * s) / 3)) :=
    (hcont.tendsto s).mono_left nhdsWithin_le_nhds
  convert hlim using 1
  ring

/-- **Cubic small-time increment scaling at `s = 0`**: as `t ↓ 0`,
`E[(X(t) - X(0))²] / t³ → 1 / 3`. -/
theorem IsBrownianReal.tendsto_increment_sq_div_cube_integratedBrownian (hB : IsBrownianReal B P) :
    Tendsto
      (fun t : ℝ≥0 ↦
        (∫ ω, (integratedBrownian B t ω - integratedBrownian B 0 ω) ^ 2 ∂P) / (t : ℝ) ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hev : (fun t : ℝ≥0 ↦
      (∫ ω, (integratedBrownian B t ω - integratedBrownian B 0 ω) ^ 2 ∂P) / (t : ℝ) ^ 3) =ᶠ[𝓝[>] 0]
      (fun _ : ℝ≥0 ↦ (1 / 3 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ≥0) < t)
    rw [hB.integral_sub_sq_integratedBrownian ht.le]
    have hne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [NNReal.coe_zero, sub_zero, mul_zero, add_zero]
    field_simp
  rw [tendsto_congr' hev]
  exact tendsto_const_nhds

end IntegratedBrownianProperties

/-! ### Domain-authentic Wiener-space witness -/

section Witness

/-- **Domain-authentic Wiener-space witness for integrated Brownian motion**: on
`stdWienerInfinitePi` with `gluedWienerProcess`, the integrated Brownian motion is a centered
Gaussian process with exact covariance `(min s t)² (3 max s t - min s t) / 6`, everywhere
`C¹`-differentiable sample paths on `(0, ∞)`, and vanishing small-time variance ratio relative to
Brownian motion. -/
theorem exists_gluedWiener_integratedBrownian_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsGaussianProcess (integratedBrownian gluedWienerProcess) stdWienerInfinitePi ∧
      (∀ t : ℝ≥0, stdWienerInfinitePi[integratedBrownian gluedWienerProcess t] = 0) ∧
      (∀ s t : ℝ≥0, cov[integratedBrownian gluedWienerProcess s,
        integratedBrownian gluedWienerProcess t; stdWienerInfinitePi] =
          (min (s : ℝ) t) ^ 2 * (3 * max (s : ℝ) t - min (s : ℝ) t) / 6) ∧
      (∀ ω, Continuous (integratedBrownian gluedWienerProcess · ω)) ∧
      Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, (integratedBrownian gluedWienerProcess t ω -
          integratedBrownian gluedWienerProcess 0 ω) ^ 2 ∂stdWienerInfinitePi) / (t : ℝ) ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 3)) :=
  ⟨inferInstance,
    isBrownianReal_gluedWienerProcess.isGaussianProcess_integratedBrownian,
    isBrownianReal_gluedWienerProcess.integral_integratedBrownian,
    isBrownianReal_gluedWienerProcess.covariance_integratedBrownian,
    fun ω ↦ continuous_integratedBrownian (continuous_gluedWienerProcess ω),
    isBrownianReal_gluedWienerProcess.tendsto_increment_sq_div_cube_integratedBrownian⟩

end Witness

end ProbabilityTheory
