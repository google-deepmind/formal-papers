module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Integral $L^q$-Dimension, Polynomial Fourier Decay, and Convolution Absolute Continuity

This module develops the integral $L^q$-dimension `MeasureTheory.integralLqDim` of Borel measures,
its uniform pointwise ball-measure and local-dimension consequences (Shmerkin's Lemma 1.7), its
exact coincidence with the dyadic $L^q$-dimension `MeasureTheory.lqDim` for probability measures on
$\mathbb{R}$, polynomial Fourier decay `MeasureTheory.HasPolynomialFourierDecay`, the $L^2$
characteristic-function criterion for absolute continuity, and the Shmerkin–Solomyak convolution
absolute continuity theorem (`(μ ∗ ν) ≪ volume` when `lowerMeasureHausdorffDim μ = 1` and
`HasPolynomialFourierDecay ν`), proved unconditionally in Lean under standard Lean axioms.

## Main declarations

- Integral $L^q$-dimension: `MeasureTheory.lqMomentIntegral`, `MeasureTheory.integralLqDim`,
  `MeasureTheory.lqMomentIntegral_def`, `MeasureTheory.lqMomentIntegral_nonneg`,
  `MeasureTheory.integralLqDim_def`,
  `MeasureTheory.exists_closedBall_le_rpow_of_lt_integralLqDim`,
  `MeasureTheory.lowerPointwiseDim_ge_of_lt_integralLqDim`,
  `MeasureTheory.lowerPointwiseDim_ge_of_forall_gt_one_le_integralLqDim`,
  `MeasureTheory.integralLqDim_eq_lqDim`.
- Polynomial Fourier decay and convolution absolute continuity:
  `MeasureTheory.HasPolynomialFourierDecay`, `MeasureTheory.hasPolynomialFourierDecay_def`,
  `MeasureTheory.hasPolynomialFourierDecay_iff`,
  `MeasureTheory.hasPolynomialFourierDecay_iff_eventually`,
  `MeasureTheory.hasPolynomialFourierDecay_volume_restrict_Icc`,
  `MeasureTheory.not_hasPolynomialFourierDecay_dirac`,
  `MeasureTheory.absolutelyContinuous_of_integrable_norm_charFun_sq`,
  `absolutelyContinuous_conv_of_lowerMeasureHausdorffDim_eq_one_of_hasPolynomialFourierDecay`.

## References

* Balázs Bárány, R. Dániel Prokaj, *On the dimension theory of Okamoto's function*,
  arXiv:2501.10584 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal FourierTransform MeasureTheory NNReal Real Topology

namespace MeasureTheory

/-! ### Section 1: Integral $L^q$-Dimension and Shmerkin's Uniform Ball Bound -/

section IntegralLqDim

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The integral $L^q$-moment $\int_X \mu(\overline{B}(x, r))^{q - 1} \, d\mu(x)$ at scale $r$. -/
noncomputable def lqMomentIntegral (μ : Measure X) (q r : ℝ) : ℝ :=
  ∫ x : X, (μ (Metric.closedBall x r)).toReal ^ (q - 1) ∂μ

/-- Definitional unfolding of `MeasureTheory.lqMomentIntegral`. -/
theorem lqMomentIntegral_def (μ : Measure X) (q r : ℝ) :
    lqMomentIntegral μ q r = ∫ x : X, (μ (Metric.closedBall x r)).toReal ^ (q - 1) ∂μ := rfl

/-- The integral $L^q$-moment `lqMomentIntegral μ q r` is always nonnegative. -/
theorem lqMomentIntegral_nonneg (μ : Measure X) (q r : ℝ) : 0 ≤ lqMomentIntegral μ q r :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg (q - 1)

/-- The lower integral $L^q$-dimension
$\liminf_{r \to 0^+} \frac{\log \int \mu(\overline{B}(x, r))^{q - 1} \, d\mu(x)}{(q - 1) \log r}$,
mapping a vanishing moment integral to `⊤` to guard against `Real.log 0 = 0`. -/
noncomputable def integralLqDim (μ : Measure X) (q : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ if lqMomentIntegral μ q r = 0 then ⊤
    else ENNReal.ofReal (Real.log (lqMomentIntegral μ q r) / ((q - 1) * Real.log r))) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.integralLqDim`. -/
theorem integralLqDim_def (μ : Measure X) (q : ℝ) :
    integralLqDim μ q = Filter.liminf (fun r : ℝ ↦ if lqMomentIntegral μ q r = 0 then ⊤
      else ENNReal.ofReal (Real.log (lqMomentIntegral μ q r) / ((q - 1) * Real.log r)))
      (𝓝[>] 0) := rfl

private lemma measurable_measure_closedBall [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (r : ℝ) : Measurable (fun x : X ↦ μ (Metric.closedBall x r)) := by
  have heq : (fun x : X ↦ μ (Metric.closedBall x r)) =
      fun x : X ↦ ⨅ n : ℕ, μ (Metric.ball x (r + 1 / ((n : ℝ) + 1))) := funext fun x ↦ by
    have hcb : Metric.closedBall x r = ⋂ n : ℕ, Metric.ball x (r + 1 / ((n : ℝ) + 1)) :=
      Set.ext fun y ↦ ⟨fun h ↦ mem_iInter.mpr fun n ↦ (mem_closedBall.mp h).trans_lt
        (lt_add_of_pos_right r (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))),
        fun h ↦ mem_closedBall.mpr <| by
          by_contra! hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          linarith [mem_ball.mp (mem_iInter.mp h n)]⟩
    have hanti : Antitone (fun n : ℕ ↦ Metric.ball x (r + 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
      Metric.ball_subset_ball (add_le_add le_rfl (one_div_le_one_div_of_le
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) (add_le_add (Nat.cast_le.mpr hmn) le_rfl)))
    rw [hcb]; exact tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩)
      (tendsto_atTop_ciInf (fun _ _ hmn ↦ measure_mono (hanti hmn)) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ zero_le⟩)
  exact heq ▸ Measurable.iInf fun n ↦ measurable_measure_ball μ (r + 1 / ((n : ℝ) + 1))

private lemma closedBall_toReal_rpow_le_one (μ : Measure X) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 1 < q) (x : X) (r : ℝ) : (μ (Metric.closedBall x r)).toReal ^ (q - 1) ≤ 1 :=
  (Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    (by linarith)).trans_eq (Real.one_rpow _)

private lemma integrable_closedBall_rpow [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q) (r : ℝ) :
    Integrable (fun x : X ↦ (μ (Metric.closedBall x r)).toReal ^ (q - 1)) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((ENNReal.measurable_toReal.comp (measurable_measure_closedBall μ r)).pow_const
      (q - 1)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      exact closedBall_toReal_rpow_le_one μ hq x r)

private lemma lqMomentIntegral_le_one [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q) (r : ℝ) : lqMomentIntegral μ q r ≤ 1 :=
  (integral_mono (integrable_closedBall_rpow μ hq r) (integrable_const 1)
    (fun x ↦ closedBall_toReal_rpow_le_one μ hq x r)).trans_eq (by simp)

private lemma lqMomentIntegral_mono [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    lqMomentIntegral μ q r₁ ≤ lqMomentIntegral μ q r₂ :=
  integral_mono (integrable_closedBall_rpow μ hq r₁) (integrable_closedBall_rpow μ hq r₂) fun x ↦
    Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (Metric.closedBall_subset_closedBall (x := x) hr))) (by linarith)

/-- **Shmerkin's Uniform Ball-Measure Lemma**: if $q > 1$ and $s < D_q(\mu)$ for a Borel
probability measure $\mu$ on a pseudometric space $X$, then there exists a uniform radius $r_0 > 0$
such that $\mu(\overline{B}(x, r)) \le r^{(1 - 1 / q) s}$ for all $x \in X$ and $r \in (0, r_0]$. -/
theorem exists_closedBall_le_rpow_of_lt_integralLqDim [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {q s : ℝ} (hq : 1 < q) (hs : ENNReal.ofReal s < integralLqDim μ q) :
    ∃ r₀ > 0, ∀ x : X, ∀ r ∈ Set.Ioc 0 r₀,
      (μ (Metric.closedBall x r)).toReal ≤ r ^ ((1 - 1 / q) * s) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  by_cases hs0 : s ≤ 0
  · exact ⟨1, zero_lt_one, fun x r ⟨hr0, hr1⟩ ↦
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans
        ((Real.rpow_zero r).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr0 hr1
          (mul_nonpos_of_nonneg_of_nonpos h1q.le hs0)))⟩
  push Not at hs0
  obtain ⟨u, hsu, hu_lt⟩ : ∃ u : ℝ, s < u ∧ ENNReal.ofReal u < integralLqDim μ q := by
    by_cases htop : integralLqDim μ q = ⊤
    · exact ⟨s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    set d : ℝ := (integralLqDim μ q).toReal
    have hslt : s < d := by simpa [ENNReal.toReal_ofReal hs0.le] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hs
    refine ⟨(s + d) / 2, by linarith, ?_⟩
    rw [← show ENNReal.ofReal d = integralLqDim μ q from ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hslt)).mpr (by linarith)
  rw [integralLqDim_def] at hu_lt
  set ε : ℝ := (1 - 1 / q) * (u - s); set C₂ : ℝ := 2 ^ ((1 - 1 / q) * u)
  have hε : 0 < ε := mul_pos h1q (sub_pos.mpr hsu)
  have ht2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ mul_pos zero_lt_two hr)
  have ht0 : Tendsto (fun r : ℝ ↦ C₂ * r ^ ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hε.ne'] using
      (((Real.continuous_rpow_const hε.le).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul C₂
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (ht2.eventually ((Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h).and
      (eventually_lt_of_lt_liminf hu_lt))).and (ht0.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨δ / 2, half_pos hδ_pos, fun x r ⟨hr0, hrr₀⟩ ↦ ?_⟩
  set m := (μ (Metric.closedBall x r)).toReal
  by_cases hm0 : m = 0
  · exact hm0.trans_le (Real.rpow_pos_of_pos hr0 _).le
  have hm_pos : 0 < m := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm0)
  have h2r_pos : 0 < 2 * r := by linarith
  obtain ⟨⟨h2r_Ioo, h2r_lt⟩, hC₂_lt⟩ := hδ
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith) hr0
  have hmom_le : lqMomentIntegral μ q (2 * r) ≤ (2 * r) ^ ((q - 1) * u) := by
    by_cases h0 : lqMomentIntegral μ q (2 * r) = 0
    · exact h0.trans_le (Real.rpow_pos_of_pos h2r_pos _).le
    rw [ite_eq_right h0] at h2r_lt
    have hdenom := mul_neg_of_pos_of_neg (by linarith : 0 < q - 1)
      (Real.log_neg h2r_Ioo.1 h2r_Ioo.2)
    have hlog : Real.log (lqMomentIntegral μ q (2 * r)) < Real.log ((2 * r) ^ ((q - 1) * u)) := by
      rw [Real.log_rpow h2r_pos]; linarith [(lt_div_iff_of_neg hdenom).mp
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hs0.trans hsu).le).mp h2r_lt)]
    exact ((Real.log_lt_log_iff (lt_of_le_of_ne (lqMomentIntegral_nonneg μ q (2 * r)) (Ne.symm h0))
      (Real.rpow_pos_of_pos h2r_pos _)).mp hlog).le
  have hmq_le : m ^ q ≤ lqMomentIntegral μ q (2 * r) := by
    rw [show m ^ q = ∫ _ in Metric.closedBall x r, m ^ (q - 1) ∂μ by
      rw [setIntegral_const, Measure.real, smul_eq_mul, show m = (μ (closedBall x r)).toReal by rfl]
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hm_pos, Real.rpow_one],
      lqMomentIntegral_def]
    have h2r_int := integrable_closedBall_rpow μ hq (2 * r)
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      h2r_int.integrableOn Metric.isClosed_closedBall.measurableSet fun y hy ↦
      Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun z hz ↦ (dist_triangle z x y).trans ((add_le_add hz
          (by rwa [Metric.mem_closedBall, dist_comm] at hy)).trans_eq (two_mul r).symm)))
        (by linarith)).trans (setIntegral_le_integral h2r_int (ae_of_all _ fun _ ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hm_le_u : m ≤ C₂ * r ^ ((1 - 1 / q) * u) := by
    have hpow := Real.rpow_le_rpow (by positivity) (hmq_le.trans hmom_le)
      (one_div_nonneg.mpr hq0.le)
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul h2r_pos.le, show (q - 1) * u * (1 / q) = (1 - 1 / q) * u by field_simp,
      Real.mul_rpow zero_le_two hr0.le] at hpow
  exact hm_le_u.trans ((by rw [mul_assoc, ← Real.rpow_add hr0]; congr 2; dsimp [ε]; ring :
    C₂ * r ^ ((1 - 1 / q) * u) = (C₂ * r ^ ε) * r ^ ((1 - 1 / q) * s)).trans_le
    (by simpa using mul_le_mul_of_nonneg_right hC₂_lt.le (Real.rpow_pos_of_pos hr0 _).le))

/-- If $q > 1$ and $s < D_q(\mu)$ for a Borel probability measure $\mu$, then
$(1 - 1 / q) s \le \underline{d}_\mu(x)$ at every point $x \in X$. -/
theorem lowerPointwiseDim_ge_of_lt_integralLqDim [OpensMeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {q s : ℝ} (hq : 1 < q) (hs : ENNReal.ofReal s < integralLqDim μ q)
    (x : X) : ENNReal.ofReal ((1 - 1 / q) * s) ≤ lowerPointwiseDim μ x := by
  obtain ⟨r₀, hr₀_pos, hball⟩ := exists_closedBall_le_rpow_of_lt_integralLqDim μ hq hs
  refine ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := 1) ?_
  filter_upwards [Ioc_mem_nhdsGT hr₀_pos] with r hr
  rw [one_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ (Metric.ball x r))]
  exact ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono Metric.ball_subset_closedBall)).trans (hball x r hr))

/-- If $t \le D_q(\mu)$ for all $q > 1$ for a Borel probability measure $\mu$, then
$t \le \underline{d}_\mu(x)$ at every point $x \in X$. -/
theorem lowerPointwiseDim_ge_of_forall_gt_one_le_integralLqDim [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {t : ℝ}
    (h : ∀ q > 1, ENNReal.ofReal t ≤ integralLqDim μ q) (x : X) :
    ENNReal.ofReal t ≤ lowerPointwiseDim μ x := by
  by_cases ht0 : t ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr ht0]; exact zero_le
  push Not at ht0
  have hs_le : ∀ s : ℝ, 0 < s → s < t → ENNReal.ofReal s ≤ lowerPointwiseDim μ x := fun s _ hst ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto s).comp
      (by simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const s))
      (Eventually.of_forall fun n ↦ ?_)
    have hqn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa [one_div] using lowerPointwiseDim_ge_of_lt_integralLqDim μ hqn
      (((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hst).trans_le (h _ hqn)) x
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha; rw [← ENNReal.ofReal_toReal hatop]
  exact hs_le a.toReal (ENNReal.toReal_pos ha0 hatop) (by simpa [ENNReal.toReal_ofReal ht0.le] using
    (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha)

end IntegralLqDim

/-! ### Section 2: Exact Coincidence of Integral and Dyadic $L^q$-Dimensions on $\mathbb{R}$ -/

section DyadicEquivalence

private lemma exists_dyadic_bracket {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ r ∧ r < (2 : ℝ)⁻¹ ^ m := by
  classical
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ r :=
    let ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds hr0)).exists; ⟨k, hk.le⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 ↦ by
    have h1 := Nat.find_spec hex; rw [h0, pow_zero] at h1; linarith
  have hle := Nat.find_spec hex; rw [hm] at hle
  exact ⟨m, hle, lt_of_not_ge (Nat.find_min hex (by omega))⟩

private lemma dyadicLqSum_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (m : ℕ) : 0 < (dyadicLqSum μ q m).toReal := by
  refine ENNReal.toReal_pos (fun h0 ↦ ?_)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (dyadicLqSum_le_one μ hq.le m))
  rw [dyadicLqSum_def, tsum_eq_zero_iff] at h0
  have hall0 : ∀ k : ℤ, μ (dyadicInterval m k) = 0 := fun k ↦ by
    by_contra hne
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (measure_ne_top μ _)).ne' (h0 k)
  have huniv : μ (⋃ k : ℤ, dyadicInterval m k) = 1 := by rw [iUnion_dyadicInterval, measure_univ]
  rw [measure_iUnion (pairwise_disjoint_dyadicInterval m) (measurableSet_dyadicInterval m)] at huniv
  simp [hall0] at huniv

private lemma dyadicLqSum_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (m : ℕ) : (dyadicLqSum μ q m).toReal ≤ lqMomentIntegral μ q ((2 : ℝ)⁻¹ ^ m) ∧
      lqMomentIntegral μ q ((2 : ℝ)⁻¹ ^ m) ≤ 5 * 3 ^ (q - 1) * (dyadicLqSum μ q m).toReal := by
  set δ : ℝ := (2 : ℝ)⁻¹ ^ m; set g : ℝ → ℝ := fun x ↦ (μ (Metric.closedBall x δ)).toReal ^ (q - 1)
  have hg_int : Integrable g μ := integrable_closedBall_rpow μ hq δ
  have hdecomp : HasSum (fun k : ℤ ↦ ∫ x in dyadicInterval m k, g x ∂μ)
      (lqMomentIntegral μ q δ) := by
    have h := hasSum_integral_iUnion (measurableSet_dyadicInterval m)
      (pairwise_disjoint_dyadicInterval m)
      (by rw [iUnion_dyadicInterval]; exact hg_int.integrableOn)
    rwa [iUnion_dyadicInterval, Measure.restrict_univ, ← lqMomentIntegral_def] at h
  set a : ℤ → ℝ := fun k ↦ (μ (dyadicInterval m k)).toReal
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ ENNReal.toReal_nonneg
  have haq_eq : ∀ k : ℤ, ((μ (dyadicInterval m k)) ^ q).toReal = a k ^ q :=
    fun k ↦ (ENNReal.toReal_rpow _ q).symm
  have haq_sum : Summable (fun k : ℤ ↦ a k ^ q) := by
    have hne : (∑' k : ℤ, (μ (dyadicInterval m k)) ^ q) ≠ ⊤ :=
      dyadicLqSum_def μ q m ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (dyadicLqSum_le_one μ hq.le m)
    simpa [haq_eq] using ENNReal.summable_toReal hne
  have hdyad_eq : (dyadicLqSum μ q m).toReal = ∑' k : ℤ, a k ^ q := by
    rw [dyadicLqSum_def, ENNReal.tsum_toReal_eq fun _ ↦
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top μ _)]; simp_rw [haq_eq]
  have hpow_self : ∀ w : ℝ, 0 ≤ w → w * w ^ (q - 1) = w ^ q := fun w hw ↦ by
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [zero_mul, Real.zero_rpow (by linarith)]
    · conv_rhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hw_pos, Real.rpow_one]
  have hmul_le : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * v ^ (q - 1) ≤ u ^ q + v ^ q := fun u v hu hv ↦ by
    rcases le_total u v with huv | hvu
    · exact (mul_le_mul_of_nonneg_right huv (Real.rpow_nonneg hv _)).trans
        ((hpow_self v hv).trans_le (le_add_of_nonneg_left (Real.rpow_nonneg hu q)))
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvu (by linarith)) hu).trans
        ((hpow_self u hu).trans_le (le_add_of_nonneg_right (Real.rpow_nonneg hv q)))
  refine ⟨?_, ?_⟩
  · rw [hdyad_eq, ← hdecomp.tsum_eq]
    refine haq_sum.tsum_le_tsum (fun k ↦ ?_) hdecomp.summable
    rw [show a k ^ q = ∫ _ in dyadicInterval m k, a k ^ (q - 1) ∂μ by
      rw [setIntegral_const, Measure.real, smul_eq_mul, hpow_self (a k) (ha_nn k)]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
      hg_int.integrableOn (measurableSet_dyadicInterval m k) fun x hx ↦
      Real.rpow_le_rpow (ha_nn k) (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun y hy ↦ by
          rw [mem_dyadicInterval_iff] at hx hy; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          change (k : ℝ) * δ ≤ x ∧ x < ((k : ℝ) + 1) * δ at hx
          change (k : ℝ) * δ ≤ y ∧ y < ((k : ℝ) + 1) * δ at hy
          exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)) (by linarith)
  · rw [← hdecomp.tsum_eq]
    have hpiece : ∀ k : ℤ, ∫ x in dyadicInterval m k, g x ∂μ ≤
        3 ^ (q - 1) * (a (k - 1) ^ q + 3 * a k ^ q + a (k + 1) ^ q) := fun k ↦ by
      set B : ℝ := 3 ^ (q - 1) * (a (k - 1) ^ (q - 1) + a k ^ (q - 1) + a (k + 1) ^ (q - 1))
      have hle_B : ∫ x in dyadicInterval m k, g x ∂μ ≤ a k * B := by
        refine (setIntegral_mono_on hg_int.integrableOn
          (integrableOn_const (C := B) (hs := measure_ne_top μ _))
          (measurableSet_dyadicInterval m k) fun x hx ↦ ?_).trans_eq
          (by rw [setIntegral_const, Measure.real, smul_eq_mul])
        have hsub : Metric.closedBall x δ ⊆
            dyadicInterval m (k - 1) ∪ dyadicInterval m k ∪ dyadicInterval m (k + 1) := by
          intro y hy; rw [mem_dyadicInterval_iff] at hx
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
          change (k : ℝ) * δ ≤ x ∧ x < ((k : ℝ) + 1) * δ at hx
          change -δ ≤ y - x ∧ y - x ≤ δ at hy
          by_cases h1 : y < (k : ℝ) * δ
          · exact Or.inl (Or.inl (mem_dyadicInterval_iff.mpr
              ⟨by change ((k - 1 : ℤ) : ℝ) * δ ≤ y; push_cast; linarith,
               by change y < (((k - 1 : ℤ) : ℝ) + 1) * δ; push_cast; linarith⟩))
          by_cases h2 : y < ((k : ℝ) + 1) * δ
          · exact Or.inl (Or.inr (mem_dyadicInterval_iff.mpr ⟨le_of_not_gt h1, h2⟩))
          exact Or.inr (mem_dyadicInterval_iff.mpr
            ⟨by change ((k + 1 : ℤ) : ℝ) * δ ≤ y; push_cast; linarith,
             by change y < (((k + 1 : ℤ) : ℝ) + 1) * δ; push_cast; linarith⟩)
        have h2 := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := μ) hsub).trans
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
        rw [ENNReal.toReal_add (by finiteness) (measure_ne_top μ _),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
        set M := max (a (k - 1)) (max (a k) (a (k + 1)))
        have hM3 : a (k - 1) + a k + a (k + 1) ≤ 3 * M := by
          linarith [le_max_left (a (k - 1)) (max (a k) (a (k + 1))),
            (le_max_left (a k) (a (k + 1))).trans (le_max_right (a (k - 1)) _),
            (le_max_right (a k) (a (k + 1))).trans (le_max_right (a (k - 1)) _)]
        have hMp : M ^ (q - 1) ≤ a (k - 1) ^ (q - 1) + a k ^ (q - 1) + a (k + 1) ^ (q - 1) := by
          have hp0 : ∀ j, 0 ≤ a j ^ (q - 1) := fun j ↦ Real.rpow_nonneg (ha_nn j) _
          rcases max_choice (a (k - 1)) (max (a k) (a (k + 1))) with hMa | hMbc
          · rw [show M = a (k - 1) from hMa]; linarith [hp0 k, hp0 (k + 1)]
          · rcases max_choice (a k) (a (k + 1)) with hMb | hMc
            · rw [show M = a k from hMbc.trans hMb]; linarith [hp0 (k - 1), hp0 (k + 1)]
            · rw [show M = a (k + 1) from hMbc.trans hMc]; linarith [hp0 (k - 1), hp0 k]
        exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (h2.trans hM3) (by linarith)).trans
          ((Real.mul_rpow (by norm_num) ((ha_nn _).trans (le_max_left _ _))).trans_le
            (mul_le_mul_of_nonneg_left hMp (Real.rpow_pos_of_pos (by norm_num) _).le))
      have hsum3 : a k * (a (k - 1) ^ (q - 1) + a k ^ (q - 1) + a (k + 1) ^ (q - 1)) ≤
          a (k - 1) ^ q + 3 * a k ^ q + a (k + 1) ^ q := by
        linarith [hmul_le _ _ (ha_nn k) (ha_nn (k - 1)), hpow_self (a k) (ha_nn k),
          hmul_le _ _ (ha_nn k) (ha_nn (k + 1))]
      exact hle_B.trans ((show a k * B = 3 ^ (q - 1) *
          (a k * (a (k - 1) ^ (q - 1) + a k ^ (q - 1) + a (k + 1) ^ (q - 1))) by
        dsimp [B]; ring).trans_le
        (mul_le_mul_of_nonneg_left hsum3 (Real.rpow_pos_of_pos (by norm_num) _).le))
    have hs1 : Summable (fun k : ℤ ↦ a (k - 1) ^ q) :=
      haq_sum.comp_injective (Equiv.subRight (1 : ℤ)).injective
    have hs2 : Summable (fun k : ℤ ↦ a (k + 1) ^ q) :=
      haq_sum.comp_injective (Equiv.addRight (1 : ℤ)).injective
    have heq1 : (∑' k : ℤ, a (k - 1) ^ q) = ∑' k : ℤ, a k ^ q :=
      (Equiv.subRight (1 : ℤ)).tsum_eq fun k ↦ a k ^ q
    have heq2 : (∑' k : ℤ, a (k + 1) ^ q) = ∑' k : ℤ, a k ^ q :=
      (Equiv.addRight (1 : ℤ)).tsum_eq fun k ↦ a k ^ q
    refine (hdecomp.summable.tsum_le_tsum hpiece
      (((hs1.add (haq_sum.mul_left 3)).add hs2).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, (hs1.add (haq_sum.mul_left 3)).tsum_add hs2,
      hs1.tsum_add (haq_sum.mul_left 3), tsum_mul_left, heq1, heq2, hdyad_eq]; ring

/-- **Exact Coincidence of Integral and Dyadic $L^q$-Dimensions**: for every Borel probability
measure $\mu$ on $\mathbb{R}$ and every $q > 1$, `integralLqDim μ q = lqDim μ q`. -/
theorem integralLqDim_eq_lqDim (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q) :
    integralLqDim μ q = lqDim μ q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set C : ℝ := 5 * 3 ^ (q - 1)
  have hC_pos : 0 < C := by positivity
  have hpos_m : ∀ m : ℕ, 0 < lqMomentIntegral μ q ((2 : ℝ)⁻¹ ^ m) := fun m ↦
    (dyadicLqSum_pos μ hq m).trans_le (dyadicLqSum_sandwich μ hq m).1
  have hpos_r : ∀ {r : ℝ}, 0 < r → 0 < lqMomentIntegral μ q r := fun {r} hr ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds hr)).exists
    exact (hpos_m m).trans_le (lqMomentIntegral_mono μ hq hm.le)
  let F : ℝ → ℝ≥0∞ := fun r ↦ if lqMomentIntegral μ q r = 0 then ⊤
    else ENNReal.ofReal (Real.log (lqMomentIntegral μ q r) / ((q - 1) * Real.log r))
  have htend_dyad : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun m ↦ pow_pos (by norm_num) m)
  rw [integralLqDim_def, lqDim_def]
  refine le_antisymm ?_ ?_
  · refine (htend_dyad.liminf_le_liminf_comp (u := F)).trans
      (liminf_le_liminf (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩))
    dsimp [F]; rw [ite_eq_right (hpos_m m).ne']
    have hD := mul_pos (mul_pos hq1 (Nat.cast_pos.mpr hm)) hlog2
    rw [Real.log_pow, Real.log_inv, show Real.log (lqMomentIntegral μ q ((2 : ℝ)⁻¹ ^ m)) /
      ((q - 1) * ((m : ℝ) * -Real.log 2)) = -Real.log (lqMomentIntegral μ q ((2 : ℝ)⁻¹ ^ m)) /
        ((q - 1) * (m : ℝ) * Real.log 2) by field_simp [hq1.ne', hlog2.ne']]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (dyadicLqSum_pos μ hq m)
        (dyadicLqSum_sandwich μ hq m).1)) hD.le)
  · rw [Filter.le_liminf_iff]; intro a ha
    obtain ⟨c, hac, hclt⟩ := exists_between ha; obtain ⟨b, hcb, hb_lt⟩ := exists_between hclt
    have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hcb; have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb_lt
    have hb_pos : 0 < b.toReal :=
      ENNReal.toReal_pos (zero_le.trans_lt (hac.trans hcb)).ne' hb_ne_top
    have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) * b.toReal -
        Real.log C / ((q - 1) * (((m : ℝ) + 1) * Real.log 2))) atTop (𝓝 b.toReal) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
        rw [show (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) = fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1) by
          ext m; field_simp; ring]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hbot : Tendsto (fun m : ℕ ↦ (q - 1) * (((m : ℝ) + 1) * Real.log 2)) atTop atTop :=
        (Tendsto.const_mul_atTop (mul_pos hq1 hlog2)
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr fun _ ↦ by ring
      simpa using (h1.mul_const b.toReal).sub
        ((tendsto_const_nhds (x := Real.log C)).div_atTop hbot)
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_lt_of_lt_liminf hb_lt).and
      (hlim.eventually (lt_mem_nhds ((ENNReal.toReal_lt_toReal hc_ne_top hb_ne_top).mpr hcb)))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ max N 1)] with r hrr
    obtain ⟨hr0, hrN⟩ := hrr
    have hr1 : r < 1 := hrN.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨m, hle_r, hr_lt⟩ := exists_dyadic_bracket hr0 hr1
    have hm_ge : max N 1 ≤ m := by
      by_contra! hlt; linarith [pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (by omega : m + 1 ≤ max N 1)]
    obtain ⟨hbm, hrat_m⟩ := hN m ((le_max_left N 1).trans hm_ge)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hm_ge)
    have hbm_real : b.toReal ≤
        -Real.log (dyadicLqSum μ q m).toReal / ((q - 1) * (m : ℝ) * Real.log 2) := by
      rw [← ENNReal.ofReal_toReal hb_ne_top] at hbm
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb_pos.le).mp hbm).le
    have hneg_log_r_le : -Real.log r ≤ ((m : ℝ) + 1) * Real.log 2 := by
      have := Real.log_le_log (by positivity) hle_r
      rw [Real.log_pow, Real.log_inv] at this; push_cast at this; linarith
    have hlog_Ir : Real.log (lqMomentIntegral μ q r) ≤
        Real.log C + Real.log (dyadicLqSum μ q m).toReal := by
      rw [← Real.log_mul hC_pos.ne' (dyadicLqSum_pos μ hq m).ne']
      exact Real.log_le_log (hpos_r hr0)
        ((lqMomentIntegral_mono μ hq hr_lt.le).trans (dyadicLqSum_sandwich μ hq m).2)
    have hval_le : ((m : ℝ) / ((m : ℝ) + 1)) * b.toReal -
        Real.log C / ((q - 1) * (((m : ℝ) + 1) * Real.log 2)) ≤
          Real.log (lqMomentIntegral μ q r) / ((q - 1) * Real.log r) :=
      ((sub_le_sub_right (mul_le_mul_of_nonneg_left hbm_real (by positivity)) _).trans
        ((by field_simp [hm_pos.ne', hq1.ne', hlog2.ne'] :
            ((m : ℝ) / ((m : ℝ) + 1)) * (-Real.log (dyadicLqSum μ q m).toReal /
              ((q - 1) * (m : ℝ) * Real.log 2)) -
              Real.log C / ((q - 1) * (((m : ℝ) + 1) * Real.log 2)) =
            (-Real.log (dyadicLqSum μ q m).toReal - Real.log C) /
              ((q - 1) * (((m : ℝ) + 1) * Real.log 2))).trans_le
          (div_le_div_of_nonneg_right (by linarith) (by positivity)))).trans
        ((div_le_div₀
          (neg_nonneg.mpr (Real.log_nonpos (hpos_r hr0).le (lqMomentIntegral_le_one μ hq r))) le_rfl
          (mul_pos hq1 (neg_pos.mpr (Real.log_neg hr0 hr1)))
          (mul_le_mul_of_nonneg_left hneg_log_r_le hq1.le)).trans_eq
          (by rw [mul_neg, neg_div_neg_eq]))
    refine hac.trans_le ?_
    change c ≤ if lqMomentIntegral μ q r = 0 then ⊤ else _
    rw [ite_eq_right (hpos_r hr0).ne', ← ENNReal.ofReal_toReal hc_ne_top]
    exact ENNReal.ofReal_le_ofReal (hrat_m.le.trans hval_le)

end DyadicEquivalence

/-! ### Section 3: Polynomial Fourier Decay and Witnesses -/

section PolynomialFourierDecay

/-- Polynomial Fourier decay (Rajchman power-law decay) of a Borel measure $\mu$ on $\mathbb{R}$:
there exist $\alpha > 0$ and $C > 0$ such that $\|\widehat{\mu}(t)\| \le C |t|^{-\alpha}$ for all
$t \ne 0$. -/
def HasPolynomialFourierDecay (μ : Measure ℝ) : Prop :=
  ∃ α > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ ≤ C * |t| ^ (-α)

/-- Definitional unfolding of `MeasureTheory.HasPolynomialFourierDecay`. -/
theorem hasPolynomialFourierDecay_def (μ : Measure ℝ) :
    HasPolynomialFourierDecay μ =
      (∃ α > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ ≤ C * |t| ^ (-α)) := rfl

/-- Pointwise `iff` characterization of `MeasureTheory.HasPolynomialFourierDecay`. -/
@[simp, grind =]
theorem hasPolynomialFourierDecay_iff {μ : Measure ℝ} :
    HasPolynomialFourierDecay μ ↔
      ∃ α > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ ≤ C * |t| ^ (-α) := Iff.rfl

/-- For any measure $\mu$ on $\mathbb{R}$, polynomial Fourier decay on
$\mathbb{R} \setminus \{0\}$ is equivalent to polynomial Fourier decay for $|t| \ge T$ ($T > 0$). -/
theorem hasPolynomialFourierDecay_iff_eventually {μ : Measure ℝ} :
    HasPolynomialFourierDecay μ ↔
      ∃ T > (0 : ℝ), ∃ α > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-α) := by
  refine ⟨fun ⟨α, hα, C, hC, h⟩ ↦ ⟨1, zero_lt_one, α, hα, C, hC, fun t ht ↦
    h t (abs_pos.mp (zero_lt_one.trans_le ht))⟩, ?_⟩
  rintro ⟨T, hT, α, hα, C, hC, h⟩
  set C' : ℝ := max C ((μ.real Set.univ + 1) * T ^ α)
  have hC'_pos : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨α, hα, C', hC'_pos, fun t ht ↦ ?_⟩
  have habs : 0 < |t| := abs_pos.mpr ht
  by_cases hTt : T ≤ |t|
  · exact (h t hTt).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos habs _).le)
  · push Not at hTt
    have hpow : T ^ (-α) ≤ |t| ^ (-α) := by
      rw [Real.rpow_neg hT.le, Real.rpow_neg habs.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos habs α) (Real.rpow_le_rpow habs.le hTt.le hα.le)
    exact (by linarith [norm_charFun_le (μ := μ) t] : ‖charFun μ t‖ ≤ (μ.real Set.univ + 1) * 1
      ).trans ((by rw [mul_assoc, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero] :
        (μ.real Set.univ + 1) * 1 = ((μ.real Set.univ + 1) * T ^ α) * T ^ (-α)).trans_le
        (mul_le_mul (le_max_right _ _) hpow (Real.rpow_pos_of_pos hT _).le hC'_pos.le))

/-- Positive witness: Lebesgue measure restricted to $[0, 1]$ satisfies
`HasPolynomialFourierDecay` (with exponent $\alpha = 1$). -/
theorem hasPolynomialFourierDecay_volume_restrict_Icc :
    HasPolynomialFourierDecay (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨1, zero_lt_one, 2, zero_lt_two, fun t ht ↦ ?_⟩
  have htc : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hchar : charFun (volume.restrict (Set.Icc (0 : ℝ) 1)) t =
      (Complex.exp ((t : ℂ) * Complex.I) - 1) / ((t : ℂ) * Complex.I) := by
    rw [charFun_apply_real, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) / ((t : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ (t : ℂ) * (y : ℂ) * Complex.I)
          ((t : ℂ) * Complex.I) x := by
        simpa [mul_assoc, mul_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (t : ℂ)).mul_const Complex.I
      have hd2 := hd1.cexp.div_const ((t : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ htc] at hd2
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, div_sub_div_same]; simp
  rw [hchar, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Real.rpow_neg_one, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    (abs_nonneg t)

/-- Negative witness: no Dirac point mass $\delta_{x_0}$ satisfies `HasPolynomialFourierDecay`. -/
theorem not_hasPolynomialFourierDecay_dirac (x₀ : ℝ) :
    ¬ HasPolynomialFourierDecay (Measure.dirac x₀) := by
  rintro ⟨α, hα, C, _, h⟩
  have htend : Tendsto (fun t : ℝ ↦ C * t ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  obtain ⟨t, ht1, ht_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (gt_mem_nhds zero_lt_one))).exists
  have hnorm : ‖charFun (Measure.dirac x₀) t‖ = 1 := by
    rw [charFun_dirac, RCLike.inner_apply, conj_trivial]
    simpa [mul_comm, mul_assoc] using Complex.norm_exp_ofReal_mul_I (x₀ * t)
  have hle := h t (by linarith); rw [hnorm, abs_of_pos (by linarith : 0 < t)] at hle; linarith

end PolynomialFourierDecay

/-! ### Section 4: $L^2$ Characteristic-Function Criterion for Absolute Continuity -/

section L2CharFunCriterion

private lemma conv_gaussian_open_le {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hΦ_L2 : MemLp (fun v : ℝ ↦ charFun σ ((2 * π) • v)) 2 volume)
    {O : Set ℝ} (hO : IsOpen O) {δ : ℝ} (hδ : 0 < δ) :
    (σ ∗ (ProbabilityTheory.gaussianReal 0 1).map (δ * ·)) O ≤
      (volume O) ^ (1 / 2 : ℝ) * eLpNorm (fun v : ℝ ↦ charFun σ ((2 * π) • v)) 2 volume := by
  set μk := σ ∗ (ProbabilityTheory.gaussianReal 0 1).map (δ * ·)
  have hnorm_μk : ∀ t : ℝ, ‖charFun μk t‖ = ‖charFun σ t‖ * Real.exp (-(δ ^ 2 * t ^ 2 / 2)) :=
    fun t ↦ by
      rw [charFun_conv, ProbabilityTheory.gaussianReal_map_const_mul,
        ProbabilityTheory.charFun_gaussianReal, norm_mul, Complex.norm_exp]
      congr 1; simp; norm_cast; ring
  have hnorm_le : ∀ t : ℝ, ‖charFun μk t‖ ≤ ‖charFun σ t‖ := fun t ↦ by
    rw [hnorm_μk t]; exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hint_μk : Integrable (charFun μk) volume :=
    Integrable.mono' ((integrable_exp_neg_mul_sq (half_pos (sq_pos_of_pos hδ))).const_mul
      (σ.real Set.univ)) stronglyMeasurable_charFun.aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [hnorm_μk t, show -(δ ^ 2 * t ^ 2 / 2) = -(δ ^ 2 / 2) * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (norm_charFun_le t) (Real.exp_pos _).le)
  let Fk : ℝ → ℂ := fun v ↦ charFun μk ((2 * π) • v)
  have hFk_int : Integrable Fk volume := hint_μk.comp_smul (by positivity)
  have hplanch : eLpNorm (𝓕 Fk) 2 volume ≤
      eLpNorm (fun v : ℝ ↦ charFun σ ((2 * π) • v)) 2 volume :=
    (hFk_int.eLpNorm_fourier_two_eq
      (hΦ_L2.norm.mono' hFk_int.aestronglyMeasurable (ae_of_all _ fun _ ↦ hnorm_le _))).trans_le
      (eLpNorm_mono hFk_int.aestronglyMeasurable fun _ ↦ hnorm_le _)
  have hdens_le : ∀ x : ℝ, ENNReal.ofReal (Measure.charFunDensity μk x) ≤ ‖𝓕 Fk x‖ₑ := fun x ↦ by
    rw [Measure.charFunDensity_eq_re_fourierInv, show 𝓕⁻ (fun v : ℝ ↦ charFun μk ((-2 * π) • v)) x =
      𝓕 Fk x by
        rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_neg_eq_self]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only [Fk]; simp only [inner_neg_left, smul_eq_mul]
        congr 2 <;> [(push_cast; ring); ring]]
    exact (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans_eq (ofReal_norm _)
  have hO_eq : μk O = ∫⁻ x in O, ENNReal.ofReal (Measure.charFunDensity μk x) ∂volume := by
    conv_lhs => rw [Measure.eq_withDensity_charFunDensity hint_μk]
    exact withDensity_apply _ hO.measurableSet
  rw [hO_eq, ← lintegral_indicator hO.measurableSet]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := O.indicator (1 : ℝ → ℝ≥0∞)) (g := fun y ↦ ‖𝓕 Fk y‖ₑ)
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hO.measurableSet).aemeasurable
    hFk_int.continuous_fourier.measurable.eNorm.aemeasurable
  have hO_l2 : ∫⁻ x : ℝ, O.indicator (1 : ℝ → ℝ≥0∞) x ^ (2 : ℝ) ∂volume = volume O := by
    rw [show (fun x : ℝ ↦ O.indicator (1 : ℝ → ℝ≥0∞) x ^ (2 : ℝ)) = O.indicator 1 by
      ext x; by_cases hx : x ∈ O <;> simp [hx], lintegral_indicator_one hO.measurableSet]
  have hFk_l2 : (∫⁻ x : ℝ, ‖𝓕 Fk x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
      eLpNorm (𝓕 Fk) 2 volume :=
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num)
      ENNReal.ofNat_ne_top hFk_int.continuous_fourier.aestronglyMeasurable).symm
  have hcs' : ∫⁻ x : ℝ, (O.indicator (1 : ℝ → ℝ≥0∞) * fun y ↦ ‖𝓕 Fk y‖ₑ) x ≤
      (volume O) ^ (1 / 2 : ℝ) * eLpNorm (𝓕 Fk) 2 volume := by simpa only [hO_l2, hFk_l2] using hcs
  exact (lintegral_mono fun x ↦ by by_cases hx : x ∈ O <;> simp [hx, hdens_le x]).trans
    (hcs'.trans (mul_le_mul_of_nonneg_left hplanch zero_le))

/-- **$L^2$ Characteristic-Function Criterion for Absolute Continuity**: any finite Borel measure
$\sigma$ on $\mathbb{R}$ whose characteristic function satisfies
$\int_{\mathbb{R}} \|\widehat{\sigma}(t)\|^2 \, dt < \infty$ is absolutely continuous with respect
to Lebesgue measure. -/
theorem absolutelyContinuous_of_integrable_norm_charFun_sq {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hL2 : Integrable (fun t : ℝ ↦ ‖charFun σ t‖ ^ 2) volume) : σ ≪ volume := by
  set Φ : ℝ → ℂ := fun v ↦ charFun σ ((2 * π) • v)
  have hΦ_L2 : MemLp Φ 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (stronglyMeasurable_charFun.comp_measurable (measurable_const_smul _)).aestronglyMeasurable
      ).mpr (hL2.comp_smul (by positivity))
  have hopen : ∀ O : Set ℝ, IsOpen O → σ O ≤ (volume O) ^ (1 / 2 : ℝ) * eLpNorm Φ 2 volume := by
    intro O hO
    let N : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let indO : ℝ → ℝ≥0∞ := O.indicator 1
    have hindO_meas : Measurable indO :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator hO.measurableSet
    have hσO : σ O = ∫⁻ p : ℝ × ℝ, indO p.1 ∂(σ.prod N) := by
      rw [show (fun p : ℝ × ℝ ↦ indO p.1) = fun p ↦ indO p.1 * (1 : ℝ≥0∞) by ext; simp,
        lintegral_prod_mul hindO_meas.aemeasurable aemeasurable_const]
      simp [indO, N, lintegral_indicator_one hO.measurableSet]
    have hpt : ∀ p : ℝ × ℝ, indO p.1 ≤ liminf (fun k : ℕ ↦ indO (p.1 + δ k * p.2)) atTop := by
      intro p; by_cases hp : p.1 ∈ O
      · have hδ0 : Tendsto δ atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
        have htend : Tendsto (fun k : ℕ ↦ p.1 + δ k * p.2) atTop (𝓝 p.1) := by
          simpa using tendsto_const_nhds.add (hδ0.mul_const p.2)
        have hev : (fun k : ℕ ↦ indO (p.1 + δ k * p.2)) =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) :=
          (htend.eventually (hO.mem_nhds hp)).mono fun _ hk ↦ indicator_of_mem hk 1
        rw [liminf_congr hev, liminf_const]; simp [indO, hp]
      · simp [indO, hp]
    have hconv_eq : ∀ k : ℕ, ∫⁻ p : ℝ × ℝ, indO (p.1 + δ k * p.2) ∂(σ.prod N) =
        (σ ∗ N.map (δ k * ·)) O := fun k ↦ by
      have hm_prod : Measurable (fun p : ℝ × ℝ ↦ indO (p.1 + δ k * p.2)) :=
        hindO_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))
      rw [← lintegral_indicator_one hO.measurableSet,
        Measure.lintegral_conv (f := indO) hindO_meas,
        lintegral_prod (fun p : ℝ × ℝ ↦ indO (p.1 + δ k * p.2)) hm_prod.aemeasurable]
      exact lintegral_congr fun x ↦ (lintegral_map
        (hindO_meas.comp (measurable_const_add x)) (measurable_const_mul (δ k))).symm
    rw [hσO]
    refine (lintegral_mono hpt).trans ((lintegral_liminf_le
      (f := fun k (p : ℝ × ℝ) ↦ indO (p.1 + δ k * p.2)) fun k ↦ hindO_meas.comp
        (measurable_fst.add (measurable_const.mul measurable_snd))).trans ?_)
    simp_rw [hconv_eq]
    exact (liminf_le_liminf (Eventually.of_forall fun k ↦
      conv_gaussian_open_le hΦ_L2 hO (by dsimp [δ]; positivity))).trans_eq (liminf_const _)
  refine Measure.AbsolutelyContinuous.mk fun A _ hvolA ↦ ?_
  have htend0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε ^ (1 / 2 : ℝ) * eLpNorm Φ 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0)
        |>.mono_left nhdsWithin_le_nhds
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hr
    simp only [Function.comp_def, ENNReal.ofReal_zero] at hof
    simpa using ENNReal.Tendsto.mul_const (hof.congr' (eventually_mem_nhdsWithin.mono
      fun _ (hε : 0 < _) ↦ (ENNReal.ofReal_rpow_of_pos hε).symm)) (Or.inr hΦ_L2.eLpNorm_ne_top)
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend0
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_))
  obtain ⟨U, hAU, hUo, hU_lt⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (by rw [hvolA]; exact ENNReal.ofReal_pos.mpr hε)
  exact (measure_mono hAU).trans ((hopen U hUo).trans (mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow hU_lt.le (by positivity : (0 : ℝ) ≤ 1 / 2)) zero_le))

end L2CharFunCriterion

/-! ### Section 5: Shmerkin–Solomyak Convolution Theorem (`Lemma 4.3(i)`) -/

section ShmerkinSolomyakConvolution

private lemma rpow_le_lintegral_Ioo_heat {β t : ℝ} (hβ1 : β ≤ 1 / 4) (ht : 1 ≤ |t|) :
    ENNReal.ofReal ((Real.exp (-(1 / 2 : ℝ)) / 2) * |t| ^ (-2 * β)) ≤
      ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s ^ (β - 1) * Real.exp (-(s * t ^ 2 / 2))) ∂volume := by
  have ht2_ge1 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  have ht2_pos : 0 < t ^ 2 := by linarith
  have habs_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  set a : ℝ := (2 * t ^ 2)⁻¹; set b : ℝ := (t ^ 2)⁻¹
  have ha_pos : 0 < a := by positivity
  have hab : a < b := inv_strictAnti₀ ht2_pos (by linarith)
  have hb_eq : b = |t| ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg habs_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  have hlhs : ENNReal.ofReal ((Real.exp (-(1 / 2 : ℝ)) / 2) * |t| ^ (-2 * β)) =
      ∫⁻ _ in Set.Ioo a b,
        ENNReal.ofReal (|t| ^ (2 - 2 * β) * Real.exp (-(1 / 2 : ℝ))) ∂volume := by
    rw [setLIntegral_const, Real.volume_Ioo, show b - a = 2⁻¹ * |t| ^ (-(2 : ℝ)) by
      rw [← hb_eq]; dsimp [a, b]; field_simp [ht2_pos.ne']; ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← show |t| ^ (2 - 2 * β) * |t| ^ (-(2 : ℝ)) = |t| ^ (-2 * β) by
      rw [← Real.rpow_add habs_pos]; congr 1; ring]; ring
  refine hlhs.trans_le ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
    (lintegral_mono_set fun _ hs ↦
      ⟨ha_pos.trans hs.1, hs.2.trans_le (inv_le_one_of_one_le₀ ht2_ge1)⟩))
  have hs_pos : 0 < s := ha_pos.trans hs.1
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_pos _).le
    (Real.rpow_pos_of_pos hs_pos _).le)
  · have hpow : b ^ (β - 1) ≤ s ^ (β - 1) := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg (ha_pos.trans hab).le,
        Real.rpow_neg hs_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hs_pos _)
        (Real.rpow_le_rpow hs_pos.le hs.2.le (by linarith))
    rwa [hb_eq, ← Real.rpow_mul habs_pos.le, show -(2 : ℝ) * (β - 1) = 2 - 2 * β by ring] at hpow
  · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hmul : s * t ^ 2 ≤ 1 := by
      simpa [b, inv_mul_cancel₀ ht2_pos.ne'] using mul_le_mul_of_nonneg_right hs.2.le ht2_pos.le
    linarith

private lemma integral_norm_charFun_sq_mul_gaussian (μ₀ : Measure ℝ) [IsFiniteMeasure μ₀]
    {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ, ‖charFun μ₀ t‖ ^ 2 * Real.exp (-(s * t ^ 2 / 2)) =
      Real.sqrt (2 * π) * s ^ (-(1 / 2 : ℝ)) *
        ∫ x : ℝ, (∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂μ₀) ∂μ₀ := by
  have hchar_sq : ∀ t : ℝ, ((‖charFun μ₀ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, Complex.exp (Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) ∂(μ₀.prod μ₀) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg, charFun_apply_real,
      charFun_apply_real, ← integral_prod_mul
        (f := fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (g := fun y : ℝ ↦ Complex.exp (((-t : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  let F : ℝ → ℝ × ℝ → ℂ := fun t p ↦ Complex.exp (Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) *
    Complex.exp (-((s / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
  have hF_int : Integrable (uncurry F) (volume.prod (μ₀.prod μ₀)) :=
    ((integrable_exp_neg_mul_sq (half_pos hs)).mul_prod
      (integrable_const (1 : ℝ) (μ := μ₀.prod μ₀))).mono'
      (by dsimp [uncurry, F]; fun_prop) (ae_of_all _ fun q ↦ by
        dsimp [uncurry, F]; rw [norm_mul, show Complex.I * (q.1 : ℂ) * ((q.2.1 - q.2.2 : ℝ) : ℂ) =
            ((q.1 * (q.2.1 - q.2.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
          show -((s / 2 : ℝ) : ℂ) * (q.1 : ℂ) ^ 2 = ((-(s / 2) * q.1 ^ 2 : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_exp, Complex.ofReal_re])
  have hinner_eval : ∀ p : ℝ × ℝ, ∫ t : ℝ, F t p = (((Real.sqrt (2 * π) * s ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((p.1 - p.2) ^ 2 / (2 * s)))) : ℝ) : ℂ) := fun p ↦ by
    have hfg := fourierIntegral_gaussian (b := ((s / 2 : ℝ) : ℂ)) (by simp [hs])
      ((p.1 - p.2 : ℝ) : ℂ)
    rw [show (fun t : ℝ ↦ F t p) = fun t : ℝ ↦
      Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-((s / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) by ext t; dsimp [F]; congr 2; ring, hfg]
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hpow_c : (((2 * π / s : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        (((2 * π / s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by positivity : 0 ≤ 2 * π / s) (1 / 2 : ℝ)]
    rw [show (π : ℂ) / ((s / 2 : ℝ) : ℂ) = ((2 * π / s : ℝ) : ℂ) by push_cast; field_simp [hs_c],
      show -(((p.1 - p.2 : ℝ) : ℂ) ^ 2) / (4 * ((s / 2 : ℝ) : ℂ)) =
        ((-((p.1 - p.2) ^ 2 / (2 * s)) : ℝ) : ℂ) by push_cast; field_simp [hs_c]; ring,
      hpow_c, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le),
      ← Real.sqrt_eq_rpow, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, mul_assoc]
  have hcomplex_eq : (((∫ t : ℝ, ‖charFun μ₀ t‖ ^ 2 * Real.exp (-(s * t ^ 2 / 2))) : ℝ) : ℂ) =
      (((∫ p : ℝ × ℝ, Real.sqrt (2 * π) * s ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((p.1 - p.2) ^ 2 / (2 * s))) ∂(μ₀.prod μ₀)) : ℝ) : ℂ) := by
    change Complex.ofRealLI _ = Complex.ofRealLI _
    rw [← Complex.ofRealLI.integral_comp_comm, ← Complex.ofRealLI.integral_comp_comm]
    dsimp only [Complex.ofRealLI_apply]
    simp_rw [show ∀ t : ℝ, ((‖charFun μ₀ t‖ ^ 2 * Real.exp (-(s * t ^ 2 / 2)) : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, F t p ∂(μ₀.prod μ₀) from fun t ↦ by
        rw [Complex.ofReal_mul, hchar_sq t, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by
          dsimp [F]; rw [Complex.ofReal_exp]; congr 2; push_cast; ring), ← hinner_eval]
    exact integral_integral_swap hF_int
  have hgauss_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-((p.1 - p.2) ^ 2 / (2 * s)))) := by
    fun_prop
  rw [Complex.ofReal_injective hcomplex_eq, integral_const_mul, integral_prod]
  exact (integrable_const (1 : ℝ)).mono' hgauss_cont.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma shell_gaussian_integral_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) {N : ℕ} {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE : ∀ x ∈ E, ∀ m ≥ N, (μ (Metric.ball x ((2 : ℝ)⁻¹ ^ m))).toReal ≤
      ((2 : ℝ)⁻¹ ^ m) ^ (1 - β)) :
    ∃ C_N > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x : ℝ, (∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂(μ.restrict E))
        ∂(μ.restrict E) ≤ C_N * s ^ ((1 - β) / 2) := by
  have hball_all : ∀ x ∈ E, ∀ {r : ℝ}, 0 < r →
      (μ (Metric.closedBall x r)).toReal ≤ 4 * (2 : ℝ) ^ N * r ^ (1 - β) := fun x hx {r} hr ↦ by
    have h1β_pos : 0 < 1 - β := by linarith
    have h1β_le1 : 1 - β ≤ 1 := by linarith
    have h2_le : (2 : ℝ) ^ (1 - β) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two h1β_le1).trans_eq (Real.rpow_one 2)
    have h2r_le : (2 * r) ^ (1 - β) ≤ 2 * r ^ (1 - β) := by
      rw [Real.mul_rpow zero_le_two hr.le]
      exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_pos_of_pos hr _).le
    by_cases hrN : (2 : ℝ)⁻¹ ^ (N + 1) ≤ 2 * r
    · have h2N : ((2 : ℝ) ^ (N + 1)) ^ (1 - β) ≤ (2 : ℝ) ^ (N + 1) :=
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) h1β_le1).trans_eq
          (Real.rpow_one _)
      exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans
        ((show (1 : ℝ) = ((2 : ℝ) ^ (N + 1)) ^ (1 - β) * ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (1 - β) by
          rw [← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
            mul_inv_cancel₀ two_ne_zero, one_pow, Real.one_rpow]).trans_le
          ((mul_le_mul h2N ((Real.rpow_le_rpow (by positivity) hrN h1β_pos.le).trans h2r_le)
            (by positivity) (by positivity)).trans_eq (by rw [pow_succ]; ring)))
    · push Not at hrN
      obtain ⟨m, hle_r, hr_lt⟩ := exists_dyadic_bracket (mul_pos zero_lt_two hr)
        (hrN.trans_le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hmN : N ≤ m := by
        by_contra! hlt; linarith [pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          (by omega : m + 1 ≤ N + 1)]
      have h1N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
      exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun z hz ↦ by
        rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith)).trans
        ((hE x hx m hmN).trans (((show ((2 : ℝ)⁻¹ ^ m) ^ (1 - β) =
            2 ^ (1 - β) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (1 - β) by
          rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; rw [pow_succ]; ring).trans_le
          (mul_le_mul h2_le ((Real.rpow_le_rpow (by positivity) hle_r h1β_pos.le).trans h2r_le)
            (by positivity) zero_le_two)).trans (by nlinarith [Real.rpow_pos_of_pos hr (1 - β)])))
  set μE := μ.restrict E; set q₀ : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hq₀_pos : 0 < q₀ := Real.exp_pos _
  have hq₀_lt1 : q₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum_geom : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * q₀ ^ k) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hq₀_pos.le]; exact hq₀_lt1)).add
      (summable_geometric_of_lt_one hq₀_pos.le hq₀_lt1)).congr fun k ↦ by ring
  set S₀ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * q₀ ^ k
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le (by positivity)
    (hsum_geom.le_tsum 0 fun _ _ ↦ by positivity)
  set C_N : ℝ := 4 * (2 : ℝ) ^ N * S₀
  refine ⟨C_N, by positivity, fun s ⟨hs0, _⟩ ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hinner_le : ∀ x ∈ E,
      ∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂μE ≤ C_N * s ^ ((1 - β) / 2) := fun x hx ↦ by
    let B : ℕ → Set ℝ := fun k ↦ Metric.closedBall x (((k : ℝ) + 1) * Real.sqrt s)
    have hg_cont : Continuous (fun y : ℝ ↦ Real.exp (-((x - y) ^ 2 / (2 * s)))) := by fun_prop
    have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-((x - y) ^ 2 / (2 * s)))) μE :=
      (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hpt : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-((x - y) ^ 2 / (2 * s)))) ≤
        ∑' k : ℕ, (B k).indicator (fun _ ↦ ENNReal.ofReal (q₀ ^ k)) y := fun y ↦ by
      let k : ℕ := ⌊dist y x / Real.sqrt s⌋₊
      have hyB : y ∈ B k := mem_closedBall.mpr
        ((div_lt_iff₀ hsqrt_pos).mp (Nat.lt_floor_add_one (dist y x / Real.sqrt s))).le
      have h1 : (k : ℝ) * Real.sqrt s ≤ |x - y| := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (le_div_iff₀ hsqrt_pos).mp (Nat.floor_le (div_nonneg dist_nonneg hsqrt_pos.le))
      have hsq : (k : ℝ) ^ 2 * s ≤ (x - y) ^ 2 := by
        nlinarith [mul_self_le_mul_self (by positivity) h1, Real.sq_sqrt hs0.le, sq_abs (x - y)]
      have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · simp [hk0]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          nlinarith
      have hexp : Real.exp (-((x - y) ^ 2 / (2 * s))) ≤ q₀ ^ k := by
        rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
        have hdiv := (by linarith : (k : ℝ) / 2 ≤ (k : ℝ) ^ 2 / 2).trans
          ((by field_simp [hs0.ne'] : (k : ℝ) ^ 2 / 2 = ((k : ℝ) ^ 2 * s) / (2 * s)).trans_le
            (div_le_div_of_nonneg_right hsq (by positivity)))
        linarith
      exact ((ENNReal.ofReal_le_ofReal hexp).trans_eq
        (indicator_of_mem hyB fun _ : ℝ ↦ ENNReal.ofReal (q₀ ^ k)).symm).trans
        (_root_.le_tsum (fun j : ℕ ↦ (B j).indicator (fun _ ↦ ENNReal.ofReal (q₀ ^ j)) y) k)
    have hlint : ENNReal.ofReal (∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂μE) ≤
        ENNReal.ofReal (C_N * s ^ ((1 - β) / 2)) := by
      have hB_meas : ∀ k : ℕ, MeasurableSet (B k) :=
        fun _ ↦ Metric.isClosed_closedBall.measurableSet
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_tsum fun k ↦
        ((measurable_const (a := ENNReal.ofReal (q₀ ^ k))).indicator (hB_meas k)).aemeasurable]
      have hterm : ∀ k : ℕ, ∫⁻ y, (B k).indicator (fun _ ↦ ENNReal.ofReal (q₀ ^ k)) y ∂μE ≤
          ENNReal.ofReal ((4 * (2 : ℝ) ^ N * s ^ ((1 - β) / 2)) * (((k : ℝ) + 1) * q₀ ^ k)) :=
        fun k ↦ by
          rw [lintegral_indicator_const (hB_meas k),
            ← ENNReal.ofReal_toReal (measure_ne_top μE (B k)), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := (ENNReal.toReal_mono (measure_ne_top μ _)
            (Measure.restrict_le_self (s := E) (B k))).trans (hball_all x hx (by positivity))
          have hpow_k : (((k : ℝ) + 1) * Real.sqrt s) ^ (1 - β) ≤
              ((k : ℝ) + 1) * s ^ ((1 - β) / 2) := by
            rw [Real.mul_rpow (by positivity) hsqrt_pos.le, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hs0.le, show (1 / 2 : ℝ) * (1 - β) = (1 - β) / 2 by ring]
            exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
              (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).trans_eq
              (Real.rpow_one _)) (Real.rpow_pos_of_pos hs0 _).le
          exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hpow_k
            (by positivity))) (by positivity)).trans_eq (by ring)
      refine (_root_.tsum_le_tsum hterm).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (hsum_geom.mul_left _), tsum_mul_left]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  have hprod_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-((p.1 - p.2) ^ 2 / (2 * s)))) := by
    fun_prop
  have houter_int : Integrable
      (fun x : ℝ ↦ ∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂μE) μE :=
    ((integrable_const (1 : ℝ) (μ := μE.prod μE)).mono' hprod_cont.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).integral_prod_left
  refine (integral_mono_ae houter_int (integrable_const _)
    ((ae_restrict_mem hE_meas).mono hinner_le)).trans ?_
  rw [integral_const, Measure.real, smul_eq_mul]
  have hle1 : (μE Set.univ).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [Measure.restrict_apply_univ, ENNReal.ofReal_one]; exact prob_le_one)
  exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)

private lemma integrable_norm_charFun_conv_sq_of_shell {μN ν : Measure ℝ} [IsFiniteMeasure μN]
    [IsProbabilityMeasure ν] {α β C C_N : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hβα : β ≤ α)
    (hC_N : 0 < C_N) (hν_dec : ∀ t : ℝ, t ≠ 0 → ‖charFun ν t‖ ≤ C * |t| ^ (-α))
    (hshell : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x : ℝ, (∫ y : ℝ, Real.exp (-((x - y) ^ 2 / (2 * s))) ∂μN) ∂μN ≤
        C_N * s ^ ((1 - β) / 2)) :
    Integrable (fun t : ℝ ↦ ‖charFun (μN ∗ ν) t‖ ^ 2) volume := by
  set c₀ : ℝ := Real.exp (-(1 / 2 : ℝ)) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have htail_meas : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (‖charFun μN t‖ ^ 2 * |t| ^ (-2 * β))) := by fun_prop
  have htail_lt_top : ∫⁻ t in {t : ℝ | 1 ≤ |t|},
      ENNReal.ofReal (‖charFun μN t‖ ^ 2 * |t| ^ (-2 * β)) ∂volume < ⊤ := by
    let H : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ENNReal.ofReal (s ^ (β - 1)) *
      ENNReal.ofReal (‖charFun μN t‖ ^ 2 * Real.exp (-(s * t ^ 2 / 2)))
    have hH_meas : Measurable (uncurry H) := by dsimp [uncurry, H]; fun_prop
    have hptwise : ∀ t ∈ {t : ℝ | 1 ≤ |t|},
        ENNReal.ofReal c₀ * ENNReal.ofReal (‖charFun μN t‖ ^ 2 * |t| ^ (-2 * β)) ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) 1, H t s ∂volume := fun t ht ↦ by
      calc ENNReal.ofReal c₀ * ENNReal.ofReal (‖charFun μN t‖ ^ 2 * |t| ^ (-2 * β))
          = ENNReal.ofReal (‖charFun μN t‖ ^ 2) * ENNReal.ofReal (c₀ * |t| ^ (-2 * β)) := by
            rw [← ENNReal.ofReal_mul hc₀_pos.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (‖charFun μN t‖ ^ 2) * ∫⁻ s in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (s ^ (β - 1) * Real.exp (-(s * t ^ 2 / 2))) ∂volume :=
            mul_le_mul_right (rpow_le_lintegral_Ioo_heat hβ1 ht) _
        _ = ∫⁻ s in Set.Ioo (0 : ℝ) 1, H t s ∂volume := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            dsimp [H]; rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le]; congr 1; ring
    have hs_bound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫⁻ t : ℝ, H t s ∂volume ≤
        ENNReal.ofReal (Real.sqrt (2 * π) * C_N * s ^ (β / 2 - 1)) := fun s hs ↦ by
      dsimp [H]; rw [lintegral_const_mul _ (by fun_prop)]
      have hint_ts : Integrable
          (fun t : ℝ ↦ ‖charFun μN t‖ ^ 2 * Real.exp (-(s * t ^ 2 / 2))) volume :=
        ((integrable_exp_neg_mul_sq (half_pos hs.1)).const_mul ((μN.real Set.univ) ^ 2)).mono'
          ((stronglyMeasurable_charFun.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (by positivity),
              show -(s * t ^ 2 / 2) = -(s / 2) * t ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le t) 2) (Real.exp_pos _).le)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ts (ae_of_all _ fun _ ↦ by positivity),
        integral_norm_charFun_sq_mul_gaussian μN hs.1]
      refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hshell s hs)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hs.1 _).le)))
        zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le]; congr 1
      calc s ^ (β - 1) * (Real.sqrt (2 * π) * s ^ (-(1 / 2 : ℝ)) * (C_N * s ^ ((1 - β) / 2)))
          = Real.sqrt (2 * π) * C_N *
              (s ^ (β - 1) * s ^ (-(1 / 2 : ℝ)) * s ^ ((1 - β) / 2)) := by ring
        _ = Real.sqrt (2 * π) * C_N * s ^ (β / 2 - 1) := by
            rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1]; congr 2; ring
    have hIoo_fin : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (2 * π) * C_N * s ^ (β / 2 - 1)) ∂volume < ⊤ := by
      have hint_c := (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := β / 2 - 1) (by linarith))).mono_set
          Set.Ioo_subset_Ioc_self).const_mul (Real.sqrt (2 * π) * C_N)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_c
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
          mul_nonneg (by positivity) (Real.rpow_pos_of_pos hs.1 _).le)]
      exact ENNReal.ofReal_lt_top
    have hmul_lt : ENNReal.ofReal c₀ * ∫⁻ t in {t : ℝ | 1 ≤ |t|},
        ENNReal.ofReal (‖charFun μN t‖ ^ 2 * |t| ^ (-2 * β)) ∂volume < ⊤ := by
      rw [← lintegral_const_mul _ htail_meas]
      exact ((setLIntegral_mono' (measurableSet_Ici.preimage continuous_abs.measurable)
        hptwise).trans ((setLIntegral_le_lintegral _ _).trans_eq
          (lintegral_lintegral_swap hH_meas.aemeasurable))).trans_lt
        ((setLIntegral_mono' measurableSet_Ioo hs_bound).trans_lt hIoo_fin)
    by_contra hge_top
    rw [top_le_iff.mp (le_of_not_gt hge_top),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  have hmeas_conv : AEStronglyMeasurable (fun t : ℝ ↦ ‖charFun (μN ∗ ν) t‖ ^ 2) volume :=
    (stronglyMeasurable_charFun.norm.pow 2).aestronglyMeasurable
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ ‖charFun (μN ∗ ν) t‖ ^ 2)
      (Set.Icc (-1 : ℝ) 1) volume :=
    Integrable.mono'
      (integrableOn_const (C := ((μN ∗ ν).real Set.univ) ^ 2) (hs := by simp [Real.volume_Icc]))
      hmeas_conv.restrict (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le t) 2)
  have hint_compl : IntegrableOn (fun t : ℝ ↦ ‖charFun (μN ∗ ν) t‖ ^ 2)
      (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
    refine ⟨hmeas_conv.restrict, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr ?_⟩
    have hsub_tail : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ {t : ℝ | 1 ≤ |t|} := fun t ht ↦ by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at ht
      exact le_abs.mpr (ht.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl h.le))
    refine ((lintegral_mono_set hsub_tail).trans ?_).trans_lt
      (ENNReal.mul_lt_top (a := ENNReal.ofReal (C ^ 2)) ENNReal.ofReal_lt_top htail_lt_top)
    rw [← lintegral_const_mul _ htail_meas]
    refine setLIntegral_mono' (measurableSet_Ici.preimage continuous_abs.measurable) fun t ht ↦ ?_
    have ht1 : 1 ≤ |t| := ht
    have hν_sq : ‖charFun ν t‖ ^ 2 ≤ C ^ 2 * |t| ^ (-2 * β) :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (hν_dec t (abs_pos.mp (zero_lt_one.trans_le ht1))) 2).trans
        ((by rw [mul_pow, ← Real.rpow_natCast (|t| ^ (-α)), ← Real.rpow_mul (abs_nonneg t)]
             congr 2; push_cast; ring : (C * |t| ^ (-α)) ^ 2 = C ^ 2 * |t| ^ (-2 * α)).trans_le
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (sq_nonneg C)))
    rw [← ENNReal.ofReal_mul (sq_nonneg C)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [charFun_conv, norm_mul, mul_pow]
    exact (mul_le_mul_of_nonneg_left hν_sq (sq_nonneg _)).trans_eq (by ring)
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact hint_Icc.union hint_compl

/-- **Shmerkin–Solomyak Convolution Theorem (`Lemma 4.3(i)`)**: if $\mu, \nu$ are Borel probability
measures on $\mathbb{R}$ such that $\underline{\dim}_{\mathrm{H}}(\mu) = 1$ and $\nu$ has
polynomial Fourier decay (`HasPolynomialFourierDecay ν`), then their convolution $\mu * \nu$ is
absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_conv_of_lowerMeasureHausdorffDim_eq_one_of_hasPolynomialFourierDecay
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdim : lowerMeasureHausdorffDim μ = 1) (hdec : HasPolynomialFourierDecay ν) :
    (μ ∗ ν) ≪ volume := by
  obtain ⟨α, hα, C, _, hν_dec⟩ := hdec
  set β : ℝ := min α (1 / 4)
  have hβ0 : 0 < β := lt_min hα (by norm_num)
  have hβ1 : β ≤ 1 / 4 := min_le_right _ _
  have hβα : β ≤ α := min_le_left _ _
  let E : ℕ → Set ℝ := fun N ↦ {x : ℝ | ∀ m ≥ N,
    (μ (Metric.ball x ((2 : ℝ)⁻¹ ^ m))).toReal ≤ ((2 : ℝ)⁻¹ ^ m) ^ (1 - β)}
  have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
    rw [show E N = ⋂ (m : ℕ) (_ : N ≤ m),
      {x : ℝ | (μ (Metric.ball x ((2 : ℝ)⁻¹ ^ m))).toReal ≤ ((2 : ℝ)⁻¹ ^ m) ^ (1 - β)} by
      ext x; simp [E]]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Iic.preimage (ENNReal.measurable_toReal.comp
        (measurable_measure_ball μ ((2 : ℝ)⁻¹ ^ m)))
  have hae_union : μ (⋃ N : ℕ, E N)ᶜ = 0 := by
    have hae_dim : ∀ᵐ x ∂μ, ENNReal.ofReal 1 ≤ lowerPointwiseDim μ x :=
      (ofReal_le_lowerMeasureHausdorffDim_iff (μ := μ) zero_le_one).mp
        (by rw [ENNReal.ofReal_one, hdim])
    have htend_m : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun m ↦ pow_pos (by norm_num) m)
    refine ae_iff.mp (hae_dim.mono fun x hx ↦ ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| htend_m.eventually <|
      (ofReal_le_lowerPointwiseDim_iff ⟨1, zero_lt_one, measure_lt_top μ _⟩ 1).mp
        hx (1 - β) (by linarith)
    exact mem_iUnion.mpr ⟨N, fun m hm ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hN m hm)⟩
  have hac_N : ∀ N : ℕ, (μ.restrict (E N) ∗ ν) ≪ volume := fun N ↦ by
    obtain ⟨C_N, hC_N, hshell⟩ := shell_gaussian_integral_le hβ0 hβ1 (hE_meas N) fun _ hx ↦ hx
    exact absolutelyContinuous_of_integrable_norm_charFun_sq
      (integrable_norm_charFun_conv_sq_of_shell hβ0 hβ1 hβα hC_N hν_dec hshell)
  refine Measure.AbsolutelyContinuous.mk fun A hA hvolA ↦ ?_
  have hconv_apply : ∀ ξ : Measure ℝ,
      (ξ ∗ ν) A = ∫⁻ x : ℝ, (∫⁻ y : ℝ, A.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂ν) ∂ξ := fun ξ ↦ by
    rw [← lintegral_indicator_one hA,
      Measure.lintegral_conv (f := A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hA)]
  let G : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, A.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂ν
  have hG_meas : Measurable G :=
    ((measurable_const.indicator hA).comp measurable_add).lintegral_prod_right'
  have hN0 : ∀ N : ℕ, ∫⁻ x : ℝ, (E N).indicator G x ∂μ = 0 := fun N ↦ by
    rw [lintegral_indicator (hE_meas N), ← hconv_apply (μ.restrict (E N))]; exact (hac_N N) hvolA
  rw [hconv_apply μ, lintegral_congr_ae (show G =ᵐ[μ] (⋃ N : ℕ, E N).indicator G from
    ae_iff.mpr (measure_mono_null (t := (⋃ N : ℕ, E N)ᶜ)
      (fun _ hx hm ↦ hx (indicator_of_mem hm G).symm) hae_union))]
  have hle_sum : ∀ x : ℝ, (⋃ N : ℕ, E N).indicator G x ≤ ∑' N : ℕ, (E N).indicator G x :=
    fun x ↦ by
      by_cases hx : x ∈ ⋃ N : ℕ, E N
      · obtain ⟨N, hxN⟩ := mem_iUnion.mp hx
        rw [indicator_of_mem hx, ← indicator_of_mem hxN G]
        exact _root_.le_tsum (fun N : ℕ ↦ (E N).indicator G x) N
      · simp [hx]
  refine nonpos_iff_eq_zero.mp ((lintegral_mono hle_sum).trans ?_)
  rw [lintegral_tsum fun N ↦ (hG_meas.indicator (hE_meas N)).aemeasurable]; simp [hN0]

end ShmerkinSolomyakConvolution

end MeasureTheory
