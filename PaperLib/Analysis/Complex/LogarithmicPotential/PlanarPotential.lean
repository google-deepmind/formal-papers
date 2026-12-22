module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Logarithmic Potential Theory and Evans–Vasilesco Continuity

This module develops $L^2$ integrability, ball-average regularization, smooth approximation,
distributional Laplacian identities, the Evans–Vasilesco continuity principle, and equilibrium
identification for planar logarithmic potentials of compactly supported finite Borel measures
on `ℂ`.

## Main definitions

* `PaperLib.MeasureTheory.logNormBallAvg`: ball-average regularization of the planar logarithmic
  kernel $\zeta \mapsto \log \lVert \zeta - \xi \rVert$.

## Main results

* `PaperLib.MeasureTheory.integrableOn_sq_log_norm_ball` and
  `PaperLib.MeasureTheory.setIntegral_sq_log_norm_sub_le`: uniform $L^2$ bounds on balls for
  shifted logarithmic kernels `z ↦ Real.log ‖z - a‖`.
* `PaperLib.MeasureTheory.tendsto_setIntegral_abs_sub_of_l2_bound`: $L^1$ convergence on
  finite-measure sets from almost-everywhere convergence and a uniform $L^2$ bound.
* `PaperLib.MeasureTheory.continuous_logNormBallAvg`,
  `PaperLib.MeasureTheory.log_norm_le_logNormBallAvg`, and
  `PaperLib.MeasureTheory.setAverage_bochnerComplexLogPotential_eq`: continuity, subharmonicity,
  and Fubini representation of ball averages of planar logarithmic potentials.
* `PaperLib.MeasureTheory.exists_contDiff_hasCompactSupport_norm_sub_le`: uniform $C^\infty_c$
  approximation of compactly supported continuous functions on `ℂ`.
* `PaperLib.MeasureTheory.integral_laplacian_mul_neg_bochnerComplexLogPotential`: the
  distributional identity $(2\pi)^{-1} \int \Delta\varphi(z) (-U_\mu(z))\,dz = \int \varphi\,d\mu$.
* `PaperLib.MeasureTheory.evans_vasilesco_continuous`: continuity of a planar logarithmic potential
  from vanishing on the support together with upper semicontinuity at the support.
* `PaperLib.MeasureTheory.eq_distributional_laplacian_of_logPotential_eq_on_compl`: identification
  of a planar potential with a continuous nonnegative function agreeing with it outside its zero
  set and dominating its ball averages, together with the resulting distributional Laplacian
  formula.

## References

* T. Ransford, *Potential Theory in the Complex Plane*, London Mathematical Society Student Texts
  28, Cambridge University Press, 1995.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Grundlehren der mathematischen
  Wissenschaften 180, Springer-Verlag, 1972.

All results are proved under standard Lean axioms.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace ContDiffBump Convolution Pointwise Laplacian

namespace PaperLib.MeasureTheory

public section

/-! ### Uniform $L^2$ integrability of planar logarithmic kernels -/

private lemma mul_sq_log_le_of_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    r * (Real.log r) ^ 2 ≤ max 16 (R ^ 3) := by
  by_cases hr1 : r ≤ 1
  · let u : ℝ := Real.sqrt (Real.sqrt r)
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hu : 0 < u := Real.sqrt_pos.mpr hsr
    have hu2 : u ^ 2 = Real.sqrt r := Real.sq_sqrt hsr.le
    have hu4 : u ^ 4 = r := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt hr.le]
    have hlog_eq : -Real.log r = 4 * Real.log u⁻¹ := by
      rw [← hu4, Real.log_pow, Real.log_inv]; push_cast; ring
    have hsq_le : (Real.log r) ^ 2 ≤ (4 * u⁻¹) ^ 2 := by
      rw [← neg_sq]
      exact pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos hr.le hr1))
        (by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hu)]) 2
    have hsr_le : Real.sqrt r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
    refine le_trans ?_ (le_max_left 16 (R ^ 3))
    calc r * (Real.log r) ^ 2 ≤ u ^ 4 * (4 * u⁻¹) ^ 2 := by
          rw [hu4]; exact mul_le_mul_of_nonneg_left hsq_le hr.le
      _ = 16 * Real.sqrt r := by rw [← hu2]; field_simp [hu.ne']; ring
      _ ≤ 16 := by linarith
  · push Not at hr1
    have hlog : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr]
    refine le_trans ?_ (le_max_right 16 (R ^ 3))
    calc r * (Real.log r) ^ 2 ≤ r ^ 3 := by
          have := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.log_nonneg hr1.le) hlog 2) hr.le
          linarith
      _ ≤ R ^ 3 := pow_le_pow_left₀ hr.le hrR.le 3

/-- The squared logarithmic kernel `z ↦ (Real.log ‖z‖) ^ 2` is integrable on every ball
centered at the origin in `ℂ`. -/
theorem integrableOn_sq_log_norm_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (Real.log ‖z‖) ^ 2) (Metric.ball 0 R) volume := by
  refine ⟨((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable,
    ?_⟩
  by_cases hR : R ≤ 0
  · simp [Metric.ball_eq_empty.mpr hR, HasFiniteIntegral]
  push Not at hR
  rw [HasFiniteIntegral]
  have h_eq : ∫⁻ z in Metric.ball (0 : ℂ) R, ‖(Real.log ‖z‖) ^ 2‖ₑ =
      ∫⁻ z : ℂ, (Metric.ball (0 : ℂ) R).indicator
        (fun z ↦ ENNReal.ofReal ((Real.log ‖z‖) ^ 2)) z := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R <;> simp [hz, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [h_eq, ← Complex.lintegral_comp_polarCoord_symm]
  have hbound : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) R).indicator
        (fun z ↦ ENNReal.ofReal ((Real.log ‖z‖) ^ 2)) (Complex.polarCoord.symm p) ≤
      ∫⁻ _ in (Ioo (0 : ℝ) R) ×ˢ (Ioo (-Real.pi) Real.pi), ENNReal.ofReal (max 16 (R ^ 3)) := by
    rw [← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [indicator_of_mem hp]
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
      by_cases hpR : p.1 < R
      · have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hpR
        rw [indicator_of_mem hmem, indicator_of_mem (⟨⟨hp1, hpR⟩, hp.2⟩ :
            p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi), smul_eq_mul,
          ← ENNReal.ofReal_mul hp1.le, hnorm]
        exact ENNReal.ofReal_le_ofReal (mul_sq_log_le_of_pos hp1 hpR)
      · have hnmem : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hpR
        rw [indicator_of_notMem hnmem, smul_zero]; exact bot_le
    · rw [indicator_of_notMem hp]; exact bot_le
  refine hbound.trans_lt ?_
  rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Uniform $L^2$ bound on `Metric.ball 0 R` for shifted logarithmic kernels
`z ↦ (Real.log ‖z - a‖) ^ 2` with `‖a‖ ≤ S`. -/
theorem setIntegral_sq_log_norm_sub_le (R S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ S →
      IntegrableOn (fun z : ℂ ↦ (Real.log ‖z - a‖) ^ 2) (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball 0 R, (Real.log ‖z - a‖) ^ 2 ≤ C := by
  let R' : ℝ := max 0 R + max 0 S
  refine ⟨∫ z in Metric.ball (0 : ℂ) R', (Real.log ‖z‖) ^ 2,
    setIntegral_nonneg measurableSet_ball (fun _ _ ↦ sq_nonneg _), fun a ha ↦ ?_⟩
  have hsub : Metric.ball (-a) R ⊆ Metric.ball (0 : ℂ) R' := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w + a) - a‖ := by ring_nf
      _ ≤ ‖w + a‖ + ‖a‖ := norm_sub_le _ _
      _ < R + S := add_lt_add_of_lt_of_le hw ha
      _ ≤ R' := add_le_add (le_max_right _ _) (le_max_right _ _)
  have hint_big := integrableOn_sq_log_norm_ball R'
  have hpre : (fun z : ℂ ↦ z - a) ⁻¹' Metric.ball (-a) R = Metric.ball (0 : ℂ) R := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  have hmp : MeasurePreserving (fun z : ℂ ↦ z - a) volume volume :=
    measurePreserving_sub_right volume a
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding).mpr
      (hint_big.mono_set hsub)
  · rw [← hpre, hmp.setIntegral_preimage_emb (Homeomorph.subRight a).measurableEmbedding
      (fun w : ℂ ↦ (Real.log ‖w‖) ^ 2)]
    exact setIntegral_mono_set hint_big (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hz ↦ hsub hz)

private lemma abs_le_min_add_sq_div {x K : ℝ} (hK : 0 < K) :
    |x| ≤ min |x| K + x ^ 2 / K := by
  by_cases hx : |x| ≤ K
  · rw [min_eq_left hx]; linarith [div_nonneg (sq_nonneg x) hK.le]
  · push Not at hx
    have hsq : |x| ≤ x ^ 2 / K := by rw [le_div_iff₀ hK, ← sq_abs]; nlinarith [abs_nonneg x]
    linarith [le_min (abs_nonneg x) hK.le]

/-- On a finite-measure subset of `ℂ`, almost-everywhere convergence together with a uniform $L^2$
bound implies $L^1$ convergence. -/
theorem tendsto_setIntegral_abs_sub_of_l2_bound {s : Set ℂ}
    (hs_fin : volume s ≠ ⊤) {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {M : ℝ}
    (hfm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict s))
    (hgm : AEStronglyMeasurable g (volume.restrict s))
    (hfl2 : ∀ n, IntegrableOn (fun z ↦ (f n z) ^ 2) s volume ∧ ∫ z in s, (f n z) ^ 2 ≤ M)
    (hgl2 : IntegrableOn (fun z ↦ (g z) ^ 2) s volume)
    (hae : ∀ᵐ z ∂(volume.restrict s),
      Filter.Tendsto (fun n ↦ f n z) Filter.atTop (nhds (g z))) :
    Filter.Tendsto (fun n ↦ ∫ z in s, |f n z - g z|) Filter.atTop (nhds 0) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let B : ℝ := max 0 (2 * M + 2 * ∫ z in s, (g z) ^ 2)
  have hB : 0 ≤ B := le_max_left _ _
  let K : ℝ := (2 * B + 1) / ε
  have hK : 0 < K := div_pos (by linarith) hε
  have hBK : B / K < ε / 2 := by
    rw [div_lt_iff₀ hK]
    calc B < (2 * B + 1) / 2 := by linarith
      _ = ε / 2 * K := by dsimp [K]; field_simp [hε.ne']
  have habs_m : ∀ n, AEStronglyMeasurable (fun z ↦ |f n z - g z|) (volume.restrict s) :=
    fun n ↦ continuous_abs.comp_aestronglyMeasurable ((hfm n).sub hgm)
  have hmin_bound : ∀ n z, ‖min |f n z - g z| K‖ ≤ K := fun n z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK.le)]; exact min_le_right _ _
  have hmin_int : ∀ n, IntegrableOn (fun z ↦ min |f n z - g z| K) s volume := fun n ↦
    (integrable_const K).mono' ((habs_m n).inf aestronglyMeasurable_const)
      (Eventually.of_forall (hmin_bound n))
  have htrunc_tendsto : Tendsto (fun n ↦ ∫ z in s, min |f n z - g z| K) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in s, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (habs_m n).inf aestronglyMeasurable_const) (integrable_const K)
      (fun n ↦ Eventually.of_forall (hmin_bound n)) ?_
    filter_upwards [hae] with z hz
    have hsub : Tendsto (fun n ↦ |f n z - g z|) atTop (𝓝 0) := by
      simpa [sub_self, abs_zero] using (hz.sub_const (g z)).abs
    simpa [min_eq_left hK.le] using hsub.min (tendsto_const_nhds (x := K))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htrunc_tendsto) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have htail_int : IntegrableOn (fun z ↦ (2 * (f n z) ^ 2 + 2 * (g z) ^ 2) / K) s volume :=
    (((hfl2 n).1.const_mul 2).add (hgl2.const_mul 2)).div_const K
  have hpt : ∀ z, |f n z - g z| ≤
      min |f n z - g z| K + (2 * (f n z) ^ 2 + 2 * (g z) ^ 2) / K := fun z ↦ by
    linarith [abs_le_min_add_sq_div (x := f n z - g z) hK,
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (f n z + g z)] :
        (f n z - g z) ^ 2 ≤ 2 * (f n z) ^ 2 + 2 * (g z) ^ 2) hK.le]
  have hsum_int : IntegrableOn (fun z ↦ min |f n z - g z| K +
      (2 * (f n z) ^ 2 + 2 * (g z) ^ 2) / K) s volume := (hmin_int n).add htail_int
  have habs_int : IntegrableOn (fun z ↦ |f n z - g z|) s volume :=
    hsum_int.mono' (habs_m n) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt z)
  have hle := integral_mono habs_int hsum_int hpt
  rw [integral_add (hmin_int n) htail_int, integral_div,
    integral_add ((hfl2 n).1.const_mul 2) (hgl2.const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  have hdiv : (2 * (∫ z in s, (f n z) ^ 2) + 2 * ∫ z in s, (g z) ^ 2) / K ≤ B / K :=
    div_le_div_of_nonneg_right ((by linarith [(hfl2 n).2] :
      2 * (∫ z in s, (f n z) ^ 2) + 2 * ∫ z in s, (g z) ^ 2 ≤
        2 * M + 2 * ∫ z in s, (g z) ^ 2).trans (le_max_right _ _)) hK.le
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ le_min (abs_nonneg _) hK.le)] at h1
  linarith

/-! ### Ball-average logarithmic kernel -/

/-- The average of `ζ ↦ Real.log ‖ζ - ξ‖` over the open ball `Metric.ball 0 r` in `ℂ`. -/
noncomputable def logNormBallAvg (r : ℝ) (ξ : ℂ) : ℝ :=
  ⨍ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖

/-- Unfolding lemma for `logNormBallAvg`. -/
theorem logNormBallAvg_def (r : ℝ) (ξ : ℂ) :
    logNormBallAvg r ξ = ⨍ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖ := by rfl

private lemma volume_real_ball_complex (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball z r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  change r ^ 2 * Real.pi = Real.pi * r ^ 2; ring

private lemma measurable_log_norm_sub (a : ℂ) :
    Measurable (fun ζ : ℂ ↦ Real.log ‖ζ - a‖) :=
  Real.measurable_log.comp (continuous_norm.comp (continuous_id.sub continuous_const)).measurable

private lemma integrableOn_log_norm_sub_ball (r : ℝ) (a : ℂ) :
    IntegrableOn (fun ζ : ℂ ↦ Real.log ‖ζ - a‖) (Metric.ball 0 r) volume := by
  obtain ⟨_, _, hC⟩ := setIntegral_sq_log_norm_sub_le r ‖a‖
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ((integrable_const (1 : ℝ)).add (hC a le_rfl).1).mono'
    (measurable_log_norm_sub a).aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Real.log ‖ζ - a‖| - 1), sq_abs (Real.log ‖ζ - a‖)]

private lemma setIntegral_abs_log_norm_sub_le_of_sq {r C : ℝ} {a : ℂ}
    (hsq : IntegrableOn (fun z : ℂ ↦ (Real.log ‖z - a‖) ^ 2) (Metric.ball 0 r) volume ∧
      ∫ z in Metric.ball 0 r, (Real.log ‖z - a‖) ^ 2 ≤ C) :
    ∫ z in Metric.ball (0 : ℂ) r, |Real.log ‖z - a‖| ≤
      volume.real (Metric.ball (0 : ℂ) r) + C := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hle : ∫ w in Metric.ball (0 : ℂ) r, |Real.log ‖w - a‖| ≤
      ∫ w in Metric.ball (0 : ℂ) r, (1 + (Real.log ‖w - a‖) ^ 2) := by
    refine integral_mono (integrableOn_log_norm_sub_ball r a).abs
      ((integrable_const (1 : ℝ)).add hsq.1) (fun w ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Real.log ‖w - a‖| - 1), sq_abs (Real.log ‖w - a‖)]
  rw [integral_add (integrable_const 1) hsq.1, setIntegral_const, smul_eq_mul, mul_one] at hle
  linarith [hsq.2]

/-- For every `r : ℝ`, the ball-average logarithmic kernel `logNormBallAvg r` is continuous on `ℂ`
(being identically `0` for `r ≤ 0`). -/
theorem continuous_logNormBallAvg (r : ℝ) : Continuous (logNormBallAvg r) := by
  rw [continuous_iff_seqContinuous]
  intro u ξ hu
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ n, ‖u n‖ ≤ S := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu).subset_closedBall (0 : ℂ)
    exact ⟨C, fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨n, rfl⟩⟩
  obtain ⟨M, _, hM⟩ := setIntegral_sq_log_norm_sub_le r (max S ‖ξ‖)
  have hL1 : Tendsto (fun n ↦ ∫ ζ in Metric.ball (0 : ℂ) r,
      |Real.log ‖ζ - u n‖ - Real.log ‖ζ - ξ‖|) atTop (𝓝 0) := by
    refine tendsto_setIntegral_abs_sub_of_l2_bound measure_ball_lt_top.ne
      (fun n ↦ (measurable_log_norm_sub (u n)).aestronglyMeasurable)
      (measurable_log_norm_sub ξ).aestronglyMeasurable
      (fun n ↦ hM (u n) ((hS n).trans (le_max_left _ _)))
      (hM ξ (le_max_right _ _)).1 ?_
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ ξ)]
      with ζ hζ
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ))).tendsto.comp
      (tendsto_const_nhds.sub hu).norm
  have hInt_tendsto : Tendsto (fun n ↦ ∫ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - u n‖)
      atTop (𝓝 (∫ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL1
    rw [← integral_sub (integrableOn_log_norm_sub_ball r (u n))
      (integrableOn_log_norm_sub_ball r ξ), Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  simpa only [Function.comp_def, logNormBallAvg_def, setAverage_eq, smul_eq_mul] using
    hInt_tendsto.const_mul (volume.real (Metric.ball (0 : ℂ) r))⁻¹

/-- Subharmonicity of the logarithmic kernel: for `r > 0` and `ξ ≠ 0`,
`Real.log ‖ξ‖ ≤ logNormBallAvg r ξ`. -/
theorem log_norm_le_logNormBallAvg {r : ℝ} (hr : 0 < r) {ξ : ℂ} (hξ : ξ ≠ 0) :
    Real.log ‖ξ‖ ≤ logNormBallAvg r ξ := by
  let f : ℂ → ℝ := (Metric.ball (0 : ℂ) r).indicator (fun ζ ↦ Real.log ‖ζ - ξ‖)
  have hf_int : Integrable f volume :=
    (integrableOn_log_norm_sub_ball r ξ).integrable_indicator measurableSet_ball
  have hpolar : ∫ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖ =
      ∫ ρ in Ioi (0 : ℝ), ρ • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 ρ θ) := by
    rw [← integral_indicator measurableSet_ball]; exact hf_int.integral_eq_integral_circleMap 0
  have hcircle_ge : ∀ ρ ∈ Ioo (0 : ℝ) r,
      2 * Real.pi * Real.log ‖ξ‖ ≤ ∫ θ in -Real.pi..Real.pi, f (circleMap 0 ρ θ) := by
    intro ρ ⟨hρ0, hρr⟩
    have hfeq : ∀ θ : ℝ, f (circleMap 0 ρ θ) = Real.log ‖circleMap 0 ρ θ - ξ‖ := fun θ ↦
      indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right, abs_of_pos hρ0, hρr]) _
    simp_rw [hfeq]
    have hper : Function.Periodic (fun θ ↦ Real.log ‖circleMap 0 ρ θ - ξ‖) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [periodic_circleMap 0 ρ θ]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [hshift]
    have hca : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap 0 ρ θ - ξ‖ = Real.log ρ + Real.posLog (ρ⁻¹ * ‖(0 : ℂ) - ξ‖) := by
      simpa [Real.circleAverage_def, smul_eq_mul] using
        circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := (0 : ℂ)) (a := ξ) hρ0.ne'
    have hlog_le : Real.log ‖ξ‖ ≤ Real.log ρ + Real.posLog (ρ⁻¹ * ‖(0 : ℂ) - ξ‖) := by
      have h1 : Real.log (ρ⁻¹ * ‖ξ‖) ≤ Real.posLog (ρ⁻¹ * ‖ξ‖) := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      rw [zero_sub, norm_neg]
      rw [Real.log_mul (inv_ne_zero hρ0.ne') (norm_ne_zero_iff.mpr hξ), Real.log_inv] at h1
      linarith
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr h2pi), hca]
    calc (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.log ‖ξ‖) = Real.log ‖ξ‖ := by field_simp [h2pi.ne']
      _ ≤ Real.log ρ + Real.posLog (ρ⁻¹ * ‖(0 : ℂ) - ξ‖) := hlog_le
  have hrad_int : IntegrableOn
      (fun ρ : ℝ ↦ ρ • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 ρ θ)) (Ioi 0) volume := by
    have hprod' : Integrable (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact TauCeti.integrableOn_comp_complexPolarCoord_symm_iff.mpr hf_int
    refine hprod'.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ _ ↦ ?_)
    dsimp only
    rw [integral_smul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_Ioc_eq_integral_Ioo]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [show Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ by
      simpa [zero_add] using TauCeti.add_polarCoord_symm_eq_circleMap 0 (ρ, θ)]
  have hlower_int : IntegrableOn
      (fun ρ : ℝ ↦ (Ioo (0 : ℝ) r).indicator (fun ρ ↦ ρ * (2 * Real.pi * Real.log ‖ξ‖)) ρ)
      (Ioi 0) volume :=
    (((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo).integrableOn
  have hmono := setIntegral_mono_on hlower_int hrad_int measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
    by_cases hρr : ρ < r
    · rw [indicator_of_mem (⟨hρ, hρr⟩ : ρ ∈ Ioo 0 r), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hcircle_ge ρ ⟨hρ, hρr⟩) hρ.le
    · rw [indicator_of_notMem (fun h : ρ ∈ Ioo 0 r ↦ hρr h.2), smul_eq_mul]
      have hzero : ∀ θ : ℝ, f (circleMap 0 ρ θ) = 0 := fun θ ↦
        indicator_of_notMem (by simp [Metric.mem_ball, dist_zero_right, abs_of_pos hρ, hρr]) _
      simp [hzero]
  have hcalc : ∫ ρ in Ioi (0 : ℝ),
      (Ioo (0 : ℝ) r).indicator (fun ρ ↦ ρ * (2 * Real.pi * Real.log ‖ξ‖)) ρ =
      Real.pi * r ^ 2 * Real.log ‖ξ‖ := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_mul_const, integral_id]; ring
  have hvol_pos : 0 < Real.pi * r ^ 2 := by positivity
  rw [logNormBallAvg_def, setAverage_eq, smul_eq_mul, volume_real_ball_complex 0 hr.le,
    ← mul_le_mul_iff_right₀ hvol_pos]
  calc Real.pi * r ^ 2 * Real.log ‖ξ‖
      ≤ ∫ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖ := by linarith [hpolar, hmono, hcalc]
    _ = Real.pi * r ^ 2 * ((Real.pi * r ^ 2)⁻¹ *
          ∫ ζ in Metric.ball (0 : ℂ) r, Real.log ‖ζ - ξ‖) := by field_simp [hvol_pos.ne']

/-- For every `z : ℂ` and `r : ℝ`, ball averages of `-bochnerComplexLogPotential μ` equal the
integral of `logNormBallAvg r (ξ - z)` against `μ` (both sides vanish for `r ≤ 0`). -/
theorem setAverage_bochnerComplexLogPotential_eq {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (z : ℂ) (r : ℝ) :
    ⨍ ζ in Metric.ball z r, (-bochnerComplexLogPotential μ ζ) =
      ∫ ξ, logNormBallAvg r (ξ - z) ∂μ := by
  simp_rw [bochnerComplexLogPotential_def, ← integral_neg, neg_neg]
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, _, hC⟩ := setIntegral_sq_log_norm_sub_le r (max 0 S + ‖z‖)
  have hmeas_prod : Measurable (Function.uncurry fun ζ ξ : ℂ ↦ Real.log ‖ζ - ξ‖) :=
    Real.measurable_log.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
  have hmp_z : MeasurePreserving (fun w : ℂ ↦ w + z) volume volume :=
    measurePreserving_add_right volume z
  have hpre_ball : (fun w : ℂ ↦ w + z) ⁻¹' Metric.ball z r = Metric.ball (0 : ℂ) r := by
    ext w; simp [Metric.mem_ball, dist_eq_norm]
  have hK_ae : ∀ᵐ ξ ∂μ, ξ ∈ K := by rw [ae_iff]; exact hμ
  have hprod_int : Integrable (Function.uncurry fun ζ ξ : ℂ ↦ Real.log ‖ζ - ξ‖)
      ((volume.restrict (Metric.ball z r)).prod μ) := by
    rw [integrable_prod_iff' hmeas_prod.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hK_ae] with ξ _
      have heq_fn : ((fun x : ℂ ↦ Function.uncurry (fun ζ ξ : ℂ ↦ Real.log ‖ζ - ξ‖) (x, ξ)) ∘
          fun w : ℂ ↦ w + z) = (fun w : ℂ ↦ Real.log ‖w - (ξ - z)‖) := by
        ext w; dsimp only [Function.comp_def, Function.uncurry]; congr 2; ring
      refine (hmp_z.integrableOn_comp_preimage (Homeomorph.addRight z).measurableEmbedding).mp ?_
      rw [hpre_ball, heq_fn]
      exact integrableOn_log_norm_sub_ball r (ξ - z)
    · refine (integrable_const (volume.real (Metric.ball (0 : ℂ) r) + C)).mono'
        hmeas_prod.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [hK_ae] with ξ hξ
      have hξ_norm : ‖ξ - z‖ ≤ max 0 S + ‖z‖ := by
        have hξS : ‖ξ‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hξ
        exact (norm_sub_le _ _).trans (by linarith [le_max_right 0 S])
      have heq_norm : ∫ ζ in Metric.ball z r, ‖Real.log ‖ζ - ξ‖‖ =
          ∫ w in Metric.ball (0 : ℂ) r, |Real.log ‖w - (ξ - z)‖| := by
        rw [← hmp_z.setIntegral_preimage_emb (Homeomorph.addRight z).measurableEmbedding,
          hpre_ball]
        refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
        rw [Real.norm_eq_abs]; congr 3; ring
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_norm]
      exact setIntegral_abs_log_norm_sub_le_of_sq (hC (ξ - z) hξ_norm)
  have hvol_eq : volume.real (Metric.ball z r) = volume.real (Metric.ball (0 : ℂ) r) := by
    simp [Measure.real, Complex.volume_ball]
  rw [setAverage_eq, smul_eq_mul, integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [logNormBallAvg_def, setAverage_eq, smul_eq_mul, hvol_eq]
  congr 1
  rw [← hmp_z.setIntegral_preimage_emb (Homeomorph.addRight z).measurableEmbedding, hpre_ball]
  refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  congr 2; ring

/-! ### Smooth compactly supported approximation on `ℂ` -/

private lemma uniformContinuous_of_continuous_hasCompactSupport {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) : UniformContinuous φ := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : ℂ)
  have huc_on := (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
    hφ.continuousOn
  have hzero : ∀ w : ℂ, R < ‖w‖ → φ w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hR h; rw [Metric.mem_ball, dist_zero_right] at this; linarith
  rw [Metric.uniformContinuous_iff]
  rw [Metric.uniformContinuousOn_iff] at huc_on
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc_on ε hε
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy_1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  by_cases hx : x ∈ Metric.closedBall (0 : ℂ) (R + 1)
  · by_cases hy : y ∈ Metric.closedBall (0 : ℂ) (R + 1)
    · exact hδ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
    · have hy_gt : R + 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have htri : ‖y‖ - ‖x‖ ≤ dist x y := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_sub_norm_le y x
      simpa [hzero x (by linarith), hzero y (by linarith)] using hε
  · have hx_gt : R + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have htri : ‖x‖ - ‖y‖ ≤ dist x y := by simpa [dist_eq_norm] using norm_sub_norm_le x y
    simpa [hzero x (by linarith), hzero y (by linarith)] using hε

/-- Every compactly supported continuous function on `ℂ` can be uniformly approximated by a
smooth compactly supported function. -/
theorem exists_contDiff_hasCompactSupport_norm_sub_le {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ z : ℂ, |φ z - ψ z| ≤ ε := by
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
  have hunif := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) one_pos)
    (uniformContinuous_of_continuous_hasCompactSupport hφ hsupp)
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨n, hn⟩ := (hunif ε hε).exists
  let ψ : ℂ → ℝ := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  refine ⟨ψ, (ρ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hφ.locallyIntegrable,
    ((isCompact_closedBall (0 : ℂ) (ρ n).rOut).add hsupp).of_isClosed_subset
      (isClosed_tsupport ψ) (ContDiffBump.tsupport_normed_convolution_subset (ρ n)),
    fun z ↦ by simpa [Real.dist_eq] using (hn z).le⟩

/-! ### Distributional Laplacian of the planar logarithmic potential -/

private lemma tsupport_laplacian_subset {φ : ℂ → ℝ} : tsupport (Δ φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have h0 : φ =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact hz (by simpa [InnerProductSpace.laplacian_const] using
    (InnerProductSpace.laplacian_congr_nhds h0).self_of_nhds)

/-- Distributional Laplacian identity for the planar logarithmic potential of a compactly
supported finite measure on `ℂ`. -/
theorem integral_laplacian_mul_neg_bochnerComplexLogPotential {μ : Measure ℂ}
    [IsFiniteMeasure μ] {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    (2 * Real.pi)⁻¹ * ∫ z : ℂ, Laplacian.laplacian φ z * (-bochnerComplexLogPotential μ z) =
      ∫ ζ : ℂ, φ ζ ∂μ := by
  have hΔ_cont : Continuous (Δ φ) := hφ.continuous_laplacian
  have hΔ_supp : HasCompactSupport (Δ φ) :=
    hsupp.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset
  obtain ⟨R, hR⟩ := hΔ_supp.isBounded.subset_ball (0 : ℂ)
  obtain ⟨M₀, hM₀⟩ := hΔ_supp.exists_bound_of_continuousOn hΔ_cont.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hM_bound : ∀ z : ℂ, ‖Δ φ z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ tsupport (Δ φ)
    · exact (hM₀ z hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact hM_nonneg
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, _, hC⟩ := setIntegral_sq_log_norm_sub_le R (max 0 S)
  have hmeas_prod : Measurable (Function.uncurry fun z ζ : ℂ ↦ Δ φ z * Real.log ‖z - ζ‖) :=
    (hΔ_cont.measurable.comp measurable_fst).mul
      (Real.measurable_log.comp
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable)
  have hpt_bound : ∀ ζ z : ℂ, ‖Δ φ z * Real.log ‖z - ζ‖‖ ≤
      (Metric.ball (0 : ℂ) R).indicator (fun z ↦ M * |Real.log ‖z - ζ‖|) z := fun ζ z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM_bound z) (abs_nonneg _)
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hR h)),
        zero_mul, norm_zero]
  have hprod_int : Integrable (Function.uncurry fun z ζ : ℂ ↦ Δ φ z * Real.log ‖z - ζ‖)
      (volume.prod μ) := by
    rw [integrable_prod_iff' hmeas_prod.aestronglyMeasurable]
    have hslice : ∀ ζ : ℂ, Integrable (fun z : ℂ ↦ Δ φ z * Real.log ‖z - ζ‖) volume := fun ζ ↦
      (IntegrableOn.integrable_indicator
        ((integrableOn_log_norm_sub_ball R ζ).abs.const_mul M) measurableSet_ball).mono'
        (hΔ_cont.aestronglyMeasurable.mul (measurable_log_norm_sub ζ).aestronglyMeasurable)
        (Eventually.of_forall (hpt_bound ζ))
    refine ⟨Eventually.of_forall hslice,
      (integrable_const (M * (volume.real (Metric.ball (0 : ℂ) R) + C))).mono'
        hmeas_prod.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_⟩
    filter_upwards [(by rw [ae_iff]; exact hμ : ∀ᵐ ζ ∂μ, ζ ∈ K)] with ζ hζ
    have hζS : ‖ζ‖ ≤ max 0 S :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hS hζ : ‖ζ‖ ≤ S).trans
        (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 := integral_mono (hslice ζ).norm
      (IntegrableOn.integrable_indicator
        ((integrableOn_log_norm_sub_ball R ζ).abs.const_mul M) measurableSet_ball)
      (hpt_bound ζ)
    rw [integral_indicator measurableSet_ball, integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_abs_log_norm_sub_le_of_sq (hC ζ hζS)) hM_nonneg)
  have hneg : ∀ z : ℂ, Δ φ z * (-bochnerComplexLogPotential μ z) =
      ∫ ζ, Δ φ z * Real.log ‖z - ζ‖ ∂μ := fun z ↦ by
    rw [bochnerComplexLogPotential_def, ← integral_neg, ← integral_const_mul]; simp
  simp_rw [hneg]
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  have hker : (2 * Real.pi)⁻¹ * ∫ z : ℂ, Δ φ z * Real.log ‖z - ζ‖ =
      -∫ z : ℂ, Δ φ z * TauCeti.planarNewtonianKernel (z - ζ) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [TauCeti.planarNewtonianKernel_def]; ring
  rw [hker, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ hsupp ζ, neg_neg]

/-! ### Evans–Vasilesco continuity principle and equilibrium identification -/

private lemma measure_singleton_eq_zero_of_notMem_support {μ : Measure ℂ} {z : ℂ}
    (hz : z ∉ μ.support) : μ {z} = 0 := by
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hz
  exact measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hU_nhds)) hU_zero

private lemma abs_log_le_of_bounds {r R x : ℝ} (hr : 0 < r) (hlo : r ≤ x) (hhi : x ≤ R) :
    |Real.log x| ≤ max |Real.log r| |Real.log R| := by
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log hr hlo, neg_abs_le (Real.log r),
      le_max_left |Real.log r| |Real.log R|],
    by linarith [Real.log_le_log (hr.trans_le hlo) hhi, le_abs_self (Real.log R),
      le_max_right |Real.log r| |Real.log R|]⟩

private lemma integrable_log_norm_sub_of_notMem_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) {z : ℂ} (hz : z ∉ μ.support) :
    Integrable (fun w : ℂ ↦ Real.log ‖z - w‖) μ := by
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hz
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hμ_ball : μ (Metric.ball z ρ) = 0 := measure_mono_null hball hU_zero
  have hae : ∀ᵐ w ∂μ, w ∈ K ∧ w ∉ Metric.ball z ρ := Filter.Eventually.and
    (by rw [ae_iff]; exact hμ) (by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ_ball)
  let M : ℝ := max |Real.log ρ| |Real.log (‖z‖ + max 0 S + ρ)|
  refine (integrable_const M).mono'
    (Real.measurable_log.comp
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    ?_
  filter_upwards [hae] with w ⟨hwK, hw_ball⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hw_ball
  have hwS : ‖w‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hwK
  rw [Real.norm_eq_abs]
  exact abs_log_le_of_bounds hρ_pos hw_ball
    ((norm_sub_le _ _).trans (by linarith [le_max_right 0 S]))

private lemma continuousAt_neg_bochnerComplexLogPotential_of_notMem_support
    {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∉ μ.support) :
    ContinuousAt (fun z : ℂ ↦ -bochnerComplexLogPotential μ z) z₀ := by
  have hneg : (fun z : ℂ ↦ -bochnerComplexLogPotential μ z) =
      (fun z : ℂ ↦ ∫ w, Real.log ‖z - w‖ ∂μ) := by
    ext z; rw [bochnerComplexLogPotential_def, ← integral_neg]; simp
  rw [hneg]
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hz₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hμ_ball : μ (Metric.ball z₀ r) = 0 := measure_mono_null hball hU_zero
  have hae : ∀ᵐ w ∂μ, w ∈ K ∧ w ∉ Metric.ball z₀ r := Filter.Eventually.and
    (by rw [ae_iff]; exact hμ) (by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ_ball)
  let M : ℝ := max |Real.log (r / 2)| |Real.log (‖z₀‖ + r / 2 + max 0 S + 1)|
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun z ↦
      (Real.measurable_log.comp
        (continuous_norm.comp
          (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr_pos)] with z hz
    filter_upwards [hae] with w ⟨hwK, hw_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hw_ball
    have htri : ‖z₀ - w‖ ≤ ‖z - z₀‖ + ‖z - w‖ := by
      rw [norm_sub_rev z z₀]
      simpa [sub_add_sub_cancel] using norm_add_le (z₀ - z) (z - w)
    have hwS : ‖w‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hwK
    have hz_le : ‖z‖ ≤ ‖z₀‖ + r / 2 := by linarith [norm_sub_norm_le z z₀]
    rw [Real.norm_eq_abs]
    exact abs_log_le_of_bounds (half_pos hr_pos) (by linarith)
      ((norm_sub_le _ _).trans (by linarith [le_max_right 0 S]))
  · filter_upwards [hae] with w ⟨_, hw_ball⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hw_ball
    exact ContinuousAt.log (by fun_prop) (hr_pos.trans_le hw_ball).ne'

private lemma atomless_and_integrable_of_extLogPotential_lt_top {μ : Measure ℂ}
    [IsFiniteMeasure μ] {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hlt : ∀ z ∈ μ.support, extLogPotentialℂ μ z < ⊤) :
    (∀ z : ℂ, μ {z} = 0) ∧ ∀ z : ℂ, Integrable (fun w : ℂ ↦ Real.log ‖z - w‖) μ := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ μ.support
    · exact ((extLogPotentialℂ_lt_top_iff hK hμ z).mp (hlt z hz)).1
    · exact measure_singleton_eq_zero_of_notMem_support hz
  · by_cases hz : z ∈ μ.support
    · simpa using ((extLogPotentialℂ_lt_top_iff hK hμ z).mp (hlt z hz)).2.neg
    · exact integrable_log_norm_sub_of_notMem_support hK hμ hz

/-- The Evans–Vasilesco continuity principle: if a compactly supported finite measure `μ` on `ℂ`
has extended logarithmic potential vanishing on `μ.support` and its negative Bochner logarithmic
potential is upper semicontinuous at `μ.support` with upper bound `0`, then
`z ↦ -bochnerComplexLogPotential μ z` is continuous on all of `ℂ`. -/
theorem evans_vasilesco_continuous {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hsupp : ∀ z ∈ μ.support, extLogPotentialℂ μ z = 0)
    (hupper : ∀ z₀ ∈ μ.support, ∀ ε > 0,
      ∀ᶠ z in nhds z₀, -bochnerComplexLogPotential μ z < ε) :
    Continuous (fun z : ℂ ↦ -bochnerComplexLogPotential μ z) := by
  have hsupp_K : μ.support ⊆ K :=
    Measure.support_subset_of_isClosed hK.isClosed (mem_ae_iff.mpr hμ)
  obtain ⟨hatomless, hint_all⟩ := atomless_and_integrable_of_extLogPotential_lt_top hK hμ
    fun z hz ↦ by rw [hsupp z hz]; exact EReal.coe_lt_top 0
  have hU_supp : ∀ z ∈ μ.support, -bochnerComplexLogPotential μ z = 0 := fun z hz ↦ by
    have hcoe := extLogPotentialℂ_eq_bochner_of_lt_top hK hμ
      (by rw [hsupp z hz]; exact EReal.coe_lt_top 0)
    rw [hsupp z hz] at hcoe
    have hb : bochnerComplexLogPotential μ z = 0 := by exact_mod_cast hcoe.symm
    simp [hb]
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ ∈ μ.support
  · rw [Metric.continuousAt_iff]
    intro ε hε
    rw [hU_supp z₀ hz₀]
    have hball_tendsto :
        Tendsto (fun n : ℕ ↦ μ (Metric.ball z₀ (2 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, Metric.ball z₀ (2 / ((n : ℝ) + 1))) = {z₀} := by
        ext z; simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
        refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h n ↦ by
          subst h; simp only [dist_self]; positivity⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / dist z z₀)
        have h2 : 2 / ((n : ℝ) + 1) < dist z z₀ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [(div_lt_iff₀ (dist_pos.mpr hne)).mp hn]
        linarith [h n]
      rw [← hatomless z₀, ← hinter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
        (fun _ _ hmn ↦ Metric.ball_subset_ball (by gcongr)) ⟨0, measure_ne_top μ _⟩
    have hreal_tendsto :
        Tendsto (fun n : ℕ ↦ Real.log 2 * μ.real (Metric.ball z₀ (2 / ((n : ℝ) + 1))))
          atTop (𝓝 0) := by
      simpa [Measure.real, Function.comp_def] using
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hball_tendsto).const_mul (Real.log 2)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal_tendsto) (ε / 2) (half_pos hε)
    let δ : ℝ := 1 / ((N : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_small : Real.log 2 * μ.real (Metric.ball z₀ (2 * δ)) < ε / 2 := by
      have h1 := hN N le_rfl
      rw [show 2 * δ = 2 / ((N : ℝ) + 1) by dsimp [δ]; ring]
      have hnn : 0 ≤ Real.log 2 * μ.real (Metric.ball z₀ (2 / ((N : ℝ) + 1))) :=
        mul_nonneg (Real.log_nonneg (by norm_num)) ENNReal.toReal_nonneg
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    let A : Set ℂ := Metric.ball z₀ (2 * δ)
    let μ₁ : Measure ℂ := μ.restrict A
    let μ₂ : Measure ℂ := μ.restrict Aᶜ
    have hμ₂_K : μ₂ Kᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_ball.compl]
      exact measure_mono_null inter_subset_left hμ
    have hz₀_not_μ₂ : z₀ ∉ μ₂.support := Measure.notMem_support_iff_exists.mpr
      ⟨A, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)), by
        change (μ.restrict Aᶜ) A = 0
        rw [Measure.restrict_apply measurableSet_ball, inter_compl_self, measure_empty]⟩
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
      (continuousAt_neg_bochnerComplexLogPotential_of_notMem_support hK hμ₂_K hz₀_not_μ₂)
      (ε / 4) (by linarith)
    obtain ⟨η', hη'_pos, hη'⟩ := Metric.eventually_nhds_iff.mp (hupper z₀ hz₀ ε hε)
    have hμ₁_supp_sub : μ₁.support ⊆ μ.support :=
      Measure.support_restrict_subset.trans inter_subset_right
    have hz₀_mem_μ₁ : z₀ ∈ μ₁.support := Measure.interior_inter_support
      ⟨by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by positivity), hz₀⟩
    have hμ₁_compact : IsCompact μ₁.support :=
      hK.of_isClosed_subset Measure.isClosed_support (hμ₁_supp_sub.trans hsupp_K)
    have hsplit : ∀ z : ℂ, -bochnerComplexLogPotential μ z =
        -bochnerComplexLogPotential μ₁ z + -bochnerComplexLogPotential μ₂ z := fun z ↦ by
      simp only [bochnerComplexLogPotential_def, ← integral_neg, neg_neg]
      exact (integral_add_compl measurableSet_ball (hint_all z)).symm
    refine ⟨min (η / 2) η', lt_min (half_pos hη_pos) hη'_pos, fun z hz ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    refine ⟨?_, hη' (lt_of_lt_of_le hz (min_le_right _ _))⟩
    obtain ⟨ζz, hζz_mem, hζz_min⟩ := hμ₁_compact.exists_isMinOn ⟨z₀, hz₀_mem_μ₁⟩
      (continuous_id.dist continuous_const).continuousOn
    have hz_lt_η2 : dist z z₀ < η / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    have hζz_lt_η : dist ζz z₀ < η := by
      have hmin0 : dist ζz z ≤ dist z₀ z := hζz_min hz₀_mem_μ₁
      rw [dist_comm z₀ z] at hmin0; linarith [dist_triangle ζz z z₀]
    have h1 := hη (hz_lt_η2.trans (half_lt_self hη_pos))
    have h2 := hη hζz_lt_η
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hμ₁_atom : ∀ x : ℂ, μ₁ {x} = 0 := fun x ↦ by
      rw [Measure.restrict_apply' measurableSet_ball]
      exact measure_mono_null inter_subset_left (hatomless x)
    have hU₁_le : -bochnerComplexLogPotential μ₁ ζz ≤
        Real.log 2 * μ.real (Metric.ball z₀ (2 * δ)) + (-bochnerComplexLogPotential μ₁ z) := by
      simp only [bochnerComplexLogPotential_def, ← integral_neg, neg_neg]
      have h1 : ∫ ζ, Real.log ‖ζz - ζ‖ ∂μ₁ ≤ ∫ ζ, (Real.log 2 + Real.log ‖z - ζ‖) ∂μ₁ := by
        refine integral_mono_ae (hint_all ζz).restrict
          ((integrable_const (Real.log 2)).add (hint_all z).restrict) ?_
        have hae : ∀ᵐ ζ ∂μ₁, ζ ∈ μ₁.support ∧ ζ ≠ z ∧ ζ ≠ ζz :=
          Filter.Eventually.and Measure.support_mem_ae (Filter.Eventually.and
            (by rw [ae_iff]; simpa using hμ₁_atom z) (by rw [ae_iff]; simpa using hμ₁_atom ζz))
        filter_upwards [hae] with ζ ⟨hζ_mem, hζ_z, hζ_ζz⟩
        have hmin : ‖ζz - z‖ ≤ ‖ζ - z‖ := by simpa [dist_eq_norm] using hζz_min hζ_mem
        have hadd : ‖ζz - ζ‖ ≤ ‖ζz - z‖ + ‖z - ζ‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζz - z) (z - ζ)
        rw [norm_sub_rev ζ z] at hmin
        rw [← Real.log_mul two_ne_zero (norm_pos_iff.mpr (sub_ne_zero.mpr hζ_z.symm)).ne']
        exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ζz.symm)) (by linarith)
      rw [integral_add (integrable_const (Real.log 2)) (hint_all z).restrict, integral_const,
        smul_eq_mul, mul_comm (μ₁.real univ)] at h1
      simpa [μ₁, A, Measure.real] using h1
    linarith [hsplit z, hsplit ζz, hU_supp ζz (hμ₁_supp_sub hζz_mem)]
  · exact continuousAt_neg_bochnerComplexLogPotential_of_notMem_support hK hμ hz₀

/-- Identification of a planar logarithmic potential agreeing with a continuous nonnegative
function `G` outside its compact zero set `K` and bounded above in ball averages by `G`,
together with the resulting distributional Laplacian formula. -/
theorem eq_distributional_laplacian_of_logPotential_eq_on_compl {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {G : ℂ → ℝ} (hG_cont : Continuous G)
    (hG_nonneg : ∀ z, 0 ≤ G z) (hK_compact : IsCompact {z : ℂ | G z = 0})
    (hμ_supp : μ.support ⊆ frontier {z : ℂ | G z = 0})
    (hU_compl : ∀ z : ℂ, G z ≠ 0 → -bochnerComplexLogPotential μ z = G z)
    (hU_avg : ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∫ ξ, logNormBallAvg r (ξ - z) ∂μ ≤ ⨍ ζ in Metric.ball z r, G ζ) :
    (∀ z : ℂ, -bochnerComplexLogPotential μ z = G z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ ζ, φ ζ ∂μ = (2 * Real.pi)⁻¹ * ∫ z : ℂ, Laplacian.laplacian φ z * G z := by
  let K : Set ℂ := {z : ℂ | G z = 0}
  have hfr_sub_K : frontier K ⊆ K := by
    rw [frontier, hK_compact.isClosed.closure_eq]; exact sdiff_subset
  have hμ_supp_K : μ.support ⊆ K := hμ_supp.trans hfr_sub_K
  have hμ_K : μ Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hμ_supp_K) (Measure.measure_compl_support (μ := μ))
  have hext_compl : ∀ z ∉ K, extLogPotentialℂ μ z ≤ 0 := fun z hz ↦ by
    have hz_supp : z ∉ μ.support := fun h ↦ hz (hμ_supp_K h)
    rw [extLogPotentialℂ_eq_bochner_of_integrable hK_compact hμ_K
      (measure_singleton_eq_zero_of_notMem_support hz_supp)
      (integrable_log_norm_sub_of_notMem_support hK_compact hμ_K hz_supp).neg,
      show bochnerComplexLogPotential μ z = -G z by linarith [hU_compl z hz]]
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr (hG_nonneg z))
  have hext_fr : ∀ z ∈ frontier K, extLogPotentialℂ μ z ≤ 0 := fun z hz ↦ by
    by_contra hpos; push Not at hpos
    obtain ⟨w, hw_nhds, hw_compl⟩ := (mem_closure_iff_nhds.mp (by rw [closure_compl]; exact hz.2))
      {w | (0 : EReal) < extLogPotentialℂ μ w}
      (lowerSemicontinuous_extLogPotentialℂ hK_compact hμ_K z 0 hpos)
    exact not_lt_of_ge (hext_compl w hw_compl) hw_nhds
  obtain ⟨hatomless, hint_all⟩ := atomless_and_integrable_of_extLogPotential_lt_top hK_compact hμ_K
    fun z hz ↦ (hext_fr z (hμ_supp hz)).trans_lt (EReal.coe_lt_top 0)
  have hU_le_G : ∀ z : ℂ, -bochnerComplexLogPotential μ z ≤ G z := fun z ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := z)) ε hε
    have hlog_avg_int : Integrable (fun ξ : ℂ ↦ logNormBallAvg δ (ξ - z)) μ := by
      have hcont : Continuous (fun ξ : ℂ ↦ logNormBallAvg δ (ξ - z)) :=
        (continuous_logNormBallAvg δ).comp (continuous_id.sub continuous_const)
      obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [(by rw [ae_iff]; exact hμ_K : ∀ᵐ ξ ∂μ, ξ ∈ K)] with ξ hξ; exact hM ξ hξ
    have hle_avg : -bochnerComplexLogPotential μ z ≤ ∫ ξ, logNormBallAvg δ (ξ - z) ∂μ := by
      rw [bochnerComplexLogPotential_def, ← integral_neg]; simp only [neg_neg]
      refine integral_mono_ae (hint_all z) hlog_avg_int ?_
      filter_upwards [(by rw [ae_iff]; simpa using hatomless z : ∀ᵐ ξ ∂μ, ξ ≠ z)] with ξ hξ
      rw [norm_sub_rev z ξ]; exact log_norm_le_logNormBallAvg hδ_pos (sub_ne_zero.mpr hξ)
    have havg_G : ⨍ ζ in Metric.ball z δ, G ζ ≤ G z + ε := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball z δ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hball_pos : 0 < volume.real (Metric.ball z δ) := by
        rw [volume_real_ball_complex z hδ_pos.le]; positivity
      have h1 := setIntegral_mono_on
        ((hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall z δ)).mono_set
          Metric.ball_subset_closedBall)
        (integrable_const (G z + ε) : IntegrableOn _ (Metric.ball z δ) volume)
        measurableSet_ball fun ζ hζ ↦ by
          have := hδ hζ; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      rw [setIntegral_const, smul_eq_mul] at h1
      rw [setAverage_eq, smul_eq_mul]
      calc (volume.real (Metric.ball z δ))⁻¹ * ∫ ζ in Metric.ball z δ, G ζ
          ≤ (volume.real (Metric.ball z δ))⁻¹ * (volume.real (Metric.ball z δ) * (G z + ε)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hball_pos.le)
        _ = G z + ε := by field_simp [hball_pos.ne']
    exact (hle_avg.trans (hU_avg z δ hδ_pos)).trans havg_G
  have hU_fr : ∀ z ∈ frontier K, -bochnerComplexLogPotential μ z = 0 := fun z hz ↦ by
    have hcoe := extLogPotentialℂ_eq_bochner_of_lt_top hK_compact hμ_K
      ((hext_fr z hz).trans_lt (EReal.coe_lt_top 0))
    have hb_le : bochnerComplexLogPotential μ z ≤ 0 := EReal.coe_nonpos.mp (hcoe ▸ hext_fr z hz)
    have hGz : G z = 0 := hfr_sub_K hz
    linarith [hU_le_G z]
  have hext_supp : ∀ z ∈ μ.support, extLogPotentialℂ μ z = 0 := fun z hz ↦ by
    rw [extLogPotentialℂ_eq_bochner_of_lt_top hK_compact hμ_K
      ((hext_fr z (hμ_supp hz)).trans_lt (EReal.coe_lt_top 0)),
      show bochnerComplexLogPotential μ z = 0 by linarith [hU_fr z (hμ_supp hz)]]
    simp
  have hU_cont : Continuous (fun z : ℂ ↦ -bochnerComplexLogPotential μ z) :=
    evans_vasilesco_continuous hK_compact hμ_K hext_supp fun z₀ hz₀ ε hε ↦ by
      have hGz₀ : G z₀ = 0 := hμ_supp_K hz₀
      filter_upwards [(isOpen_lt hG_cont continuous_const).mem_nhds
        (by simpa [hGz₀] using hε)] with z hz
      exact (hU_le_G z).trans_lt hz
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun z : ℂ ↦ -bochnerComplexLogPotential μ z) (interior K) := by
    refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume)
      (Ω := ⟨interior K, isOpen_interior⟩) hU_cont.continuousOn).mpr ?_
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hU_cont.locallyIntegrable.locallyIntegrableOn (interior K), fun φ ↦ ?_⟩
    have hlap := integral_laplacian_mul_neg_bochnerComplexLogPotential hK_compact hμ_K
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hint_φ : ∫ ζ, (φ : ℂ → ℝ) ζ ∂μ = 0 := integral_eq_zero_of_ae (by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with ζ hζ
      exact image_eq_zero_of_notMem_tsupport fun h ↦ (hμ_supp hζ).2 (φ.tsupport_subset h))
    rw [hint_φ] at hlap
    simpa [smul_eq_mul] using (mul_eq_zero.mp hlap).resolve_left (inv_ne_zero (by positivity))
  have hU_int : ∀ z ∈ interior K, -bochnerComplexLogPotential μ z = 0 := by
    have hfr_sub : frontier (interior K) ⊆ frontier K := fun x ⟨hx_cl, hx_nint⟩ ↦
      ⟨closure_mono interior_subset hx_cl, by simpa [interior_interior] using hx_nint⟩
    have hU_le0 := hharm.subharmonicOn.le_of_le_frontier isOpen_interior
      (hK_compact.isBounded.subset interior_subset) hU_cont.continuousOn
      (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) continuous_const.continuousOn
      (fun x hx ↦ le_of_eq (hU_fr x (hfr_sub hx)))
    have hneg_le0 := hharm.neg.subharmonicOn.le_of_le_frontier isOpen_interior
      (hK_compact.isBounded.subset interior_subset) hU_cont.neg.continuousOn
      (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) continuous_const.continuousOn
      (fun x hx ↦ by dsimp only [Pi.neg_apply]; rw [hU_fr x (hfr_sub hx), neg_zero])
    intro z hz
    have h2 := hneg_le0 z (subset_closure hz)
    dsimp only [Pi.neg_apply] at h2
    linarith [hU_le0 z (subset_closure hz)]
  have hU_eq_G : ∀ z : ℂ, -bochnerComplexLogPotential μ z = G z := fun z ↦ by
    by_cases hz : G z = 0
    · by_cases hz_int : z ∈ interior K
      · rw [hU_int z hz_int, hz]
      · rw [hU_fr z ⟨subset_closure hz, hz_int⟩, hz]
    · exact hU_compl z hz
  refine ⟨hU_eq_G, fun φ hφ hsupp ↦ ?_⟩
  rw [← integral_laplacian_mul_neg_bochnerComplexLogPotential hK_compact hμ_K hφ hsupp]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [hU_eq_G z]

end

end PaperLib.MeasureTheory
