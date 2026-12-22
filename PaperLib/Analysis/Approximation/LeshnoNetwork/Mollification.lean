module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Locally Bounded Mollification, Nonvanishing Derivatives, and Hyperplane-Slice Transfers

Foundational mollification and measure-theoretic estimates supporting the
Leshno–Lin–Pinkus–Schocken universal approximation theorem:

1. **$L^1_{\mathrm{loc}}(\mathbb{R})$ mollification**: convolution of any locally bounded Borel
   measurable activation $\sigma$ with shrinking smooth bumps `mollifierSeq σ n` converges in
   $L^1([-R, R])$, forcing `iteratedDeriv m (mollifierSeq σ n)` to be nonvanishing for every order
   $m$ whenever $\sigma$ is not almost everywhere equal to a polynomial.
2. **Hyperplane-slice Lebesgue bound and $L^r(\mu)$ Riemann-sum transfer**: bounds the Lebesgue
   measure of preimages $\{x \in [-B, B]^d : \langle w, x \rangle + b \in A\}$ and transfers
   $L^1$ Riemann-sum convergence of `mollifierSeq σ n` to $L^r(\mu)$ approximation of smooth
   mollified ridge atoms for any compactly supported finite measure $\mu \ll \mathrm{volume}$.

## Main declarations

* `ShallowNetwork.mollifierSeq`: convolution of `σ` with shrinking normalized smooth bumps.
* `ShallowNetwork.exists_mollifierSeq_kernel`: continuous nonnegative compactly supported kernel
  representation of `mollifierSeq`.
* `ShallowNetwork.contDiff_mollifierSeq`: smoothness (`C^∞`) of `mollifierSeq σ n`.
* `ShallowNetwork.exists_mollifierSeq_iteratedDeriv_ne_zero`: every order derivative is nonzero on
  some `mollifierSeq σ n` for locally bounded measurable a.e.-nonpolynomial `σ`.
* `ShallowNetwork.exists_ne_zero_of_ae_ne_polynomial`: a.e.-nonpolynomial functions cannot vanish
  identically.
* `ShallowNetwork.exists_eval_eLpNorm_sub_mollifier_ridge_lt`: $L^r(\mu)$ approximation of
  mollified ridge atoms by shallow networks with activation `σ`.

## References

* Oxana A. Manita, Mark A. Peletier, Jacobus W. Portegies, Jaron Sanders, Albert Senen-Cerda,
  *Universal Approximation in Dropout Neural Networks*, arXiv:2012.10351 (2020) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Interval Real

namespace ShallowNetwork

/-! ### Section 1: Mollification and nonvanishing derivatives -/

private def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ContDiffBump.shrinking one_pos n

/-- Convolution of `σ : ℝ → ℝ` with the `n`-th shrinking normalized smooth bump kernel. -/
def mollifierSeq (σ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (mollifierBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ

private lemma mollifierBump_rOut_le_one (n : ℕ) : (mollifierBump n).rOut ≤ 1 := by
  simpa [mollifierBump] using div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)

private lemma locallyIntegrable_of_measurable_locallyBounded {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M) :
    LocallyIntegrable σ volume := by
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  obtain ⟨M, hM⟩ := hσ_loc (|x| + 1)
  refine IntegrableOn.of_bound measure_closedBall_lt_top hσ_meas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
  rw [Real.norm_eq_abs]
  have htx : |t - x| ≤ 1 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
  have ht_abs : |t| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub t x]
  exact hM t (abs_le.mp ht_abs)

/-- Smoothness (`C^∞`) of the mollified activation `mollifierSeq σ n`. -/
theorem contDiff_mollifierSeq {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M) (n : ℕ) :
    ContDiff ℝ ∞ (mollifierSeq σ n) :=
  (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (mollifierBump n).contDiff_normed
    (locallyIntegrable_of_measurable_locallyBounded hσ_meas hσ_loc)

private lemma mollifierSeq_eq_intervalIntegral (σ : ℝ → ℝ) (n : ℕ) (u : ℝ) :
    mollifierSeq σ n u =
      ∫ y in (-(mollifierBump n).rOut)..(mollifierBump n).rOut,
        (mollifierBump n).normed volume y * σ (u - y) := by
  rw [intervalIntegral.integral_of_le (by linarith [(mollifierBump n).rOut_pos])]
  symm
  have hsupp :
      Function.support (fun y ↦ (mollifierBump n).normed volume y * σ (u - y)) ⊆
        Ioc (-(mollifierBump n).rOut) (mollifierBump n).rOut := fun y hy ↦ by
    have hb : y ∈ ball (0 : ℝ) (mollifierBump n).rOut :=
      (mollifierBump n).support_normed_eq.subset (left_ne_zero_of_mul hy)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb
    exact ⟨hb.1, hb.2.le⟩
  simpa [mollifierSeq, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by_contra fun h ↦ hy (hsupp h)

/-- Kernel representation of `mollifierSeq σ n`: there exist `r > 0` and a continuous nonnegative
function `φ : ℝ → ℝ` such that `mollifierSeq σ n u = ∫ y in -r..r, φ y * σ (u - y)` for all
`u : ℝ`. -/
theorem exists_mollifierSeq_kernel (σ : ℝ → ℝ) (n : ℕ) :
    ∃ (φ : ℝ → ℝ) (r : ℝ), 0 < r ∧ Continuous φ ∧ (∀ y : ℝ, 0 ≤ φ y) ∧
      ∀ u : ℝ, mollifierSeq σ n u = ∫ y in -r..r, φ y * σ (u - y) :=
  ⟨(mollifierBump n).normed volume, (mollifierBump n).rOut, (mollifierBump n).rOut_pos,
    ((mollifierBump n).contDiff_normed (n := (0 : ℕ∞))).continuous,
    (mollifierBump n).nonneg_normed, mollifierSeq_eq_intervalIntegral σ n⟩

private lemma integrable_indicator_Icc {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M) (A : ℝ) :
    Integrable ((Icc (-A) A).indicator σ) volume := by
  obtain ⟨M, hM⟩ := hσ_loc A
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  refine IntegrableOn.of_bound measure_Icc_lt_top hσ_meas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hM t ht

private lemma integrable_mollifier_prod {φ σR : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_nonneg : ∀ y, 0 ≤ φ y)
    (hφ_supp : HasCompactSupport φ) (hσR_meas : Measurable σR)
    (hσR_int : Integrable σR volume) :
    Integrable (fun p : ℝ × ℝ ↦ φ p.2 * |σR (p.1 - p.2) - σR p.1|) (volume.prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ φ p.2 * |σR (p.1 - p.2) - σR p.1|) :=
    (hφ_cont.measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp
        ((hσR_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hσR_meas.comp measurable_fst)))
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · have htr : Integrable (fun t : ℝ ↦ σR (t - y)) volume :=
      hσR_int.comp_sub_right y
    exact ((htr.sub hσR_int).abs).const_mul (φ y)
  · have hbdd : Integrable (fun y : ℝ ↦ φ y * (2 * ∫ t : ℝ, |σR t|)) volume :=
      (hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const _
    refine hbdd.mono' (hmeas.aestronglyMeasurable.prod_swap.norm.integral_prod_right')
      (Eventually.of_forall fun y ↦ ?_)
    have htr : Integrable (fun t : ℝ ↦ σR (t - y)) volume :=
      hσR_int.comp_sub_right y
    have hnn : ∀ t : ℝ, 0 ≤ φ y * |σR (t - y) - σR t| := fun t ↦
      mul_nonneg (hφ_nonneg y) (abs_nonneg _)
    have h1 : ∫ t : ℝ, ‖φ y * |σR (t - y) - σR t|‖ =
        φ y * ∫ t : ℝ, |σR (t - y) - σR t| := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _), integral_const_mul]
    have h2 : ∫ t : ℝ, |σR (t - y) - σR t| ≤ 2 * ∫ t : ℝ, |σR t| := by
      calc ∫ t : ℝ, |σR (t - y) - σR t|
          ≤ ∫ t : ℝ, (|σR (t - y)| + |σR t|) :=
            integral_mono (htr.sub hσR_int).abs (htr.abs.add hσR_int.abs) fun t ↦ abs_sub _ _
        _ = 2 * ∫ t : ℝ, |σR t| := by
            rw [integral_add htr.abs hσR_int.abs,
              integral_sub_right_eq_self (fun t ↦ |σR t|) y, two_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h1]
    exact mul_le_mul_of_nonneg_left h2 (hφ_nonneg y)

private lemma tendsto_integral_abs_mollifierSeq_sub {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M) (R : ℝ) :
    Tendsto (fun n ↦ ∫ t in Icc (-R) R, |mollifierSeq σ n t - σ t|) atTop (𝓝 0) := by
  have hR_le : R ≤ max R 0 := le_max_left R 0
  let R' : ℝ := max R 0
  let σR : ℝ → ℝ := (Icc (-R' - 1) (R' + 1)).indicator σ
  have hσR_meas : Measurable σR := hσ_meas.indicator measurableSet_Icc
  have hσR_int : Integrable σR volume := by
    simpa [σR, show (-R' - 1 : ℝ) = -(R' + 1) by ring] using
      integrable_indicator_Icc hσ_meas hσ_loc (R' + 1)
  let G : ℝ → ℝ := fun y ↦ ∫ t : ℝ, |σR (t - y) - σR t|
  have hG_tendsto : Tendsto G (𝓝 0) (𝓝 0) := by
    simpa [G, Real.norm_eq_abs, sub_zero] using
      hσR_int.tendsto_integral_norm_translate_sub (b := (0 : ℝ)) tendsto_id
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hG_tendsto (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  let φ : ℝ → ℝ := (mollifierBump n).normed volume
  have hφ_cont : Continuous φ := ((mollifierBump n).contDiff_normed (n := (0 : ℕ∞))).continuous
  have hφ_nonneg (y : ℝ) : 0 ≤ φ y := (mollifierBump n).nonneg_normed y
  have hφ_int : ∫ y : ℝ, φ y = 1 := (mollifierBump n).integral_normed
  have hφ_supp : HasCompactSupport φ := (mollifierBump n).hasCompactSupport_normed
  have hφ_rOut : (mollifierBump n).rOut < δ := by
    have hr : (mollifierBump n).rOut = 1 / ((n : ℝ) + 1) := by simp [mollifierBump]
    rw [hr, div_lt_iff₀ (by positivity)]
    have hmul : (n : ℝ) + 1 > 1 / δ :=
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)).trans (lt_add_one _)
    rw [mul_comm]
    exact (div_lt_iff₀ hδpos).mp hmul
  have hφ_rOut_le : (mollifierBump n).rOut ≤ 1 := mollifierBump_rOut_le_one n
  have hprod := integrable_mollifier_prod hφ_cont hφ_nonneg hφ_supp hσR_meas hσR_int
  have hpoint (t : ℝ) (ht : t ∈ Icc (-R) R) :
      |mollifierSeq σ n t - σ t| ≤ ∫ y : ℝ, φ y * |σR (t - y) - σR t| := by
    have htR' : t ∈ Icc (-R' - 1) (R' + 1) :=
      ⟨by linarith [ht.1, hR_le], by linarith [ht.2, hR_le]⟩
    have heq_y (y : ℝ) : φ y * σ (t - y) - φ y * σ t = φ y * (σR (t - y) - σR t) := by
      by_cases hy : y ∈ ball (0 : ℝ) (mollifierBump n).rOut
      · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hy
        have hty : t - y ∈ Icc (-R' - 1) (R' + 1) :=
          ⟨by linarith [ht.1, hR_le, hy.2, hφ_rOut_le],
           by linarith [ht.2, hR_le, hy.1, hφ_rOut_le]⟩
        dsimp only [σR]
        rw [indicator_of_mem hty, indicator_of_mem htR']; ring
      · have hφ0 : φ y = 0 := by
          by_contra hne; exact hy ((mollifierBump n).support_normed_eq.subset hne)
        simp [hφ0]
    have hi_sub : Integrable (fun y : ℝ ↦ φ y * (σR (t - y) - σR t)) volume := by
      obtain ⟨M, hM⟩ := hσ_loc (R' + 1)
      have hM_nonneg : 0 ≤ M := by
        have h0 : (0 : ℝ) ∈ Icc (-(R' + 1)) (R' + 1) :=
          ⟨by linarith [le_max_right R 0], by positivity⟩
        exact (abs_nonneg _).trans (hM 0 h0)
      have hσR_bdd (z : ℝ) : |σR z| ≤ M := by
        by_cases hz : z ∈ Icc (-R' - 1) (R' + 1)
        · dsimp only [σR]; rw [indicator_of_mem hz]; exact hM z ⟨by linarith [hz.1], hz.2⟩
        · dsimp only [σR]; rw [indicator_of_notMem hz, abs_zero]; exact hM_nonneg
      refine (hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const (2 * M) |>.mono'
        ((hφ_cont.measurable.mul ((hσR_meas.comp (measurable_const.sub measurable_id)).sub
          measurable_const)).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y)]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hσR_bdd (t - y), hσR_bdd t])) (hφ_nonneg y)
    have hi1 : Integrable (fun y : ℝ ↦ φ y * σ (t - y)) volume := by
      have heq_f : (fun y ↦ φ y * σ (t - y)) =
          fun y ↦ φ y * (σR (t - y) - σR t) + φ y * σ t :=
        funext fun y ↦ by linarith [heq_y y]
      rw [heq_f]
      exact hi_sub.add ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const (σ t))
    have hi2 : Integrable (fun y : ℝ ↦ φ y * σ t) volume :=
      (hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const (σ t)
    have hdiff : mollifierSeq σ n t - σ t = ∫ y : ℝ, φ y * (σR (t - y) - σR t) := by
      calc mollifierSeq σ n t - σ t
          = (∫ y : ℝ, φ y * σ (t - y)) - ∫ y : ℝ, φ y * σ t := by
              simp [mollifierSeq, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
                integral_mul_const, hφ_int, φ]
        _ = ∫ y : ℝ, (φ y * σ (t - y) - φ y * σ t) := (integral_sub hi1 hi2).symm
        _ = ∫ y : ℝ, φ y * (σR (t - y) - σR t) := integral_congr_ae (Eventually.of_forall heq_y)
    rw [hdiff]
    calc |∫ y : ℝ, φ y * (σR (t - y) - σR t)|
        ≤ ∫ y : ℝ, |φ y * (σR (t - y) - σR t)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : ℝ ↦ φ y * (σR (t - y) - σR t))
      _ = ∫ y : ℝ, φ y * |σR (t - y) - σR t| :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nonneg y)])
  have hlhs_int : IntegrableOn (fun t ↦ |mollifierSeq σ n t - σ t|) (Icc (-R) R) volume := by
    have hcd := (contDiff_mollifierSeq hσ_meas hσ_loc n).continuous
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd.continuousOn
    obtain ⟨M₂, hM₂⟩ := hσ_loc R
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (continuous_abs.measurable.comp (hcd.measurable.sub hσ_meas)).aestronglyMeasurable
      (M₁ + M₂) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans
      (add_le_add (by simpa [Real.norm_eq_abs] using hM₁ t ht) (hM₂ t ht))
  have hrhs_int : Integrable (fun t : ℝ ↦ ∫ y : ℝ, φ y * |σR (t - y) - σR t|) volume :=
    ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).2.congr
      (Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg y) (abs_nonneg _))]))
  calc ∫ t in Icc (-R) R, |mollifierSeq σ n t - σ t|
      ≤ ∫ t in Icc (-R) R, ∫ y : ℝ, φ y * |σR (t - y) - σR t| :=
        setIntegral_mono_on hlhs_int hrhs_int.integrableOn measurableSet_Icc hpoint
    _ ≤ ∫ t : ℝ, ∫ y : ℝ, φ y * |σR (t - y) - σR t| :=
        setIntegral_le_integral hrhs_int (Eventually.of_forall fun t ↦
          integral_nonneg fun y ↦ mul_nonneg (hφ_nonneg y) (abs_nonneg _))
    _ = ∫ y : ℝ, ∫ t : ℝ, φ y * |σR (t - y) - σR t| :=
        integral_integral_swap hprod
    _ = ∫ y : ℝ, φ y * G y :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [G, integral_const_mul])
    _ ≤ ∫ y : ℝ, φ y * (ε / 2) := by
        refine integral_mono (((integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod).2.congr
          (Eventually.of_forall fun y ↦ by
            simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg y) (abs_nonneg _)),
              integral_const_mul, G]))
          ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).mul_const (ε / 2)) fun y ↦ ?_
        by_cases hy : y ∈ ball (0 : ℝ) (mollifierBump n).rOut
        · have hyδ : dist y 0 < δ := (mem_ball.mp hy).trans hφ_rOut
          have hGy : G y < ε / 2 := (le_abs_self (G y)).trans_lt (by
            simpa [Real.dist_eq, sub_zero] using hδ hyδ)
          exact mul_le_mul_of_nonneg_left hGy.le (hφ_nonneg y)
        · have hφ0 : φ y = 0 := by
            by_contra hne; exact hy ((mollifierBump n).support_normed_eq.subset hne)
          simp [hφ0]
    _ = ε / 2 := by rw [integral_mul_const, hφ_int, one_mul]
    _ < ε := half_lt_self hε

private lemma eq_of_continuous_ae_eqOn_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hae : f =ᵐ[volume.restrict (Ioo a b)] g) : ∀ t ∈ Ioo a b, f t = g t := by
  intro t ht
  by_contra hne
  let U : Set ℝ := Ioo a b ∩ {s | f s ≠ g s}
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun hf hg)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨t, ht, hne⟩
  have hU_null : volume U = 0 := by
    have h0 : volume.restrict (Ioo a b) {s | f s ≠ g s} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply (isOpen_ne_fun hf hg).measurableSet] at h0
    simpa [U, inter_comm] using measure_mono_null (fun s hs ↦ hs) h0
  exact hU_pos.ne' hU_null

private lemma poly_eq_of_ae_eq_Ioo {p q : Polynomial ℝ}
    (hae : p.eval =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] q.eval) : p = q := by
  have heq : ∀ t ∈ Ioo (-1 : ℝ) 1, p.eval t = q.eval t :=
    eq_of_continuous_ae_eqOn_Ioo p.continuous q.continuous hae
  by_contra hne
  have hsub : Ioo (-1 : ℝ) 1 ⊆ ((p - q).roots.toFinset : Set ℝ) := fun t ht ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot.def, Polynomial.eval_sub, heq t ht, sub_self]
  exact ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono hsub)
    (Finset.finite_toSet _)

private lemma memLp_of_measurable_bounded_Icc {f : ℝ → ℝ} (hf : Measurable f) (R : ℝ)
    (hf_bdd : ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |f t| ≤ M) :
    MemLp f 1 (volume.restrict (Icc (-R) R)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]; exact hM t ht

/-- For any locally bounded Borel measurable activation `σ` that is not a.e. equal to any
polynomial, every derivative order `m : ℕ` is nonvanishing on some smooth mollification
`mollifierSeq σ n`. -/
theorem exists_mollifierSeq_iteratedDeriv_ne_zero {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval)) (m : ℕ) :
    ∃ (n : ℕ) (b : ℝ), iteratedDeriv m (mollifierSeq σ n) b ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hmoll_loc (n : ℕ) (R : ℝ) : ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |mollifierSeq σ n t| ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_mollifierSeq hσ_meas hσ_loc n).continuous.continuousOn
  cases m with
  | zero =>
    have hmoll0 (n : ℕ) (t : ℝ) : mollifierSeq σ n t = 0 := by
      simpa [iteratedDeriv_zero] using hzero n t
    have hae_R (k : ℕ) : σ =ᵐ[volume.restrict (Icc (-(k : ℝ)) k)] (0 : Polynomial ℝ).eval := by
      have hint_zero : ∫ t in Icc (-(k : ℝ)) k, |σ t| = 0 := by
        have htend := tendsto_integral_abs_mollifierSeq_sub hσ_meas hσ_loc k
        have hconst : (fun _ : ℕ ↦ ∫ t in Icc (-(k : ℝ)) k, |σ t|) =
            fun n ↦ ∫ t in Icc (-(k : ℝ)) k, |mollifierSeq σ n t - σ t| :=
          funext fun n ↦ setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
            simp [hmoll0 n t]
        rw [← hconst] at htend
        exact (tendsto_nhds_unique htend tendsto_const_nhds).symm
      have hint_abs : IntegrableOn (fun t ↦ |σ t|) (Icc (-(k : ℝ)) k) volume := by
        obtain ⟨M, hM⟩ := hσ_loc k
        refine IntegrableOn.of_bound measure_Icc_lt_top
          (continuous_abs.measurable.comp hσ_meas).aestronglyMeasurable M ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [Real.norm_eq_abs] using hM t ht
      have h0ae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs).mp hint_zero
      filter_upwards [h0ae] with t ht
      simpa using ht
    have hcov : (⋃ k : ℕ, Icc (-(k : ℝ)) k) = Set.univ := by
      ext t; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge |t|
      exact ⟨k, by linarith [neg_abs_le t], (le_abs_self t).trans hk⟩
    have hae : σ =ᵐ[volume] (0 : Polynomial ℝ).eval := by
      rw [← Measure.restrict_univ (μ := volume)]
      change ∀ᵐ t ∂volume.restrict Set.univ, _
      rw [← hcov, ae_restrict_iUnion_iff]
      exact hae_R
    exact hnp 0 hae
  | succ k =>
    have hpoly_n (n : ℕ) (t : ℝ) :
        mollifierSeq σ n t = ∑ i : Fin (k + 1),
          ((i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (mollifierSeq σ n) 0) * t ^ i.val := by
      have hcd := contDiff_mollifierSeq hσ_meas hσ_loc n
      rcases eq_or_ne (0 : ℝ) t with rfl | ht
      · rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [zero_pow hi0]) (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
        simp [iteratedDeriv_zero]
      · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht
          (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        rw [hzero n x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
        rw [hx', Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
          ((i.factorial : ℝ)⁻¹ * iteratedDeriv i (mollifierSeq σ n) 0) * t ^ i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
          (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt left_mem_uIcc]
        simp [smul_eq_mul]; ring
    have hpoly_R (R : ℕ) : ∃ P : Polynomial ℝ,
        σ =ᵐ[volume.restrict (Icc (-(R : ℝ)) R)] P.eval := by
      let μR : Measure ℝ := volume.restrict (Icc (-(R : ℝ)) R)
      have : IsFiniteMeasure μR :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have hmem_pow (i : Fin (k + 1)) : MemLp (fun t : ℝ ↦ t ^ i.val) 1 μR :=
        memLp_of_measurable_bounded_Icc (measurable_id.pow_const i.val) R
          (isCompact_Icc.exists_bound_of_continuousOn (continuous_id.pow i.val).continuousOn)
      let T : (Fin (k + 1) → ℝ) →ₗ[ℝ] Lp ℝ 1 μR :=
        { toFun := fun a ↦ ∑ i : Fin (k + 1), a i • (hmem_pow i).toLp (fun t : ℝ ↦ t ^ i.val)
          map_add' := fun a b ↦ by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c a ↦ by
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
      have hT_ae (a : Fin (k + 1) → ℝ) :
          ⇑(T a) =ᵐ[μR] fun t : ℝ ↦ ∑ i : Fin (k + 1), a i * t ^ i.val := by
        have hterm (i : Fin (k + 1)) :
            ⇑(a i • (hmem_pow i).toLp (fun t : ℝ ↦ t ^ i.val)) =ᵐ[μR]
              fun t : ℝ ↦ a i * t ^ i.val := by
          filter_upwards [Lp.coeFn_smul (a i) ((hmem_pow i).toLp _),
            (hmem_pow i).coeFn_toLp] with t ht1 ht2
          rw [ht1, Pi.smul_apply, ht2, smul_eq_mul]
        classical
        have hsum_fn : ⇑(T a) =ᵐ[μR] fun t : ℝ ↦ ∑ i : Fin (k + 1),
            ⇑(a i • (hmem_pow i).toLp (fun t : ℝ ↦ t ^ i.val)) t := by
          filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (k + 1)))
            (fun i ↦ a i • (hmem_pow i).toLp (fun t : ℝ ↦ t ^ i.val))] with t ht
          change ⇑(∑ i : Fin (k + 1), a i • (hmem_pow i).toLp (fun t : ℝ ↦ t ^ i.val)) t = _
          rw [ht, Finset.sum_apply]
        refine hsum_fn.trans ?_
        filter_upwards [ae_all_iff.mpr hterm] with t ht
        exact Finset.sum_congr rfl fun i _ ↦ ht i
      have hclosed : IsClosed (LinearMap.range T : Set (Lp ℝ 1 μR)) :=
        (LinearMap.range T).isClosed_of_finiteDimensional
      have hmem_σ : MemLp σ 1 μR := memLp_of_measurable_bounded_Icc hσ_meas R (hσ_loc R)
      have hmem_moll (n : ℕ) : MemLp (mollifierSeq σ n) 1 μR :=
        memLp_of_measurable_bounded_Icc
          (contDiff_mollifierSeq hσ_meas hσ_loc n).continuous.measurable R (hmoll_loc n R)
      let fσ : Lp ℝ 1 μR := hmem_σ.toLp σ
      let fm (n : ℕ) : Lp ℝ 1 μR := (hmem_moll n).toLp (mollifierSeq σ n)
      have hfm_mem (n : ℕ) : fm n ∈ LinearMap.range T := by
        let a : Fin (k + 1) → ℝ := fun i ↦
          (i.val.factorial : ℝ)⁻¹ * iteratedDeriv i.val (mollifierSeq σ n) 0
        refine ⟨a, Lp.ext ?_⟩
        filter_upwards [hT_ae a, (hmem_moll n).coeFn_toLp] with t ht1 ht2
        rw [ht1, ht2]; exact (hpoly_n n t).symm
      have htend : Tendsto fm atTop (𝓝 fσ) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
          (tendsto_integral_abs_mollifierSeq_sub hσ_meas hσ_loc R) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm, L1.norm_eq_integral_norm]
        have heq_int : ∫ t, ‖⇑(fm n - fσ) t‖ ∂μR =
            ∫ t in Icc (-(R : ℝ)) R, |mollifierSeq σ n t - σ t| := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (fm n) fσ, (hmem_moll n).coeFn_toLp,
            hmem_σ.coeFn_toLp] with t hsub hm hs
          rw [hsub, Pi.sub_apply, hm, hs, Real.norm_eq_abs]
        rw [heq_int]
        have hlt := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
      obtain ⟨a, ha⟩ := hclosed.mem_of_tendsto htend (Eventually.of_forall hfm_mem)
      refine ⟨∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ i.val, ?_⟩
      have hev : (fun t : ℝ ↦ (∑ i : Fin (k + 1),
          Polynomial.C (a i) * Polynomial.X ^ i.val).eval t) =
          fun t ↦ ∑ i : Fin (k + 1), a i * t ^ i.val := by
        funext t
        change Polynomial.evalRingHom t _ = _
        simp [map_sum, map_mul, map_pow]
      rw [hev]
      have hTa := hT_ae a
      rw [ha] at hTa
      filter_upwards [hmem_σ.coeFn_toLp, hTa] with t ht1 ht2
      rw [← ht1, ← ht2]
    choose P hP using hpoly_R
    have hP_eq (R : ℕ) (hR : 1 ≤ R) : P R = P 1 := by
      have hsub : Ioo (-1 : ℝ) 1 ⊆ Icc (-(R : ℝ)) R := fun t ht ↦
        ⟨by linarith [ht.1, (show (1 : ℝ) ≤ R by exact_mod_cast hR)],
         by linarith [ht.2, (show (1 : ℝ) ≤ R by exact_mod_cast hR)]⟩
      have hsub1 : Ioo (-1 : ℝ) 1 ⊆ Icc (-(1 : ℕ) : ℝ) (1 : ℕ) := by
        intro t ht; simp only [Nat.cast_one, mem_Icc]; exact ⟨ht.1.le, ht.2.le⟩
      have hR1 : (P R).eval =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] σ :=
        (ae_restrict_of_ae_restrict_of_subset hsub (hP R)).mono fun _ h ↦ h.symm
      have h1 : σ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (P 1).eval :=
        ae_restrict_of_ae_restrict_of_subset hsub1 (hP 1)
      exact poly_eq_of_ae_eq_Ioo (hR1.trans h1)
    have hcov : (⋃ R : ℕ, Icc (-(R : ℝ)) R) = Set.univ := by
      ext t; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge |t|
      exact ⟨k, by linarith [neg_abs_le t], (le_abs_self t).trans hk⟩
    have hae_univ : σ =ᵐ[volume] (P 1).eval := by
      rw [← Measure.restrict_univ (μ := volume)]
      change ∀ᵐ t ∂volume.restrict Set.univ, _
      rw [← hcov, ae_restrict_iUnion_iff]
      intro R
      rcases Nat.eq_zero_or_pos R with rfl | hpos
      · have h01 : Icc (-(0 : ℕ) : ℝ) (0 : ℕ) ⊆ Icc (-(1 : ℕ) : ℝ) (1 : ℕ) := by
          intro t ht; simp only [CharP.cast_eq_zero, neg_zero, Nat.cast_one, mem_Icc] at ht ⊢
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ae_restrict_of_ae_restrict_of_subset h01 (hP 1)
      · rw [← hP_eq R hpos]; exact hP R
    exact hnp (P 1) hae_univ

/-- An almost-everywhere non-polynomial function takes at least one nonzero value. -/
theorem exists_ne_zero_of_ae_ne_polynomial {σ : ℝ → ℝ}
    (hnp : ∀ p : Polynomial ℝ, ¬ (σ =ᵐ[volume] p.eval)) : ∃ t₀ : ℝ, σ t₀ ≠ 0 := by
  by_contra h; push Not at h
  exact hnp 0 (Eventually.of_forall fun t ↦ by simp [h t])

/-! ### Section 2: Hyperplane slice bound and `L^1` Riemann sums of mollifiers -/

private lemma volume_box_inter_hyperplane_le {m : ℕ}
    (w : EuclideanSpace ℝ (Fin (m + 1))) (k₀ : Fin (m + 1)) (hk₀ : w.ofLp k₀ ≠ 0)
    (b B : ℝ) (hB : 0 ≤ B) {A : Set ℝ} (hA : MeasurableSet A) :
    volume {x : EuclideanSpace ℝ (Fin (m + 1)) |
      (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A} ≤
        ENNReal.ofReal (|w.ofLp k₀|⁻¹ * (2 * B) ^ m) * volume A := by
  let S₀ : Set (Fin (m + 1) → ℝ) :=
    {v | (∀ j, |v j| ≤ B) ∧ (∑ j : Fin (m + 1), w.ofLp j * v j) + b ∈ A}
  have hS₀_eq :
      {x : EuclideanSpace ℝ (Fin (m + 1)) | (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A} =
        WithLp.ofLp ⁻¹' S₀ := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, S₀, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct]
    refine and_congr_right fun _ ↦ ?_
    have hsum : ∑ i : Fin (m + 1), x.ofLp i * w.ofLp i =
        ∑ j : Fin (m + 1), w.ofLp j * x.ofLp j :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum]
  have hS₀_meas : MeasurableSet S₀ := by
    have hm1 : MeasurableSet {v : Fin (m + 1) → ℝ | ∀ j, |v j| ≤ B} := by
      rw [show {v : Fin (m + 1) → ℝ | ∀ j, |v j| ≤ B} = ⋂ j, {v | |v j| ≤ B} by ext; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le (continuous_apply j).abs.measurable measurable_const
    have hm2 : MeasurableSet {v : Fin (m + 1) → ℝ |
        (∑ j : Fin (m + 1), w.ofLp j * v j) + b ∈ A} :=
      hA.preimage ((Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (continuous_apply j).measurable).add measurable_const)
    exact hm1.inter hm2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀
  let c : (Fin m → ℝ) → ℝ := fun u ↦ ∑ j : Fin m, w.ofLp (k₀.succAbove j) * u j
  let S₁ : Set (ℝ × (Fin m → ℝ)) :=
    {p | (∀ j, |p.2 j| ≤ B) ∧ w.ofLp k₀ * p.1 + (c p.2 + b) ∈ A}
  have he_sub : e '' S₀ ⊆ S₁ := by
    rintro _ ⟨v, hv, rfl⟩
    change (∀ j, |v (k₀.succAbove j)| ≤ B) ∧
      w.ofLp k₀ * v k₀ + (c (fun j ↦ v (k₀.succAbove j)) + b) ∈ A
    refine ⟨fun j ↦ hv.1 (k₀.succAbove j), ?_⟩
    have hsp := Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ w.ofLp j * v j) k₀
    have hsum_eq :
        (∑ j : Fin m, w.ofLp (k₀.succAbove j) * v (k₀.succAbove j)) =
          c (fun j ↦ v (k₀.succAbove j)) := rfl
    have heq :
        w.ofLp k₀ * v k₀ + (c (fun j ↦ v (k₀.succAbove j)) + b) =
          (∑ j : Fin (m + 1), w.ofLp j * v j) + b := by
      linarith [hsp, hsum_eq]
    rw [heq]; exact hv.2
  have hS₁_meas : MeasurableSet S₁ := by
    have hm1 : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j, |p.2 j| ≤ B} := by
      rw [show {p : ℝ × (Fin m → ℝ) | ∀ j, |p.2 j| ≤ B} = ⋂ j, {p | |p.2 j| ≤ B} by ext; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le ((continuous_apply j).comp continuous_snd).abs.measurable measurable_const
    have hm2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | w.ofLp k₀ * p.1 + (c p.2 + b) ∈ A} :=
      hA.preimage ((measurable_const.mul measurable_fst).add
        ((Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((continuous_apply j).comp continuous_snd).measurable).add
            measurable_const))
    exact hm1.inter hm2
  have hvol₀ : volume {x : EuclideanSpace ℝ (Fin (m + 1)) |
      (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A} = volume S₀ := by
    rw [hS₀_eq]
    exact (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage hS₀_meas.nullMeasurableSet
  have hvol₁ : volume S₀ ≤ (volume.prod volume) S₁ := by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k₀).measure_preimage
      (e.measurableSet_image.mpr hS₀_meas).nullMeasurableSet
    have hpre : e ⁻¹' (e '' S₀) = S₀ := e.toEquiv.preimage_image S₀
    change volume S₀ ≤ volume S₁
    rw [← hpre, hmp]
    exact measure_mono he_sub
  have hprod_eval : (volume.prod volume) S₁ =
      ∫⁻ u : Fin m → ℝ,
        ({u : Fin m → ℝ | ∀ j, |u j| ≤ B}.indicator
          (fun _ ↦ ENNReal.ofReal |w.ofLp k₀|⁻¹ * volume A)) u := by
    rw [Measure.prod_apply_symm hS₁_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : ∀ j, |u j| ≤ B
    · rw [indicator_of_mem hu]
      have hset : {y : ℝ | (y, u) ∈ S₁} =
          (fun y ↦ w.ofLp k₀ * y) ⁻¹' ((fun z ↦ z + (c u + b)) ⁻¹' A) := by
        ext y; simp [S₁, hu]
      change volume {y : ℝ | (y, u) ∈ S₁} = _
      rw [hset, Real.volume_preimage_mul_left hk₀, measure_preimage_add_right, abs_inv]
    · rw [indicator_of_notMem hu]
      have hset : {y : ℝ | (y, u) ∈ S₁} = ∅ := by
        ext y; simp [S₁, hu]
      change volume {y : ℝ | (y, u) ∈ S₁} = _
      rw [hset, measure_empty]
  have hbox_meas : MeasurableSet {u : Fin m → ℝ | ∀ j, |u j| ≤ B} := by
    rw [show {u : Fin m → ℝ | ∀ j, |u j| ≤ B} = ⋂ j, {u | |u j| ≤ B} by ext; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (continuous_apply j).abs.measurable measurable_const
  have hbox_eq : {u : Fin m → ℝ | ∀ j, |u j| ≤ B} =
      Set.pi Set.univ fun _ : Fin m ↦ Icc (-B) B := by
    ext u; simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  have hbox_vol : volume {u : Fin m → ℝ | ∀ j, |u j| ≤ B} = ENNReal.ofReal ((2 * B) ^ m) := by
    rw [hbox_eq, volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * B)]
  calc volume {x : EuclideanSpace ℝ (Fin (m + 1)) |
          (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A}
      = volume S₀ := hvol₀
    _ ≤ (volume.prod volume) S₁ := hvol₁
    _ = (ENNReal.ofReal |w.ofLp k₀|⁻¹ * volume A) * volume {u : Fin m → ℝ | ∀ j, |u j| ≤ B} := by
        rw [hprod_eval, lintegral_indicator hbox_meas, setLIntegral_const]
    _ = ENNReal.ofReal (|w.ofLp k₀|⁻¹ * (2 * B) ^ m) * volume A := by
        rw [hbox_vol, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
        ring

private lemma exists_riemann_sum_L1_mollifierSeq {σ : ℝ → ℝ} (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M) (n : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ (U : ℝ), 0 < U ∧ ∀ {η : ℝ}, 0 < η → ∃ (M : ℕ) (c s : Fin M → ℝ),
      (∀ u ∈ Icc (-R₀) R₀,
        |(∑ i : Fin M, c i * σ (u - s i)) - mollifierSeq σ n u| ≤ U) ∧
      ∫ u in Icc (-R₀) R₀,
        |(∑ i : Fin M, c i * σ (u - s i)) - mollifierSeq σ n u| < η := by
  let φ : ℝ → ℝ := (mollifierBump n).normed volume
  let r : ℝ := (mollifierBump n).rOut
  have hr_pos : 0 < r := (mollifierBump n).rOut_pos
  have hφ_cont : Continuous φ :=
    ((mollifierBump n).contDiff_normed (n := (0 : ℕ∞))).continuous
  have hφ_nonneg (y : ℝ) : 0 ≤ φ y := (mollifierBump n).nonneg_normed y
  obtain ⟨Cφ, hCφ⟩ :=
    (isCompact_Icc : IsCompact (Icc (-r) r)).exists_bound_of_continuousOn hφ_cont.continuousOn
  have hCφ_nn : 0 ≤ Cφ := by
    have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr_pos.le⟩
    exact (norm_nonneg _).trans (hCφ 0 h0)
  obtain ⟨Cσ, hCσ⟩ := hσ_loc (R₀ + r + 1)
  have hCσ_nn : 0 ≤ Cσ := by
    have h0 : (0 : ℝ) ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hCσ 0 h0)
  let U : ℝ := (2 * r * Cφ + 1) * Cσ + 1
  have hU_pos : 0 < U := by positivity
  refine ⟨U, hU_pos, fun {η} hη ↦ ?_⟩
  let σR : ℝ → ℝ := (Icc (-(R₀ + r + 1)) (R₀ + r + 1)).indicator σ
  have hσR_meas : Measurable σR := hσ_meas.indicator measurableSet_Icc
  have hσR_int : Integrable σR volume := integrable_indicator_Icc hσ_meas hσ_loc (R₀ + r + 1)
  let G : ℝ → ℝ := fun z ↦ ∫ u : ℝ, |σR (u - z) - σR u|
  have hG_tendsto : Tendsto G (𝓝 0) (𝓝 0) := by
    simpa [G, Real.norm_eq_abs, sub_zero] using
      hσR_int.tendsto_integral_norm_translate_sub (b := (0 : ℝ)) tendsto_id
  let denom : ℝ := 2 * r * ((2 * R₀) * Cσ + Cφ + 1)
  have hdenom_pos : 0 < denom := by positivity
  let η' : ℝ := η / denom
  have hη'_pos : 0 < η' := div_pos hη hdenom_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (-r) r)).uniformContinuousOn_of_continuous
      hφ_cont.continuousOn) η' hη'_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hG_tendsto η' hη'_pos
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let M : ℕ := N₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos N₀
  let h : ℝ := 2 * r / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    rw [show h = 2 * r / (M : ℝ) from rfl, div_lt_iff₀ (Nat.cast_pos.mpr hM_pos),
      mul_comm δ (M : ℝ)]
    exact (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (Nat.le_succ N₀)))
  let pt (i : ℕ) : ℝ := -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptM : pt M = r := by
    simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']; ring
  have hpt_mem {i : Fin M} {y : ℝ} (h1 : pt i.val ≤ y) (h2 : y ≤ pt (i.val + 1)) :
      y ∈ Icc (-r) r := by
    have hiM : (i.val + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.isLt
    have hpt0 : -r ≤ pt i.val := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hpt1 : pt (i.val + 1) ≤ r := by
      calc pt (i.val + 1) = -r + (i.val + 1 : ℝ) * h := by simp [pt]
        _ ≤ -r + (M : ℝ) * h := by gcongr
        _ = r := by simpa [pt] using hptM
    exact ⟨hpt0.trans h1, h2.trans hpt1⟩
  have hS_bd (u : ℝ) (hu : u ∈ Icc (-R₀) R₀) :
      |∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)| ≤ 2 * r * Cφ * Cσ := by
    calc |∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)|
        ≤ ∑ i : Fin M, |h * φ (pt i.val) * σ (u - pt i.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin M, h * Cφ * Cσ := Finset.sum_le_sum fun i _ ↦ by
          have hpti : pt i.val ∈ Icc (-r) r := hpt_mem le_rfl (by linarith [hpt_sub i.val])
          have hup : u - pt i.val ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
            ⟨by linarith [hu.1, hpti.2], by linarith [hu.2, hpti.1]⟩
          rw [abs_mul, abs_mul, abs_of_pos hh_pos, abs_of_nonneg (hφ_nonneg _)]
          have hφ_i : φ (pt i.val) ≤ Cφ := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] using hCφ (pt i.val) hpti
          exact mul_le_mul (mul_le_mul_of_nonneg_left hφ_i hh_pos.le) (hCσ _ hup)
            (abs_nonneg _) (mul_nonneg hh_pos.le hCφ_nn)
      _ = 2 * r * Cφ * Cσ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
          field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']
  have hmoll_bd (u : ℝ) (hu : u ∈ Icc (-R₀) R₀) : |mollifierSeq σ n u| ≤ Cσ := by
    rw [mollifierSeq_eq_intervalIntegral, intervalIntegral.integral_of_le (by linarith)]
    have hint_bd : IntegrableOn (fun y ↦ φ y * σ (u - y)) (Ioc (-r) r) volume := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((hφ_cont.measurable.mul
          (hσ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Cφ * Cσ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy_icc : y ∈ Icc (-r) r := Ioc_subset_Icc_self hy
      have huy : u - y ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
        ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y)]
      exact mul_le_mul (by simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] using hCφ y hy_icc)
        (hCσ _ huy) (abs_nonneg _) hCφ_nn
    calc |∫ y in Ioc (-r) r, φ y * σ (u - y)|
        ≤ ∫ y in Ioc (-r) r, |φ y * σ (u - y)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ φ y * σ (u - y))
      _ ≤ ∫ y in Ioc (-r) r, φ y * Cσ := by
          refine setIntegral_mono_on hint_bd.abs
            ((hφ_cont.integrable_of_hasCompactSupport
              (mollifierBump n).hasCompactSupport_normed).integrableOn.mul_const Cσ)
            measurableSet_Ioc fun y hy ↦ ?_
          have hy_icc : y ∈ Icc (-r) r := Ioc_subset_Icc_self hy
          have huy : u - y ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
            ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
          rw [abs_mul, abs_of_nonneg (hφ_nonneg y)]
          exact mul_le_mul_of_nonneg_left (hCσ _ huy) (hφ_nonneg y)
      _ = (∫ y in Ioc (-r) r, φ y) * Cσ := by rw [integral_mul_const]
      _ ≤ (∫ y : ℝ, φ y) * Cσ := by
          refine mul_le_mul_of_nonneg_right (setIntegral_le_integral
            (hφ_cont.integrable_of_hasCompactSupport
              (mollifierBump n).hasCompactSupport_normed)
            (Eventually.of_forall hφ_nonneg)) hCσ_nn
      _ = Cσ := by rw [(mollifierBump n).integral_normed, one_mul]
  have hU_bd (u : ℝ) (hu : u ∈ Icc (-R₀) R₀) :
      |(∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)) - mollifierSeq σ n u| ≤ U := by
    calc |(∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)) - mollifierSeq σ n u|
        ≤ |∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)| + |mollifierSeq σ n u| := abs_sub _ _
      _ ≤ 2 * r * Cφ * Cσ + Cσ := add_le_add (hS_bd u hu) (hmoll_bd u hu)
      _ ≤ U := by simp only [U]; linarith
  refine ⟨M, fun i ↦ h * φ (pt i.val), fun i ↦ pt i.val, ?_, ?_⟩
  · intro u hu; simpa [mul_assoc] using hU_bd u hu
  · let F : Fin M → ℝ → ℝ → ℝ := fun i u y ↦
      |φ (pt i.val) - φ y| * Cσ + Cφ * |σR (u - pt i.val) - σR (u - y)|
    have hF_meas (i : Fin M) : Measurable (Function.uncurry (F i)) :=
      ((continuous_abs.measurable.comp
          (continuous_const.sub (hφ_cont.comp continuous_snd)).measurable).mul
          measurable_const).add
        (measurable_const.mul (continuous_abs.measurable.comp
          ((hσR_meas.comp (continuous_fst.sub continuous_const).measurable).sub
            (hσR_meas.comp (measurable_fst.sub measurable_snd)))))
    have hF_int (i : Fin M) :
        Integrable (Function.uncurry (F i))
          ((volume.restrict (Icc (-R₀) R₀)).prod
            (volume.restrict (Ioc (pt i.val) (pt (i.val + 1))))) := by
      have : IsFiniteMeasure (volume.restrict (Icc (-R₀) R₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioc (pt i.val) (pt (i.val + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine Integrable.of_bound (hF_meas i).aestronglyMeasurable (2 * Cφ * Cσ + Cφ * (2 * Cσ)) ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Icc (-R₀) R₀)).prod
          (volume.restrict (Ioc (pt i.val) (pt (i.val + 1))))),
          p ∈ Icc (-R₀) R₀ ×ˢ Ioc (pt i.val) (pt (i.val + 1)) := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Ioc)]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact ⟨hu, hy⟩
      filter_upwards [hae] with p hp
      rcases hp with ⟨hu, hy⟩
      have hle : pt i.val ≤ pt (i.val + 1) := by linarith [hpt_sub i.val]
      have hpti := hpt_mem (i := i) le_rfl hle
      have hy_icc := hpt_mem (i := i) hy.1.le hy.2
      have hup : p.1 - pt i.val ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
        ⟨by linarith [hu.1, hpti.2], by linarith [hu.2, hpti.1]⟩
      have huy : p.1 - p.2 ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
        ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
      have h1 : |φ (pt i.val) - φ p.2| ≤ 2 * Cφ := (abs_sub _ _).trans (by
        have a1 := hCφ (pt i.val) hpti; have a2 := hCφ p.2 hy_icc
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] at a1 a2
        rw [abs_of_nonneg (hφ_nonneg _), abs_of_nonneg (hφ_nonneg _)]
        linarith)
      have h2 : |σR (p.1 - pt i.val) - σR (p.1 - p.2)| ≤ 2 * Cσ := by
        dsimp only [σR]
        rw [indicator_of_mem hup, indicator_of_mem huy]
        exact (abs_sub _ _).trans (by linarith [hCσ _ hup, hCσ _ huy])
      change ‖F i p.1 p.2‖ ≤ 2 * Cφ * Cσ + Cφ * (2 * Cσ)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg
        (add_nonneg (mul_nonneg (abs_nonneg _) hCσ_nn) (mul_nonneg hCφ_nn (abs_nonneg _)))]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 hCσ_nn) (mul_le_mul_of_nonneg_left h2 hCφ_nn)
    have hdiff_eq (u : ℝ) (hu : u ∈ Icc (-R₀) R₀) :
        |(∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)) - mollifierSeq σ n u| ≤
          ∑ i : Fin M, ∫ y in Ioc (pt i.val) (pt (i.val + 1)), F i u y := by
      have hint_piece (i : ℕ) (hi : i < M) :
          IntervalIntegrable (fun y ↦ φ y * σ (u - y)) volume (pt i) (pt (i + 1)) := by
        have hle : pt i ≤ pt (i + 1) := by linarith [hpt_sub i]
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        refine IntegrableOn.of_bound measure_Ioc_lt_top
          ((hφ_cont.measurable.mul
            (hσ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
          (Cφ * Cσ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hy_icc : y ∈ Icc (-r) r := hpt_mem (i := ⟨i, hi⟩) hy.1.le hy.2
        have huy : u - y ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
          ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y)]
        exact mul_le_mul
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] using hCφ y hy_icc)
          (hCσ _ huy) (abs_nonneg _) hCφ_nn
      have hsp : mollifierSeq σ n u =
          ∑ i : Fin M, ∫ y in pt i.val..pt (i.val + 1), φ y * σ (u - y) := by
        rw [mollifierSeq_eq_intervalIntegral]
        change ∫ y in -r..r, φ y * σ (u - y) =
          ∑ i : Fin M, ∫ y in pt i.val..pt (i.val + 1), φ y * σ (u - y)
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), φ y * σ (u - y)),
          intervalIntegral.sum_integral_adjacent_intervals hint_piece,
          show pt 0 = -r by simp [pt], hptM]
      have hsum_sub :
          (∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)) - mollifierSeq σ n u =
            ∑ i : Fin M, ∫ y in pt i.val..pt (i.val + 1),
              (φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y)) := by
        rw [hsp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hint_piece i.val i.isLt
        rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
          intervalIntegral.integral_const, smul_eq_mul, hpt_sub]; ring
      rw [hsum_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hle : pt i.val ≤ pt (i.val + 1) := by linarith [hpt_sub i.val]
      rw [intervalIntegral.integral_of_le hle]
      have hint_integrand :
          IntegrableOn (fun y ↦ φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y))
            (Ioc (pt i.val) (pt (i.val + 1))) volume :=
        (intervalIntegrable_const.sub (hint_piece i.val i.isLt)).1
      have hF_u_int : IntegrableOn (F i u) (Ioc (pt i.val) (pt (i.val + 1))) volume := by
        refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (2 * Cφ * Cσ + Cφ * (2 * Cσ)) ?_
        · exact ((continuous_abs.measurable.comp
              (continuous_const.sub hφ_cont).measurable).mul measurable_const |>.add
              (measurable_const.mul (continuous_abs.measurable.comp
                (measurable_const.sub
                  (hσR_meas.comp (measurable_const.sub measurable_id)))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hpti := hpt_mem (i := i) le_rfl hle
          have hy_icc := hpt_mem (i := i) hy.1.le hy.2
          have hup : u - pt i.val ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
            ⟨by linarith [hu.1, hpti.2], by linarith [hu.2, hpti.1]⟩
          have huy : u - y ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
            ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
          have h1 : |φ (pt i.val) - φ y| ≤ 2 * Cφ := (abs_sub _ _).trans (by
            have a1 := hCφ (pt i.val) hpti; have a2 := hCφ y hy_icc
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] at a1 a2
            rw [abs_of_nonneg (hφ_nonneg _), abs_of_nonneg (hφ_nonneg _)]
            linarith)
          have h2 : |σR (u - pt i.val) - σR (u - y)| ≤ 2 * Cσ := by
            dsimp only [σR]
            rw [indicator_of_mem hup, indicator_of_mem huy]
            exact (abs_sub _ _).trans (by linarith [hCσ _ hup, hCσ _ huy])
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_of_nonneg
            (add_nonneg (mul_nonneg (abs_nonneg _) hCσ_nn) (mul_nonneg hCφ_nn (abs_nonneg _)))]
          exact add_le_add (mul_le_mul_of_nonneg_right h1 hCσ_nn)
            (mul_le_mul_of_nonneg_left h2 hCφ_nn)
      calc |∫ y in Ioc (pt i.val) (pt (i.val + 1)),
              (φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y))|
          ≤ ∫ y in Ioc (pt i.val) (pt (i.val + 1)),
              |φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y ↦ φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y))
        _ ≤ ∫ y in Ioc (pt i.val) (pt (i.val + 1)), F i u y := by
            refine setIntegral_mono_on hint_integrand.abs hF_u_int measurableSet_Ioc fun y hy ↦ ?_
            have hpti := hpt_mem (i := i) le_rfl hle
            have hy_icc := hpt_mem (i := i) hy.1.le hy.2
            have hup : u - pt i.val ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
              ⟨by linarith [hu.1, hpti.2], by linarith [hu.2, hpti.1]⟩
            have huy : u - y ∈ Icc (-(R₀ + r + 1)) (R₀ + r + 1) :=
              ⟨by linarith [hu.1, hy_icc.2], by linarith [hu.2, hy_icc.1]⟩
            have hsplit : φ (pt i.val) * σ (u - pt i.val) - φ y * σ (u - y) =
                (φ (pt i.val) - φ y) * σ (u - pt i.val) +
                  φ y * (σR (u - pt i.val) - σR (u - y)) := by
              dsimp only [σR]
              rw [indicator_of_mem hup, indicator_of_mem huy]; ring
            rw [hsplit]
            calc |(φ (pt i.val) - φ y) * σ (u - pt i.val) + φ y * (σR (u - pt i.val) - σR (u - y))|
                ≤ |(φ (pt i.val) - φ y) * σ (u - pt i.val)| +
                    |φ y * (σR (u - pt i.val) - σR (u - y))| := abs_add_le _ _
              _ = |φ (pt i.val) - φ y| * |σ (u - pt i.val)| +
                    φ y * |σR (u - pt i.val) - σR (u - y)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nonneg y)]
              _ ≤ |φ (pt i.val) - φ y| * Cσ + Cφ * |σR (u - pt i.val) - σR (u - y)| := by
                  refine add_le_add (mul_le_mul_of_nonneg_left (hCσ _ hup) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
                  simpa [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)] using hCφ y hy_icc
    have hlhs_int : IntegrableOn
        (fun u ↦ |(∑ i : Fin M, h * φ (pt i.val) * σ (u - pt i.val)) - mollifierSeq σ n u|)
        (Icc (-R₀) R₀) volume := by
      refine IntegrableOn.of_bound measure_Icc_lt_top ?_ U ?_
      · exact (continuous_abs.measurable.comp
          ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
            (hσ_meas.comp (measurable_id.sub measurable_const))).sub
            (contDiff_mollifierSeq hσ_meas hσ_loc n).continuous.measurable)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_abs]; exact hU_bd u hu
    have hrhs_i_int (i : Fin M) :
        IntegrableOn (fun u ↦ ∫ y in Ioc (pt i.val) (pt (i.val + 1)), F i u y)
          (Icc (-R₀) R₀) volume :=
      ((integrable_prod_iff (hF_int i).aestronglyMeasurable).mp (hF_int i)).2.congr
        (Eventually.of_forall fun u ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only [Function.uncurry_apply_pair, F]
          rw [Real.norm_eq_abs, abs_of_nonneg
            (add_nonneg (mul_nonneg (abs_nonneg _) hCσ_nn) (mul_nonneg hCφ_nn (abs_nonneg _)))]))
    have hpiece_bound (i : Fin M) :
        ∫ y in Ioc (pt i.val) (pt (i.val + 1)), ∫ u in Icc (-R₀) R₀, F i u y <
          h * (((2 * R₀) * Cσ + Cφ + 1) * η') := by
      let C_y : ℝ := ((2 * R₀) * Cσ + Cφ) * η'
      have hinner_bd (y : ℝ) (hy : y ∈ Ioc (pt i.val) (pt (i.val + 1))) :
          ∫ u in Icc (-R₀) R₀, F i u y ≤ C_y := by
        have hpti : pt i.val ∈ Icc (-r) r := hpt_mem (i := i) le_rfl (by linarith [hpt_sub i.val])
        have hy_icc : y ∈ Icc (-r) r := hpt_mem (i := i) hy.1.le hy.2
        have hdist1 : dist (pt i.val) y < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hy.1]), neg_sub]
          have hle1 : y - pt i.val ≤ h := by linarith [hy.2, hpt_sub i.val]
          exact hle1.trans_lt (hh_lt.trans_le (min_le_left _ _))
        have hφ_lt : |φ (pt i.val) - φ y| < η' := by
          simpa [Real.dist_eq] using hδ₁ (pt i.val) hpti y hy_icc hdist1
        have hdist2 : dist (y - pt i.val) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]
          exact (show y - pt i.val ≤ h by linarith [hy.2, hpt_sub i.val]).trans_lt
            (hh_lt.trans_le (min_le_right _ _))
        have hG_lt : G (y - pt i.val) < η' := by
          simpa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), G]
            using hδ₂ hdist2
        have hint_1 : IntegrableOn (fun _ : ℝ ↦ |φ (pt i.val) - φ y| * Cσ) (Icc (-R₀) R₀) volume :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hint_2 : Integrable (fun u : ℝ ↦ Cφ * |σR (u - pt i.val) - σR (u - y)|) volume :=
          ((hσR_int.comp_sub_right (pt i.val)).sub (hσR_int.comp_sub_right y)).abs.const_mul Cφ
        have hG_eq : ∫ u : ℝ, |σR (u - pt i.val) - σR (u - y)| = G (y - pt i.val) := by
          have hshift := integral_sub_right_eq_self (μ := volume)
            (fun z : ℝ ↦ |σR (z - (y - pt i.val)) - σR z|) (pt i.val)
          calc ∫ u : ℝ, |σR (u - pt i.val) - σR (u - y)|
              = ∫ u : ℝ, |σR ((u - pt i.val) - (y - pt i.val)) - σR (u - pt i.val)| := by
                  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
                  dsimp only
                  rw [abs_sub_comm, show u - y = u - pt i.val - (y - pt i.val) by ring]
            _ = G (y - pt i.val) := hshift
        calc ∫ u in Icc (-R₀) R₀, F i u y
            = (∫ u in Icc (-R₀) R₀, |φ (pt i.val) - φ y| * Cσ) +
                (∫ u in Icc (-R₀) R₀, Cφ * |σR (u - pt i.val) - σR (u - y)|) :=
              integral_add hint_1 hint_2.integrableOn
          _ ≤ (|φ (pt i.val) - φ y| * Cσ) * (2 * R₀) +
                Cφ * ∫ u : ℝ, |σR (u - pt i.val) - σR (u - y)| := by
              refine add_le_add ?_ ?_
              · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
                  show R₀ - -R₀ = 2 * R₀ by ring, mul_comm]
              · rw [← integral_const_mul]
                exact setIntegral_le_integral hint_2
                  (Eventually.of_forall fun _ ↦ mul_nonneg hCφ_nn (abs_nonneg _))
          _ ≤ (η' * Cσ) * (2 * R₀) + Cφ * G (y - pt i.val) :=
              add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hφ_lt.le hCσ_nn) (by linarith))
                (mul_le_mul_of_nonneg_left hG_eq.le hCφ_nn)
          _ ≤ C_y := by
              have h2 : Cφ * G (y - pt i.val) ≤ Cφ * η' := mul_le_mul_of_nonneg_left hG_lt.le hCφ_nn
              dsimp only [C_y]; linarith
      have houter_int : IntegrableOn (fun y ↦ ∫ u in Icc (-R₀) R₀, F i u y)
          (Ioc (pt i.val) (pt (i.val + 1))) volume :=
        ((integrable_prod_iff' (hF_int i).aestronglyMeasurable).mp (hF_int i)).2.congr
          (Eventually.of_forall fun y ↦ integral_congr_ae (Eventually.of_forall fun u ↦ by
            dsimp only [Function.uncurry_apply_pair, F]
            rw [Real.norm_eq_abs, abs_of_nonneg
              (add_nonneg (mul_nonneg (abs_nonneg _) hCσ_nn) (mul_nonneg hCφ_nn (abs_nonneg _)))]))
      calc ∫ y in Ioc (pt i.val) (pt (i.val + 1)), ∫ u in Icc (-R₀) R₀, F i u y
          ≤ ∫ _y in Ioc (pt i.val) (pt (i.val + 1)), C_y :=
            setIntegral_mono_on houter_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc hinner_bd
        _ = h * C_y := by
            rw [setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by linarith [hpt_sub i.val]), hpt_sub]
        _ < h * (((2 * R₀) * Cσ + Cφ + 1) * η') := by
            refine mul_lt_mul_of_pos_left ?_ hh_pos
            dsimp only [C_y]; linarith
    calc ∫ u in Icc (-R₀) R₀,
            |(∑ i : Fin M, (h * φ (pt i.val)) * σ (u - pt i.val)) - mollifierSeq σ n u|
        ≤ ∫ u in Icc (-R₀) R₀, ∑ i : Fin M, ∫ y in Ioc (pt i.val) (pt (i.val + 1)), F i u y :=
          setIntegral_mono_on hlhs_int
            (integrable_finsetSum Finset.univ fun i _ ↦ hrhs_i_int i)
            measurableSet_Icc fun u hu ↦ by simpa [mul_assoc] using hdiff_eq u hu
      _ = ∑ i : Fin M, ∫ u in Icc (-R₀) R₀, ∫ y in Ioc (pt i.val) (pt (i.val + 1)), F i u y :=
          integral_finsetSum Finset.univ fun i _ ↦ hrhs_i_int i
      _ = ∑ i : Fin M, ∫ y in Ioc (pt i.val) (pt (i.val + 1)), ∫ u in Icc (-R₀) R₀, F i u y :=
          Finset.sum_congr rfl fun i _ ↦ integral_integral_swap (hF_int i)
      _ < ∑ _i : Fin M, h * (((2 * R₀) * Cσ + Cφ + 1) * η') :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_pos⟩⟩)
            fun i _ ↦ hpiece_bound i
      _ = η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h, η',
            denom]
          field_simp [Nat.cast_ne_zero.mpr hM_pos.ne', hr_pos.ne',
            (show (2 * R₀) * Cσ + Cφ + 1 ≠ 0 by positivity)]

/-- Any mollified ridge atom `ridgeAtom (mollifierSeq σ n) w b` can be approximated arbitrarily
closely in `L^r(μ)` (`1 ≤ r < ∞`) by shallow networks with activation `σ`, provided `σ` is
locally bounded Borel measurable and takes at least one nonzero value, and `μ ≪ volume` is a
compactly supported finite measure. -/
theorem exists_eval_eLpNorm_sub_mollifier_ridge_lt {d : ℕ} {σ : ℝ → ℝ}
    (hσ_meas : Measurable σ)
    (hσ_loc : ∀ R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (-R) R, |σ t| ≤ M)
    (hσ_ne : ∃ t₀ : ℝ, σ t₀ ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_supp : IsCompact μ.support) (hμ_ac : μ ≪ volume)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      eLpNorm (fun x ↦ eval σ P x - ridgeAtom (mollifierSeq σ n) w b x) r μ < ε := by
  by_cases hw : w = 0
  · subst hw
    obtain ⟨t₀, ht₀⟩ := hσ_ne
    let P : Params d 1 := Params.single (mollifierSeq σ n b / σ t₀) 0 t₀
    refine ⟨1, P, ?_⟩
    have hzero : (fun x ↦ eval σ P x - ridgeAtom (mollifierSeq σ n) 0 b x) = 0 := by
      funext x
      simp [P, eval_single, ridgeAtom_zero_dir, div_mul_cancel₀ _ ht₀]
    rw [hzero, eLpNorm_zero]
    exact hε
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, w.ofLp k₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hw (by ext j; exact h j)
    cases d with
    | zero => exact k₀.elim0
    | succ m =>
      have hm_supp : Bornology.IsBounded μ.support := hμ_supp.isBounded
      obtain ⟨B₀, hB₀⟩ := hm_supp.subset_closedBall 0
      let B : ℝ := max B₀ 0
      have hB : 0 ≤ B := le_max_right _ _
      have hbox (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ μ.support) (j : Fin (m + 1)) :
          |x.ofLp j| ≤ B := by
        have h1 : |x.ofLp j| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        have h2 : ‖x‖ ≤ B₀ := by simpa [mem_closedBall, dist_zero_right] using hB₀ hx
        exact h1.trans (h2.trans (le_max_left _ _))
      obtain ⟨R₁, hR₁⟩ := hμ_supp.exists_bound_of_continuousOn
        ((continuous_const.inner continuous_id).add continuous_const :
          Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ⟪w, x⟫_ℝ + b).continuousOn
      let R₀ : ℝ := max R₁ 0
      have hR₀ : 0 ≤ R₀ := le_max_right _ _
      have hR₀_mem (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ μ.support) :
          ⟪w, x⟫_ℝ + b ∈ Icc (-R₀) R₀ := by
        have h : |⟪w, x⟫_ℝ + b| ≤ R₁ := by simpa [Real.norm_eq_abs] using hR₁ x hx
        exact abs_le.mp (h.trans (le_max_left _ _))
      have hr0 : (0 : ℝ) ≠ r.toReal :=
        (ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top).ne
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
      obtain ⟨U, hU_pos, hriemann⟩ := exists_riemann_sum_L1_mollifierSeq hσ_meas hσ_loc n hR₀
      let ε₀ : ℝ := min 1 (if ε = ⊤ then 1 else ε.toReal)
      have hε₀_pos : 0 < ε₀ := by
        refine lt_min zero_lt_one ?_
        by_cases htop : ε = ⊤
        · simp [htop]
        · simp [htop, ENNReal.toReal_pos hε.ne' htop]
      have hε₀_le : ENNReal.ofReal ε₀ ≤ ε := by
        by_cases htop : ε = ⊤
        · simp [htop]
        · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
            (by simp [htop, ENNReal.ofReal_toReal htop])
      let δ₀ : ℝ := (ε₀ / 2) ^ r.toReal
      have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (half_pos hε₀_pos) _
      let Ur : ℝ := U ^ r.toReal
      have hUr_pos : 0 < Ur := Real.rpow_pos_of_pos hU_pos _
      let tμ : ℝ := δ₀ / (2 * Ur)
      have htμ_pos : 0 < tμ := by positivity
      obtain ⟨δ_vol, hδ_vol_pos, hδ_vol⟩ :=
        hμ_ac.exists_pos_measure_lt_of_measure_lt (ENNReal.ofReal_pos.mpr htμ_pos).ne'
      let η_vol : ℝ := if δ_vol = ⊤ then 1 else δ_vol.toReal / 2
      have hη_vol_pos : 0 < η_vol := by
        by_cases htop : δ_vol = ⊤
        · simp [η_vol, htop]
        · simp [η_vol, htop, half_pos (ENNReal.toReal_pos hδ_vol_pos.ne' htop)]
      have hη_vol_lt : ENNReal.ofReal η_vol < δ_vol := by
        by_cases htop : δ_vol = ⊤
        · simp [η_vol, htop]
        · simp only [η_vol, htop, ↓reduceIte]
          calc ENNReal.ofReal (δ_vol.toReal / 2)
              < ENNReal.ofReal δ_vol.toReal :=
                ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hδ_vol_pos.ne' htop) |>.mpr
                  (half_lt_self (ENNReal.toReal_pos hδ_vol_pos.ne' htop))
            _ = δ_vol := ENNReal.ofReal_toReal htop
      let C_sl : ℝ := |w.ofLp k₀|⁻¹ * (2 * B) ^ m + 1
      have hC_sl_pos : 0 < C_sl := by positivity
      let δ_A : ℝ := η_vol / C_sl
      have hδ_A_pos : 0 < δ_A := div_pos hη_vol_pos hC_sl_pos
      let μ_univ : ℝ := (μ univ).toReal
      have hμ_univ_nn : 0 ≤ μ_univ := ENNReal.toReal_nonneg
      let η : ℝ := (δ₀ / (2 * (μ_univ + 1))) ^ (1 / r.toReal) / 2
      have hη_pos : 0 < η := by positivity
      obtain ⟨M, c, s, hM_bd, hM_int⟩ := hriemann (η := η * δ_A) (mul_pos hη_pos hδ_A_pos)
      let P : Params (m + 1) M := ⟨c, fun _ ↦ w, fun i ↦ b - s i⟩
      refine ⟨M, P, ?_⟩
      have heval_eq (x : EuclideanSpace ℝ (Fin (m + 1))) :
          eval σ P x - ridgeAtom (mollifierSeq σ n) w b x =
            (∑ i : Fin M, c i * σ ((⟪w, x⟫_ℝ + b) - s i)) -
              mollifierSeq σ n (⟪w, x⟫_ℝ + b) := by
        simp only [eval_def, ridgeAtom_def, P]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
      let diff_1d : ℝ → ℝ := fun u ↦
        (∑ i : Fin M, c i * σ (u - s i)) - mollifierSeq σ n u
      have hdiff_1d_meas : Measurable diff_1d :=
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (hσ_meas.comp (measurable_id.sub measurable_const))).sub
          (contDiff_mollifierSeq hσ_meas hσ_loc n).continuous.measurable
      let A : Set ℝ := {u ∈ Icc (-R₀) R₀ | η < |diff_1d u|}
      have hA_meas : MeasurableSet A :=
        measurableSet_Icc.inter
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp hdiff_1d_meas))
      have hA_sub : A ⊆ Icc (-R₀) R₀ := fun _ hu ↦ hu.1
      have hA_fin : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA_sub) measure_Icc_lt_top).ne
      have hA_lt : volume A < ENNReal.ofReal δ_A := by
        have hdiff_int : IntegrableOn (fun u ↦ |diff_1d u|) (Icc (-R₀) R₀) volume := by
          refine IntegrableOn.of_bound measure_Icc_lt_top
            (continuous_abs.measurable.comp hdiff_1d_meas).aestronglyMeasurable U ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          rw [Real.norm_eq_abs, abs_abs]; exact hM_bd u hu
        have hmarkov : η * (volume A).toReal < η * δ_A :=
          calc η * (volume A).toReal
              = ∫ _u in A, η := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∫ u in A, |diff_1d u| :=
                setIntegral_mono_on integrableOn_const (hdiff_int.mono_set hA_sub) hA_meas
                  fun u hu ↦ hu.2.le
            _ ≤ ∫ u in Icc (-R₀) R₀, |diff_1d u| :=
                setIntegral_mono_set hdiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  hA_sub.eventuallySubset
            _ < η * δ_A := hM_int
        have hreal_lt : (volume A).toReal < δ_A := lt_of_mul_lt_mul_left hmarkov hη_pos.le
        rw [← ENNReal.ofReal_toReal hA_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ_A_pos).mpr hreal_lt
      let E : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
        {x ∈ μ.support | ⟪w, x⟫_ℝ + b ∈ A}
      have hE_meas : MeasurableSet E :=
        μ.isClosed_support.measurableSet.inter (hA_meas.preimage
          ((continuous_const.inner continuous_id).add continuous_const).measurable)
      have hE_sub : E ⊆ {x : EuclideanSpace ℝ (Fin (m + 1)) |
          (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A} :=
        fun x hx ↦ ⟨hbox x hx.1, hx.2⟩
      have hvol_E : volume E < δ_vol := by
        calc volume E
            ≤ volume {x : EuclideanSpace ℝ (Fin (m + 1)) |
                (∀ j, |x.ofLp j| ≤ B) ∧ ⟪w, x⟫_ℝ + b ∈ A} := measure_mono hE_sub
          _ ≤ ENNReal.ofReal (|w.ofLp k₀|⁻¹ * (2 * B) ^ m) * volume A :=
              volume_box_inter_hyperplane_le w k₀ hk₀ b B hB hA_meas
          _ ≤ ENNReal.ofReal (|w.ofLp k₀|⁻¹ * (2 * B) ^ m) * ENNReal.ofReal δ_A := by gcongr
          _ ≤ ENNReal.ofReal C_sl * ENNReal.ofReal δ_A := by
              gcongr; dsimp only [C_sl]; linarith
          _ = ENNReal.ofReal η_vol := by
              rw [← ENNReal.ofReal_mul hC_sl_pos.le]
              congr 1; simp [δ_A]; field_simp [hC_sl_pos.ne']
          _ < δ_vol := hη_vol_lt
      have hμ_E : μ E < ENNReal.ofReal tμ := hδ_vol E hvol_E
      have hsupp_eq : μ.restrict μ.support = μ :=
        Measure.restrict_eq_self_of_ae_mem μ.measure_compl_support
      have hpt_bd (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ μ.support) :
          ‖eval σ P x - ridgeAtom (mollifierSeq σ n) w b x‖ₑ ^ r.toReal ≤
            E.indicator (fun _ ↦ ENNReal.ofReal U ^ r.toReal) x +
              (ENNReal.ofReal η) ^ r.toReal := by
        rw [heval_eq x, Real.eNorm_eq_ofReal_abs]
        change ENNReal.ofReal |diff_1d (⟪w, x⟫_ℝ + b)| ^ r.toReal ≤ _
        by_cases hxE : x ∈ E
        · rw [indicator_of_mem hxE]
          refine le_trans ?_ (le_self_add)
          exact ENNReal.rpow_le_rpow
            (ENNReal.ofReal_le_ofReal (hM_bd _ (hR₀_mem x hx))) hr_pos.le
        · rw [indicator_of_notMem hxE, zero_add]
          have hnotA : ⟪w, x⟫_ℝ + b ∉ A := fun hA_mem ↦ hxE ⟨hx, hA_mem⟩
          have hle_η : |diff_1d (⟪w, x⟫_ℝ + b)| ≤ η := by
            by_contra hlt; exact hnotA ⟨hR₀_mem x hx, not_le.mp hlt⟩
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle_η) hr_pos.le
      have hdiff_meas : Measurable (fun x ↦ eval σ P x - ridgeAtom (mollifierSeq σ n) w b x) := by
        rw [show (fun x ↦ eval σ P x - ridgeAtom (mollifierSeq σ n) w b x) =
            fun x ↦ (∑ i : Fin M, c i * σ ((⟪w, x⟫_ℝ + b) - s i)) -
              mollifierSeq σ n (⟪w, x⟫_ℝ + b) from funext heval_eq]
        exact (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (hσ_meas.comp
            (((continuous_const.inner continuous_id).add continuous_const).measurable.sub
              measurable_const))).sub
          ((contDiff_mollifierSeq hσ_meas hσ_loc n).continuous.measurable.comp
            ((continuous_const.inner continuous_id).add continuous_const).measurable)
      have hterm1 : ENNReal.ofReal U ^ r.toReal * μ E ≤ ENNReal.ofReal (δ₀ / 2) := by
        rw [ENNReal.ofReal_rpow_of_pos hU_pos]
        calc ENNReal.ofReal Ur * μ E
            ≤ ENNReal.ofReal Ur * ENNReal.ofReal tμ := by gcongr
          _ = ENNReal.ofReal (Ur * tμ) := (ENNReal.ofReal_mul hUr_pos.le).symm
          _ = ENNReal.ofReal (δ₀ / 2) := by congr 1; simp [tμ]; field_simp [hUr_pos.ne']
      have hterm2 : (ENNReal.ofReal η) ^ r.toReal * μ univ < ENNReal.ofReal (δ₀ / 2) := by
        rw [ENNReal.ofReal_rpow_of_pos hη_pos]
        have hη_rpow : η ^ r.toReal < δ₀ / (2 * (μ_univ + 1)) := by
          have hhalf : (1 / 2 : ℝ) ^ r.toReal < 1 :=
            Real.rpow_lt_one (by positivity) (by norm_num) hr_pos
          have hpow : η ^ r.toReal =
              (δ₀ / (2 * (μ_univ + 1))) * (1 / 2 : ℝ) ^ r.toReal := by
            dsimp only [η]
            rw [div_eq_mul_inv, mul_comm, inv_eq_one_div,
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.symm, Real.rpow_one,
              mul_comm]
          rw [hpow]
          exact mul_lt_of_lt_one_right (by positivity) hhalf
        have hμ_eq : μ univ = ENNReal.ofReal μ_univ :=
          (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
        calc ENNReal.ofReal (η ^ r.toReal) * μ univ
            = ENNReal.ofReal (η ^ r.toReal * μ_univ) := by
              rw [hμ_eq, ← ENNReal.ofReal_mul (by positivity)]
          _ < ENNReal.ofReal (δ₀ / 2) := by
              refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
              have h1 : η ^ r.toReal * μ_univ ≤ (δ₀ / (2 * (μ_univ + 1))) * μ_univ :=
                mul_le_mul_of_nonneg_right hη_rpow.le hμ_univ_nn
              have h2 : (δ₀ / (2 * (μ_univ + 1))) * μ_univ <
                  (δ₀ / (2 * (μ_univ + 1))) * (μ_univ + 1) :=
                mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
              have h3 : (δ₀ / (2 * (μ_univ + 1))) * (μ_univ + 1) = δ₀ / 2 := by
                field_simp [(show μ_univ + 1 ≠ 0 by positivity)]
              linarith
      have hlint :
          ∫⁻ x, ‖eval σ P x - ridgeAtom (mollifierSeq σ n) w b x‖ₑ ^ r.toReal ∂μ <
            ENNReal.ofReal δ₀ := by
        calc ∫⁻ x, ‖eval σ P x - ridgeAtom (mollifierSeq σ n) w b x‖ₑ ^ r.toReal ∂μ
            = ∫⁻ x in μ.support,
                ‖eval σ P x - ridgeAtom (mollifierSeq σ n) w b x‖ₑ ^ r.toReal ∂μ := by
                nth_rw 1 [← hsupp_eq]
          _ ≤ ∫⁻ x in μ.support, (E.indicator (fun _ ↦ ENNReal.ofReal U ^ r.toReal) x +
                (ENNReal.ofReal η) ^ r.toReal) ∂μ := setLIntegral_mono'
                μ.isClosed_support.measurableSet hpt_bd
          _ ≤ ∫⁻ x, (E.indicator (fun _ ↦ ENNReal.ofReal U ^ r.toReal) x +
                (ENNReal.ofReal η) ^ r.toReal) ∂μ := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal U ^ r.toReal * μ E + (ENNReal.ofReal η) ^ r.toReal * μ univ := by
              rw [lintegral_add_right _ measurable_const, lintegral_indicator hE_meas,
                setLIntegral_const, lintegral_const]
          _ < ENNReal.ofReal (δ₀ / 2) + ENNReal.ofReal (δ₀ / 2) :=
              ENNReal.add_lt_add_of_le_of_lt (by finiteness) hterm1 hterm2
          _ = ENNReal.ofReal δ₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hr1).ne' hr_top
        hdiff_meas.aestronglyMeasurable]
      calc (∫⁻ x, ‖eval σ P x - ridgeAtom (mollifierSeq σ n) w b x‖ₑ ^ r.toReal ∂μ) ^ (1 / r.toReal)
          ≤ (ENNReal.ofReal δ₀) ^ (1 / r.toReal) :=
            ENNReal.rpow_le_rpow hlint.le (by positivity)
        _ = ENNReal.ofReal (ε₀ / 2) := by
            rw [ENNReal.ofReal_rpow_of_pos hδ₀_pos]
            congr 1
            dsimp only [δ₀]
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.symm, Real.rpow_one]
        _ < ENNReal.ofReal ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr (half_lt_self hε₀_pos)
        _ ≤ ε := hε₀_le

end ShallowNetwork
