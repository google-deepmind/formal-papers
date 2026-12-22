module

public import PaperLib.Dynamics.DistributedDelay.BieleckiWellPosedness
public import PaperLib.Dynamics.DistributedDelay.MeasureLinear

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Half-Line Laplace Transforms and Resolvent Convexity for Linear Delay Equations

This module develops the half-line Laplace transform and moment-generating theory for
measure-distributed linear delay differential equations on $\mathbb{R}$ with constant initial
history $\phi \equiv c$. It establishes integrability on $(0, \infty)$ for spectral parameters
$s > |\alpha|$, explicit scalar resolvent formulas in terms of the delay moment-generating
integral $m_s(\mu) = \int \mathrm{e}^{-s\tau}\,\mathrm{d}\mu(\tau)$, the exact Jensen--resolvent
defect identity comparing averaged point-delay transforms with the $\mu$-distributed transform,
and the Dirac characterization of equality.

## Main declarations

* `Dynamics.delayLaplaceMGF`: delay moment-generating integral $m_s(\mu)$.
* `Dynamics.delayLaplaceMGF_pos`, `Dynamics.delayLaplaceMGF_le_one`: positivity and unit bound on
  probability measures supported on $[0, \infty)$.
* `Dynamics.delayLaplaceTransform`: half-line Laplace transform $L_\mu(s)$ for constant history.
* `Dynamics.integrableOn_Ioi_delayLaplace`, `Dynamics.integrableOn_Ioi_constantDelayLaplace`:
  half-line Lebesgue integrability for $s > |\alpha|$.
* `Dynamics.integral_delayLaplaceTransform_eq`,
  `Dynamics.integral_constantDelayLaplaceTransform_eq`: explicit scalar resolvent formulas.
* `Dynamics.integral_delayLaplaceTransform_sub_eq`: exact Jensen--resolvent defect identity.
* `Dynamics.integral_delayLaplaceTransform_eq_iff`: Dirac characterization of transform equality.

## References

* Philip Doldo, Jamol Pender, *A Note on the Interpretation of Distributed Delay Equations*,
  arXiv:2106.11413 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

section DelayLaplaceMGF

private lemma ae_nonneg_of_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ τ : ℝ ∂μ, 0 ≤ τ := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hμ

private lemma dirac_Iio_zero_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.dirac δ) (Set.Iio (0 : ℝ)) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem]
  simpa only [Set.mem_Iio, not_lt] using hδ

private lemma integrable_exp_neg_mul_of_Iio_eq_zero {s : ℝ} (hs : 0 ≤ s) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    Integrable (fun τ : ℝ ↦ Real.exp (-s * τ)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hτ

/-- The delay moment-generating integral
$m_s(\mu) = \int \mathrm{e}^{-s\tau}\,\mathrm{d}\mu(\tau)$ of a Borel measure $\mu$ on
$\mathbb{R}$ at spectral parameter $s \in \mathbb{R}$. -/
noncomputable def delayLaplaceMGF (s : ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ τ : ℝ, Real.exp (-s * τ) ∂μ

/-- Definitional unfolding of `Dynamics.delayLaplaceMGF`. -/
theorem delayLaplaceMGF_def (s : ℝ) (μ : Measure ℝ) :
    delayLaplaceMGF s μ = ∫ τ : ℝ, Real.exp (-s * τ) ∂μ := by rfl

/-- Positivity of the delay moment-generating integral for a probability measure supported on
$[0, \infty)$ when $s \ge 0$. -/
theorem delayLaplaceMGF_pos {s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : 0 ≤ s) (hμ : μ (Set.Iio 0) = 0) : 0 < delayLaplaceMGF s μ := by
  rw [delayLaplaceMGF_def]
  exact integral_exp_pos (f := fun τ : ℝ ↦ -s * τ) (integrable_exp_neg_mul_of_Iio_eq_zero hs hμ)

/-- Unit upper bound $m_s(\mu) \le 1$ for a probability measure supported on $[0, \infty)$ when
$s \ge 0$. -/
theorem delayLaplaceMGF_le_one {s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : 0 ≤ s) (hμ : μ (Set.Iio 0) = 0) : delayLaplaceMGF s μ ≤ 1 := by
  rw [delayLaplaceMGF_def]
  refine (integral_mono_ae (integrable_exp_neg_mul_of_Iio_eq_zero hs hμ)
    (integrable_const (1 : ℝ)) ?_).trans_eq ?_
  · filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hτ)
  · rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

/-- Evaluation of `Dynamics.delayLaplaceMGF` at a Dirac mass $\delta_\delta$. -/
@[simp, grind =]
theorem delayLaplaceMGF_dirac (s δ : ℝ) :
    delayLaplaceMGF s (Measure.dirac δ) = Real.exp (-s * δ) := by
  rw [delayLaplaceMGF_def, integral_dirac]

/-- Spectral gap lower bound $s - |\alpha| \le s - \alpha m_s(\mu)$ for $s > |\alpha|$. -/
theorem sub_abs_le_sub_mul_delayLaplaceMGF {α s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : |α| < s) (hμ : μ (Set.Iio 0) = 0) :
    s - |α| ≤ s - α * delayLaplaceMGF s μ := by
  have hs0 : 0 ≤ s := (abs_nonneg α).trans hs.le
  have hm_pos : 0 < delayLaplaceMGF s μ := delayLaplaceMGF_pos hs0 hμ
  have hm_le : delayLaplaceMGF s μ ≤ 1 := delayLaplaceMGF_le_one hs0 hμ
  have hbound : α * delayLaplaceMGF s μ ≤ |α| := by
    calc
      α * delayLaplaceMGF s μ ≤ |α| * delayLaplaceMGF s μ :=
        mul_le_mul_of_nonneg_right (le_abs_self α) hm_pos.le
      _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left hm_le (abs_nonneg α)
      _ = |α| := mul_one _
  linarith

/-- Strict positivity $0 < s - \alpha m_s(\mu)$ for $s > |\alpha|$. -/
theorem sub_mul_delayLaplaceMGF_pos {α s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : |α| < s) (hμ : μ (Set.Iio 0) = 0) :
    0 < s - α * delayLaplaceMGF s μ :=
  (sub_pos.mpr hs).trans_le (sub_abs_le_sub_mul_delayLaplaceMGF hs hμ)

end DelayLaplaceMGF

section HalfLineLaplace

private lemma isMeasureDelaySol_const (α c : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) :
    IsMeasureDelaySol α μ (fun _ : ℝ ↦ c) (measureDelaySol α μ (fun _ : ℝ ↦ c)) :=
  isMeasureDelaySol_measureDelaySol_of_bounded hμ continuousOn_const ⟨|c|, fun _ _ ↦ le_rfl⟩

private lemma norm_measureDelaySol_const_le {α c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖measureDelaySol α μ (fun _ : ℝ ↦ c) t‖ ≤ |c| * Real.exp (|α| * t) :=
  norm_measureDelaySol_le hμ continuousOn_const (abs_nonneg c) (fun _ _ ↦ le_rfl) ht

/-- Half-line Laplace transform $\int_0^\infty \mathrm{e}^{-st} u_\mu(t)\,\mathrm{d}t$ of the
canonical scalar measure-distributed delay solution with constant history $\phi \equiv c$. -/
noncomputable def delayLaplaceTransform (α : ℝ) (μ : Measure ℝ) (c s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) t

/-- Definitional unfolding of `Dynamics.delayLaplaceTransform`. -/
theorem delayLaplaceTransform_def (α : ℝ) (μ : Measure ℝ) (c s : ℝ) :
    delayLaplaceTransform α μ c s =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) t := by rfl

/-- Half-line Lebesgue integrability of $t \mapsto \mathrm{e}^{-st} u_\mu(t)$ on $(0, \infty)$ for
$s > |\alpha|$. -/
theorem integrableOn_Ioi_delayLaplace {α c s : ℝ} (hs : |α| < s) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) t)
      (Set.Ioi 0) volume := by
  have hu := isMeasureDelaySol_const α c hμ
  have hdom : IntegrableOn (fun t : ℝ ↦ |c| * Real.exp (-(s - |α|) * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s - |α|) < 0) 0).const_mul |c|
  refine hdom.mono' ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id')).mul hu.continuous).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-s * t) * |measureDelaySol α μ (fun _ ↦ c) t|
      ≤ Real.exp (-s * t) * (|c| * Real.exp (|α| * t)) :=
        mul_le_mul_of_nonneg_left (norm_measureDelaySol_const_le hμ ht.le) (Real.exp_pos _).le
    _ = |c| * Real.exp (-(s - |α|) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Half-line Lebesgue integrability of $t \mapsto \mathrm{e}^{-st} v_\delta(t)$ on $(0, \infty)$
for a constant delay $\delta \ge 0$ and $s > |\alpha|$. -/
theorem integrableOn_Ioi_constantDelayLaplace {α δ c s : ℝ} (hδ : 0 ≤ δ) (hs : |α| < s) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t)
      (Set.Ioi 0) volume := by
  simpa only [constantDelaySol_def] using
    integrableOn_Ioi_delayLaplace hs (dirac_Iio_zero_eq_zero hδ)

private lemma integrable_prod_exp_mul_delaySol {α c s : ℝ} (hs : |α| < s) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    Integrable (Function.uncurry fun t τ : ℝ ↦
        Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) (t - τ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
  have hu := isMeasureDelaySol_const α c hμ
  have hcont : Continuous (Function.uncurry fun t τ : ℝ ↦
      Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) (t - τ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hu.continuous.comp (continuous_fst.sub continuous_snd))
  have hdom_t :
      Integrable (fun t : ℝ ↦ |c| * Real.exp (-(s - |α|) * t))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(s - |α|) < 0) 0).const_mul |c|
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |c| * Real.exp (-(s - |α|) * p.1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
    hdom_t.comp_fst μ
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod μ),
      0 < p.1 ∧ 0 ≤ p.2 := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Ioi.prod measurableSet_Ici)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ
    exact ⟨ht, hτ⟩
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hprod_ae] with p hp
  rcases hp with ⟨ht, hτ⟩
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt (p.1 - p.2) 0 with hneg | hpos
  · rw [hu.eq_history hneg]
    have hexp_le : Real.exp (-s * p.1) ≤ Real.exp (-(s - |α|) * p.1) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [abs_nonneg α, ht]
    calc
      Real.exp (-s * p.1) * |c| ≤ Real.exp (-(s - |α|) * p.1) * |c| :=
        mul_le_mul_of_nonneg_right hexp_le (abs_nonneg c)
      _ = |c| * Real.exp (-(s - |α|) * p.1) := mul_comm _ _
  · have hsol := norm_measureDelaySol_const_le (α := α) (c := c) hμ hpos.le
    have hexp_sub : Real.exp (|α| * (p.1 - p.2)) ≤ Real.exp (|α| * p.1) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self p.1 hτ) (abs_nonneg α))
    calc
      Real.exp (-s * p.1) * |measureDelaySol α μ (fun _ ↦ c) (p.1 - p.2)|
        ≤ Real.exp (-s * p.1) * (|c| * Real.exp (|α| * (p.1 - p.2))) :=
          mul_le_mul_of_nonneg_left hsol (Real.exp_pos _).le
      _ ≤ Real.exp (-s * p.1) * (|c| * Real.exp (|α| * p.1)) := by gcongr
      _ = |c| * Real.exp (-(s - |α|) * p.1) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma setIntegral_Ioi_exp_mul_delaySol_sub {α c s τ : ℝ} (hτ : 0 ≤ τ) (hs : |α| < s)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * measureDelaySol α μ (fun _ ↦ c) (t - τ) =
      c * ((1 - Real.exp (-s * τ)) / s) +
        Real.exp (-s * τ) * delayLaplaceTransform α μ c s := by
  have hs_pos : 0 < s := (abs_nonneg α).trans_lt hs
  have hu := isMeasureDelaySol_const α c hμ
  let u := measureDelaySol α μ (fun _ ↦ c)
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * u (t - τ)
  let g : ℝ → ℝ := fun r ↦ Real.exp (-s * r) * u r
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      (hu.continuous.comp (continuous_id'.sub continuous_const))
  have hf_Ioc : IntegrableOn f (Set.Ioc 0 τ) volume :=
    hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hshift_eq : ∀ t : ℝ, f t = Real.exp (-s * τ) * g (t - τ) := fun t ↦ by
    dsimp [f, g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hg_Ioi : IntegrableOn g (Set.Ioi 0) volume := integrableOn_Ioi_delayLaplace hs hμ
  have he : MeasurableEmbedding (fun t : ℝ ↦ t + (-τ)) :=
    (Homeomorph.addRight (-τ)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ ↦ t + (-τ)) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi τ := by
    ext t; simp [Set.mem_Ioi, zero_add]
  have hmap_vol : Measure.map (fun t : ℝ ↦ t + (-τ)) volume = volume := by
    simpa only [Function.comp_def] using
      (map_add_right_eq_self (volume : Measure ℝ) (-τ))
  have hmp : MeasurePreserving (fun t : ℝ ↦ t + (-τ)) volume volume :=
    ⟨he.measurable, hmap_vol⟩
  have hg_shift_Ioi : IntegrableOn (fun t : ℝ ↦ g (t - τ)) (Set.Ioi τ) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ g (t + (-τ)))
        ((fun t : ℝ ↦ t + (-τ)) ⁻¹' Set.Ioi (0 : ℝ)) volume :=
      (hmp.integrableOn_comp_preimage he).mpr hg_Ioi
    rw [hpre] at h1
    simpa only [← sub_eq_add_neg] using h1
  have hf_Ioi : IntegrableOn f (Set.Ioi τ) volume := by
    have hf_eq : f = fun t : ℝ ↦ Real.exp (-s * τ) * g (t - τ) := funext hshift_eq
    rw [hf_eq]
    exact hg_shift_Ioi.const_mul (Real.exp (-s * τ))
  have hunion : Set.Ioc (0 : ℝ) τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left hτ.trans_lt, fun ht ↦ le_or_gt t τ |>.imp (⟨ht, ·⟩) id⟩
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc 0 τ, f t) + ∫ t in Set.Ioi τ, f t := by
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_Ioc hf_Ioi]
  have hleft : ∫ t in Set.Ioc 0 τ, f t = c * ((1 - Real.exp (-s * τ)) / s) := by
    have hcongr : ∫ t in Set.Ioc 0 τ, f t = ∫ t in Set.Ioc 0 τ, c * Real.exp (-s * t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hu_eq : u (t - τ) = c := hu.eq_history (sub_nonpos.mpr ht.2)
      dsimp [f]
      rw [hu_eq, mul_comm]
    rw [hcongr, ← intervalIntegral.integral_of_le hτ, intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ -Real.exp (-s * r) / s)
        (Real.exp (-s * x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -s * r) (-s) x := by
        simpa using (hasDerivAt_id' x).const_mul (-s)
      exact (h1.exp.neg.div_const s).congr_deriv (by field_simp [hs_pos.ne'])
    have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-s * r)) volume 0 τ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 τ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hright : ∫ t in Set.Ioi τ, f t = Real.exp (-s * τ) * delayLaplaceTransform α μ c s := by
    have hcongr : ∫ t in Set.Ioi τ, f t =
        Real.exp (-s * τ) * ∫ t in Set.Ioi τ, g (t - τ) := by
      simp_rw [hshift_eq]
      exact integral_const_mul _ _
    have hmap : ∫ t in Set.Ioi τ, g (t - τ) = ∫ r in Set.Ioi (0 : ℝ), g r := by
      have hset := he.setIntegral_map (μ := volume) g (Set.Ioi (0 : ℝ))
      rw [hmap_vol, hpre] at hset
      simpa only [← sub_eq_add_neg] using hset.symm
    rw [hcongr, hmap, delayLaplaceTransform_def]
  rw [hsplit, hleft, hright]

/-- Explicit scalar resolvent formula for the half-line Laplace transform of a measure-distributed
linear delay solution with constant history $\phi \equiv c$ at $s > |\alpha|$. -/
theorem integral_delayLaplaceTransform_eq {α c s : ℝ} (hs : |α| < s) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    delayLaplaceTransform α μ c s =
      c * (1 / s + α / (s * (s - α * delayLaplaceMGF s μ))) := by
  have hs_pos : 0 < s := (abs_nonneg α).trans_lt hs
  have hB_pos : 0 < s - α * delayLaplaceMGF s μ := sub_mul_delayLaplaceMGF_pos hs hμ
  have hu := isMeasureDelaySol_const α c hμ
  let u := measureDelaySol α μ (fun _ ↦ c)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * u t
  let g' : ℝ → ℝ := fun t ↦
    -s * (Real.exp (-s * t) * u t) + α * (Real.exp (-s * t) * ∫ τ : ℝ, u (t - τ) ∂μ)
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      hu.continuous).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := by
      have hexp : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) t := by
        simpa using (hasDerivAt_id' t).const_mul (-s)
      simpa [mul_comm] using hexp.exp
    have h2 : HasDerivAt u (α * ∫ τ : ℝ, u (t - τ) ∂μ) t := by
      simpa only [smul_eq_mul] using hu.hasDerivAt_of_pos ht
    exact (h1.mul h2).congr_deriv (by dsimp [g']; ring)
  have hprod : Integrable (Function.uncurry fun t τ : ℝ ↦ Real.exp (-s * t) * u (t - τ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
    integrable_prod_exp_mul_delaySol hs hμ
  have hg'_int1 : IntegrableOn (fun t : ℝ ↦ -s * (Real.exp (-s * t) * u t)) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_delayLaplace hs hμ).const_mul (-s)
  have hg'_int2_base :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ τ : ℝ, u (t - τ) ∂μ)
        (Set.Ioi 0) volume := by
    rw [IntegrableOn]
    refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    change ∫ τ : ℝ, Real.exp (-s * t) * u (t - τ) ∂μ =
      Real.exp (-s * t) * ∫ τ : ℝ, u (t - τ) ∂μ
    exact integral_const_mul (Real.exp (-s * t)) (fun τ : ℝ ↦ u (t - τ))
  have hg'_int : IntegrableOn g' (Set.Ioi 0) volume :=
    hg'_int1.add (hg'_int2_base.const_mul α)
  have htend_dom : Tendsto (fun t : ℝ ↦ |c| * Real.exp (-(s - |α|) * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -(s - |α|) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(s - |α|) < 0) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul |c|
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htend_dom
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-s * t) * |u t| ≤ Real.exp (-s * t) * (|c| * Real.exp (|α| * t)) :=
        mul_le_mul_of_nonneg_left (norm_measureDelaySol_const_le hμ ht) (Real.exp_pos _).le
      _ = |c| * Real.exp (-(s - |α|) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hg'_int htend
  have hg0 : g 0 = c := by
    dsimp [g, u]
    rw [mul_zero, Real.exp_zero, one_mul, hu.eq_history le_rfl]
  rw [hg0, zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g' t =
      -s * delayLaplaceTransform α μ c s +
        α * ∫ t in Set.Ioi (0 : ℝ), ∫ τ : ℝ, Real.exp (-s * t) * u (t - τ) ∂μ := by
    dsimp [g']
    rw [integral_add hg'_int1 (hg'_int2_base.const_mul α), integral_const_mul,
      integral_const_mul, ← delayLaplaceTransform_def]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact (integral_const_mul _ _).symm
  have hfubini :
      ∫ t in Set.Ioi (0 : ℝ), (∫ τ : ℝ, Real.exp (-s * t) * u (t - τ) ∂μ) =
        ∫ τ : ℝ, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * u (t - τ)) ∂μ :=
    integral_integral_swap hprod
  have hinner :
      ∫ τ : ℝ, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * u (t - τ)) ∂μ =
        c * ((1 - delayLaplaceMGF s μ) / s) +
          delayLaplaceMGF s μ * delayLaplaceTransform α μ c s := by
    have hae : (fun τ : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * u (t - τ)) =ᵐ[μ]
        fun τ : ℝ ↦ c * ((1 - Real.exp (-s * τ)) / s) +
          Real.exp (-s * τ) * delayLaplaceTransform α μ c s := by
      filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with τ hτ
      exact setIntegral_Ioi_exp_mul_delaySol_sub hτ hs hμ
    rw [integral_congr_ae hae]
    have hexp_int : Integrable (fun τ : ℝ ↦ Real.exp (-s * τ)) μ :=
      integrable_exp_neg_mul_of_Iio_eq_zero hs_pos.le hμ
    have h1 : Integrable (fun τ : ℝ ↦ c * ((1 - Real.exp (-s * τ)) / s)) μ :=
      (((integrable_const (1 : ℝ)).sub hexp_int).div_const s).const_mul c
    have h2 : Integrable (fun τ : ℝ ↦ Real.exp (-s * τ) * delayLaplaceTransform α μ c s) μ :=
      hexp_int.mul_const _
    rw [integral_add h1 h2, integral_const_mul, integral_div, integral_sub (integrable_const 1)
      hexp_int, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul, ← delayLaplaceMGF_def, integral_mul_const, ← delayLaplaceMGF_def]
  have heq : -s * delayLaplaceTransform α μ c s +
      α * (c * ((1 - delayLaplaceMGF s μ) / s) +
        delayLaplaceMGF s μ * delayLaplaceTransform α μ c s) = -c := by
    rw [← hinner, ← hfubini, ← hsplit, hftc]
  field_simp [hs_pos.ne'] at heq
  field_simp [hs_pos.ne', hB_pos.ne']
  linarith

/-- Explicit scalar resolvent formula for the constant-delay solution $v_\delta$ ($\delta \ge 0$)
with constant history $\phi \equiv c$ at $s > |\alpha|$. -/
theorem integral_constantDelayLaplaceTransform_eq {α δ c s : ℝ} (hδ : 0 ≤ δ) (hs : |α| < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t =
      c * (1 / s + α / (s * (s - α * Real.exp (-s * δ)))) := by
  have h := integral_delayLaplaceTransform_eq (c := c) hs (dirac_Iio_zero_eq_zero hδ)
  simpa only [delayLaplaceTransform_def, constantDelaySol_def, delayLaplaceMGF_dirac] using h

end HalfLineLaplace

section ResolventConvexity

private lemma sub_abs_le_sub_mul_exp {α s δ : ℝ} (hs : |α| < s) (hδ : 0 ≤ δ) :
    s - |α| ≤ s - α * Real.exp (-s * δ) := by
  have hs0 : 0 ≤ s := (abs_nonneg α).trans hs.le
  have hexp_pos : 0 < Real.exp (-s * δ) := Real.exp_pos _
  have hexp_le : Real.exp (-s * δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) hδ)
  have hmul : α * Real.exp (-s * δ) ≤ |α| :=
    (mul_le_mul_of_nonneg_right (le_abs_self α) hexp_pos.le).trans
      (mul_le_of_le_one_right (abs_nonneg α) hexp_le)
  linarith

private lemma sub_mul_exp_pos {α s δ : ℝ} (hs : |α| < s) (hδ : 0 ≤ δ) :
    0 < s - α * Real.exp (-s * δ) :=
  (sub_pos.mpr hs).trans_le (sub_abs_le_sub_mul_exp hs hδ)

private lemma integrable_defect_kernel {α s : ℝ} (hs : |α| < s) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    Integrable
      (fun δ : ℝ ↦
        (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ)))
      μ := by
  have hs0 : 0 ≤ s := (abs_nonneg α).trans hs.le
  have hm_pos : 0 < delayLaplaceMGF s μ := delayLaplaceMGF_pos hs0 hμ
  have hm_le : delayLaplaceMGF s μ ≤ 1 := delayLaplaceMGF_le_one hs0 hμ
  have hsub_cont : Continuous (fun δ : ℝ ↦ Real.exp (-s * δ) - delayLaplaceMGF s μ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).sub continuous_const
  have hmeas : Measurable
      (fun δ : ℝ ↦
        (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ))) := by
    refine ((hsub_cont.pow 2).measurable).div ?_
    exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')))).measurable
  refine (integrable_const (1 / (s - |α|))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
  have hexp_pos : 0 < Real.exp (-s * δ) := Real.exp_pos _
  have hexp_le : Real.exp (-s * δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) hδ)
  have hA_lo : s - |α| ≤ s - α * Real.exp (-s * δ) := sub_abs_le_sub_mul_exp hs hδ
  have hA_pos : 0 < s - α * Real.exp (-s * δ) := sub_mul_exp_pos hs hδ
  have hnum_abs : |Real.exp (-s * δ) - delayLaplaceMGF s μ| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum_sq : (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.exp (-s * δ) - delayLaplaceMGF s μ), hnum_abs]
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hA_pos.le)]
  exact div_le_div₀ zero_le_one hnum_sq (sub_pos.mpr hs) hA_lo

private lemma defect_alg_id {α c s m e : ℝ} (hs : s ≠ 0) (hB : s - α * m ≠ 0)
    (hA : s - α * e ≠ 0) :
    c * (1 / s + α / (s * (s - α * e))) =
      c * α ^ 2 / (s * (s - α * m) ^ 2) * (e - m) +
        c * α ^ 3 / (s * (s - α * m) ^ 2) * ((e - m) ^ 2 / (s - α * e)) +
      c * (1 / s + α / (s * (s - α * m))) := by
  field_simp
  ring

/-- Exact Jensen--resolvent defect identity comparing the $\mu$-averaged point-delay Laplace
transform with the measure-distributed Laplace transform for $s > |\alpha|$. -/
theorem integral_delayLaplaceTransform_sub_eq {α c s : ℝ} (hs : |α| < s) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    (∫ δ : ℝ,
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t) ∂μ) -
      delayLaplaceTransform α μ c s =
      (c * α ^ 3 / (s * (s - α * delayLaplaceMGF s μ) ^ 2)) *
        ∫ δ : ℝ,
          (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ)) ∂μ := by
  have hs_pos : 0 < s := (abs_nonneg α).trans_lt hs
  let m : ℝ := delayLaplaceMGF s μ
  let L : ℝ := delayLaplaceTransform α μ c s
  let B : ℝ := s - α * m
  have hB_pos : 0 < B := sub_mul_delayLaplaceMGF_pos hs hμ
  have hae_sol :
      (fun δ : ℝ ↦
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t)
        =ᵐ[μ]
      fun δ : ℝ ↦ c * (1 / s + α / (s * (s - α * Real.exp (-s * δ)))) := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
    exact integral_constantDelayLaplaceTransform_eq hδ hs
  let g₁ : ℝ → ℝ := fun δ ↦ (c * α ^ 2 / (s * B ^ 2)) * (Real.exp (-s * δ) - m)
  let g₂ : ℝ → ℝ := fun δ ↦
    (c * α ^ 3 / (s * B ^ 2)) *
      ((Real.exp (-s * δ) - m) ^ 2 / (s - α * Real.exp (-s * δ)))
  have hexp_int : Integrable (fun δ : ℝ ↦ Real.exp (-s * δ)) μ :=
    integrable_exp_neg_mul_of_Iio_eq_zero hs_pos.le hμ
  have hg₁ : Integrable g₁ μ := (hexp_int.sub (integrable_const m)).const_mul _
  have hg₂ : Integrable g₂ μ := (integrable_defect_kernel hs hμ).const_mul _
  have hL_eq : L = c * (1 / s + α / (s * B)) := integral_delayLaplaceTransform_eq hs hμ
  have hae_id :
      (fun δ : ℝ ↦ c * (1 / s + α / (s * (s - α * Real.exp (-s * δ))))) =ᵐ[μ]
      fun δ : ℝ ↦ (g₁ δ + g₂ δ) + L := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
    have hA_pos : 0 < s - α * Real.exp (-s * δ) := sub_mul_exp_pos hs hδ
    dsimp [g₁, g₂]
    rw [hL_eq]
    exact defect_alg_id hs_pos.ne' hB_pos.ne' hA_pos.ne'
  have hg₁₂ : Integrable (fun δ : ℝ ↦ g₁ δ + g₂ δ) μ := hg₁.add hg₂
  rw [integral_congr_ae (hae_sol.trans hae_id)]
  rw [integral_add hg₁₂ (integrable_const L), integral_add hg₁ hg₂]
  have hg₁_zero : ∫ δ : ℝ, g₁ δ ∂μ = 0 := by
    dsimp [g₁]
    rw [integral_const_mul, integral_sub hexp_int (integrable_const m), ← delayLaplaceMGF_def,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    simp [m]
  have hconst_L : ∫ _ : ℝ, L ∂μ = L := by
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [hg₁_zero, zero_add, hconst_L, add_sub_cancel_right]
  dsimp [g₂]
  exact integral_const_mul _ _

/-- Dirac characterization of Laplace-transform equality: for $\alpha \ne 0$, $c \ne 0$, and
$s > |\alpha|$, the $\mu$-averaged constant-delay Laplace transform coincides with the
$\mu$-distributed Laplace transform if and only if $\mu = \delta_{\delta_0}$ for some
deterministic delay $\delta_0 \ge 0$. -/
theorem integral_delayLaplaceTransform_eq_iff {α c s : ℝ} (hα : α ≠ 0) (hc : c ≠ 0)
    (hs : |α| < s) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    (∫ δ : ℝ,
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t) ∂μ) =
      delayLaplaceTransform α μ c s ↔
      ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ μ = Measure.dirac δ₀ := by
  constructor
  · intro heq
    have hs_pos : 0 < s := (abs_nonneg α).trans_lt hs
    have hB_pos : 0 < s - α * delayLaplaceMGF s μ := sub_mul_delayLaplaceMGF_pos hs hμ
    have hm_pos : 0 < delayLaplaceMGF s μ := delayLaplaceMGF_pos hs_pos.le hμ
    have hm_le : delayLaplaceMGF s μ ≤ 1 := delayLaplaceMGF_le_one hs_pos.le hμ
    have hsub : (∫ δ : ℝ,
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * constantDelaySol α δ (fun _ ↦ c) t) ∂μ) -
        delayLaplaceTransform α μ c s = 0 := sub_eq_zero.mpr heq
    rw [integral_delayLaplaceTransform_sub_eq hs hμ] at hsub
    have hpref : c * α ^ 3 / (s * (s - α * delayLaplaceMGF s μ) ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hc (pow_ne_zero 3 hα))
        (mul_ne_zero hs_pos.ne' (pow_ne_zero 2 hB_pos.ne'))
    have hint_zero : ∫ δ : ℝ,
        (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ)) ∂μ = 0 :=
      (mul_eq_zero.mp hsub).resolve_left hpref
    have hnonneg : 0 ≤ᵐ[μ] fun δ : ℝ ↦
        (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ)) := by
      filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with δ hδ
      exact div_nonneg (sq_nonneg _) (sub_mul_exp_pos hs hδ).le
    have hae_zero :
        (fun δ : ℝ ↦
          (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 / (s - α * Real.exp (-s * δ))) =ᵐ[μ]
        0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg (integrable_defect_kernel hs hμ)).mp hint_zero
    let δ₀ : ℝ := -Real.log (delayLaplaceMGF s μ) / s
    have hδ₀_nonneg : 0 ≤ δ₀ :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hm_pos.le hm_le)) hs_pos.le
    have hexp_δ₀ : Real.exp (-s * δ₀) = delayLaplaceMGF s μ := by
      have harg : -s * δ₀ = Real.log (delayLaplaceMGF s μ) := by
        dsimp [δ₀]; field_simp [hs_pos.ne']
      rw [harg, Real.exp_log hm_pos]
    have hae_mem : ∀ᵐ δ : ℝ ∂μ, δ ∈ ({δ₀} : Finset ℝ) := by
      filter_upwards [ae_nonneg_of_Iio_eq_zero hμ, hae_zero] with δ hδ h0
      have hA_pos : 0 < s - α * Real.exp (-s * δ) := sub_mul_exp_pos hs hδ
      have hsq : (Real.exp (-s * δ) - delayLaplaceMGF s μ) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hA_pos.ne'
      have hexp_eq : Real.exp (-s * δ) = Real.exp (-s * δ₀) := by
        rw [hexp_δ₀]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
      have hmul_eq : -s * δ = -s * δ₀ := Real.exp_injective hexp_eq
      have hδ_eq : δ = δ₀ := mul_left_cancel₀ (neg_ne_zero.mpr hs_pos.ne') hmul_eq
      simp [hδ_eq]
    have hμ_smul : μ = μ {δ₀} • Measure.dirac δ₀ := by
      simpa using (Measure.ae_mem_finset_iff (μ := μ) (s := ({δ₀} : Finset ℝ))).mp hae_mem
    have hmass : μ {δ₀} = 1 := by
      have huniv := congr_arg (fun ν : Measure ℝ ↦ ν Set.univ) hμ_smul
      simpa only [smul_apply, smul_eq_mul, measure_univ, mul_one] using huniv.symm
    refine ⟨δ₀, hδ₀_nonneg, ?_⟩
    rw [hμ_smul, hmass, one_smul]
  · rintro ⟨δ₀, _, rfl⟩
    rw [integral_dirac, delayLaplaceTransform_def]
    simp only [constantDelaySol_def]

end ResolventConvexity

end Dynamics
