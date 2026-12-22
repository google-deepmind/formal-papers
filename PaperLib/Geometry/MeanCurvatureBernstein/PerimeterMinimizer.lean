module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.CutByBall.Basic
import TauCeti.Analysis.BoundedVariation.CutByBall.Hausdorff
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.Multiplication
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.BoundedVariation.Sobolev.Basic
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Basic.Real.ConjExponents
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.Instances.ENNReal

/-!
# Perimeter Minimizers: Cut-and-Paste and Uniform Density Estimates

This module develops the foundational theory of sets minimizing perimeter locally in an open subset
`Ω` of a finite-dimensional real inner product space `E`:

1. **Master cut-and-paste inequality**: gluing `t` inside `ball x₀ r` to `s` outside `ball x₀ r`
   adds at most `d/dr vol((t ∆ s) ∩ ball x₀ r)` at a.e. radius `r`.
2. **Definition and symmetries of `TauCeti.IsPerimeterMinimizerOn`**: invariance under a.e.
   modification, open restriction, complementation, translation, positive dilation, and linear
   isometry.
3. **Uniform upper and lower density estimates**: sharp upper perimeter bound
   `2 * P(s; B_r) ≤ P(B_r)`, uniform lower volume density bounds `c r^n ≤ vol(s ∩ B_r)` and
   `c r^n ≤ vol(B_r \ s)`, lower perimeter density `c' r^{n-1} ≤ P(s; B_r)` at every point of the
   measure-theoretic boundary `TauCeti.perimeterSupport Ω s`, and Hausdorff convergence of
   `perimeterSupport` along `L¹_loc`-convergent sequences of minimizers.
-/

@[expose] public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology ContDiff Distributions symmDiff Pointwise

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 1: Master Cut-and-Paste Inequality -/

section CutAndPaste

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Pointwise Leibniz bound for the convex combination `ψ 1_t + (1 - ψ) 1_s` of two indicators
across a smooth radial cutoff `ψ` transitioning from `1` on `closedBall x₀ r` to `0` off
`ball x₀ R`. -/
private theorem totalVariationOn_convexComb_indicator_le {Ω U_in U_out : Opens E}
    {s t : Set E} {x₀ : E} {r R : ℝ} {ψ : E → ℝ} {K : ℝ≥0}
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ)
    (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψ01 : range ψ ⊆ Icc 0 1)
    (hψ1 : EqOn ψ 1 (closedBall x₀ r)) (hψR : support ψ ⊆ ball x₀ R) (hψK : LipschitzWith K ψ)
    (hUin : closedBall x₀ R ⊆ U_in) (hUout : (Ω : Set E) \ ball x₀ r ⊆ U_out) :
    totalVariationOn μ Ω (fun x ↦ ψ x * t.indicator 1 x + (1 - ψ x) * s.indicator 1 x) ≤
      perimeter μ U_in t + perimeter μ U_out s +
        K * μ ((t ∆ s) ∩ (ball x₀ R \ ball x₀ r)) := by
  have h1 : LocallyIntegrable (1 : E → ℝ) μ := locallyIntegrable_const 1
  have hts_loc : LocallyIntegrableOn (t.indicator (1 : E → ℝ)) U_in μ :=
    (h1.indicator₀ ht).locallyIntegrableOn _
  have hss_loc : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) U_out μ :=
    (h1.indicator₀ hs).locallyIntegrableOn _
  have hψ0 (x : E) : 0 ≤ ψ x := (hψ01 (mem_range_self x)).1
  have hψle (x : E) : ψ x ≤ 1 := (hψ01 (mem_range_self x)).2
  have hsupp_in : tsupport ψ ∩ (Ω : Set E) ⊆ U_in :=
    inter_subset_left.trans ((closure_mono hψR).trans (closure_ball_subset_closedBall.trans hUin))
  have hsupp_out : tsupport (fun x ↦ 1 - ψ x) ∩ (Ω : Set E) ⊆ U_out := by
    intro x ⟨hx1, hxΩ⟩
    refine hUout ⟨hxΩ, fun hxr ↦ ?_⟩
    have hzero : (fun y ↦ 1 - ψ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
      simp [hψ1 (ball_subset_closedBall hy)]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx1
  refine totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hφd : ContDiff ℝ (∞ : WithTop ℕ∞) (φ : E → E) := φ.contDiff
  obtain ⟨ψφ, hψφ_apply⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ ψ x • ContinuousLinearMap.id ℝ E) (hψ.smul contDiff_const)
    ((inter_subset_inter_left _ (tsupport_smul_subset_left ψ fun _ ↦ ContinuousLinearMap.id ℝ E)
      ).trans hsupp_in) φ
  obtain ⟨cψφ, hcψφ_apply⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ (1 - ψ x) • ContinuousLinearMap.id ℝ E)
    ((contDiff_const.sub hψ).smul contDiff_const)
    ((inter_subset_inter_left _
      (tsupport_smul_subset_left (fun x ↦ 1 - ψ x) fun _ ↦ ContinuousLinearMap.id ℝ E)
      ).trans hsupp_out) φ
  obtain ⟨a, ha⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (hψ.fderiv_right le_rfl)
    ((inter_subset_inter_left _ (tsupport_fderiv_subset ℝ)).trans inter_subset_right) φ
  have hψφ' : (ψφ : E → E) = fun x ↦ ψ x • φ x := by rw [hψφ_apply]; rfl
  have hcψφ' : (cψφ : E → E) = fun x ↦ (1 - ψ x) • φ x := by rw [hcψφ_apply]; rfl
  have hdiv1 (x : E) :
      TestFunction.divergenceCLM ψφ x = ψ x * TestFunction.divergenceCLM φ x + a x := by
    rw [TestFunction.divergenceCLM_apply, TestFunction.divergenceCLM_apply, hψφ', ha,
      trace_fderiv_smul (hψ.differentiable (by simp) x) (hφd.differentiable (by simp) x)]
  have hdiv2 (x : E) :
      TestFunction.divergenceCLM cψφ x = (1 - ψ x) * TestFunction.divergenceCLM φ x - a x := by
    have hsub : fderiv ℝ (fun y ↦ 1 - ψ y) x = -fderiv ℝ ψ x := by
      simpa [Pi.sub_def] using ((hasFDerivAt_const (1 : ℝ) x).sub
        (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [TestFunction.divergenceCLM_apply, TestFunction.divergenceCLM_apply, hcψφ',
      trace_fderiv_smul ((contDiff_const.sub hψ).differentiable (by simp) x)
        (hφd.differentiable (by simp) x), hsub, neg_apply, ha]
    ring
  have hψφ_le (x : E) : ‖ψφ x‖ ≤ 1 := by
    rw [hψφ', norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]
    exact (mul_le_of_le_one_right (hψ0 x) (hφ x)).trans (hψle x)
  have hcψφ_le (x : E) : ‖cψφ x‖ ≤ 1 := by
    rw [hcψφ', norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hψle x))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (hψle x)) (hφ x)).trans (by linarith [hψ0 x])
  have hint_t : Integrable (fun x ↦ TestFunction.divergenceCLM ψφ x * t.indicator 1 x) μ := by
    simpa using (TestFunction.divergenceCLM ψφ).integrable_smul hts_loc
  have hint_s : Integrable (fun x ↦ TestFunction.divergenceCLM cψφ x * s.indicator 1 x) μ := by
    simpa using (TestFunction.divergenceCLM cψφ).integrable_smul hss_loc
  have hint_a : Integrable (fun x ↦ a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x)) μ := by
    simpa using a.integrable_smul
      (((h1.indicator₀ ht).sub (h1.indicator₀ hs)).locallyIntegrableOn _)
  have hsplit : ∫ x, TestFunction.divergenceCLM φ x *
        (ψ x * t.indicator 1 x + (1 - ψ x) * s.indicator 1 x) ∂μ =
      (∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x ∂μ +
        ∫ x, TestFunction.divergenceCLM cψφ x * s.indicator 1 x ∂μ) -
        ∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ := by
    rw [← integral_add hint_t hint_s, ← integral_sub (hint_t.fun_add hint_s) hint_a]
    congr 1 with x
    rw [hdiv1 x, hdiv2 x]
    ring
  have hrem : ENNReal.ofReal |∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ| ≤
      K * μ ((t ∆ s) ∩ (ball x₀ R \ ball x₀ r)) := by
    have h := φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := μ)
      (fun x ↦ (t.indicator (1 : E → ℝ) x - s.indicator 1 x) • fderiv ℝ ψ x)
    rw [← Real.eNorm_eq_ofReal_abs]
    have h_eq : ∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ =
        ∫ x, ((t.indicator (1 : E → ℝ) x - s.indicator 1 x) • fderiv ℝ ψ x) (φ x) ∂μ := by
      congr 1 with x
      simp [ha, mul_comm]
    rw [h_eq]
    refine h.trans ?_
    calc ∫⁻ x in (Ω : Set E),
          ‖(t.indicator (1 : E → ℝ) x - s.indicator 1 x) • fderiv ℝ ψ x‖ₑ ∂μ
        ≤ ∫⁻ x, ((t ∆ s) ∩ (ball x₀ R \ ball x₀ r)).indicator (fun _ ↦ (K : ℝ≥0∞)) x ∂μ := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
          have hpt : ‖t.indicator (1 : E → ℝ) x - s.indicator 1 x‖ₑ =
              ‖(t ∆ s).indicator (1 : E → ℝ) x‖ₑ := by
            by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s <;> simp [mem_symmDiff, hxt, hxs]
          rw [eNorm_smul, hpt, mul_comm]
          exact enorm_fderiv_mul_indicator_le_indicator hψ01 hψ1 hψR hψK (t ∆ s) x
      _ = K * μ ((t ∆ s) ∩ (ball x₀ R \ ball x₀ r)) :=
          lintegral_indicator_const₀
            ((ht.symmDiff hs).inter
              (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet) _
  rw [hsplit, perimeter_def, perimeter_def]
  calc ENNReal.ofReal ((∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x ∂μ +
          ∫ x, TestFunction.divergenceCLM cψφ x * s.indicator 1 x ∂μ) -
          ∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ)
      ≤ ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψφ x * t.indicator 1 x ∂μ) +
          ENNReal.ofReal (∫ x, TestFunction.divergenceCLM cψφ x * s.indicator 1 x ∂μ) +
          ENNReal.ofReal |∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ| := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans
          (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
        linarith [neg_abs_le (∫ x, a x * (t.indicator (1 : E → ℝ) x - s.indicator 1 x) ∂μ)]
    _ ≤ _ := add_le_add (add_le_add
        ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
          (by simpa using ofReal_abs_integral_le_ofReal_mul_totalVariationOn (c := 1) ψφ hψφ_le))
        ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
          (by simpa using ofReal_abs_integral_le_ofReal_mul_totalVariationOn (c := 1) cψφ hcψφ_le)))
        hrem

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The convex combination `ψ 1_t + (1 - ψ) 1_s` differs from the glued indicator
`1_{(t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)}` only on the shell
`ball x₀ R \ closedBall x₀ r`, by at most `1`. -/
private theorem enorm_convexComb_sub_glued_le {s t : Set E} {x₀ : E} {r R : ℝ} {ψ : E → ℝ}
    (hψ01 : range ψ ⊆ Icc 0 1) (hψ1 : EqOn ψ 1 (closedBall x₀ r))
    (hψR : support ψ ⊆ ball x₀ R) (x : E) :
    ‖(ψ x * t.indicator (1 : E → ℝ) x + (1 - ψ x) * s.indicator 1 x) -
        ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)).indicator 1 x‖ₑ ≤
      (ball x₀ R \ closedBall x₀ r).indicator 1 x := by
  have hψ0 : 0 ≤ ψ x := (hψ01 (mem_range_self x)).1
  have hψle : ψ x ≤ 1 := (hψ01 (mem_range_self x)).2
  by_cases hxr : x ∈ closedBall x₀ r
  · have h1 : ψ x = 1 := hψ1 hxr
    by_cases hxt : x ∈ t <;> simp [hxr, h1, hxt]
  · by_cases hxR : x ∈ ball x₀ R
    · rw [indicator_of_mem (mem_sdiff_of_mem hxR hxr), Pi.one_apply, ← ofReal_norm,
        ENNReal.ofReal_le_one, Real.norm_eq_abs]
      by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s <;>
        simp [hxr, hxt, hxs, abs_le] <;> constructor <;> linarith
    · have h0 : ψ x = 0 := notMem_support.mp fun h ↦ hxR (hψR h)
      by_cases hxs : x ∈ s <;> simp [hxr, hxR, h0, hxs]

/-- **Master cut-and-paste inequality with lower difference quotient.** Gluing `t` inside
`ball x₀ r` to `s` outside `ball x₀ r` in `Ω` yields perimeter bounded by `P(t; U_in) + P(s; U_out)`
plus the lower radial difference quotient of `μ((t ∆ s) ∩ ball x₀ ·)`. -/
theorem perimeter_union_sdiff_ball_le_add_liminf {Ω U_in U_out : Opens E} {s t : Set E}
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ)
    (hUin : closedBall x₀ r ⊆ U_in) (hUout : (Ω : Set E) \ ball x₀ r ⊆ U_out) :
    perimeter μ Ω ((t ∩ ball x₀ r) ∪ (s \ ball x₀ r)) ≤
      perimeter μ U_in t + perimeter μ U_out s +
        liminf (fun h ↦ μ ((t ∆ s) ∩ (ball x₀ (r + h) \ ball x₀ r)) / ENNReal.ofReal h)
          (𝓝[>] 0) := by
  have hball_ae : ((t ∩ ball x₀ r) ∪ (s \ ball x₀ r)) =ᵐ[μ.restrict Ω]
      ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)) := by
    have hsp : μ (sphere x₀ r) = 0 := Measure.addHaar_sphere_of_ne_zero μ x₀ hr.ne'
    have hfull : ((t ∩ ball x₀ r) ∪ (s \ ball x₀ r)) =ᵐ[μ]
        ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)) := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) hsp,
        measure_mono_null (fun x hx ↦ ?_) hsp⟩
      · simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or, not_and] at hx
        by_cases hcb : x ∈ closedBall x₀ r
        · rcases hx.1 with ⟨hxt, _⟩ | ⟨_, hnb⟩
          · exact absurd hcb (hx.2.1 hxt)
          · exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcb) (not_lt.mp hnb))
        · rcases hx.1 with ⟨_, hxb⟩ | ⟨hxs, _⟩
          · exact absurd (ball_subset_closedBall hxb) hcb
          · exact absurd hcb (hx.2.2 hxs)
      · simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or, not_and] at hx
        by_cases hxb : x ∈ ball x₀ r
        · rcases hx.1 with ⟨hxt, _⟩ | ⟨_, hnc⟩
          · exact absurd hxb (hx.2.1 hxt)
          · exact absurd (ball_subset_closedBall hxb) hnc
        · rcases hx.1 with ⟨_, hcb⟩ | ⟨hxs, _⟩
          · exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcb) (not_lt.mp hxb))
          · exact absurd hxb (hx.2.2 hxs)
    exact hfull.filter_mono (ae_mono Measure.restrict_le_self)
  rw [perimeter_congr_ae hball_ae]
  refine ENNReal.le_add_of_forall_one_lt_le_add_mul fun c hc ↦ ?_
  choose! ψ hψs hψ01 hψ1 hψR hψK using fun (h : ℝ) (hh : 0 < h) ↦
    exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv (r := r) x₀ hh hc
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall x₀ r).exists_cthickening_subset_open U_in.isOpen hUin
  rw [cthickening_closedBall hδ.le hr.le] at hδU
  have hshell (h : ℝ) : MeasurableSet (ball x₀ (r + h) \ closedBall x₀ r) :=
    measurableSet_ball.diff measurableSet_closedBall
  have hshell_lim : Tendsto (fun h ↦ μ (ball x₀ (r + h) \ closedBall x₀ r)) (𝓝[>] 0) (𝓝 0) := by
    have hlim := tendsto_measure_biInter_gt (μ := μ) (a := (0 : ℝ))
      (s := fun h ↦ ball x₀ (r + h) \ closedBall x₀ r) (fun h _ ↦ (hshell h).nullMeasurableSet)
      (fun i j _ hij ↦ sdiff_subset_sdiff_left (ball_subset_ball (by linarith)))
      ⟨1, one_pos, measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne⟩
    have hempty : ⋂ h > (0 : ℝ), ball x₀ (r + h) \ closedBall x₀ r = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      simp only [mem_iInter, Set.mem_sdiff, mem_ball, mem_closedBall] at hx
      exact (hx 1 one_pos).2 (le_of_forall_pos_lt_add fun h hh ↦ (hx h hh).1)
    rwa [hempty, measure_empty] at hlim
  have h1 : LocallyIntegrable (1 : E → ℝ) μ := locallyIntegrable_const 1
  have hglued_meas : NullMeasurableSet ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)) μ :=
    (ht.inter measurableSet_closedBall.nullMeasurableSet).union
      (hs.diff measurableSet_closedBall.nullMeasurableSet)
  have hlsc : perimeter μ Ω ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)) ≤
      liminf (fun h ↦ totalVariationOn μ Ω
        (fun x ↦ ψ h x * t.indicator 1 x + (1 - ψ h x) * s.indicator 1 x)) (𝓝[>] 0) := by
    rw [perimeter_def]
    refine totalVariationOn_le_liminf ?_ ((h1.indicator₀ hglued_meas).locallyIntegrableOn _)
      fun K _ _ ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (((h1.indicator₀ ht).continuous_mul (hψs h hh).continuous).add
        ((h1.indicator₀ hs).continuous_mul
          (continuous_const.sub (hψs h hh).continuous))).locallyIntegrableOn _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshell_lim
        (.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      calc ∫⁻ x in K, ‖(ψ h x * t.indicator (1 : E → ℝ) x + (1 - ψ h x) * s.indicator 1 x) -
              ((t ∩ closedBall x₀ r) ∪ (s \ closedBall x₀ r)).indicator 1 x‖ₑ ∂μ
          ≤ ∫⁻ x, (ball x₀ (r + h) \ closedBall x₀ r).indicator 1 x ∂μ :=
            (lintegral_mono fun x ↦ enorm_convexComb_sub_glued_le (hψ01 h hh) (hψ1 h hh)
              (hψR h hh) x).trans (setLIntegral_le_lintegral _ _)
        _ = μ (ball x₀ (r + h) \ closedBall x₀ r) := lintegral_indicator_one (hshell h)
  refine hlsc.trans ?_
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      totalVariationOn μ Ω
        (fun x ↦ ψ h x * t.indicator 1 x + (1 - ψ h x) * s.indicator 1 x) ≤
      perimeter μ U_in t + perimeter μ U_out s +
        c * (μ ((t ∆ s) ∩ (ball x₀ (r + h) \ ball x₀ r)) / ENNReal.ofReal h) := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
    refine (totalVariationOn_convexComb_indicator_le hs ht (hψs h hh.1) (hψ01 h hh.1)
      (hψ1 h hh.1) (hψR h hh.1) (hψK h hh.1)
      ((closedBall_subset_closedBall (show r + h ≤ δ + r by linarith [hh.2])).trans hδU)
      hUout).trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_inv (by simpa using hh.1), ENNReal.ofNNReal_toNNReal,
      ENNReal.div_eq_inv_mul, mul_assoc]
  refine (liminf_le_liminf hbound).trans_eq ?_
  exact ((Monotone.const_add (mul_right_mono) _).map_liminf_of_continuousAt _
    (continuous_const.add (ENNReal.continuous_const_mul ENNReal.coe_ne_top)).continuousAt).symm

/-- **Master cut-and-paste inequality at almost every radius.** For null-measurable `s, t`,
at a.e. positive radius `r`,
`P((t ∩ B_r) ∪ (s \ B_r); Ω) ≤ P(t; B_r) + P(s; Ω \ closedBall x₀ r) + d/dr μ((t ∆ s) ∩ B_r)`. -/
theorem ae_perimeter_union_sdiff_ball_le {Ω : Opens E} {s t : Set E}
    (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ) (x₀ : E) :
    ∀ᵐ r : ℝ, 0 < r →
      perimeter μ Ω ((t ∩ ball x₀ r) ∪ (s \ ball x₀ r)) ≤
        perimeter μ ⟨ball x₀ r, isOpen_ball⟩ t +
          perimeter μ ⟨(Ω : Set E) \ closedBall x₀ r, Ω.isOpen.sdiff isClosed_closedBall⟩ s +
          ENNReal.ofReal (deriv (fun ρ ↦ μ.real ((t ∆ s) ∩ ball x₀ ρ)) r) := by
  have hFin : Monotone fun ρ : ℝ ↦ perimeter μ ⟨ball x₀ ρ, isOpen_ball⟩ t := fun ρ ρ' h ↦
    perimeter_mono fun x hx ↦ ball_subset_ball h hx
  have hFout : Antitone fun ρ : ℝ ↦
      perimeter μ ⟨(Ω : Set E) \ closedBall x₀ ρ, Ω.isOpen.sdiff isClosed_closedBall⟩ s :=
    fun ρ ρ' h ↦ perimeter_mono fun x hx ↦ ⟨hx.1, fun h' ↦ hx.2 (closedBall_subset_closedBall h h')⟩
  filter_upwards [(monotone_measureReal_inter_ball μ (t ∆ s) x₀).ae_differentiableAt,
    hFin.countable_not_continuousAt.ae_notMem volume,
    hFout.countable_not_continuousAt.ae_notMem volume] with r hdiff hcont_in hcont_out hr
  rw [not_not] at hcont_in hcont_out
  have hshift_pos : Tendsto (fun h : ℝ ↦ r + h) (𝓝[>] 0) (𝓝 r) :=
    ((continuous_const.add continuous_id : Continuous fun h : ℝ ↦ r + h).tendsto' 0 r
      (add_zero r)).mono_left nhdsWithin_le_nhds
  have hshift_neg : Tendsto (fun h : ℝ ↦ r - h) (𝓝[>] 0) (𝓝 r) :=
    ((continuous_const.sub continuous_id : Continuous fun h : ℝ ↦ r - h).tendsto' 0 r
      (sub_zero r)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h : ℝ ↦
        perimeter μ ⟨ball x₀ (r + h), isOpen_ball⟩ t +
          perimeter μ ⟨(Ω : Set E) \ closedBall x₀ (r - h), Ω.isOpen.sdiff isClosed_closedBall⟩ s +
          ENNReal.ofReal (deriv (fun ρ ↦ μ.real ((t ∆ s) ∩ ball x₀ ρ)) r))
      (𝓝[>] 0)
      (𝓝 (perimeter μ ⟨ball x₀ r, isOpen_ball⟩ t +
        perimeter μ ⟨(Ω : Set E) \ closedBall x₀ r, Ω.isOpen.sdiff isClosed_closedBall⟩ s +
        ENNReal.ofReal (deriv (fun ρ ↦ μ.real ((t ∆ s) ∩ ball x₀ ρ)) r))) :=
    ((hcont_in.tendsto.comp hshift_pos).add (hcont_out.tendsto.comp hshift_neg)).add_const _
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hUin : closedBall x₀ r ⊆ (⟨ball x₀ (r + h), isOpen_ball⟩ : Opens E) :=
    closedBall_subset_ball (lt_add_of_pos_right r hh)
  have hUout : (Ω : Set E) \ ball x₀ r ⊆
      (⟨(Ω : Set E) \ closedBall x₀ (r - h), Ω.isOpen.sdiff isClosed_closedBall⟩ : Opens E) :=
    fun x ⟨hxΩ, hxnb⟩ ↦ ⟨hxΩ, fun hcb ↦ hxnb (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hcb)
      (sub_lt_self r hh)))⟩
  have hliminf := perimeter_union_sdiff_ball_le_add_liminf (μ := μ) (Ω := Ω) hr hs ht hUin hUout
  rwa [(tendsto_measure_inter_ball_sdiff_ball_div_of_hasDerivWithinAt (ht.symmDiff hs)
    hdiff.hasDerivAt.hasDerivWithinAt).liminf_eq] at hliminf

end CutAndPaste

/-! ### Part 2: Perimeter Minimizers and Symmetries -/

section MinimizerDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- A set `s ⊆ E` is a **perimeter minimizer** in an open set `Ω ⊆ E` if it has locally finite
perimeter in `Ω` and for every null-measurable competitor `t` agreeing with `s` a.e. outside a
compact subset `K ⊆ Ω`, `P(s; V) ≤ P(t; V)` on every open `V` with `K ⊆ V ⊆ Ω`. -/
def IsPerimeterMinimizerOn (Ω : Opens E) (s : Set E) : Prop :=
  HasLocallyFinitePerimeterOn volume Ω s ∧
    ∀ (t : Set E) (K : Set E), NullMeasurableSet t volume → IsCompact K → K ⊆ Ω →
      volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 →
      ∀ V : Opens E, K ⊆ (V : Set E) → V ≤ Ω → perimeter volume V s ≤ perimeter volume V t

variable {Ω Ω' : Opens E} {s s' : Set E}

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem IsPerimeterMinimizerOn.hasLocallyFinitePerimeterOn (hs : IsPerimeterMinimizerOn Ω s) :
    HasLocallyFinitePerimeterOn volume Ω s := hs.1

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem IsPerimeterMinimizerOn.perimeter_le (hs : IsPerimeterMinimizerOn Ω s) {t K : Set E}
    (ht : NullMeasurableSet t volume) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hdiff : volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0) {V : Opens E} (hKV : K ⊆ (V : Set E))
    (hVΩ : V ≤ Ω) :
    perimeter volume V s ≤ perimeter volume V t :=
  hs.2 t K ht hK hKΩ hdiff V hKV hVΩ

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Modifying a perimeter minimizer on a Lebesgue null set inside `Ω` preserves minimality. -/
theorem IsPerimeterMinimizerOn.congr_ae (hs : IsPerimeterMinimizerOn Ω s)
    (h : s =ᵐ[volume.restrict Ω] s') : IsPerimeterMinimizerOn Ω s' := by
  refine ⟨hs.1.congr_ae h, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  have hs' : volume ((s ∆ s') ∩ Ω) = 0 := by
    have h1 := ae_eq_set.mp h
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet,
      Measure.restrict_apply' Ω.isOpen.measurableSet] at h1
    have hsub : (s ∆ s') ∩ Ω ⊆ (s \ s') ∩ Ω ∪ (s' \ s) ∩ Ω := by
      intro x ⟨hx, hxΩ⟩; rcases hx with h1' | h2'
      · exact Or.inl ⟨h1', hxΩ⟩
      · exact Or.inr ⟨h2', hxΩ⟩
    exact measure_mono_null hsub (measure_union_null h1.1 h1.2)
  have hdiff' : volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 := by
    have hsub : (s ∆ t) ∩ ((Ω : Set E) \ K) ⊆ ((s ∆ s') ∩ Ω) ∪ ((s' ∆ t) ∩ ((Ω : Set E) \ K)) := by
      intro x ⟨hx, hxΩ, hxK⟩
      by_cases hmem : x ∈ s ∆ s'
      · exact Or.inl ⟨hmem, hxΩ⟩
      · refine Or.inr ⟨?_, hxΩ, hxK⟩
        have hiff : x ∈ s ↔ x ∈ s' :=
          ⟨fun h1' ↦ by_contra fun h2' ↦ hmem (Or.inl ⟨h1', h2'⟩),
           fun h2' ↦ by_contra fun h1' ↦ hmem (Or.inr ⟨h2', h1'⟩)⟩
        rcases hx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨hiff.mp h1', h2'⟩
        · exact Or.inr ⟨h1', mt hiff.mpr h2'⟩
    exact measure_mono_null hsub (measure_union_null hs' hdiff)
  rw [← perimeter_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono hVΩ le_rfl)))]
  exact hs.perimeter_le ht hK hKΩ hdiff' hKV hVΩ

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- A perimeter minimizer on `Ω` is a perimeter minimizer on every smaller open set `Ω' ≤ Ω`. -/
theorem IsPerimeterMinimizerOn.mono_opens (hs : IsPerimeterMinimizerOn Ω s) (h : Ω' ≤ Ω) :
    IsPerimeterMinimizerOn Ω' s := by
  refine ⟨hs.1.mono_opens h, fun t K ht hK hKΩ' hdiff V hKV hVΩ' ↦ ?_⟩
  let t' : Set E := (t ∩ Ω') ∪ ((s ∩ Ω) \ Ω')
  have ht' : NullMeasurableSet t' volume :=
    (ht.inter Ω'.isOpen.measurableSet.nullMeasurableSet).union
      (hs.1.nullMeasurableSet_inter.diff Ω'.isOpen.measurableSet.nullMeasurableSet)
  have hdiff' : volume ((s ∆ t') ∩ ((Ω : Set E) \ K)) = 0 := by
    refine measure_mono_null (fun x ⟨hx, hxΩ, hxK⟩ ↦ ?_) hdiff
    by_cases hxΩ' : x ∈ (Ω' : Set E)
    · refine ⟨?_, hxΩ', hxK⟩
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, fun hxt ↦ h2 (Or.inl ⟨hxt, hxΩ'⟩)⟩
      · rcases h1 with ⟨hxt, _⟩ | ⟨_, hnot⟩
        · exact Or.inr ⟨hxt, h2⟩
        · exact absurd hxΩ' hnot
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Or.inr ⟨⟨h1, hxΩ⟩, hxΩ'⟩) h2
      · rcases h1 with ⟨_, hmem⟩ | ⟨⟨hxs, _⟩, _⟩
        · exact absurd hmem hxΩ'
        · exact absurd hxs h2
  have hpt : t' ∩ V = t ∩ V := by
    ext x
    constructor
    · rintro ⟨⟨hxt, _⟩ | ⟨_, hnot⟩, hxV⟩
      · exact ⟨hxt, hxV⟩
      · exact absurd (hVΩ' hxV) hnot
    · rintro ⟨hxt, hxV⟩
      exact ⟨Or.inl ⟨hxt, hVΩ' hxV⟩, hxV⟩
  rw [← perimeter_congr_of_inter_eq hpt]
  exact hs.perimeter_le ht' hK (hKΩ'.trans h) hdiff' hKV (hVΩ'.trans h)

/-- Complementation preserves perimeter minimality. -/
theorem IsPerimeterMinimizerOn.compl (hs : IsPerimeterMinimizerOn Ω s) :
    IsPerimeterMinimizerOn Ω sᶜ := by
  refine ⟨hs.1.compl, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  rw [perimeter_compl, ← perimeter_compl (s := t)]
  have hsymm : s ∆ tᶜ = sᶜ ∆ t := by
    ext x; by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [mem_symmDiff, hxs, hxt]
  exact hs.perimeter_le ht.compl hK hKΩ (by rwa [hsymm]) hKV hVΩ

/-- Translation preserves perimeter minimality. -/
theorem IsPerimeterMinimizerOn.preimage_addRight (hs : IsPerimeterMinimizerOn Ω s) (h : E) :
    IsPerimeterMinimizerOn (⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩)
      ((· + h) ⁻¹' s) := by
  set Ωh : Opens E := ⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩
  have hloc : HasLocallyFinitePerimeterOn volume Ωh ((· + h) ⁻¹' s) := by
    refine ⟨?_, fun K hK hKΩ ↦ ?_⟩
    · have hmeas : NullMeasurableSet (((· + h) ⁻¹' s) ∩ Ωh) volume := by
        have hpre : ((· + h) ⁻¹' s) ∩ (Ωh : Set E) = (· + h) ⁻¹' (s ∩ Ω) := rfl
        rw [hpre]
        exact hs.1.nullMeasurableSet_inter.preimage
          (measurePreserving_add_right volume h).quasiMeasurePreserving
      exact locallyIntegrableOn_indicator_const
        ((MeasureTheory.nullMeasurableSet_restrict Ωh.isOpen.measurableSet.nullMeasurableSet).mpr
          hmeas) 1
    · obtain ⟨U, hKU, hUfin⟩ := hs.1.exists_opens_totalVariationOn_ne_top
        (hK.image (continuous_add_const h)) (image_subset_iff.mpr hKΩ)
      refine ⟨⟨(· + h) ⁻¹' (U : Set E), U.isOpen.preimage (continuous_add_const h)⟩,
        fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
      rw [← perimeter_def, perimeter_preimage_add_right (Ω := U) (fun _ hx ↦ hx)
        (fun y hy ↦ by change y - h + h ∈ U; simpa using hy)]
      rwa [← perimeter_def] at hUfin
  refine ⟨hloc, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  let Kh : Set E := (· + h) '' K
  let Vh : Opens E := ⟨(· + (-h)) ⁻¹' (V : Set E), V.isOpen.preimage (continuous_add_const (-h))⟩
  let th : Set E := (· + (-h)) ⁻¹' t
  have hKh : IsCompact Kh := hK.image (continuous_add_const h)
  have hKhΩ : Kh ⊆ Ω := image_subset_iff.mpr hKΩ
  have hKhVh : Kh ⊆ (Vh : Set E) := by
    rintro _ ⟨x, hxK, rfl⟩; change x + h + -h ∈ V; simpa using hKV hxK
  have hVhΩ : Vh ≤ Ω := by
    intro y hy; have hmem := hVΩ hy; change y + -h + h ∈ (Ω : Set E) at hmem; simpa using hmem
  have hth : NullMeasurableSet th volume :=
    ht.preimage (measurePreserving_add_right volume (-h)).quasiMeasurePreserving
  have hdiff' : volume ((s ∆ th) ∩ ((Ω : Set E) \ Kh)) = 0 := by
    have hpre : (· + h) ⁻¹' ((s ∆ th) ∩ ((Ω : Set E) \ Kh)) =
        (((· + h) ⁻¹' s) ∆ t) ∩ ((Ωh : Set E) \ K) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_symmDiff, Set.mem_sdiff, Kh, th, Ωh, Opens.coe_mk]
      simp
    rw [← (measurePreserving_add_right volume h).measure_preimage_emb
      (Homeomorph.addRight h).measurableEmbedding, hpre]
    exact hdiff
  have hV_eq : V = ⟨(· + h) ⁻¹' (Vh : Set E), Vh.isOpen.preimage (continuous_add_const h)⟩ := by
    ext x; simp [Vh]
  have hs_eq : perimeter volume V ((· + h) ⁻¹' s) = perimeter volume Vh s := by
    rw [hV_eq]; exact perimeter_preimage_add_right (Ω := Vh) (fun _ hx ↦ hx)
      (fun y hy ↦ by change y - h + h ∈ Vh; simpa using hy)
  have ht_eq : perimeter volume V t = perimeter volume Vh th := by
    have hts : t = (· + h) ⁻¹' th := by ext x; simp [th]
    rw [hts, hV_eq]
    exact perimeter_preimage_add_right (Ω := Vh) (fun _ hx ↦ hx)
      (fun y hy ↦ by change y - h + h ∈ Vh; simpa using hy)
  rw [hs_eq, ht_eq]
  exact hs.perimeter_le hth hKh hKhΩ hdiff' hKhVh hVhΩ

/-- Positive dilation preserves perimeter minimality. -/
theorem IsPerimeterMinimizerOn.preimage_smul (hs : IsPerimeterMinimizerOn Ω s) {r : ℝ}
    (hr : 0 < r) :
    IsPerimeterMinimizerOn (⟨(r • ·) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_const_smul r)⟩)
      ((r • ·) ⁻¹' s) := by
  set Ωr : Opens E := ⟨(r • ·) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_const_smul r)⟩
  have hqmp (c : ℝ) (hc : 0 < c) : QuasiMeasurePreserving (c • · : E → E) volume volume := by
    refine ⟨(continuous_const_smul c).measurable.aemeasurable,
      Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
    rw [Measure.map_apply (continuous_const_smul c).measurable hA]
    have hpre : (c • · : E → E) ⁻¹' A = c⁻¹ • A := by
      ext x
      exact ⟨fun hx ↦ ⟨c • x, hx, inv_smul_smul₀ hc.ne' x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ hc.ne'] using hy⟩
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le), hA0, mul_zero]
  have hloc : HasLocallyFinitePerimeterOn volume Ωr ((r • ·) ⁻¹' s) := by
    refine ⟨?_, fun K hK hKΩ ↦ ?_⟩
    · have hmeas : NullMeasurableSet (((r • ·) ⁻¹' s) ∩ Ωr) volume := by
        have hpre : ((r • ·) ⁻¹' s) ∩ (Ωr : Set E) = (r • ·) ⁻¹' (s ∩ Ω) := rfl
        rw [hpre]
        exact hs.1.nullMeasurableSet_inter.preimage (hqmp r hr)
      exact locallyIntegrableOn_indicator_const
        ((MeasureTheory.nullMeasurableSet_restrict Ωr.isOpen.measurableSet.nullMeasurableSet).mpr
          hmeas) 1
    · obtain ⟨U, hKU, hUfin⟩ := hs.1.exists_opens_totalVariationOn_ne_top
        (hK.image (continuous_const_smul r)) (image_subset_iff.mpr hKΩ)
      refine ⟨⟨(r • ·) ⁻¹' (U : Set E), U.isOpen.preimage (continuous_const_smul r)⟩,
        fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
      rw [← perimeter_def, perimeter_preimage_smul (r := r) (Ω := U) (fun _ hx ↦ hx) (fun y hy ↦ by
        change r • (r⁻¹ • y) ∈ U; simpa [smul_inv_smul₀ hr.ne'] using hy)]
      rw [← perimeter_def] at hUfin
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin
  refine ⟨hloc, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  let Kr : Set E := (r • ·) '' K
  let Vr : Opens E := ⟨(r⁻¹ • ·) ⁻¹' (V : Set E), V.isOpen.preimage (continuous_const_smul r⁻¹)⟩
  let tr : Set E := (r⁻¹ • ·) ⁻¹' t
  have hKr : IsCompact Kr := hK.image (continuous_const_smul r)
  have hKrΩ : Kr ⊆ Ω := image_subset_iff.mpr hKΩ
  have hKrVr : Kr ⊆ (Vr : Set E) := by
    rintro _ ⟨x, hxK, rfl⟩; change r⁻¹ • (r • x) ∈ V; simpa [inv_smul_smul₀ hr.ne'] using hKV hxK
  have hVrΩ : Vr ≤ Ω := by
    intro y hy; have hmem := hVΩ hy; change r • (r⁻¹ • y) ∈ (Ω : Set E) at hmem
    simpa [smul_inv_smul₀ hr.ne'] using hmem
  have htr : NullMeasurableSet tr volume := ht.preimage (hqmp r⁻¹ (inv_pos.mpr hr))
  have hdiff' : volume ((s ∆ tr) ∩ ((Ω : Set E) \ Kr)) = 0 := by
    have hpre : (r • ·) ⁻¹' ((s ∆ tr) ∩ ((Ω : Set E) \ Kr)) =
        (((r • ·) ⁻¹' s) ∆ t) ∩ ((Ωr : Set E) \ K) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_symmDiff, Set.mem_sdiff, Kr, tr, Ωr, Opens.coe_mk]
      simp [inv_smul_smul₀ hr.ne', smul_mem_smul_set_iff₀ hr.ne']
    have hbi : Function.Surjective (r • · : E → E) := fun y ↦ ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩
    have himg' : (s ∆ tr) ∩ ((Ω : Set E) \ Kr) =
        r • ((((r • ·) ⁻¹' s) ∆ t) ∩ ((Ωr : Set E) \ K)) := by
      rw [← hpre]; exact (image_preimage_eq _ hbi).symm
    rw [himg', Measure.addHaar_smul_of_nonneg volume hr.le, hdiff, mul_zero]
  have hV_eq : V = ⟨(r • ·) ⁻¹' (Vr : Set E), Vr.isOpen.preimage (continuous_const_smul r)⟩ := by
    ext x; simp [Vr, inv_smul_smul₀ hr.ne']
  have hs_eq : perimeter volume V ((r • ·) ⁻¹' s) =
      ENNReal.ofReal (|r| / |r| ^ finrank ℝ E) * perimeter volume Vr s := by
    rw [hV_eq]; exact perimeter_preimage_smul (r := r) (Ω := Vr) (fun _ hx ↦ hx) (fun y hy ↦ by
      change r • (r⁻¹ • y) ∈ Vr; simpa [smul_inv_smul₀ hr.ne'] using hy)
  have ht_eq : perimeter volume V t =
      ENNReal.ofReal (|r| / |r| ^ finrank ℝ E) * perimeter volume Vr tr := by
    have hts : t = (r • ·) ⁻¹' tr := by ext x; simp [tr, inv_smul_smul₀ hr.ne']
    rw [hts, hV_eq]
    exact perimeter_preimage_smul (r := r) (Ω := Vr) (fun _ hx ↦ hx) (fun y hy ↦ by
      change r • (r⁻¹ • y) ∈ Vr; simpa [smul_inv_smul₀ hr.ne'] using hy)
  rw [hs_eq, ht_eq]
  gcongr
  exact hs.perimeter_le htr hKr hKrΩ hdiff' hKrVr hVrΩ

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Linear isometries preserve perimeter minimality. -/
theorem IsPerimeterMinimizerOn.preimage_lie {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasureSpace E'] [BorelSpace E']
    [(volume : Measure E').IsAddHaarMeasure]
    (e : E' ≃ₗᵢ[ℝ] E) (he : MeasurePreserving e volume volume)
    (hs : IsPerimeterMinimizerOn Ω s) :
    IsPerimeterMinimizerOn (⟨e ⁻¹' (Ω : Set E), Ω.isOpen.preimage e.continuous⟩) (e ⁻¹' s) := by
  set Ωe : Opens E' := ⟨e ⁻¹' (Ω : Set E), Ω.isOpen.preimage e.continuous⟩
  have hloc : HasLocallyFinitePerimeterOn volume Ωe (e ⁻¹' s) := by
    refine ⟨?_, fun K hK hKΩ ↦ ?_⟩
    · have hmeas : NullMeasurableSet ((e ⁻¹' s) ∩ Ωe) volume := by
        have hpre : (e ⁻¹' s) ∩ (Ωe : Set E') = e ⁻¹' (s ∩ Ω) := rfl
        rw [hpre]
        exact hs.1.nullMeasurableSet_inter.preimage he.quasiMeasurePreserving
      exact locallyIntegrableOn_indicator_const
        ((MeasureTheory.nullMeasurableSet_restrict Ωe.isOpen.measurableSet.nullMeasurableSet).mpr
          hmeas) 1
    · obtain ⟨U, hKU, hUfin⟩ := hs.1.exists_opens_totalVariationOn_ne_top
        (hK.image e.continuous) (image_subset_iff.mpr hKΩ)
      refine ⟨⟨e ⁻¹' (U : Set E), U.isOpen.preimage e.continuous⟩,
        fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
      rw [← perimeter_def, LinearIsometryEquiv.perimeter_preimage e he
        e.symm.continuous.measurable (Ω := U) (fun _ hx ↦ hx)
        (fun y hy ↦ by change e (e.symm y) ∈ U; simpa using hy)]
      rwa [← perimeter_def] at hUfin
  refine ⟨hloc, fun t K ht hK hKΩ hdiff V hKV hVΩ ↦ ?_⟩
  let Ke : Set E := e '' K
  let Ve : Opens E := ⟨e.symm ⁻¹' (V : Set E'), V.isOpen.preimage e.symm.continuous⟩
  let te : Set E := e.symm ⁻¹' t
  have hKe : IsCompact Ke := hK.image e.continuous
  have hKeΩ : Ke ⊆ Ω := image_subset_iff.mpr hKΩ
  have hKeVe : Ke ⊆ (Ve : Set E) := by
    rintro _ ⟨x, hxK, rfl⟩; change e.symm (e x) ∈ V; simpa using hKV hxK
  have hVeΩ : Ve ≤ Ω := by
    intro y hy; have hmem := hVΩ hy; change e (e.symm y) ∈ (Ω : Set E) at hmem; simpa using hmem
  have hsymm_mp : MeasurePreserving e.symm volume volume := he.symm e.toHomeomorph.toMeasurableEquiv
  have hte : NullMeasurableSet te volume := ht.preimage hsymm_mp.quasiMeasurePreserving
  have hdiff' : volume ((s ∆ te) ∩ ((Ω : Set E) \ Ke)) = 0 := by
    have hpre : e ⁻¹' ((s ∆ te) ∩ ((Ω : Set E) \ Ke)) =
        ((e ⁻¹' s) ∆ t) ∩ ((Ωe : Set E') \ K) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_symmDiff, Set.mem_sdiff, Ke, te, Ωe, Opens.coe_mk]
      have hxK : e x ∈ e '' K ↔ x ∈ K := e.injective.mem_set_image
      simp [hxK]
    rw [← he.measure_preimage_emb e.toHomeomorph.measurableEmbedding, hpre]
    exact hdiff
  have hV_eq : V = ⟨e ⁻¹' (Ve : Set E), Ve.isOpen.preimage e.continuous⟩ := by
    ext x; simp [Ve]
  have hs_eq : perimeter volume V (e ⁻¹' s) = perimeter volume Ve s := by
    rw [hV_eq]
    exact LinearIsometryEquiv.perimeter_preimage e he e.symm.continuous.measurable (Ω := Ve)
      (fun _ hx ↦ hx) (fun y hy ↦ by change e (e.symm y) ∈ Ve; simpa using hy)
  have ht_eq : perimeter volume V t = perimeter volume Ve te := by
    have hts : t = e ⁻¹' te := by ext x; simp [te]
    rw [hts, hV_eq]
    exact LinearIsometryEquiv.perimeter_preimage e he e.symm.continuous.measurable (Ω := Ve)
      (fun _ hx ↦ hx) (fun y hy ↦ by change e (e.symm y) ∈ Ve; simpa using hy)
  rw [hs_eq, ht_eq]
  exact hs.perimeter_le hte hKe hKeΩ hdiff' hKeVe hVeΩ

end MinimizerDef

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]

/-- For a set of locally finite perimeter on `Ω`, the perimeter in an open ball `ball x₀ r` plus the
perimeter in `V \ closedBall x₀ r` is at most the perimeter in `V` whenever `ball x₀ r ⊆ V ≤ Ω`. -/
theorem HasLocallyFinitePerimeterOn.perimeter_ball_add_sdiff_le {Ω V : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) {x₀ : E} {r : ℝ}
    (hBV : ball x₀ r ⊆ (V : Set E)) (hVΩ : V ≤ Ω) :
    perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s +
        perimeter volume ⟨(V : Set E) \ closedBall x₀ r, V.isOpen.sdiff isClosed_closedBall⟩ s ≤
      perimeter volume V s := by
  set lam := variationMeasure volume Ω (s.indicator 1)
  have hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (s.indicator 1) ≠ ⊤ :=
    fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ
  rw [perimeter_def, perimeter_def, perimeter_def,
    ← variationMeasure_preimage_coe hs.locallyIntegrableOn hfin (hBV.trans hVΩ),
    ← variationMeasure_preimage_coe hs.locallyIntegrableOn hfin (sdiff_subset.trans hVΩ),
    ← variationMeasure_preimage_coe hs.locallyIntegrableOn hfin hVΩ]
  have hdisj : Disjoint (((↑) : Ω → E) ⁻¹' ball x₀ r)
      (((↑) : Ω → E) ⁻¹' ((V : Set E) \ closedBall x₀ r)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 (ball_subset_closedBall hx1)
  have hmeas : MeasurableSet (((↑) : Ω → E) ⁻¹' ((V : Set E) \ closedBall x₀ r)) :=
    (V.isOpen.sdiff isClosed_closedBall).measurableSet.preimage continuous_subtypeVal.measurable
  simp only [Opens.coe_mk]
  rw [← measure_union hdisj hmeas]
  exact measure_mono (union_subset (preimage_mono hBV) (preimage_mono sdiff_subset))

end

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 3: Uniform Density Estimates, Measure-Theoretic Boundary, and Hausdorff Convergence -/

section DensityEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Key comparison inequality for a perimeter minimizer: for a.e. `r ∈ (0, R)` with
`closedBall x₀ R ⊆ Ω` and any null-measurable competitor `t`,
`P(s; B_r) ≤ P(t; B_r) + d/dr vol((t ∆ s) ∩ B_r)`. -/
theorem IsPerimeterMinimizerOn.ae_perimeter_ball_le_add_deriv {Ω : Opens E} {s t : Set E}
    (hs : IsPerimeterMinimizerOn Ω s) (ht : NullMeasurableSet t volume) {x₀ : E} {R : ℝ}
    (hR : closedBall x₀ R ⊆ Ω) :
    ∀ᵐ r : ℝ, r ∈ Ioo 0 R →
      perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s ≤
        perimeter volume ⟨ball x₀ r, isOpen_ball⟩ t +
          ENNReal.ofReal (deriv (fun ρ ↦ volume.real ((t ∆ s) ∩ ball x₀ ρ)) r) := by
  let s' : Set E := s ∩ Ω
  have hs'_meas : NullMeasurableSet s' volume := hs.1.nullMeasurableSet_inter
  have hs'_ae : s =ᵐ[volume.restrict Ω] s' := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [s', hx]
  have hs' : IsPerimeterMinimizerOn Ω s' := hs.congr_ae hs'_ae
  set V : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  have hVΩ : V ≤ Ω := ball_subset_closedBall.trans hR
  have hPV_lt : perimeter volume V s' ≠ ⊤ := by
    obtain ⟨U, hKU, hUfin⟩ :=
      hs'.1.exists_opens_totalVariationOn_ne_top (isCompact_closedBall x₀ R) hR
    exact ne_top_of_le_ne_top hUfin (by
      rw [← perimeter_def]
      exact perimeter_mono (ball_subset_closedBall.trans hKU))
  filter_upwards [ae_perimeter_union_sdiff_ball_le (μ := volume) (Ω := V) hs'_meas ht x₀]
    with r hcut hr
  have hcut' := hcut hr.1
  let w : Set E := (t ∩ ball x₀ r) ∪ (s' \ ball x₀ r)
  have hw_meas : NullMeasurableSet w volume :=
    (ht.inter measurableSet_ball.nullMeasurableSet).union
      (hs'_meas.diff measurableSet_ball.nullMeasurableSet)
  have hmin : perimeter volume V s' ≤ perimeter volume V w := by
    refine hs'.perimeter_le hw_meas (isCompact_closedBall x₀ r)
      ((closedBall_subset_closedBall hr.2.le).trans hR) ?_ (closedBall_subset_ball hr.2) hVΩ
    have hempty : (s' ∆ w) ∩ ((Ω : Set E) \ closedBall x₀ r) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_symmDiff, Set.mem_sdiff, mem_empty_iff_false, iff_false,
        not_and, w]
      intro hx hxΩ hncb
      have hnb : x ∉ ball x₀ r := fun h ↦ hncb (ball_subset_closedBall h)
      rcases hx with ⟨hxs, hnw⟩ | ⟨hwx, hns⟩
      · exact hnw (Or.inr ⟨hxs, hnb⟩)
      · rcases hwx with ⟨_, hxb⟩ | ⟨hxs, _⟩
        · exact hnb hxb
        · exact hns hxs
    rw [hempty, measure_empty]
  have hsplit := hs'.1.perimeter_ball_add_sdiff_le (V := V) (ball_subset_ball hr.2.le) hVΩ
  set Vout : Opens E := ⟨(V : Set E) \ closedBall x₀ r, V.isOpen.sdiff isClosed_closedBall⟩
  have hcomb : perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s' + perimeter volume Vout s' ≤
      (perimeter volume ⟨ball x₀ r, isOpen_ball⟩ t +
        ENNReal.ofReal (deriv (fun ρ ↦ volume.real ((t ∆ s') ∩ ball x₀ ρ)) r)) +
        perimeter volume Vout s' := by
    calc _ ≤ perimeter volume V s' := hsplit
      _ ≤ perimeter volume V w := hmin
      _ ≤ _ := hcut'.trans_eq (by ac_rfl)
  have hout_ne : perimeter volume Vout s' ≠ ⊤ :=
    ne_top_of_le_ne_top hPV_lt (perimeter_mono sdiff_subset)
  have hres := (ENNReal.add_le_add_iff_right hout_ne).mp hcomb
  have hPs : perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s =
      perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s' :=
    perimeter_congr_ae (hs'_ae.filter_mono
      (ae_mono (Measure.restrict_mono ((ball_subset_ball hr.2.le).trans hVΩ) le_rfl)))
  have hderiv : deriv (fun ρ ↦ volume.real ((t ∆ s') ∩ ball x₀ ρ)) r =
      deriv (fun ρ ↦ volume.real ((t ∆ s) ∩ ball x₀ ρ)) r := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Iio_mem_nhds hr.2] with ρ (hρ : ρ < R)
    congr 1
    ext x
    simp only [mem_inter_iff, mem_symmDiff, s']
    by_cases hxb : x ∈ ball x₀ ρ
    · have hxΩ : x ∈ (Ω : Set E) := hR (ball_subset_closedBall (ball_subset_ball hρ.le hxb))
      simp [hxb, hxΩ]
    · simp [hxb]
  rw [hPs, ← hderiv]
  exact hres

/-- For a perimeter minimizer `s` on `Ω` and `closedBall x₀ R ⊆ Ω`, at a.e. `r ∈ (0, R)`,
`P(s; ball x₀ r) ≤ d/dr vol(s ∩ ball x₀ r)`. -/
theorem IsPerimeterMinimizerOn.ae_perimeter_ball_le_deriv_measureReal {Ω : Opens E} {s : Set E}
    (hs : IsPerimeterMinimizerOn Ω s) {x₀ : E} {R : ℝ} (hR : closedBall x₀ R ⊆ Ω) :
    ∀ᵐ r : ℝ, r ∈ Ioo 0 R →
      perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s ≤
        ENNReal.ofReal (deriv (fun ρ ↦ volume.real (s ∩ ball x₀ ρ)) r) := by
  filter_upwards [hs.ae_perimeter_ball_le_add_deriv MeasurableSet.empty.nullMeasurableSet hR]
    with r h hr
  have h1 := h hr
  have hem : (∅ : Set E) ∆ s = s := by ext x; simp [mem_symmDiff]
  simpa only [perimeter_empty, zero_add, hem] using h1

/-- Sharp upper perimeter density estimate for a perimeter minimizer:
for every `r > 0` with `closedBall x₀ r ⊆ Ω`,
`2 * P(s; ball x₀ r) ≤ P(ball x₀ r)`. -/
theorem IsPerimeterMinimizerOn.two_mul_perimeter_ball_le {Ω : Opens E} {s : Set E}
    (hs : IsPerimeterMinimizerOn Ω s) {x₀ : E} {r : ℝ} (hr : 0 < r) (hR : closedBall x₀ r ⊆ Ω) :
    2 * perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s ≤ perimeter volume ⊤ (ball x₀ r) := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall x₀ r).exists_cthickening_subset_open Ω.isOpen hR
  rw [cthickening_closedBall hδ.le hr.le] at hδΩ
  set R := δ + r
  have hrR : r < R := lt_add_of_pos_left r hδ
  have hball_vol (ρ : ℝ) (hρ : 0 < ρ) :
      volume.real (ball x₀ ρ) = ρ ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ.le _), measureReal_def]
  have h_ae : ∀ᵐ ρ : ℝ, ρ ∈ Ioo r R →
      2 * perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s ≤
        ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
          volume.real (ball (0 : E) 1)) := by
    filter_upwards [hs.ae_perimeter_ball_le_deriv_measureReal hδΩ,
      hs.compl.ae_perimeter_ball_le_deriv_measureReal hδΩ,
      (monotone_measureReal_inter_ball volume s x₀).ae_differentiableAt,
      (monotone_measureReal_inter_ball volume sᶜ x₀).ae_differentiableAt]
      with ρ h1 h2 hd1 hd2 hρ
    have hρ0 : 0 < ρ := hr.trans hρ.1
    have h1' := h1 ⟨hρ0, hρ.2⟩
    have h2' := h2 ⟨hρ0, hρ.2⟩
    rw [perimeter_compl] at h2'
    have hsum_fn : (fun t ↦ volume.real (s ∩ ball x₀ t) + volume.real (sᶜ ∩ ball x₀ t)) =ᶠ[𝓝 ρ]
        (fun t ↦ t ^ finrank ℝ E * volume.real (ball (0 : E) 1)) := by
      filter_upwards [Ioo_mem_nhds hρ0 hρ.2] with t ht
      have hts : NullMeasurableSet (s ∩ ball x₀ t) volume := by
        have : s ∩ ball x₀ t = (s ∩ Ω) ∩ ball x₀ t := by
          ext y; constructor
          · rintro ⟨hys, hyb⟩
            exact ⟨⟨hys, hδΩ (ball_subset_closedBall (ball_subset_ball ht.2.le hyb))⟩, hyb⟩
          · rintro ⟨⟨hys, _⟩, hyb⟩; exact ⟨hys, hyb⟩
        rw [this]
        exact hs.1.nullMeasurableSet_inter.inter measurableSet_ball.nullMeasurableSet
      have htsc : NullMeasurableSet (sᶜ ∩ ball x₀ t) volume := by
        have : sᶜ ∩ ball x₀ t = ball x₀ t \ (s ∩ ball x₀ t) := by
          ext y; simp [and_comm]
        rw [this]
        exact measurableSet_ball.nullMeasurableSet.diff hts
      have hdisj : Disjoint (s ∩ ball x₀ t) (sᶜ ∩ ball x₀ t) :=
        disjoint_compl_right.mono inter_subset_left inter_subset_left
      have hunion : (s ∩ ball x₀ t) ∪ (sᶜ ∩ ball x₀ t) = ball x₀ t := by
        rw [← union_inter_distrib_right, union_compl_self, univ_inter]
      rw [← measureReal_union₀ htsc hdisj.aedisjoint
          (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
          (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne),
        hunion, hball_vol t ht.1]
    have hderiv_sum : deriv (fun t ↦ volume.real (s ∩ ball x₀ t)) ρ +
        deriv (fun t ↦ volume.real (sᶜ ∩ ball x₀ t)) ρ =
        (finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) * volume.real (ball (0 : E) 1) := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ finrank ℝ E * volume.real (ball (0 : E) 1))
          ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) * volume.real (ball (0 : E) 1)) ρ :=
        (hasDerivAt_pow (finrank ℝ E) ρ).mul_const _
      have hadd := hd1.hasDerivAt.add hd2.hasDerivAt
      exact hadd.unique (hpow.congr_of_eventuallyEq hsum_fn)
    have hd1_nn : 0 ≤ deriv (fun t ↦ volume.real (s ∩ ball x₀ t)) ρ :=
      (monotone_measureReal_inter_ball volume s x₀).deriv_nonneg
    have hd2_nn : 0 ≤ deriv (fun t ↦ volume.real (sᶜ ∩ ball x₀ t)) ρ :=
      (monotone_measureReal_inter_ball volume sᶜ x₀).deriv_nonneg
    calc 2 * perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s
        = perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s +
            perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s := two_mul _
      _ ≤ ENNReal.ofReal (deriv (fun t ↦ volume.real (s ∩ ball x₀ t)) ρ) +
            ENNReal.ofReal (deriv (fun t ↦ volume.real (sᶜ ∩ ball x₀ t)) ρ) := add_le_add h1' h2'
      _ = ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
            volume.real (ball (0 : E) 1)) := by
          rw [← ENNReal.ofReal_add hd1_nn hd2_nn, hderiv_sum]
  have hfreq0 : ∃ᶠ ρ in 𝓝[>] r, ρ ∈ Ioo r R ∧ (ρ ∈ Ioo r R →
      2 * perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s ≤
        ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
          volume.real (ball (0 : E) 1))) := by
    have hmem : Ioo r R ∈ 𝓝[>] r := Ioo_mem_nhdsGT hrR
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨b, hb, hbU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Filter.inter_mem hU hmem)
    have hne : (Ioo r b ∩ {ρ | ρ ∈ Ioo r R →
        2 * perimeter volume ⟨ball x₀ ρ, isOpen_ball⟩ s ≤
          ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
            volume.real (ball (0 : E) 1))}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : volume (Ioo r b) = 0 := by
        refine measure_mono_null (fun ρ hρ ↦ ?_) (ae_iff.mp h_ae)
        intro hgood
        exact Set.eq_empty_iff_forall_notMem.mp hempty ρ ⟨hρ, hgood⟩
      simp only [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hzero
      exact not_lt_of_ge hzero hb
    obtain ⟨ρ, hρ1, hρ2⟩ := hne
    exact ⟨ρ, (hbU hρ1).1, (hbU hρ1).2, hρ2⟩
  have hfreq : ∃ᶠ ρ in 𝓝[>] r,
      2 * perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s ≤
        ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
          volume.real (ball (0 : E) 1)) :=
    hfreq0.mono fun ρ ⟨hρI, hρle⟩ ↦
      (mul_le_mul_of_nonneg_left (perimeter_mono (ball_subset_ball hρI.1.le)) zero_le).trans
        (hρle hρI)
  have hcont : Continuous (fun ρ : ℝ ↦
      ENNReal.ofReal ((finrank ℝ E : ℝ) * ρ ^ (finrank ℝ E - 1) *
        volume.real (ball (0 : E) 1))) :=
    ENNReal.continuous_ofReal.comp ((continuous_const.mul (continuous_pow _)).mul continuous_const)
  have hlim := ge_of_tendsto_of_frequently (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    hfreq
  refine hlim.trans_eq ?_
  rw [perimeter_ball hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal measure_ball_lt_top.ne, ENNReal.ofReal_natCast]

/-- Uniform lower volume density estimate for a perimeter minimizer (`finrank ℝ E ≥ 2`):
if `vol(s ∩ ball x ρ) > 0` for all `ρ > 0`, then for EVERY `r > 0` with `closedBall x r ⊆ Ω`,
`r ^ n ≤ (2 n C) ^ n · vol(s ∩ ball x r)`. -/
theorem IsPerimeterMinimizerOn.ofReal_pow_le_mul_measure_inter_ball {Ω : Opens E} {s : Set E}
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (hs : IsPerimeterMinimizerOn Ω s) {x : E} {r : ℝ} (hr : 0 < r) (hR : closedBall x r ⊆ Ω)
    (hpos : ∀ ρ > 0, 0 < volume (s ∩ ball x ρ)) :
    ENNReal.ofReal (r ^ finrank ℝ E) ≤
      (2 * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ≥0) ^
        finrank ℝ E * volume (s ∩ ball x r) := by
  have hn_two : 2 ≤ finrank ℝ E := hp.two_le_of_natCast
  have hn_pos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast zero_lt_two.trans_le hn_two
  have hn_ne : finrank ℝ E ≠ 0 := (zero_lt_two.trans_le hn_two).ne'
  set m : ℝ → ℝ := fun ρ ↦ volume.real (s ∩ ball x ρ)
  set C : ℝ≥0 := eLpNormLESNormFDerivOneConst (volume : Measure E) p
  have hexp : 1 - (finrank ℝ E : ℝ)⁻¹ = (p : ℝ)⁻¹ := by simpa using hp.coe.one_sub_inv
  let s' : Set E := s ∩ Ω
  have hs'_meas : NullMeasurableSet s' volume := hs.1.nullMeasurableSet_inter
  have hs'_inter (ρ : ℝ) (hρ : ρ ≤ r) : s' ∩ ball x ρ = s ∩ ball x ρ := by
    ext y; constructor
    · rintro ⟨⟨hys, _⟩, hyb⟩; exact ⟨hys, hyb⟩
    · rintro ⟨hys, hyb⟩
      exact ⟨⟨hys, hR (ball_subset_closedBall (ball_subset_ball hρ hyb))⟩, hyb⟩
  have hdiff_ineq : ∀ᵐ ρ : ℝ, ρ ∈ Ioo 0 r →
      m ρ ^ (1 - (finrank ℝ E : ℝ)⁻¹) ≤ ((2 * C : ℝ≥0) : ℝ) * deriv m ρ := by
    filter_upwards [ae_perimeter_inter_ball_le (μ := volume) hs'_meas x,
      hs.ae_perimeter_ball_le_deriv_measureReal hR] with ρ hcut hmin hρ
    have hmin' := hmin hρ
    have hfin' : volume (s' ∩ ball x ρ) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
    have hderiv_eq : deriv (fun t ↦ volume.real (s' ∩ ball x t)) ρ = deriv m ρ := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Iio_mem_nhds hρ.2] with t (ht : t < r)
      simp [m, hs'_inter t ht.le]
    have hP_eq : perimeter volume ⟨ball x ρ, isOpen_ball⟩ s' =
        perimeter volume ⟨ball x ρ, isOpen_ball⟩ s :=
      perimeter_congr_of_inter_eq (hs'_inter ρ hρ.2.le)
    have key : volume (s' ∩ ball x ρ) ^ (p : ℝ)⁻¹ ≤ ENNReal.ofReal ((2 * C : ℝ≥0) * deriv m ρ) := by
      calc volume (s' ∩ ball x ρ) ^ (p : ℝ)⁻¹
          ≤ C * perimeter volume ⊤ (s' ∩ ball x ρ) :=
            measure_rpow_le_perimeter (hs'_meas.inter measurableSet_ball.nullMeasurableSet) hfin' hp
        _ ≤ C * (ENNReal.ofReal (deriv m ρ) + ENNReal.ofReal (deriv m ρ)) := by
            gcongr
            rw [hderiv_eq, hP_eq] at hcut
            exact hcut.trans (by gcongr)
        _ = ENNReal.ofReal ((2 * C : ℝ≥0) * deriv m ρ) := by
            rw [← two_mul, ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
            push_cast
            ring
    have hdm_nn : 0 ≤ deriv m ρ := (monotone_measureReal_inter_ball volume s x).deriv_nonneg
    rw [hs'_inter ρ hρ.2.le] at key hfin'
    rw [← ofReal_measureReal hfin',
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg NNReal.zero_le_coe hdm_nn)] at key
    rwa [hexp]
  have hfin_r : volume (s ∩ ball x r) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hode := mul_le_mul_rpow_of_rpow_one_sub_le_mul_deriv hr.le
    ((monotone_measureReal_inter_ball volume s x).monotoneOn _) measureReal_nonneg
    (fun ρ hρ ↦ ENNReal.toReal_pos (hpos ρ hρ.1).ne'
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne))
    NNReal.zero_le_coe hdiff_ineq
  have hr_le : ENNReal.ofReal r ≤
      (2 * finrank ℝ E * C : ℝ≥0) * volume (s ∩ ball x r) ^ (finrank ℝ E : ℝ)⁻¹ := by
    rw [← ofReal_measureReal hfin_r,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hn_pos] at hode
    refine hode.trans_eq ?_
    push_cast
    ring
  rw [ENNReal.ofReal_pow hr.le]
  refine (pow_le_pow_left₀ zero_le hr_le _).trans_eq ?_
  rw [mul_pow, ENNReal.rpow_inv_natCast_pow hn_ne]

/-- Uniform lower volume density estimate for the complement of a perimeter minimizer. -/
theorem IsPerimeterMinimizerOn.ofReal_pow_le_mul_measure_ball_sdiff {Ω : Opens E} {s : Set E}
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (hs : IsPerimeterMinimizerOn Ω s) {x : E} {r : ℝ} (hr : 0 < r) (hR : closedBall x r ⊆ Ω)
    (hpos : ∀ ρ > 0, 0 < volume (ball x ρ \ s)) :
    ENNReal.ofReal (r ^ finrank ℝ E) ≤
      (2 * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ≥0) ^
        finrank ℝ E * volume (ball x r \ s) := by
  have h : ∀ ρ, ball x ρ \ s = sᶜ ∩ ball x ρ := fun ρ ↦ by ext y; simp [and_comm]
  rw [h r]
  exact hs.compl.ofReal_pow_le_mul_measure_inter_ball hp hr hR fun ρ hρ ↦ by
    rw [← h ρ]; exact hpos ρ hρ

/-- The measure-theoretic boundary (`perimeterSupport Ω s`) of `s` inside `Ω`: points where every
ball meets both `s` and `sᶜ` in positive Lebesgue measure. -/
def perimeterSupport (Ω : Opens E) (s : Set E) : Set E :=
  {x ∈ (Ω : Set E) | ∀ r > 0, 0 < volume (s ∩ ball x r) ∧ 0 < volume (ball x r \ s)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem mem_perimeterSupport_iff {Ω : Opens E} {s : Set E} {x : E} :
    x ∈ perimeterSupport Ω s ↔
      x ∈ (Ω : Set E) ∧ ∀ r > 0, 0 < volume (s ∩ ball x r) ∧ 0 < volume (ball x r \ s) :=
  Iff.rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem perimeterSupport_subset (Ω : Opens E) (s : Set E) :
    perimeterSupport Ω s ⊆ Ω := fun _ hx ↦ hx.1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem perimeterSupport_congr_ae {Ω : Opens E} {s t : Set E} (h : s =ᵐ[volume.restrict Ω] t) :
    perimeterSupport Ω s = perimeterSupport Ω t := by
  ext x
  simp only [mem_perimeterSupport_iff]
  refine and_congr_right fun hxΩ ↦ ?_
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  have heq (ρ : ℝ) (hρ : ρ ≤ ε) :
      volume (s ∩ ball x ρ) = volume (t ∩ ball x ρ) ∧
      volume (ball x ρ \ s) = volume (ball x ρ \ t) := by
    have hsub : ball x ρ ⊆ Ω := (ball_subset_ball hρ).trans hεΩ
    have hae : s =ᵐ[volume.restrict (ball x ρ)] t :=
      h.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hsd (u : Set E) : ball x ρ \ u = uᶜ ∩ ball x ρ := by ext; simp [and_comm]
    constructor
    · rw [← Measure.restrict_apply' measurableSet_ball,
        ← Measure.restrict_apply' measurableSet_ball]
      exact measure_congr hae
    · rw [hsd s, hsd t, ← Measure.restrict_apply' measurableSet_ball,
        ← Measure.restrict_apply' measurableSet_ball]
      exact measure_congr hae.compl
  constructor
  · intro h1 r hr
    have hm : 0 < min r ε := lt_min hr hε
    have hle : min r ε ≤ ε := min_le_right r ε
    have hlr : min r ε ≤ r := min_le_left r ε
    exact ⟨lt_of_lt_of_le ((heq _ hle).1 ▸ (h1 _ hm).1)
        (measure_mono (inter_subset_inter_right _ (ball_subset_ball hlr))),
      lt_of_lt_of_le ((heq _ hle).2 ▸ (h1 _ hm).2)
        (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball hlr)))⟩
  · intro h1 r hr
    have hm : 0 < min r ε := lt_min hr hε
    have hle : min r ε ≤ ε := min_le_right r ε
    have hlr : min r ε ≤ r := min_le_left r ε
    exact ⟨lt_of_lt_of_le ((heq _ hle).1.symm ▸ (h1 _ hm).1)
        (measure_mono (inter_subset_inter_right _ (ball_subset_ball hlr))),
      lt_of_lt_of_le ((heq _ hle).2.symm ▸ (h1 _ hm).2)
        (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball hlr)))⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem perimeterSupport_compl (Ω : Opens E) (s : Set E) :
    perimeterSupport Ω sᶜ = perimeterSupport Ω s := by
  ext x
  have h1 (r : ℝ) : sᶜ ∩ ball x r = ball x r \ s := by ext y; simp [and_comm]
  have h2 (r : ℝ) : ball x r \ sᶜ = s ∩ ball x r := by ext y; simp [and_comm]
  simp only [mem_perimeterSupport_iff, h1, h2, and_comm]

theorem reducedBoundary_subset_perimeterSupport {Ω : Opens E} {s : Set E} :
    reducedBoundary volume Ω s ⊆ perimeterSupport Ω s := by
  intro x hx
  refine ⟨reducedBoundary_subset hx, fun r hr ↦ ⟨measure_inter_ball_pos hx hr, ?_⟩⟩
  have hx' : x ∈ reducedBoundary volume Ω sᶜ := by rwa [reducedBoundary_compl]
  have heq : ball x r \ s = sᶜ ∩ ball x r := by ext y; simp [and_comm]
  rw [heq]
  exact measure_inter_ball_pos hx' hr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- `perimeterSupport Ω s` is relatively closed in `Ω`. -/
theorem closure_perimeterSupport_inter_eq (Ω : Opens E) (s : Set E) :
    closure (perimeterSupport Ω s) ∩ Ω = perimeterSupport Ω s := by
  refine Subset.antisymm ?_ (subset_inter subset_closure (perimeterSupport_subset Ω s))
  intro x ⟨hxcl, hxΩ⟩
  refine ⟨hxΩ, fun r hr ↦ ?_⟩
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp hxcl (r / 2) (half_pos hr)
  have hsub : ball y (r / 2) ⊆ ball x r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < r / 2 + r / 2 := add_lt_add hz (by rwa [dist_comm])
      _ = r := add_halves r
  exact ⟨lt_of_lt_of_le (hy.2 (r / 2) (half_pos hr)).1
      (measure_mono (inter_subset_inter_right _ hsub)),
    lt_of_lt_of_le (hy.2 (r / 2) (half_pos hr)).2
      (measure_mono (sdiff_subset_sdiff_left hsub))⟩

/-- Uniform lower perimeter density estimate at every point of `perimeterSupport Ω s`
(`finrank ℝ E ≥ 2`). -/
theorem IsPerimeterMinimizerOn.ofReal_pow_le_mul_perimeter_ball {Ω : Opens E} {s : Set E}
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (hs : IsPerimeterMinimizerOn Ω s) {x : E} (hx : x ∈ perimeterSupport Ω s)
    {r : ℝ} (hr : 0 < r) (hR : closedBall x r ⊆ Ω) :
    ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≤
      (2 * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ≥0) ^
        (finrank ℝ E - 1) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 1) /
          volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        perimeter volume ⟨ball x r, isOpen_ball⟩ s := by
  have hn2 : 2 ≤ finrank ℝ E := hp.two_le_of_natCast
  have hn0 : finrank ℝ E ≠ 0 := (zero_lt_two.trans_le hn2).ne'
  set K : ℝ≥0 := 2 * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) p
  set Crel : ℝ≥0∞ :=
    ENNReal.ofReal (2 ^ (finrank ℝ E + 1) /
      volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹)
  have h1 := hs.ofReal_pow_le_mul_measure_inter_ball hp hr hR (fun ρ hρ ↦ (hx.2 ρ hρ).1)
  have h2 := hs.ofReal_pow_le_mul_measure_ball_sdiff hp hr hR (fun ρ hρ ↦ (hx.2 ρ hρ).2)
  have hmin : ENNReal.ofReal (r ^ finrank ℝ E) ≤
      (K : ℝ≥0∞) ^ finrank ℝ E * min (volume (s ∩ ball x r)) (volume (ball x r \ s)) := by
    rw [mul_min_of_nonneg _ _ zero_le]
    exact le_min h1 h2
  have hexp : (0 : ℝ) < 1 - (finrank ℝ E : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn2))
  have hrpow := ENNReal.rpow_le_rpow hmin hexp.le
  have hrel := min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := volume)
    (Ω := ⟨ball x r, isOpen_ball⟩) hn2
    (hs.1.nullMeasurableSet_restrict.mono
      (Measure.restrict_mono (ball_subset_closedBall.trans hR) le_rfl))
    Subset.rfl
  have hexp_eq :
      (finrank ℝ E : ℝ) * (1 - (finrank ℝ E : ℝ)⁻¹) = ((finrank ℝ E - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hn2), Nat.cast_one, mul_sub, mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0)]
  have hlhs : ENNReal.ofReal (r ^ finrank ℝ E) ^ (1 - (finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) := by
    rw [ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp_eq,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow hr.le]
  have hKpow : ((K : ℝ≥0∞) ^ finrank ℝ E) ^ (1 - (finrank ℝ E : ℝ)⁻¹) =
      (K : ℝ≥0∞) ^ (finrank ℝ E - 1) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp_eq, ENNReal.rpow_natCast]
  calc ENNReal.ofReal (r ^ (finrank ℝ E - 1))
      = ENNReal.ofReal (r ^ finrank ℝ E) ^ (1 - (finrank ℝ E : ℝ)⁻¹) := hlhs.symm
    _ ≤ ((K : ℝ≥0∞) ^ finrank ℝ E * min (volume (s ∩ ball x r)) (volume (ball x r \ s))) ^
          (1 - (finrank ℝ E : ℝ)⁻¹) := hrpow
    _ = (K : ℝ≥0∞) ^ (finrank ℝ E - 1) *
          min (volume (s ∩ ball x r)) (volume (ball x r \ s)) ^ (1 - (finrank ℝ E : ℝ)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hexp.le, hKpow]
    _ ≤ (K : ℝ≥0∞) ^ (finrank ℝ E - 1) * (Crel * perimeter volume ⟨ball x r, isOpen_ball⟩ s) := by
        gcongr
    _ = (K : ℝ≥0∞) ^ (finrank ℝ E - 1) * Crel * perimeter volume ⟨ball x r, isOpen_ball⟩ s := by
        rw [mul_assoc]

private theorem measure_inter_ball_pos_of_tendsto_symmDiff {Ω : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0))
    {xseq : ℕ → E} {x : E} (hx : ∀ k, ∀ t > 0, 0 < volume (Eseq k ∩ ball (xseq k) t))
    (hx_lim : Tendsto xseq atTop (𝓝 x)) (hxΩ : x ∈ (Ω : Set E)) {r : ℝ} (hr : 0 < r) :
    0 < volume (E₀ ∩ ball x r) := by
  set Kconst : ℝ≥0 := 2 * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) p
  obtain ⟨ρ₀, hρ₀, hρ₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  set ρ := min (r / 2) (ρ₀ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hρ₀)
  have hρ_le_r : ρ ≤ r / 2 := min_le_left _ _
  have hρ_le_ρ₀ : ρ ≤ ρ₀ / 2 := min_le_right _ _
  have hcb_sub : closedBall x (2 * ρ) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hρ₀Ω
  have hpos_c : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ ^ finrank ℝ E) := by
    rw [ENNReal.ofReal_pos]; positivity
  have hev_x : ∀ᶠ k in atTop, dist (xseq k) x < ρ :=
    hx_lim.eventually (Metric.ball_mem_nhds x hρ)
  have hlim_symm := hconv (closedBall x (2 * ρ)) (isCompact_closedBall x (2 * ρ)) hcb_sub
  have hto0 : Tendsto (fun k ↦ (Kconst : ℝ≥0∞) ^ finrank ℝ E *
      volume ((Eseq k ∆ E₀) ∩ closedBall x (2 * ρ))) atTop (𝓝 0) := by
    have hne : (Kconst : ℝ≥0∞) ^ finrank ℝ E ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hmul := (ENNReal.continuous_const_mul hne).continuousAt.tendsto.comp hlim_symm
    simpa [Function.comp_def] using hmul
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  have hev_le : ∀ᶠ k in atTop,
      ENNReal.ofReal (ρ ^ finrank ℝ E) ≤
        (Kconst : ℝ≥0∞) ^ finrank ℝ E * volume ((Eseq k ∆ E₀) ∩ closedBall x (2 * ρ)) := by
    filter_upwards [hev_x] with k hk
    have hcbk : closedBall (xseq k) ρ ⊆ closedBall x (2 * ρ) := fun y hy ↦ by
      rw [mem_closedBall] at hy ⊢
      calc dist y x ≤ dist y (xseq k) + dist (xseq k) x := dist_triangle _ _ _
        _ ≤ ρ + ρ := add_le_add hy hk.le
        _ = 2 * ρ := by ring
    have hbk_r : ball (xseq k) ρ ⊆ ball x r := fun y hy ↦ by
      rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y (xseq k) + dist (xseq k) x := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add hy hk
        _ ≤ r := by linarith
    have hlb := (hmin k).ofReal_pow_le_mul_measure_inter_ball hp hρ (hcbk.trans hcb_sub) (hx k)
    refine hlb.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    calc volume (Eseq k ∩ ball (xseq k) ρ)
        ≤ volume (((Eseq k ∆ E₀) ∩ closedBall x (2 * ρ)) ∪ (E₀ ∩ ball x r)) := by
          refine measure_mono fun y ⟨hyE, hyb⟩ ↦ ?_
          by_cases hy0 : y ∈ E₀
          · exact Or.inr ⟨hy0, hbk_r hyb⟩
          · exact Or.inl ⟨Or.inl ⟨hyE, hy0⟩, hcbk (ball_subset_closedBall hyb)⟩
      _ ≤ volume ((Eseq k ∆ E₀) ∩ closedBall x (2 * ρ)) + volume (E₀ ∩ ball x r) :=
          measure_union_le _ _
      _ = volume ((Eseq k ∆ E₀) ∩ closedBall x (2 * ρ)) := by rw [hzero, add_zero]
  exact (not_le_of_gt hpos_c) (ge_of_tendsto hto0 hev_le)

/-- **Hausdorff convergence of `perimeterSupport` (upper semicontinuity)** under `L¹_loc`
convergence of perimeter minimizers (`finrank ℝ E ≥ 2`): if `E_k → E` locally in measure on `Ω`,
`x_k ∈ perimeterSupport Ω (E_k)`, and `x_k → x ∈ Ω`, then `x ∈ perimeterSupport Ω E`. -/
theorem mem_perimeterSupport_of_tendsto_measure_symmDiff {Ω : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} (hn : 2 ≤ finrank ℝ E) (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0))
    {xseq : ℕ → E} {x : E} (hx : ∀ k, xseq k ∈ perimeterSupport Ω (Eseq k))
    (hx_lim : Tendsto xseq atTop (𝓝 x)) (hxΩ : x ∈ (Ω : Set E)) :
    x ∈ perimeterSupport Ω E₀ := by
  let p : ℝ≥0 := (finrank ℝ E : ℝ≥0) / ((finrank ℝ E : ℝ≥0) - 1)
  have h1lt : (1 : ℝ≥0) < (finrank ℝ E : ℝ≥0) := by exact_mod_cast (show 1 < finrank ℝ E by omega)
  have hn_ne : (finrank ℝ E : ℝ≥0) ≠ 0 := (zero_lt_one.trans h1lt).ne'
  have hp : NNReal.HolderConjugate (finrank ℝ E) p := by
    rw [NNReal.holderConjugate_iff]
    refine ⟨h1lt, ?_⟩
    dsimp only [p]
    rw [inv_div, inv_eq_one_div, ← add_div, add_comm, tsub_add_cancel_of_le h1lt.le, div_self hn_ne]
  refine ⟨hxΩ, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact measure_inter_ball_pos_of_tendsto_symmDiff hp hmin hconv
      (fun k t ht ↦ ((hx k).2 t ht).1) hx_lim hxΩ hr
  · have hsd : ball x r \ E₀ = E₀ᶜ ∩ ball x r := by ext y; simp [and_comm]
    rw [hsd]
    exact measure_inter_ball_pos_of_tendsto_symmDiff hp (fun k ↦ (hmin k).compl)
      (fun K hK hKΩ ↦ by simpa [compl_symmDiff_compl] using hconv K hK hKΩ)
      (fun k t ht ↦ by
        have hsdk : (Eseq k)ᶜ ∩ ball (xseq k) t = ball (xseq k) t \ Eseq k := by
          ext y; simp [and_comm]
        rw [hsdk]; exact ((hx k).2 t ht).2)
      hx_lim hxΩ hr

/-- **Uniform Hausdorff convergence of `perimeterSupport` on compact sets**: if `E_k → E₀` locally
in measure on `Ω` where `E_k` are perimeter minimizers (`finrank ℝ E ≥ 2`), then for every compact
`K ⊆ Ω` and `ε > 0`, eventually `perimeterSupport Ω (E_k) ∩ K` lies in the `ε`-neighborhood of
`perimeterSupport Ω E₀`. -/
theorem eventually_perimeterSupport_subset_thickening {Ω : Opens E} {Eseq : ℕ → Set E}
    {E₀ : Set E} (hn : 2 ≤ finrank ℝ E) (hmin : ∀ k, IsPerimeterMinimizerOn Ω (Eseq k))
    (hconv : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ volume ((Eseq k ∆ E₀) ∩ K)) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      perimeterSupport Ω (Eseq k) ∩ K ⊆ thickening ε (perimeterSupport Ω E₀) := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex_step : ∀ n : ℕ, ∃ k > n, ∃ x ∈ perimeterSupport Ω (Eseq k) ∩ K,
      x ∉ thickening ε (perimeterSupport Ω E₀) := fun n ↦ by
    obtain ⟨k, hk, hsub⟩ := (Filter.frequently_atTop.mp hnot) (n + 1)
    rw [Set.not_subset] at hsub
    obtain ⟨x, hx1, hx2⟩ := hsub
    exact ⟨k, hk, x, hx1, hx2⟩
  choose next hnext_gt xwit hxwit_mem hxwit_not using hex_step
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ hnext_gt (φ j)
  let y : ℕ → E := fun j ↦ match j with | 0 => xwit 0 | j + 1 => xwit (φ j)
  have hy_mem (j : ℕ) : y j ∈ perimeterSupport Ω (Eseq (φ j)) ∩ K := by
    cases j with
    | zero => exact hxwit_mem 0
    | succ j => exact hxwit_mem (φ j)
  have hy_not (j : ℕ) : y j ∉ thickening ε (perimeterSupport Ω E₀) := by
    cases j with
    | zero => exact hxwit_not 0
    | succ j => exact hxwit_not (φ j)
  obtain ⟨x, hxK, ψ, hψ_strict, hy_lim⟩ := hK.tendsto_subseq (fun j ↦ (hy_mem j).2)
  have hx_supp : x ∈ perimeterSupport Ω E₀ :=
    mem_perimeterSupport_of_tendsto_measure_symmDiff hn (fun j ↦ hmin (φ (ψ j)))
      (fun L hL hLΩ ↦ (hconv L hL hLΩ).comp (hφ_strict.comp hψ_strict).tendsto_atTop)
      (fun j ↦ (hy_mem (ψ j)).1) hy_lim (hKΩ hxK)
  have hev : ∀ᶠ j in atTop, y (ψ j) ∈ ball x ε :=
    hy_lim.eventually (Metric.ball_mem_nhds x hε)
  obtain ⟨j, hj⟩ := hev.exists
  exact hy_not (ψ j)
    (Metric.mem_thickening_iff.mpr ⟨x, hx_supp, by simpa [dist_comm] using hj⟩)

end DensityEstimates

end TauCeti
