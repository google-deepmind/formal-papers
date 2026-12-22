module

public import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerCones
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.HalfSpace
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Half-Space Minimizers and Cylinder Splitting

This file establishes two foundational pillars for the higher-dimensional Bernstein theorem
(`n ≤ 7`) under standard Lean axioms:

1. **Half-space perimeter minimizers**: every open half-space `{x | ⟪x, ν⟫ < c}` (`‖ν‖ = 1`) is a
   global perimeter minimizer on `⊤` with boundary points in `perimeterSupport` and constant
   `(m - 1)`-dimensional varifold volume ratio identically equal to `1`.
2. **Cylinder splitting**: if a global perimeter minimizer `s` on `E` has outer normal orthogonal
   to a unit vector `e` a.e. on `∂*s`, then `s` is translation-invariant along `e`, agrees a.e.
   with a cylinder `cylinderSet e he F` over a measurable global perimeter minimizer
   `F ⊆ (ℝ ∙ e)ᗮ`, and preserves `0 ∈ perimeterSupport`, cone invariance, and half-space structure.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Module InnerProductSpace TestFunction
open scoped ENNReal Topology ContDiff Distributions Gradient RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-- **Translation invariance from orthogonal outer normal**: if `s` has locally finite perimeter
on `⊤` and `⟪e, outerNormal volume ⊤ s x⟫ = 0` for `μHE[m-1]`-a.e. `x ∈ ∂*s`, then
`(· + t • e)⁻¹' s =ᵐ[volume] s` for every `t : ℝ`. -/
theorem HasLocallyFinitePerimeterOn.ae_eq_preimage_add_smul_of_ae_inner_outerNormal_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) {e : E}
    (horth : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)),
      ⟪e, outerNormal volume ⊤ s x⟫ = 0) (t : ℝ) :
    ((· + t • e) ⁻¹' s : Set E) =ᵐ[volume] s := by
  have hpull : ∀ᵐ y : (⊤ : Opens E) ∂variationMeasure volume ⊤ (s.indicator 1),
      ⟪e, outerNormal volume ⊤ s y⟫ = 0 := by
    have hmap := map_variationMeasure_eq_restrict_reducedBoundary (E := E) (⊤ : Opens E) s
    have h0 : (variationMeasure volume ⊤ (s.indicator 1)).map (Subtype.val : (⊤ : Opens E) → E)
        {x : E | ⟪e, outerNormal volume ⊤ s x⟫ ≠ 0} = 0 := by
      rw [hmap]; exact ae_iff.mp horth
    have hemb : MeasurableEmbedding (Subtype.val : (⊤ : Opens E) → E) :=
      MeasurableEmbedding.subtypeVal isOpen_univ.measurableSet
    rw [hemb.map_apply] at h0
    exact ae_iff.mpr h0
  have horth_var : ∀ᵐ y : (⊤ : Opens E) ∂variationMeasure volume ⊤ (s.indicator 1),
      ⟪e, polarDensity volume ⊤ (s.indicator 1) y⟫ = 0 := by
    filter_upwards [hpull, ae_outerNormal_eq (μ := volume) (Ω := (⊤ : Opens E)) (s := s)]
      with y hy hν
    rw [hν, inner_neg_right, neg_eq_zero] at hy
    exact hy
  have hle_dir (r : ℝ) : ∀ᵐ x ∂volume,
      s.indicator (1 : E → ℝ) x ≤ s.indicator (1 : E → ℝ) (x + r • e) := by
    have h := ae_le_comp_add_of_ae_inner_polarDensity_nonneg (μ := volume) (Ω := ⊤) (V := ⊤)
      (h := r • e) hs.locallyIntegrableOn
      (fun K hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ)
      (fun _ _ _ _ ↦ trivial)
      (horth_var.mono fun y hy ↦ by rw [real_inner_smul_left, hy, mul_zero])
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hle1 := hle_dir t
  have hle2 : ∀ᵐ x ∂volume,
      s.indicator (1 : E → ℝ) (x + t • e) ≤ s.indicator (1 : E → ℝ) x := by
    have h := (measurePreserving_add_right volume (t • e)).quasiMeasurePreserving.ae (hle_dir (-t))
    filter_upwards [h] with x hx
    simpa [neg_smul, add_assoc] using hx
  have hae : ∀ᵐ x ∂volume, ((· + t • e) ⁻¹' s : Set E).indicator (1 : E → ℝ) x =
      s.indicator 1 x := by
    filter_upwards [hle1, hle2] with x h1 h2
    have heq : s.indicator (1 : E → ℝ) (x + t • e) = s.indicator 1 x := le_antisymm h2 h1
    by_cases hx : x + t • e ∈ s <;> by_cases hx' : x ∈ s <;> simp_all
  refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null ?_ (ae_iff.mp hae))
  intro x hx
  simp only [mem_symmDiff] at hx
  simp only [mem_ofPred_eq]
  rcases hx with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 0: Perimeter Upper Bound for `C¹` Compactly Supported Vector Fields -/

section C1PerimeterBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any null-measurable set `t`, open `V`, and compactly supported `C¹` vector field `φ`
with `tsupport φ ⊆ V` and `‖φ‖ ≤ 1`, we have `ENNReal.ofReal (∫_t div φ) ≤ perimeter volume V t`. -/
theorem ofReal_integral_trace_fderiv_le_perimeter {V : Opens E} {t : Set E}
    (ht : NullMeasurableSet t volume) {φ : E → E} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ (V : Set E)) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in t, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)) ≤
      perimeter volume V t := by
  by_cases htop : perimeter volume V t = (∞ : ℝ≥0∞)
  · simp [htop]
  have hloc : LocallyIntegrableOn (t.indicator (1 : E → ℝ)) (V : Set E) volume :=
    (LocallyIntegrable.indicator₀ (locallyIntegrable_const (1 : ℝ)) ht).locallyIntegrableOn _
  have hfin : ∀ K, IsCompact K → K ⊆ (V : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (t.indicator 1) ≠ (∞ : ℝ≥0∞) :=
    fun _ _ hKV ↦ ⟨V, hKV, by rwa [← perimeter_def]⟩
  have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hloc hfin hφ hφc hφV
  have hlhs : ∫ x in t, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * t.indicator 1 x := by
    rw [← integral_indicator₀ ht]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ t <;> simp [hx]
  let νm := variationMeasure volume V (t.indicator 1)
  have hνm_tot : νm univ = perimeter volume V t := by
    have h := variationMeasure_preimage_coe hloc hfin (le_refl V)
    have hpre : (Subtype.val : V → E) ⁻¹' (V : Set E) = univ := by
      ext ⟨x, hx⟩; simp [hx]
    rw [hpre, ← perimeter_def] at h
    exact h
  have hνm_fin : νm univ ≠ (∞ : ℝ≥0∞) := hνm_tot ▸ htop
  have hnorm_int : Integrable (fun _ : V ↦ (1 : ℝ)) νm :=
    integrable_const_iff.mpr (Or.inr ⟨hνm_fin.lt_top⟩)
  have hle_int : ∫ y : V, ⟪φ y, outerNormal volume V t y⟫ ∂νm ≤ ∫ _ : V, (1 : ℝ) ∂νm := by
    refine integral_mono_ae ?_ hnorm_int ?_
    · refine hnorm_int.mono' ?_ ?_
      · exact (hφ.continuous.comp continuous_subtypeVal).aestronglyMeasurable.inner
          (integrableOn_univ.mp (integrableOn_outerNormal (S := univ) hνm_fin)).aestronglyMeasurable
      · filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := V) (s := t)] with y hy
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [norm_outerNormal hy, mul_one]; exact hφ1 y)
    · filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := V) (s := t)] with y hy
      exact (real_inner_le_norm _ _).trans (by
        rw [norm_outerNormal hy, mul_one]; exact hφ1 y)
  have hrhs : ∫ _ : V, (1 : ℝ) ∂νm = (perimeter volume V t).toReal := by
    simp [integral_const, smul_eq_mul, Measure.real, hνm_tot]
  calc ENNReal.ofReal (∫ x in t, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E))
      = ENNReal.ofReal (∫ y : V, ⟪φ y, outerNormal volume V t y⟫ ∂νm) := by rw [hlhs, hgg]
    _ ≤ ENNReal.ofReal (perimeter volume V t).toReal :=
        ENNReal.ofReal_le_ofReal (hrhs ▸ hle_int)
    _ = perimeter volume V t := ENNReal.ofReal_toReal htop

end C1PerimeterBound

/-! ### Part 1: Half-Spaces as Global Perimeter Minimizers -/

section HalfSpaceMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every open half-space `{x | ⟪x, ν⟫ < c}` (`‖ν‖ = 1`) has locally finite perimeter on `⊤`. -/
theorem hasLocallyFinitePerimeterOn_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) {x : E | ⟪x, ν⟫ < c} := by
  have hmeas : MeasurableSet {x : E | ⟪x, ν⟫ < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  refine ⟨(LocallyIntegrable.indicator₀ (locallyIntegrable_const (1 : ℝ))
    hmeas.nullMeasurableSet).locallyIntegrableOn _, fun K hK _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (c • ν)
  let R' := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  refine ⟨⟨ball (c • ν) R', isOpen_ball⟩,
    hR.trans (closedBall_subset_ball (by simp only [R']; linarith [le_max_left R 0])), ?_⟩
  have hc_inner : ⟪c • ν, ν⟫ = c := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  rw [← perimeter_def]
  have hper := perimeter_ball_setOf_inner_lt hν (c • ν) hR'_pos
  rw [hc_inner] at hper
  rw [hper]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne

/-- **Calibration of half-spaces**: every open half-space `{x | ⟪x, ν⟫ < c}` (`‖ν‖ = 1`) is a
global perimeter minimizer on `⊤`. -/
theorem isPerimeterMinimizerOn_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) :
    IsPerimeterMinimizerOn (⊤ : Opens E) {x : E | ⟪x, ν⟫ < c} := by
  set H : Set E := {x : E | ⟪x, ν⟫ < c}
  have hH_meas : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  refine ⟨hasLocallyFinitePerimeterOn_setOf_inner_lt hν c, fun t K ht hK _ hdiff V hKV _ ↦ ?_⟩
  rw [perimeter_setOf_inner_lt hν c V]
  set ι : (ℝ ∙ ν)ᗮ → E := fun y ↦ c • ν + (y : E)
  have hι : Continuous ι := by fun_prop
  have hS : MeasurableSet {x : E | ⟪x, ν⟫ = c} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [← Measure.restrict_apply' hS, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
    Measure.map_apply hι.measurable V.isOpen.measurableSet,
    (V.isOpen.preimage hι).measure_eq_iSup_isCompact]
  refine iSup₂_le fun C hCV ↦ iSup_le fun hC ↦ ?_
  have hKC_cpt : IsCompact (K ∪ ι '' C) := hK.union (hC.image hι)
  have hKC_sub : K ∪ ι '' C ⊆ (V : Set E) := union_subset hKV (image_subset_iff.2 hCV)
  obtain ⟨χ, hχ1, hχ01⟩ := exists_eventually_eq_one (n := ⊤) hKC_cpt hKC_sub
  let φ : E → E := fun x ↦ χ x • ν
  have hφ_cd : ContDiff ℝ 1 φ := (χ.contDiff.of_le (by simp)).smul contDiff_const
  have hφ_cpt : HasCompactSupport φ := χ.hasCompactSupport.smul_right
  have hφ_sub : tsupport φ ⊆ (V : Set E) := (tsupport_smul_subset_left _ _).trans χ.tsupport_subset
  have hφ_norm (x : E) : ‖φ x‖ ≤ 1 := by
    simp only [φ, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  have hdiv_zero_K : ∀ x ∈ K, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ ν := by
      filter_upwards [(eventually_nhdsSet_iff_forall.mp hχ1) x (subset_union_left hx)] with y hy
      simp [φ, hy]
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hint_eq : ∫ x in H, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ x in t, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := by
    rw [← integral_indicator₀ hH_meas.nullMeasurableSet, ← integral_indicator₀ ht]
    refine integral_congr_ae ?_
    have hdiff_ae : ∀ᵐ x ∂volume, x ∉ (H ∆ t) ∩ ((⊤ : Opens E) \ K) :=
      compl_mem_ae_iff.mpr (by simpa [compl_compl] using hdiff)
    filter_upwards [hdiff_ae] with x hx
    by_cases hxK : x ∈ K
    · by_cases h1 : x ∈ H <;> by_cases h2 : x ∈ t <;> simp [h1, h2, hdiv_zero_K x hxK]
    · have hxt : x ∈ H ↔ x ∈ t := by
        by_contra hne
        refine hx ⟨?_, trivial, hxK⟩
        by_cases h1 : x ∈ H
        · exact Or.inl ⟨h1, fun h2 ↦ hne (iff_of_true h1 h2)⟩
        · have h2 : x ∈ t := by tauto
          exact Or.inr ⟨h2, h1⟩
      by_cases h1 : x ∈ H
      · rw [indicator_of_mem h1, indicator_of_mem (hxt.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hxt.mpr h1)]
  have hdiv_H := setIntegral_setOf_inner_lt_trace_fderiv hν c hφ_cd hφ_cpt
  have hχι : Integrable (fun y : (ℝ ∙ ν)ᗮ ↦ χ (ι y)) volume := by
    have h := integrableOn_setOf_inner_eq hν c χ.continuous χ.hasCompactSupport
    rwa [IntegrableOn, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
      integrable_map_measure χ.continuous.aestronglyMeasurable hι.aemeasurable] at h
  calc volume C = ENNReal.ofReal (∫ y : (ℝ ∙ ν)ᗮ, C.indicator 1 y) := by
        rw [integral_indicator_one hC.measurableSet, ofReal_measureReal hC.measure_lt_top.ne]
    _ ≤ ENNReal.ofReal (∫ y : (ℝ ∙ ν)ᗮ, χ (ι y)) := by
        refine ENNReal.ofReal_le_ofReal (integral_mono
          ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const
            hC.measure_lt_top.ne)) hχι fun y ↦ ?_)
        by_cases hy : y ∈ C
        · rw [indicator_of_mem hy, Pi.one_apply,
            hχ1.self_of_nhdsSet _ (Or.inr (mem_image_of_mem ι hy))]
        · rw [indicator_of_notMem hy]; exact (hχ01 _).1
    _ = ENNReal.ofReal (∫ x in H, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)) := by
        rw [hdiv_H, setIntegral_setOf_inner_eq hν]
        simp [φ, ι, real_inner_smul_left, hν]
    _ = ENNReal.ofReal (∫ x in t, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)) := by
        rw [hint_eq]
    _ ≤ perimeter volume V t :=
        ofReal_integral_trace_fderiv_le_perimeter ht hφ_cd hφ_cpt hφ_sub hφ_norm

/-- Every open half-space `{y | ⟪y, ν⟫ < ⟪x, ν⟫}` (`‖ν‖ = 1`) has `(m - 1)`-dimensional varifold
volume ratio identically equal to `1` at `x` for every `r > 0`. -/
theorem varifoldVolumeRatio_setOf_inner_lt (hdim : 1 ≤ finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1)
    (x : E) {r : ℝ} (hr : 0 < r) :
    varifoldVolumeRatio (finrank ℝ E - 1)
      (perimeterVarifold ⊤ {y : E | ⟪y, ν⟫ < ⟪x, ν⟫}) x r = 1 := by
  rw [varifoldVolumeRatio_perimeterVarifold hdim
      (hasLocallyFinitePerimeterOn_setOf_inner_lt hν ⟪x, ν⟫) (subset_univ _),
    perimeter_ball_setOf_inner_lt hν x hr, ← ENNReal.ofReal_pow hr.le, mul_comm]
  have hne0 : volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≠ 0 :=
    mul_ne_zero
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) one_pos).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hnetop : volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  exact ENNReal.div_self hne0 hnetop

/-- Every boundary point of an open half-space `{y | ⟪y, ν⟫ < c}` (`‖ν‖ = 1`) lies in its
perimeter support on `⊤`. -/
theorem mem_perimeterSupport_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) {c : ℝ} {x : E}
    (hx : ⟪x, ν⟫ = c) : x ∈ perimeterSupport (⊤ : Opens E) {y : E | ⟪y, ν⟫ < c} := by
  refine ⟨trivial, fun r hr ↦ ⟨?_, ?_⟩⟩
  · have hsub : ball (x - (r / 2) • ν) (r / 2) ⊆ {y : E | ⟪y, ν⟫ < c} ∩ ball x r := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hyn : ‖y - x‖ < r := by
        have htri := norm_add_le (y - (x - (r / 2) • ν)) (-(r / 2) • ν)
        have heq : (y - (x - (r / 2) • ν)) + (-(r / 2) • ν) = y - x := by module
        rw [heq, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hr), hν, mul_one]
          at htri
        linarith
      refine ⟨?_, by rwa [mem_ball, dist_eq_norm]⟩
      change ⟪y, ν⟫ < c
      have h1 : ⟪y - (x - (r / 2) • ν), ν⟫ < r / 2 :=
        (real_inner_le_norm _ _).trans_lt (by rw [hν, mul_one]; exact hy)
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
        hx] at h1
      norm_num at h1
      linarith
    exact (measure_ball_pos volume (x - (r / 2) • ν) (half_pos hr)).trans_le (measure_mono hsub)
  · have hsub : ball (x + (r / 2) • ν) (r / 2) ⊆ ball x r \ {y : E | ⟪y, ν⟫ < c} := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hyn : ‖y - x‖ < r := by
        have htri := norm_add_le (y - (x + (r / 2) • ν)) ((r / 2) • ν)
        have heq : (y - (x + (r / 2) • ν)) + (r / 2) • ν = y - x := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), hν, mul_one] at htri
        linarith
      refine ⟨by rwa [mem_ball, dist_eq_norm], ?_⟩
      simp only [mem_ofPred_eq, not_lt]
      have h1 : ⟪(x + (r / 2) • ν) - y, ν⟫ < r / 2 :=
        (real_inner_le_norm _ _).trans_lt (by
          rw [hν, mul_one, norm_sub_rev]; exact hy)
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν,
        hx] at h1
      norm_num at h1
      linarith
    exact (measure_ball_pos volume (x + (r / 2) • ν) (half_pos hr)).trans_le (measure_mono hsub)

end HalfSpaceMinimizer

/-! ### Part 2: Cylinder Splitting for Global Perimeter Minimizers -/

section CylinderSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The vertical cylinder over `F ⊆ (ℝ ∙ e)ᗮ` along a unit direction `e : E`. -/
def cylinderSet (e : E) (he : ‖e‖ = 1) (F : Set (ℝ ∙ e)ᗮ) : Set E :=
  (orthogonalLineEquiv e he).symm ⁻¹' (F ×ˢ (univ : Set ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_cylinderSet_iff {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ} {x : E} :
    x ∈ cylinderSet e he F ↔ ((orthogonalLineEquiv e he).symm x).1 ∈ F := by
  simp [cylinderSet]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem orthogonalLineEquiv_mem_cylinderSet_iff {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ}
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineEquiv e he (y, t) ∈ cylinderSet e he F ↔ y ∈ F := by
  simp only [cylinderSet, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_prod, mem_univ,
    and_true]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_cylinderSet {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ}
    (hF : MeasurableSet F) : MeasurableSet (cylinderSet e he F) :=
  (hF.prod MeasurableSet.univ).preimage (orthogonalLineEquiv e he).symm.continuous.measurable

omit [MeasurableSpace E] [BorelSpace E] in
/-- Block trace decomposition along a unit vector `e`: for any `L : E →ₗ[ℝ] E`,
`tr_E(L) = tr_{(ℝ ∙ e)ᗮ}(P_H ∘ L ∘ ι_H) + ⟪L e, e⟫`. -/
private lemma trace_eq_trace_orthogonalLine_add_inner {e : E} (he : ‖e‖ = 1) (L : E →ₗ[ℝ] E) :
    let H := (ℝ ∙ e)ᗮ
    let Φ := (orthogonalLineEquiv e he).toLinearEquiv
    LinearMap.trace ℝ E L =
      LinearMap.trace ℝ H ((LinearMap.fst ℝ H ℝ).comp ((Φ.symm.toLinearMap.comp
        (L.comp Φ.toLinearMap)).comp (LinearMap.inl ℝ H ℝ))) + ⟪L e, e⟫ := by
  intro H Φ
  let M : (H × ℝ) →ₗ[ℝ] (H × ℝ) := Φ.symm.toLinearMap.comp (L.comp Φ.toLinearMap)
  have htr_conj : LinearMap.trace ℝ E L = LinearMap.trace ℝ (H × ℝ) M := by
    have h1 := LinearMap.trace_comp_comm' (R := ℝ) (L.comp Φ.toLinearMap) Φ.symm.toLinearMap
    have h2 : (L.comp Φ.toLinearMap).comp Φ.symm.toLinearMap = L := by
      ext x; simp
    rw [h2] at h1
    exact h1.symm
  let fH : H →ₗ[ℝ] H := (LinearMap.fst ℝ H ℝ).comp (M.comp (LinearMap.inl ℝ H ℝ))
  let fR : ℝ →ₗ[ℝ] ℝ := (LinearMap.snd ℝ H ℝ).comp (M.comp (LinearMap.inr ℝ H ℝ))
  let u : ℝ →ₗ[ℝ] H := (LinearMap.fst ℝ H ℝ).comp (M.comp (LinearMap.inr ℝ H ℝ))
  let v : H →ₗ[ℝ] ℝ := (LinearMap.snd ℝ H ℝ).comp (M.comp (LinearMap.inl ℝ H ℝ))
  have hdecomp : M = LinearMap.prodMap fH fR +
      (LinearMap.inl ℝ H ℝ).comp (u.comp (LinearMap.snd ℝ H ℝ)) +
      (LinearMap.inr ℝ H ℝ).comp (v.comp (LinearMap.fst ℝ H ℝ)) := by
    apply LinearMap.ext
    rintro ⟨y, t⟩
    have hyt : (y, t) = (y, (0 : ℝ)) + ((0 : H), t) := by ext <;> simp
    ext
    · conv_lhs => rw [hyt, map_add]
      simp [fH, fR, u, v]
    · conv_lhs => rw [hyt, map_add]
      simp only [Prod.snd_add, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.coe_comp,
        LinearMap.coe_inl, LinearMap.coe_snd, Function.comp_apply, Prod.mk_add_mk, add_zero,
        LinearMap.coe_inr, LinearMap.coe_fst, fR, v]
      exact add_comm _ _
  have htr_u : LinearMap.trace ℝ (H × ℝ)
      ((LinearMap.inl ℝ H ℝ).comp (u.comp (LinearMap.snd ℝ H ℝ))) = 0 := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have h0 : (LinearMap.snd ℝ H ℝ).comp (LinearMap.inl ℝ H ℝ) = 0 := by ext; simp
    rw [h0]; simp
  have htr_v : LinearMap.trace ℝ (H × ℝ)
      ((LinearMap.inr ℝ H ℝ).comp (v.comp (LinearMap.fst ℝ H ℝ))) = 0 := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have h0 : (LinearMap.fst ℝ H ℝ).comp (LinearMap.inr ℝ H ℝ) = 0 := by ext; simp
    rw [h0]; simp
  have htr_fR : LinearMap.trace ℝ ℝ fR = ⟪L e, e⟫ := by
    rw [LinearMap.trace_eq_sum_inner fR (OrthonormalBasis.singleton Unit ℝ)]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      OrthonormalBasis.singleton_apply, RCLike.inner_apply, conj_trivial, mul_one]
    have hΦ01 : Φ (0, 1) = e := by
      change orthogonalLineEquiv e he (0, 1) = e
      simp [orthogonalLineEquiv_apply]
    change ((orthogonalLineEquiv e he).symm (L (Φ (0, 1)))).2 = ⟪L e, e⟫
    rw [hΦ01, orthogonalLineEquiv_symm_snd, real_inner_comm]
  rw [htr_conj, hdecomp, map_add, map_add, LinearMap.trace_prodMap', htr_u, htr_v, add_zero,
    add_zero, htr_fR]

/-- **Translation-invariant measurable sets are cylinders**: if `s` is null-measurable and
`(· + t • e)⁻¹' s =ᵐ[volume] s` for every `t : ℝ`, then there exists a measurable set
`F ⊆ (ℝ ∙ e)ᗮ` such that `s =ᵐ[volume] cylinderSet e he F`. -/
theorem exists_cylinderSet_ae_eq_of_forall_add_smul {e : E} (he : ‖e‖ = 1) {s : Set E}
    (hs : NullMeasurableSet s volume)
    (hinv : ∀ t : ℝ, ((· + t • e) ⁻¹' s : Set E) =ᵐ[volume] s) :
    ∃ F : Set (ℝ ∙ e)ᗮ, MeasurableSet F ∧ s =ᵐ[volume] cylinderSet e he F := by
  let H := (ℝ ∙ e)ᗮ
  let Φ := orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  obtain ⟨s₀, _, hs₀_meas, hs₀_ae⟩ := hs.exists_measurable_subset_ae_eq
  let A : Set (H × ℝ) := Φ ⁻¹' s₀
  have hA_meas : MeasurableSet A := hs₀_meas.preimage Φ.continuous.measurable
  have hA_inv : ∀ t : ℝ, (fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A =ᵐ[volume.prod volume] A := by
    intro t
    have hs₀_inv : ((· + t • e) ⁻¹' s₀ : Set E) =ᵐ[volume] s₀ := by
      have h1 : ((· + t • e) ⁻¹' s₀ : Set E) =ᵐ[volume] ((· + t • e) ⁻¹' s : Set E) :=
        (measurePreserving_add_right volume (t • e)).quasiMeasurePreserving.preimage_ae_eq hs₀_ae
      exact h1.trans ((hinv t).trans hs₀_ae.symm)
    have heq : (fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A = Φ ⁻¹' ((· + t • e) ⁻¹' s₀) := by
      ext ⟨y, r⟩
      change orthogonalLineEquiv e he (y, r + t) ∈ s₀ ↔ orthogonalLineEquiv e he (y, r) + t • e ∈ s₀
      rw [orthogonalLineEquiv_apply, orthogonalLineEquiv_apply, add_smul, add_assoc]
    rw [heq]
    exact hmp.quasiMeasurePreserving.preimage_ae_eq hs₀_inv
  let D : Set ((H × ℝ) × ℝ) :=
    {q : (H × ℝ) × ℝ | (q.1.1, q.1.2 + q.2) ∈ A} ∆ {q : (H × ℝ) × ℝ | q.1 ∈ A}
  have hD_meas : MeasurableSet D :=
    (hA_meas.preimage ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))).symmDiff
      (hA_meas.preimage measurable_fst)
  let indD : (H × ℝ) × ℝ → ℝ≥0∞ := D.indicator (1 : (H × ℝ) × ℝ → ℝ≥0∞)
  have hindD_meas : Measurable indD := measurable_const.indicator hD_meas
  have hzero_N (N : ℕ) :
      ∫⁻ y : H, ∫⁻ r : ℝ, ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), indD ((y, r), t) = 0 := by
    let g : ℝ × (H × ℝ) → ℝ≥0∞ := fun q ↦ indD (q.2, q.1)
    have hg_meas : Measurable g := hindD_meas.comp measurable_swap
    have hprod0 : ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ),
        (∫⁻ p : H × ℝ, g (t, p) ∂(volume.prod volume)) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioo (fun t _ ↦ ?_)
      have hsec : (fun p : H × ℝ ↦ g (t, p)) =
          (((fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A) ∆ A).indicator 1 := by
        ext p
        change D.indicator (1 : (H × ℝ) × ℝ → ℝ≥0∞) (p, t) =
          (((fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A) ∆ A).indicator 1 p
        have hmem_iff : (p, t) ∈ D ↔ p ∈ (((fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A) ∆ A) := by
          simp [D, mem_symmDiff]
        by_cases hm : (p, t) ∈ D
        · rw [indicator_of_mem hm, indicator_of_mem (hmem_iff.mp hm)]; rfl
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem_iff.mpr hm)]
      have hmeas_symm : MeasurableSet (((fun p : H × ℝ ↦ (p.1, p.2 + t)) ⁻¹' A) ∆ A) :=
        (hA_meas.preimage (measurable_fst.prodMk (measurable_snd.add measurable_const))).symmDiff
          hA_meas
      rw [hsec, lintegral_indicator_one hmeas_symm]
      exact measure_symmDiff_eq_zero_iff.mpr (hA_inv t)
    have hswap : ∫⁻ p : H × ℝ, (∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), g (t, p))
        ∂(volume.prod volume) = 0 := by
      rw [← hprod0]
      exact (lintegral_lintegral_swap hg_meas.aemeasurable).symm
    rw [lintegral_prod _ (hg_meas.lintegral_prod_left'.aemeasurable)] at hswap
    exact hswap
  have hae_y : ∀ᵐ y : H ∂volume, ∀ N : ℕ,
      ∫⁻ r : ℝ, ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), indD ((y, r), t) = 0 := by
    rw [ae_all_iff]
    intro N
    have hmeas_N : Measurable (fun y : H ↦
        ∫⁻ r : ℝ, ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), indD ((y, r), t)) :=
      hindD_meas.lintegral_prod_right'.lintegral_prod_right'
    exact (lintegral_eq_zero_iff hmeas_N).mp (hzero_N N)
  have hslice_dich : ∀ᵐ y : H ∂volume,
      {u : ℝ | (y, u) ∈ A} =ᵐ[volume] (univ : Set ℝ) ∨
      {u : ℝ | (y, u) ∈ A} =ᵐ[volume] (∅ : Set ℝ) := by
    filter_upwards [hae_y] with y hy
    have hyr : ∀ᵐ r : ℝ ∂volume, ∀ N : ℕ,
        ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), indD ((y, r), t) = 0 := by
      rw [ae_all_iff]
      intro N
      have hmeas_r : Measurable (fun r : ℝ ↦
          ∫⁻ t : ℝ in Ioo (-(N : ℝ)) (N : ℝ), indD ((y, r), t)) :=
        (hindD_meas.comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)).lintegral_prod_right'
      exact (lintegral_eq_zero_iff hmeas_r).mp (hy N)
    obtain ⟨r₀, hr₀⟩ := hyr.exists
    have htr : ∀ᵐ t : ℝ ∂volume, ((y, r₀ + t) ∈ A) ↔ ((y, r₀) ∈ A) := by
      have hnull_N (N : ℕ) : volume ({t : ℝ | ¬(((y, r₀ + t) ∈ A) ↔ ((y, r₀) ∈ A))} ∩
          Ioo (-(N : ℝ)) (N : ℝ)) = 0 := by
        have hmeas_t : Measurable (fun t : ℝ ↦ indD ((y, r₀), t)) :=
          hindD_meas.comp (measurable_const.prodMk measurable_id)
        have haeN : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo (-(N : ℝ)) (N : ℝ) → indD ((y, r₀), t) = 0 :=
          (ae_restrict_iff' measurableSet_Ioo).mp ((lintegral_eq_zero_iff hmeas_t).mp (hr₀ N))
        refine measure_mono_null ?_ (ae_iff.mp haeN)
        intro t ⟨ht, htI⟩
        simp only [mem_ofPred_eq, not_imp]
        refine ⟨htI, ?_⟩
        intro heq
        apply ht
        have hnotmem : ((y, r₀), t) ∉ D := by
          intro hmem; simp [indD, hmem] at heq
        by_cases h1 : (y, r₀ + t) ∈ A <;> by_cases h2 : (y, r₀) ∈ A
        · exact iff_of_true h1 h2
        · exact False.elim (hnotmem (Or.inl ⟨h1, h2⟩))
        · exact False.elim (hnotmem (Or.inr ⟨h2, h1⟩))
        · exact iff_of_false h1 h2
      have hunion : {t : ℝ | ¬(((y, r₀ + t) ∈ A) ↔ ((y, r₀) ∈ A))} =
          ⋃ N : ℕ, {t : ℝ | ¬(((y, r₀ + t) ∈ A) ↔ ((y, r₀) ∈ A))} ∩ Ioo (-(N : ℝ)) (N : ℝ) := by
        ext t
        simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
        refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
        obtain ⟨N, hN⟩ := exists_nat_gt |t|
        exact ⟨N, ht, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [ae_iff, hunion]
      exact measure_iUnion_null hnull_N
    have hu_ae : ∀ᵐ u : ℝ ∂volume, ((y, u) ∈ A) ↔ ((y, r₀) ∈ A) := by
      have h := (measurePreserving_add_left volume (-r₀)).quasiMeasurePreserving.ae htr
      filter_upwards [h] with u hu
      simpa using hu
    by_cases hr0A : (y, r₀) ∈ A
    · left
      refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null ?_ (ae_iff.mp hu_ae))
      intro u hu
      simp only [mem_symmDiff, mem_ofPred_eq, mem_univ, not_true_eq_false, and_false,
        false_or, true_and] at hu ⊢
      exact fun hiff ↦ hu (hiff.mpr hr0A)
    · right
      refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null ?_ (ae_iff.mp hu_ae))
      intro u hu
      simp only [mem_symmDiff, mem_ofPred_eq, mem_empty_iff_false, not_false_eq_true, and_true,
        false_and, or_false] at hu ⊢
      exact fun hiff ↦ hr0A (hiff.mp hu)
  let F : Set H := {y : H | 0 < ∫⁻ t : ℝ in Ioo (0 : ℝ) 1, A.indicator (1 : H × ℝ → ℝ≥0∞) (y, t)}
  have hF_meas : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_const.indicator hA_meas).lintegral_prod_right'
  have hA_eq : A =ᵐ[volume.prod volume] F ×ˢ (univ : Set ℝ) := by
    have hsymm_meas : MeasurableSet (A ∆ (F ×ˢ (univ : Set ℝ))) :=
      hA_meas.symmDiff (hF_meas.prod MeasurableSet.univ)
    refine measure_symmDiff_eq_zero_iff.mp ?_
    rw [Measure.prod_apply hsymm_meas]
    have hae0 : (fun y : H ↦ volume (Prod.mk y ⁻¹' (A ∆ (F ×ˢ (univ : Set ℝ))))) =ᵐ[volume]
        fun _ ↦ 0 := by
      filter_upwards [hslice_dich] with y hy
      have hslice_eq : Prod.mk y ⁻¹' (A ∆ (F ×ˢ (univ : Set ℝ))) =
          {u : ℝ | (y, u) ∈ A} ∆ (if y ∈ F then univ else ∅) := by
        ext u
        by_cases hyF : y ∈ F
        · simp only [hyF, ↓reduceIte, mem_preimage, mem_symmDiff, mem_prod, mem_univ, and_true,
            mem_ofPred_eq]
        · simp only [hyF, ↓reduceIte, mem_preimage, mem_symmDiff, mem_prod, mem_univ, and_true,
            mem_empty_iff_false, mem_ofPred_eq]
      change volume (Prod.mk y ⁻¹' (A ∆ (F ×ˢ (univ : Set ℝ)))) = 0
      rw [hslice_eq]
      rcases hy with hy_univ | hy_empty
      · have hyF : y ∈ F := by
          change 0 < ∫⁻ t : ℝ in Ioo (0 : ℝ) 1, A.indicator (1 : H × ℝ → ℝ≥0∞) (y, t)
          have hmem_ae : ∀ᵐ t : ℝ ∂volume, (y, t) ∈ A := by
            have h0 : volume ({u : ℝ | (y, u) ∈ A} ∆ (univ : Set ℝ)) = 0 :=
              measure_symmDiff_eq_zero_iff.mpr hy_univ
            refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) h0)
            exact Or.inr ⟨trivial, ht⟩
          have hcongr : ∫⁻ t : ℝ in Ioo (0 : ℝ) 1, A.indicator (1 : H × ℝ → ℝ≥0∞) (y, t) =
              ∫⁻ _ : ℝ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
            refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
            filter_upwards [hmem_ae] with t ht _
            simp [ht]
          rw [hcongr, setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
          exact zero_lt_one
        simp only [hyF, ↓reduceIte]
        exact measure_symmDiff_eq_zero_iff.mpr hy_univ
      · have hyF : y ∉ F := by
          change ¬ 0 < ∫⁻ t : ℝ in Ioo (0 : ℝ) 1, A.indicator (1 : H × ℝ → ℝ≥0∞) (y, t)
          have hnmem_ae : ∀ᵐ t : ℝ ∂volume, (y, t) ∉ A := by
            have h0 : volume ({u : ℝ | (y, u) ∈ A} ∆ (∅ : Set ℝ)) = 0 :=
              measure_symmDiff_eq_zero_iff.mpr hy_empty
            refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) h0)
            exact Or.inl ⟨not_not.mp ht, False.elim⟩
          have hcongr : ∫⁻ t : ℝ in Ioo (0 : ℝ) 1, A.indicator (1 : H × ℝ → ℝ≥0∞) (y, t) =
              ∫⁻ _ : ℝ in Ioo (0 : ℝ) 1, (0 : ℝ≥0∞) := by
            refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
            filter_upwards [hnmem_ae] with t ht _
            simp [ht]
          rw [hcongr, lintegral_zero]
          exact lt_irrefl 0
        simp only [hyF, ↓reduceIte]
        exact measure_symmDiff_eq_zero_iff.mpr hy_empty
    rw [lintegral_congr_ae hae0, lintegral_zero]
  refine ⟨F, hF_meas, hs₀_ae.symm.trans ?_⟩
  have hmp_symm : MeasurePreserving Φ.symm volume (volume.prod volume) :=
    hmp.symm Φ.toHomeomorph.toMeasurableEquiv
  have hpull := hmp_symm.quasiMeasurePreserving.preimage_ae_eq hA_eq
  have hpreA : Φ.symm ⁻¹' A = s₀ := by
    ext x
    simp [A]
  rw [hpreA] at hpull
  exact hpull

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_orthogonalLineEquiv_symm_fst_le {e : E} (he : ‖e‖ = 1) (z : E) :
    ‖((orthogonalLineEquiv e he).symm z).1‖ ≤ ‖z‖ := by
  let Φ := orthogonalLineEquiv e he
  have hz : z = ((Φ.symm z).1 : E) + (Φ.symm z).2 • e :=
    (Φ.apply_symm_apply z).symm.trans (orthogonalLineEquiv_apply e he _ _)
  have horth : ⟪((Φ.symm z).1 : E), (Φ.symm z).2 • e⟫ = 0 := by
    rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Φ.symm z).1.property, mul_zero]
  have hsq : ‖((Φ.symm z).1 : E)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [hz, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖(Φ.symm z).2 • e‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma integral_deriv_Ioo_eq_sub {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioo a b, deriv g t = g b - g a := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hg.differentiable one_ne_zero x)
    ((hg.continuous_deriv le_rfl).intervalIntegrable a b)

private lemma integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hsupp : Function.support (deriv g) ⊆ Ioo (-M) M := by
    intro t ht
    have htg : t ∈ tsupport g := tsupport_deriv_subset (𝕜 := ℝ) (subset_tsupport _ ht)
    have hnorm : |t| ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR htg
    rw [mem_Ioo]
    exact ⟨by linarith [neg_abs_le t, le_max_left R 0],
      by linarith [le_abs_self t, le_max_left R 0]⟩
  have hzero_bdy (t : ℝ) (ht : |t| = M) : g t = 0 := by
    by_contra hne
    have hnorm : |t| ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR (subset_tsupport g hne)
    linarith [le_max_left R 0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-M) M) (fun t ht ↦ by
    by_contra hne; exact ht (hsupp hne)),
    integral_deriv_Ioo_eq_sub hg (by linarith : -M ≤ M),
    hzero_bdy M (abs_of_pos hM_pos), hzero_bdy (-M) (by rw [abs_neg, abs_of_pos hM_pos]), sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma deriv_inner_orthogonalLine_eq {e : E} (he : ‖e‖ = 1) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    deriv (fun s : ℝ ↦ ⟪φ (orthogonalLineEquiv e he (y, s)), e⟫) t =
      ⟪fderiv ℝ φ (orthogonalLineEquiv e he (y, t)) e, e⟫ := by
  have hd_line : HasDerivAt (fun s : ℝ ↦ orthogonalLineEquiv e he (y, s)) e t := by
    have hfun : (fun s : ℝ ↦ orthogonalLineEquiv e he (y, s)) = fun s : ℝ ↦ (y : E) + s • e :=
      funext fun s ↦ orthogonalLineEquiv_apply e he y s
    rw [hfun]
    have h := ((hasDerivAt_id t).smul_const e).const_add (y : E)
    simpa only [id_eq, one_smul] using h
  have hd_φ : HasDerivAt (fun s : ℝ ↦ φ (orthogonalLineEquiv e he (y, s)))
      (fderiv ℝ φ (orthogonalLineEquiv e he (y, t)) e) t :=
    (hφ.differentiable one_ne_zero (orthogonalLineEquiv e he (y, t))).hasFDerivAt.comp_hasDerivAt
      t hd_line
  have hd_inn := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hd_φ
  have hfun : (innerSL ℝ e ∘ fun s : ℝ ↦ φ (orthogonalLineEquiv e he (y, s))) =
      fun s : ℝ ↦ ⟪φ (orthogonalLineEquiv e he (y, s)), e⟫ := by
    ext s; exact real_inner_comm _ _
  rw [hfun] at hd_inn
  rw [hd_inn.deriv, innerSL_apply_apply, real_inner_comm]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma trace_fderiv_orthogonalLine_eq {e : E} (he : ‖e‖ = 1) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    let Φ := orthogonalLineEquiv e he
    LinearMap.trace ℝ E (fderiv ℝ φ (Φ (y, t)) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', t)))).1) y :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) +
        deriv (fun s : ℝ ↦ ⟪φ (Φ (y, s)), e⟫) t := by
  intro Φ
  rw [trace_eq_trace_orthogonalLine_add_inner he (fderiv ℝ φ (Φ (y, t)) : E →ₗ[ℝ] E),
    deriv_inner_orthogonalLine_eq he hφ y t]
  congr 2
  let ψ : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ := fun y' ↦ (Φ.symm (φ (Φ (y', t)))).1
  have hfd_in : HasFDerivAt (fun y' : (ℝ ∙ e)ᗮ ↦ Φ (y', t))
      (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (ℝ ∙ e)ᗮ ℝ)) y := by
    have hpair : HasFDerivAt (fun y' : (ℝ ∙ e)ᗮ ↦ (y', t))
        (ContinuousLinearMap.inl ℝ (ℝ ∙ e)ᗮ ℝ) y := by
      simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact Φ.hasFDerivAt.comp y hpair
  have hfd_φ : HasFDerivAt (fun y' : (ℝ ∙ e)ᗮ ↦ φ (Φ (y', t)))
      ((fderiv ℝ φ (Φ (y, t))).comp
        (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (ℝ ∙ e)ᗮ ℝ))) y :=
    (hφ.differentiable one_ne_zero (Φ (y, t))).hasFDerivAt.comp y hfd_in
  have hfd_ψ : HasFDerivAt ψ
      ((ContinuousLinearMap.fst ℝ (ℝ ∙ e)ᗮ ℝ).comp
        (Φ.symm.toContinuousLinearMap.comp
          ((fderiv ℝ φ (Φ (y, t))).comp
            (Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (ℝ ∙ e)ᗮ ℝ))))) y :=
    (ContinuousLinearMap.fst ℝ (ℝ ∙ e)ᗮ ℝ).hasFDerivAt.comp y (Φ.symm.hasFDerivAt.comp y hfd_φ)
  rw [hfd_ψ.fderiv]
  ext v
  rfl

private lemma integrable_orthogonalLine_parts {e : E} (he : ‖e‖ = 1) {W : Opens E}
    (φ : 𝓓(W, E)) :
    let Φ := orthogonalLineEquiv e he
    Integrable
        (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
          LinearMap.trace ℝ (ℝ ∙ e)ᗮ
            (fderiv ℝ (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', p.2)))).1) p.1 :
              (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ))
        (volume.prod volume) ∧
      Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2)
        (volume.prod volume) := by
  intro Φ
  have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  have hdiv_int : Integrable (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E))
      volume := by
    have hcongr : (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)) =
        (divergenceCLM φ : E → ℝ) := funext fun x ↦ by simp [divergenceCLM_apply]
    rw [hcongr]
    exact (divergenceCLM φ).continuous.integrable_of_hasCompactSupport
      (divergenceCLM φ).hasCompactSupport
  have hdrV_eq (p : (ℝ ∙ e)ᗮ × ℝ) :
      deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2 = ⟪fderiv ℝ φ (Φ p) e, e⟫ :=
    deriv_inner_orthogonalLine_eq he hφ_cd p.1 p.2
  have hdrV_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2)
      (volume.prod volume) := by
    have hcont : Continuous
        (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2) := by
      rw [funext hdrV_eq]
      exact ((hφ_cd.continuous_fderiv one_ne_zero).comp Φ.continuous |>.clm_apply
        continuous_const).inner continuous_const
    have hcpt : HasCompactSupport
        (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2) := by
      have : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2) =
          (fun x ↦ ⟪fderiv ℝ φ x e, e⟫) ∘ Φ := funext hdrV_eq
      rw [this]
      exact ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E ↦ ⟪L e, e⟫)
        (by simp)).comp_homeomorph Φ.toHomeomorph
    exact hcont.integrable_of_hasCompactSupport hcpt
  refine ⟨?_, hdrV_int⟩
  have htot := hmp.integrable_comp_of_integrable hdiv_int
  have hsub : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', p.2)))).1) p.1 :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
      fun p ↦ LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E) -
        deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2 := by
    ext p; linarith [trace_fderiv_orthogonalLine_eq he hφ_cd p.1 p.2]
  rw [hsub]
  exact htot.sub hdrV_int

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_inner_slice {e : E} (he : ‖e‖ = 1) {U : Opens (ℝ ∙ e)ᗮ}
    {a b : ℝ} (φ : 𝓓(⟨orthogonalLineEquiv e he '' ((U : Set (ℝ ∙ e)ᗮ) ×ˢ Ioo a b),
      (orthogonalLineEquiv e he).toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩, E))
    (y : (ℝ ∙ e)ᗮ) :
    HasCompactSupport (fun s : ℝ ↦ ⟪φ (orthogonalLineEquiv e he (y, s)), e⟫) := by
  let Φ := orthogonalLineEquiv e he
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    fun s hs ↦ ?_
  have hmem : Φ (y, s) ∈ tsupport (φ : E → E) :=
    subset_tsupport (φ : E → E)
      (fun h0 ↦ hs (by change ⟪φ (Φ (y, s)), e⟫ = 0; rw [h0, inner_zero_left]))
  rcases φ.tsupport_subset hmem with ⟨⟨y', s'⟩, ⟨_, hs'⟩, heq⟩
  rcases Prod.mk.inj (Φ.injective heq) with ⟨rfl, rfl⟩
  exact Ioo_subset_Icc_self hs'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma slice_trH_eq_zero_of_notMem {e : E} (he : ‖e‖ = 1) {U : Opens (ℝ ∙ e)ᗮ}
    {a b : ℝ} (φ : 𝓓(⟨orthogonalLineEquiv e he '' ((U : Set (ℝ ∙ e)ᗮ) ×ˢ Ioo a b),
      (orthogonalLineEquiv e he).toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩, E))
    {t : ℝ} (ht : t ∉ Ioo a b) (y : (ℝ ∙ e)ᗮ) :
    let Φ := orthogonalLineEquiv e he
    LinearMap.trace ℝ (ℝ ∙ e)ᗮ
      (fderiv ℝ (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', t)))).1) y :
        (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) = 0 := by
  intro Φ
  have hzero : (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', t)))).1) = fun _ ↦ 0 := by
    ext y'
    have hnotW : Φ (y', t) ∉ Φ '' ((U : Set (ℝ ∙ e)ᗮ) ×ˢ Ioo a b) := by
      rintro ⟨⟨y'', t''⟩, ⟨_, ht''⟩, heq⟩
      rcases Prod.mk.inj (Φ.injective heq) with ⟨rfl, rfl⟩
      exact ht ht''
    have h0 : φ (Φ (y', t)) = 0 := (notMem_tsupport_iff_eventuallyEq.mp
      (fun hm ↦ hnotW (φ.tsupport_subset hm))).self_of_nhds
    simp [h0]
  simp [hzero]

private lemma integral_slice_trH_le_perimeter {e : E} (he : ‖e‖ = 1) {U : Opens (ℝ ∙ e)ᗮ}
    {a b : ℝ} (φ : 𝓓(⟨orthogonalLineEquiv e he '' ((U : Set (ℝ ∙ e)ᗮ) ×ˢ Ioo a b),
      (orthogonalLineEquiv e he).toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩, E))
    (hφ1 : ∀ x : E, ‖φ x‖ ≤ 1) {A : Set (ℝ ∙ e)ᗮ} (hA : NullMeasurableSet A volume)
    (hAfin : perimeter volume U A ≠ (∞ : ℝ≥0∞)) (t : ℝ) :
    let Φ := orthogonalLineEquiv e he
    ∫ y in A, LinearMap.trace ℝ (ℝ ∙ e)ᗮ
      (fderiv ℝ (fun y' : (ℝ ∙ e)ᗮ ↦ (Φ.symm (φ (Φ (y', t)))).1) y :
        (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) ≤ (perimeter volume U A).toReal := by
  intro Φ
  let H := (ℝ ∙ e)ᗮ
  let ψ : H → H := fun y' ↦ (Φ.symm (φ (Φ (y', t)))).1
  have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (ContinuousLinearMap.fst ℝ H ℝ).contDiff.comp (Φ.symm.contDiff.comp
      (hφ_cd.comp (Φ.contDiff.comp (contDiff_id.prodMk contDiff_const))))
  have hψ_sub : tsupport ψ ⊆ (U : Set H) := by
    have hsub1 : tsupport ψ ⊆ (fun y' : H ↦ Φ (y', t)) ⁻¹' tsupport (φ : E → E) := by
      refine closure_minimal ?_ ((isClosed_tsupport _).preimage
        (Φ.continuous.comp (continuous_id.prodMk continuous_const)))
      intro y' hy'
      exact subset_tsupport (φ : E → E) (fun h0 ↦ hy' (by simp [ψ, h0]))
    refine hsub1.trans (fun y' hy' ↦ ?_)
    rcases φ.tsupport_subset hy' with ⟨⟨y'', t''⟩, ⟨hy'', _⟩, heq⟩
    rcases Prod.mk.inj (Φ.injective heq) with ⟨rfl, rfl⟩
    exact hy''
  have hψ_cpt : HasCompactSupport ψ := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : E)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : H) R)
      fun y' hy' ↦ ?_
    have hmem : Φ (y', t) ∈ closedBall (0 : E) R :=
      hR (subset_tsupport (φ : E → E) (fun h0 ↦ hy' (by simp [ψ, h0])))
    rw [mem_closedBall, dist_zero_right] at hmem ⊢
    have hle := norm_orthogonalLineEquiv_symm_fst_le he (Φ (y', t))
    rw [Φ.symm_apply_apply] at hle
    exact hle.trans hmem
  have hψ1 (y' : H) : ‖ψ y'‖ ≤ 1 :=
    (norm_orthogonalLineEquiv_symm_fst_le he _).trans (hφ1 _)
  exact (ENNReal.ofReal_le_iff_le_toReal hAfin).mp
    (ofReal_integral_trace_fderiv_le_perimeter hA hψ_cd hψ_cpt hψ_sub hψ1)

/-- **Perimeter of a cylinder over a product open set**: for `U ⊆ (ℝ ∙ e)ᗮ` open, `a < b`, and
`F ⊆ (ℝ ∙ e)ᗮ` null-measurable,
`P(cylinderSet e he F; Φ '' (U × (a, b))) = (b - a) * P(F; U)`. -/
theorem perimeter_cylinderSet_prod_Ioo {e : E} (he : ‖e‖ = 1) (U : Opens (ℝ ∙ e)ᗮ)
    {a b : ℝ} (hab : a < b) {F : Set (ℝ ∙ e)ᗮ} (hF : NullMeasurableSet F volume) :
    perimeter volume
        ⟨orthogonalLineEquiv e he '' ((U : Set (ℝ ∙ e)ᗮ) ×ˢ Ioo a b),
          (orthogonalLineEquiv e he).toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩
        (cylinderSet e he F) =
      ENNReal.ofReal (b - a) * perimeter volume U F := by
  let H := (ℝ ∙ e)ᗮ
  let Φ := orthogonalLineEquiv e he
  let W : Opens E := ⟨Φ '' ((U : Set H) ×ˢ Ioo a b),
    Φ.toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  have hmp_symm : MeasurePreserving Φ.symm volume (volume.prod volume) :=
    hmp.symm Φ.toHomeomorph.toMeasurableEquiv
  have hcyl_nm : NullMeasurableSet (cylinderSet e he F) volume :=
    (hF.prod MeasurableSet.univ.nullMeasurableSet).preimage hmp_symm.quasiMeasurePreserving
  apply le_antisymm
  · by_cases htop : perimeter volume U F = (∞ : ℝ≥0∞)
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne']
      exact le_top
    rw [perimeter_eq_iSup hcyl_nm]
    refine iSup₂_le fun φ hφ1 ↦ ?_
    have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
    have hchange : ∫ x in cylinderSet e he F, divergenceCLM φ x =
        ∫ p in F ×ˢ (univ : Set ℝ),
          LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E) ∂(volume.prod volume) := by
      have h1 : ∀ x : E, divergenceCLM φ x =
          LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := fun x ↦ by
        simp [divergenceCLM_apply]
      simp_rw [h1]
      have hpre : Φ ⁻¹' (cylinderSet e he F) = F ×ˢ (univ : Set ℝ) := by
        ext ⟨y, t⟩
        simp only [Φ, mem_preimage, mem_prod, mem_univ, and_true]
        exact orthogonalLineEquiv_mem_cylinderSet_iff he y t
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding _
        (cylinderSet e he F)).symm
    let trH : H × ℝ → ℝ := fun p ↦
      LinearMap.trace ℝ H (fderiv ℝ (fun y' : H ↦ (Φ.symm (φ (Φ (y', p.2)))).1) p.1 : H →ₗ[ℝ] H)
    let drV : H × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2
    obtain ⟨htrH_int, hdrV_int⟩ := integrable_orthogonalLine_parts he φ
    have hsum_int : ∫ p in F ×ˢ (univ : Set ℝ),
        LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E) ∂(volume.prod volume) =
        (∫ p in F ×ˢ (univ : Set ℝ), trH p ∂(volume.prod volume)) +
        (∫ p in F ×ˢ (univ : Set ℝ), drV p ∂(volume.prod volume)) := by
      rw [← integral_add htrH_int.integrableOn hdrV_int.integrableOn]
      refine setIntegral_congr_fun₀ (hF.prod MeasurableSet.univ.nullMeasurableSet) (fun p _ ↦ ?_)
      exact trace_fderiv_orthogonalLine_eq he hφ_cd p.1 p.2
    have hdrV_zero : ∫ p in F ×ˢ (univ : Set ℝ), drV p ∂(volume.prod volume) = 0 := by
      have hprod_int : Integrable drV ((volume.restrict F).prod volume) := by
        rw [Measure.restrict_prod_eq_prod_univ]; exact hdrV_int.integrableOn
      rw [← Measure.restrict_prod_eq_prod_univ, integral_prod _ hprod_int]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      have hg_cd : ContDiff ℝ 1 (fun s : ℝ ↦ ⟪φ (Φ (y, s)), e⟫) :=
        (hφ_cd.comp (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id))).inner ℝ contDiff_const
      exact integral_deriv_eq_zero_of_hasCompactSupport hg_cd
        (hasCompactSupport_inner_slice he φ y)
    have htrH_prod : Integrable trH ((volume.restrict F).prod volume) := by
      rw [Measure.restrict_prod_eq_prod_univ]; exact htrH_int.integrableOn
    have htrH_fub : ∫ p in F ×ˢ (univ : Set ℝ), trH p ∂(volume.prod volume) =
        ∫ t : ℝ in Ioo a b, ∫ y in F, trH (y, t) := by
      rw [← Measure.restrict_prod_eq_prod_univ, integral_prod_symm _ htrH_prod]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ ?_)).symm
      exact setIntegral_eq_zero_of_forall_eq_zero (fun y _ ↦ slice_trH_eq_zero_of_notMem he φ ht y)
    have htrH_le : ∫ t : ℝ in Ioo a b, ∫ y in F, trH (y, t) ≤
        (b - a) * (perimeter volume U F).toReal := by
      have hint_t : IntegrableOn (fun t : ℝ ↦ ∫ y in F, trH (y, t)) (Ioo a b) volume :=
        htrH_prod.integral_prod_right.integrableOn
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (perimeter volume U F).toReal) (Ioo a b)
          volume := integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      calc ∫ t : ℝ in Ioo a b, ∫ y in F, trH (y, t)
          ≤ ∫ _ : ℝ in Ioo a b, (perimeter volume U F).toReal :=
            setIntegral_mono_on hint_t hconst_int measurableSet_Ioo
              (fun t _ ↦ integral_slice_trH_le_perimeter he φ hφ1 hF htop t)
        _ = (b - a) * (perimeter volume U F).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    calc ENNReal.ofReal (∫ x in cylinderSet e he F, divergenceCLM φ x)
        = ENNReal.ofReal (∫ t : ℝ in Ioo a b, ∫ y in F, trH (y, t)) := by
          rw [hchange, hsum_int, hdrV_zero, add_zero, htrH_fub]
      _ ≤ ENNReal.ofReal ((b - a) * (perimeter volume U F).toReal) :=
          ENNReal.ofReal_le_ofReal htrH_le
      _ = ENNReal.ofReal (b - a) * perimeter volume U F := by
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), ENNReal.ofReal_toReal htop]
  · rw [perimeter_eq_iSup hF, ENNReal.mul_iSup]
    refine iSup_le fun ψ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hψ1 ↦ ?_
    suffices hε : ∀ ε : ℝ, 0 < ε → 2 * ε < b - a →
        ENNReal.ofReal (b - a - 2 * ε) * ENNReal.ofReal (∫ y in F, divergenceCLM ψ y) ≤
          perimeter volume W (cylinderSet e he F) by
      by_cases hint_pos : 0 < ∫ y in F, divergenceCLM ψ y
      · have htend : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal (b - a - 2 * ((b - a) / (4 * (k + 1 : ℝ)))) *
              ENNReal.ofReal (∫ y in F, divergenceCLM ψ y)) atTop
            (𝓝 (ENNReal.ofReal (b - a) * ENNReal.ofReal (∫ y in F, divergenceCLM ψ y))) := by
          refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have h0 : Tendsto (fun k : ℕ ↦ 2 * ((b - a) / (4 * (k + 1 : ℝ)))) atTop (𝓝 0) := by
            have hk : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hinv : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hk
            have heq : (fun k : ℕ ↦ 2 * ((b - a) / (4 * (k + 1 : ℝ)))) =
                fun k : ℕ ↦ ((b - a) / 2) * (k + 1 : ℝ)⁻¹ := by
              ext k; have : (k + 1 : ℝ) ≠ 0 := by positivity
              field_simp; ring
            rw [heq]
            simpa using hinv.const_mul ((b - a) / 2)
          simpa using tendsto_const_nhds.sub h0
        refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
        have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        refine hε ((b - a) / (4 * (k + 1 : ℝ))) (by positivity) ?_
        have hba : 0 < b - a := sub_pos.mpr hab
        have h1 : (2 : ℝ) * ((b - a) / (4 * (k + 1 : ℝ))) = (b - a) / (2 * (k + 1 : ℝ)) := by
          field_simp; ring
        rw [h1, div_lt_iff₀ (by positivity)]
        nlinarith
      · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hint_pos), mul_zero]
        exact bot_le
    intro ε hε h2ε
    have hIcc_sub : Icc (a + ε) (b - ε) ⊆ Ioo a b := fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    obtain ⟨η, hη1, hη01⟩ := exists_eventually_eq_one (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (n := ⊤)
      isCompact_Icc hIcc_sub
    let φ : E → E := fun x ↦ η ⟪e, x⟫ • (ψ ((Φ.symm x).1) : E)
    have hη_cd : ContDiff ℝ 1 (η : ℝ → ℝ) := η.contDiff.of_le (by simp)
    have hψ_cd : ContDiff ℝ 1 (ψ : H → H) := ψ.contDiff.of_le (by simp)
    have hφ_cd : ContDiff ℝ 1 φ :=
      (hη_cd.comp (innerSL ℝ e).contDiff).smul
        (H.subtypeL.contDiff.comp (hψ_cd.comp
          ((ContinuousLinearMap.fst ℝ H ℝ).contDiff.comp Φ.symm.contDiff)))
    have hsupp : Function.support φ ⊆ Φ '' (tsupport (ψ : H → H) ×ˢ tsupport (η : ℝ → ℝ)) := by
      intro x hx
      refine ⟨Φ.symm x, ⟨subset_tsupport (ψ : H → H) (fun h0 ↦ hx (by simp [φ, h0])), ?_⟩,
        Φ.apply_symm_apply x⟩
      rw [orthogonalLineEquiv_symm_snd e he x]
      exact subset_tsupport (η : ℝ → ℝ) (fun h0 ↦ hx (by simp [φ, h0]))
    have hK_cpt : IsCompact (Φ '' (tsupport (ψ : H → H) ×ˢ tsupport (η : ℝ → ℝ))) :=
      (ψ.hasCompactSupport.prod η.hasCompactSupport).image Φ.continuous
    have hφ_sub : tsupport φ ⊆ (W : Set E) :=
      (closure_minimal hsupp hK_cpt.isClosed).trans
        (image_mono (prod_mono ψ.tsupport_subset η.tsupport_subset))
    have hφ_cpt : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp
    have hφ1 (x : E) : ‖φ x‖ ≤ 1 := by
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη01 _).1]
      change η ⟪e, x⟫ * ‖ψ (Φ.symm x).1‖ ≤ 1
      calc η ⟪e, x⟫ * ‖ψ (Φ.symm x).1‖ ≤ 1 * 1 :=
            mul_le_mul (hη01 _).2 (hψ1 _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have htr_φ (y : H) (t : ℝ) :
        LinearMap.trace ℝ E (fderiv ℝ φ (Φ (y, t)) : E →ₗ[ℝ] E) = η t * divergenceCLM ψ y := by
      rw [trace_fderiv_orthogonalLine_eq he hφ_cd y t]
      have hvert : (fun s : ℝ ↦ ⟪φ (Φ (y, s)), e⟫) = fun _ ↦ 0 := by
        ext s
        simp only [φ, real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ψ _).property, mul_zero]
      have hhor : (fun y' : H ↦ (Φ.symm (φ (Φ (y', t)))).1) = (η t) • (ψ : H → H) := by
        ext y'
        have hinner : ⟪e, Φ (y', t)⟫ = t := by
          rw [← orthogonalLineEquiv_symm_snd e he (Φ (y', t)), Φ.symm_apply_apply]
        have hval : φ (Φ (y', t)) = Φ (η t • ψ y', 0) := by
          dsimp only [φ]
          rw [hinner, Φ.symm_apply_apply]
          simp [Φ, orthogonalLineEquiv_apply]
        rw [hval, Φ.symm_apply_apply]; rfl
      rw [hvert, deriv_const, add_zero, hhor, fderiv_const_smul
        (hψ_cd.differentiable one_ne_zero y)]
      have hsmul : ((η t • fderiv ℝ (ψ : H → H) y : H →L[ℝ] H) : H →ₗ[ℝ] H) =
          η t • (fderiv ℝ (ψ : H → H) y : H →ₗ[ℝ] H) := rfl
      rw [hsmul, LinearMap.map_smul, smul_eq_mul, divergenceCLM_apply]
    have hchange : ∫ x in cylinderSet e he F, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
        (∫ t : ℝ, η t) * (∫ y in F, divergenceCLM ψ y) := by
      have hpre : Φ ⁻¹' (cylinderSet e he F) = F ×ˢ (univ : Set ℝ) := by
        ext ⟨y, t⟩
        simp only [Φ, mem_preimage, mem_prod, mem_univ, and_true]
        exact orthogonalLineEquiv_mem_cylinderSet_iff he y t
      rw [(hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding _
        (cylinderSet e he F)).symm, hpre]
      have hcongr : ∫ p in F ×ˢ (univ : Set ℝ),
          LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E) ∂(volume.prod volume) =
          ∫ p in F ×ˢ (univ : Set ℝ), (divergenceCLM ψ p.1 * η p.2) ∂(volume.prod volume) := by
        refine setIntegral_congr_fun₀ (hF.prod MeasurableSet.univ.nullMeasurableSet) (fun p _ ↦ ?_)
        rw [htr_φ p.1 p.2, mul_comm]
      rw [hcongr, ← Measure.restrict_prod_eq_prod_univ,
        MeasureTheory.integral_prod_mul (f := fun y : H ↦ divergenceCLM ψ y) (g := fun t : ℝ ↦ η t),
        mul_comm]
    have hη_ge : b - a - 2 * ε ≤ ∫ t : ℝ, η t := by
      have hη_int : Integrable (η : ℝ → ℝ) volume :=
        η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
      have hIcc_int : Integrable ((Icc (a + ε) (b - ε)).indicator (1 : ℝ → ℝ)) volume :=
        (integrable_indicator_iff measurableSet_Icc).2
          (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      calc b - a - 2 * ε = (b - ε) - (a + ε) := by ring
        _ = ∫ t : ℝ, (Icc (a + ε) (b - ε)).indicator (1 : ℝ → ℝ) t := by
            rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
        _ ≤ ∫ t : ℝ, η t := by
            refine integral_mono hIcc_int hη_int fun t ↦ ?_
            by_cases ht : t ∈ Icc (a + ε) (b - ε)
            · rw [indicator_of_mem ht, Pi.one_apply, hη1.self_of_nhdsSet _ ht]
            · rw [indicator_of_notMem ht]; exact (hη01 t).1
    have hbound := ofReal_integral_trace_fderiv_le_perimeter hcyl_nm hφ_cd hφ_cpt hφ_sub hφ1
    rw [hchange] at hbound
    by_cases hpos : 0 ≤ ∫ y in F, divergenceCLM ψ y
    · calc ENNReal.ofReal (b - a - 2 * ε) * ENNReal.ofReal (∫ y in F, divergenceCLM ψ y)
          = ENNReal.ofReal ((b - a - 2 * ε) * ∫ y in F, divergenceCLM ψ y) :=
            (ENNReal.ofReal_mul (by linarith)).symm
        _ ≤ ENNReal.ofReal ((∫ t : ℝ, η t) * ∫ y in F, divergenceCLM ψ y) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη_ge hpos)
        _ ≤ perimeter volume W (cylinderSet e he F) := hbound
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hpos), mul_zero]; exact bot_le

/-- **Cylinder splitting preserves global perimeter minimality**: if `cylinderSet e he F` is a
global perimeter minimizer on `⊤` in `E` and `F ⊆ (ℝ ∙ e)ᗮ` is null-measurable, then `F` is a
global perimeter minimizer on `⊤` in `(ℝ ∙ e)ᗮ`. -/
theorem isPerimeterMinimizerOn_of_isPerimeterMinimizerOn_cylinderSet {e : E} (he : ‖e‖ = 1)
    {F : Set (ℝ ∙ e)ᗮ} (hF : NullMeasurableSet F volume)
    (hmin : IsPerimeterMinimizerOn (⊤ : Opens E) (cylinderSet e he F)) :
    IsPerimeterMinimizerOn (⊤ : Opens (ℝ ∙ e)ᗮ) F := by
  let H := (ℝ ∙ e)ᗮ
  let Φ := orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  have hmp_symm : MeasurePreserving Φ.symm volume (volume.prod volume) :=
    hmp.symm Φ.toHomeomorph.toMeasurableEquiv
  have hlocF : HasLocallyFinitePerimeterOn volume (⊤ : Opens H) F := by
    refine ⟨(LocallyIntegrable.indicator₀
        (locallyIntegrable_const (1 : ℝ)) hF).locallyIntegrableOn _,
      fun K hK _ ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : H)
    let R' := max R 0 + 1
    let U : Opens H := ⟨ball (0 : H) R', isOpen_ball⟩
    let W : Opens E := ⟨Φ '' ((U : Set H) ×ˢ Ioo (0 : ℝ) 1),
      Φ.toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩
    have hW_cpt : IsCompact (closure (W : Set E)) :=
      (((isCompact_closedBall (0 : H) R').prod isCompact_Icc).image Φ.continuous).of_isClosed_subset
        isClosed_closure (closure_minimal
          (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
          (((isCompact_closedBall (0 : H) R').prod isCompact_Icc).image Φ.continuous).isClosed)
    obtain ⟨W', hW'_sub, hW'_fin⟩ :=
      hmin.hasLocallyFinitePerimeterOn.exists_opens_totalVariationOn_ne_top hW_cpt (subset_univ _)
    have hW_fin : perimeter volume W (cylinderSet e he F) ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top hW'_fin (by
        rw [← perimeter_def]; exact perimeter_mono (subset_closure.trans hW'_sub))
    have hprod := perimeter_cylinderSet_prod_Ioo he U (zero_lt_one) hF
    rw [sub_zero, ENNReal.ofReal_one, one_mul] at hprod
    refine ⟨U, hR.trans (closedBall_subset_ball
      (by simp only [R']; linarith [le_max_left R 0])), ?_⟩
    rw [← perimeter_def, ← hprod]; exact hW_fin
  refine ⟨hlocF, fun G K hG hK _ hdiff V hKV _ ↦ ?_⟩
  let G' : Set H := (G ∩ K) ∪ (F \ K)
  have hG'_nm : NullMeasurableSet G' volume :=
    (hG.inter hK.measurableSet.nullMeasurableSet).union (hF.diff hK.measurableSet.nullMeasurableSet)
  have hG'_ae : G' =ᵐ[volume] G := by
    refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun y hy ↦ ?_) hdiff)
    by_cases hyK : y ∈ K
    · exfalso; rcases hy with ⟨⟨hg, _⟩ | ⟨_, hnk⟩, h2⟩ | ⟨h2, h1⟩
      · exact h2 hg
      · exact hnk hyK
      · exact h1 (Or.inl ⟨h2, hyK⟩)
    · refine ⟨?_, trivial, hyK⟩
      rcases hy with ⟨⟨_, hk⟩ | ⟨hf, _⟩, h2⟩ | ⟨h2, h1⟩
      · exact False.elim (hyK hk)
      · exact Or.inl ⟨hf, h2⟩
      · exact Or.inr ⟨h2, fun hf ↦ h1 (Or.inr ⟨hf, hyK⟩)⟩
  have hG'_diff : F ∆ G' ⊆ K := by
    intro y hy; by_contra hyK
    rcases hy with ⟨hf, hng⟩ | ⟨⟨_, hk⟩ | ⟨hf, _⟩, hnf⟩
    · exact hng (Or.inr ⟨hf, hyK⟩)
    · exact hyK hk
    · exact hnf hf
  rw [← perimeter_congr_ae (ae_restrict_of_ae hG'_ae)]
  have hbound_U (U : Opens H) (hKU : K ⊆ (U : Set H))
      (hU_fin : perimeter volume U F ≠ (∞ : ℝ≥0∞)) :
      perimeter volume U F ≤ perimeter volume U G' := by
    by_cases hGtop : perimeter volume U G' = (∞ : ℝ≥0∞)
    · simp [hGtop]
    have hL_ineq (L : ℝ) (hL : 0 < L) :
        ENNReal.ofReal (2 * L) * perimeter volume U F ≤
          ENNReal.ofReal (2 * L) * perimeter volume U G' + ENNReal.ofReal 2 * volume K := by
      let W : Opens E := ⟨Φ '' ((U : Set H) ×ˢ Ioo (-L - 1) (L + 1)),
        Φ.toHomeomorph.isOpenMap _ (U.isOpen.prod isOpen_Ioo)⟩
      let S_L : Set (H × ℝ) := (G' ×ˢ Ioo (-L) L) ∪ (F ×ˢ (Ioo (-L) L)ᶜ)
      let T_L : Set E := Φ.symm ⁻¹' S_L
      have hS_nm : NullMeasurableSet S_L (volume.prod volume) :=
        (hG'_nm.prod measurableSet_Ioo.nullMeasurableSet).union
          (hF.prod measurableSet_Ioo.compl.nullMeasurableSet)
      have hT_nm : NullMeasurableSet T_L volume := hS_nm.preimage hmp_symm.quasiMeasurePreserving
      let K_L : Set E := Φ '' (K ×ˢ Icc (-L) L)
      have hK_L_cpt : IsCompact K_L := (hK.prod isCompact_Icc).image Φ.continuous
      have hK_L_sub : K_L ⊆ (W : Set E) :=
        image_mono (prod_mono hKU (fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩))
      have hT_diff : volume ((cylinderSet e he F ∆ T_L) ∩ ((⊤ : Opens E) \ K_L)) = 0 := by
        have hempty : (cylinderSet e he F ∆ T_L) ∩ ((⊤ : Opens E) \ K_L) = ∅ := by
          ext x
          simp only [mem_inter_iff, Set.mem_sdiff, Opens.coe_top, mem_univ, true_and,
            mem_empty_iff_false, iff_false, not_and, not_not]
          intro hsymm
          have hpair : Φ.symm x ∈ (F ×ˢ (univ : Set ℝ)) ∆ S_L := hsymm
          have hy_diff : (Φ.symm x).1 ∈ F ∆ G' := by
            rcases hpair with ⟨⟨hf, _⟩, hns⟩ | ⟨⟨hg, _⟩ | ⟨hf, _⟩, hnf⟩
            · refine Or.inl ⟨hf, fun hg ↦ hns ?_⟩
              by_cases ht : (Φ.symm x).2 ∈ Ioo (-L) L
              · exact Or.inl ⟨hg, ht⟩
              · exact Or.inr ⟨hf, ht⟩
            · exact Or.inr ⟨hg, fun hf ↦ hnf ⟨hf, trivial⟩⟩
            · exact False.elim (hnf ⟨hf, trivial⟩)
          have ht_in : (Φ.symm x).2 ∈ Ioo (-L) L := by
            by_contra hnt
            rcases hpair with ⟨⟨hf, _⟩, hns⟩ | ⟨⟨_, ht⟩ | ⟨hf, _⟩, hnf⟩
            · exact hns (Or.inr ⟨hf, hnt⟩)
            · exact hnt ht
            · exact hnf ⟨hf, trivial⟩
          exact ⟨Φ.symm x, ⟨hG'_diff hy_diff, Ioo_subset_Icc_self ht_in⟩, Φ.apply_symm_apply x⟩
        rw [hempty, measure_empty]
      have hmin_L := hmin.perimeter_le hT_nm hK_L_cpt (subset_univ _) hT_diff hK_L_sub (le_top)
      have hlhs : perimeter volume W (cylinderSet e he F) =
          ENNReal.ofReal (2 * L) * perimeter volume U F +
            ENNReal.ofReal 2 * perimeter volume U F := by
        rw [perimeter_cylinderSet_prod_Ioo he U (by linarith : -L - 1 < L + 1) hF]
        have hlen : L + 1 - (-L - 1) = 2 * L + 2 := by ring
        rw [hlen, ENNReal.ofReal_add (by linarith) (by norm_num), add_mul]
      have hrhs : perimeter volume W T_L ≤
          ENNReal.ofReal (2 * L) * perimeter volume U G' +
            ENNReal.ofReal 2 * perimeter volume U F + ENNReal.ofReal 2 * volume K := by
        rw [perimeter_eq_iSup hT_nm]
        refine iSup₂_le fun φ hφ1 ↦ ?_
        have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
        have hchange : ∫ x in T_L, divergenceCLM φ x =
            ∫ p in S_L, LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E)
              ∂(volume.prod volume) := by
          have h1 : ∀ x : E, divergenceCLM φ x =
              LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := fun x ↦ by
            simp [divergenceCLM_apply]
          simp_rw [h1]
          have hpre : Φ ⁻¹' T_L = S_L := by ext p; simp [T_L]
          rw [← hpre]
          exact (hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding _ T_L).symm
        let trH : H × ℝ → ℝ := fun p ↦
          LinearMap.trace ℝ H (fderiv ℝ (fun y' : H ↦ (Φ.symm (φ (Φ (y', p.2)))).1) p.1 :
            H →ₗ[ℝ] H)
        let drV : H × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ ⟪φ (Φ (p.1, s)), e⟫) p.2
        obtain ⟨htrH_int, hdrV_int⟩ := integrable_orthogonalLine_parts he φ
        have hsum_int : ∫ p in S_L, LinearMap.trace ℝ E (fderiv ℝ φ (Φ p) : E →ₗ[ℝ] E)
            ∂(volume.prod volume) =
            (∫ p in S_L, trH p ∂(volume.prod volume)) +
            (∫ p in S_L, drV p ∂(volume.prod volume)) := by
          rw [← integral_add htrH_int.integrableOn hdrV_int.integrableOn]
          exact setIntegral_congr_fun₀ hS_nm (fun p _ ↦
            trace_fderiv_orthogonalLine_eq he hφ_cd p.1 p.2)
        have hdisj : Disjoint (G' ×ˢ Ioo (-L) L) (F ×ˢ (Ioo (-L) L)ᶜ) :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
        have htrH_p1 :
            Integrable trH ((volume.restrict G').prod (volume.restrict (Ioo (-L) L))) := by
          rw [Measure.prod_restrict]; exact htrH_int.integrableOn
        have htrH_p2 :
            Integrable trH ((volume.restrict F).prod (volume.restrict (Ioo (-L) L)ᶜ)) := by
          rw [Measure.prod_restrict]; exact htrH_int.integrableOn
        have htrH_split : ∫ p in S_L, trH p ∂(volume.prod volume) =
            (∫ t : ℝ in Ioo (-L) L, ∫ y in G', trH (y, t)) +
            (∫ t : ℝ in Ioo (-L - 1) (L + 1) \ Ioo (-L) L, ∫ y in F, trH (y, t)) := by
          rw [setIntegral_union₀ hdisj.aedisjoint
            (hF.prod measurableSet_Ioo.compl.nullMeasurableSet)
            htrH_int.integrableOn htrH_int.integrableOn]
          congr 1
          · rw [← Measure.prod_restrict, integral_prod_symm _ htrH_p1]
          · rw [← Measure.prod_restrict, integral_prod_symm _ htrH_p2,
              ← integral_indicator measurableSet_Ioo.compl,
              ← integral_indicator (measurableSet_Ioo.diff measurableSet_Ioo)]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            by_cases ht1 : t ∈ Ioo (-L) L
            · have h1 : t ∉ (Ioo (-L) L)ᶜ := by simpa using ht1
              have h2 : t ∉ Ioo (-L - 1) (L + 1) \ Ioo (-L) L := fun h ↦ h.2 ht1
              rw [indicator_of_notMem h1, indicator_of_notMem h2]
            · by_cases ht2 : t ∈ Ioo (-L - 1) (L + 1)
              · have h2 : t ∈ Ioo (-L - 1) (L + 1) \ Ioo (-L) L := ⟨ht2, ht1⟩
                rw [indicator_of_mem ht1, indicator_of_mem h2]
              · have h2 : t ∉ Ioo (-L - 1) (L + 1) \ Ioo (-L) L := fun h ↦ ht2 h.1
                rw [indicator_of_mem ht1, indicator_of_notMem h2]
                exact setIntegral_eq_zero_of_forall_eq_zero
                  (fun y _ ↦ slice_trH_eq_zero_of_notMem he φ ht2 y)
        have htrH_le : ∫ p in S_L, trH p ∂(volume.prod volume) ≤
            (2 * L) * (perimeter volume U G').toReal + 2 * (perimeter volume U F).toReal := by
          rw [htrH_split]
          refine add_le_add ?_ ?_
          · have hc1 : IntegrableOn (fun _ : ℝ ↦ (perimeter volume U G').toReal) (Ioo (-L) L)
                volume := integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
            calc ∫ t : ℝ in Ioo (-L) L, ∫ y in G', trH (y, t)
                ≤ ∫ _ : ℝ in Ioo (-L) L, (perimeter volume U G').toReal :=
                  setIntegral_mono_on htrH_p1.integral_prod_right hc1 measurableSet_Ioo
                    (fun t _ ↦ integral_slice_trH_le_perimeter he φ hφ1 hG'_nm hGtop t)
              _ = (2 * L) * (perimeter volume U G').toReal := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
                    ENNReal.toReal_ofReal (by linarith)]; ring
          · let Bset : Set ℝ := Ioo (-L - 1) (L + 1) \ Ioo (-L) L
            have hB_meas : MeasurableSet Bset := measurableSet_Ioo.diff measurableSet_Ioo
            have hB_vol : volume Bset = ENNReal.ofReal 2 := by
              have hsub : Ioo (-L) L ⊆ Ioo (-L - 1) (L + 1) :=
                fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
              rw [measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet
                (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
                Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith)]
              congr 1; ring
            have htrH_pB : Integrable trH ((volume.restrict F).prod (volume.restrict Bset)) := by
              rw [Measure.prod_restrict]; exact htrH_int.integrableOn
            have hc2 : IntegrableOn (fun _ : ℝ ↦ (perimeter volume U F).toReal) Bset volume :=
              integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top)
            calc ∫ t : ℝ in Bset, ∫ y in F, trH (y, t)
                ≤ ∫ _ : ℝ in Bset, (perimeter volume U F).toReal :=
                  setIntegral_mono_on htrH_pB.integral_prod_right hc2 hB_meas
                    (fun t _ ↦ integral_slice_trH_le_perimeter he φ hφ1 hF hU_fin t)
              _ = 2 * (perimeter volume U F).toReal := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, hB_vol,
                    ENNReal.toReal_ofReal (by norm_num)]
        have hdrV_le : ∫ p in S_L, drV p ∂(volume.prod volume) ≤ 2 * (volume K).toReal := by
          have hind_int : Integrable (S_L.indicator drV) (volume.prod volume) :=
            hdrV_int.indicator₀ hS_nm
          rw [← integral_indicator₀ hS_nm, integral_prod _ hind_int]
          have hpt (y : H) :
              ∫ t : ℝ, S_L.indicator drV (y, t) ≤ K.indicator (fun _ ↦ (2 : ℝ)) y := by
            have hg_cd : ContDiff ℝ 1 (fun s : ℝ ↦ ⟪φ (Φ (y, s)), e⟫) :=
              (hφ_cd.comp (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id))).inner ℝ
                contDiff_const
            have hg_cpt := hasCompactSupport_inner_slice he φ y
            have hg_tot : ∫ t : ℝ, drV (y, t) = 0 :=
              integral_deriv_eq_zero_of_hasCompactSupport hg_cd hg_cpt
            have hg_Ioo : ∫ t : ℝ in Ioo (-L) L, drV (y, t) =
                ⟪φ (Φ (y, L)), e⟫ - ⟪φ (Φ (y, -L)), e⟫ :=
              integral_deriv_Ioo_eq_sub hg_cd (by linarith)
            have hg_abs (s : ℝ) : |⟪φ (Φ (y, s)), e⟫| ≤ 1 :=
              (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hφ1 _)
            by_cases hyG : y ∈ G' <;> by_cases hyF : y ∈ F
            · have heq : (fun t : ℝ ↦ S_L.indicator drV (y, t)) = fun t : ℝ ↦ drV (y, t) := by
                ext t
                have hmem : (y, t) ∈ S_L := by
                  by_cases ht : t ∈ Ioo (-L) L
                  · exact Or.inl ⟨hyG, ht⟩
                  · exact Or.inr ⟨hyF, ht⟩
                rw [indicator_of_mem hmem]
              rw [heq, hg_tot]; by_cases hyK : y ∈ K <;> simp [hyK]
            · have hyK : y ∈ K := hG'_diff (Or.inr ⟨hyG, hyF⟩)
              have heq : (fun t : ℝ ↦ S_L.indicator drV (y, t)) =
                  (Ioo (-L) L).indicator (fun t : ℝ ↦ drV (y, t)) := by
                ext t; by_cases ht : t ∈ Ioo (-L) L
                · rw [indicator_of_mem (Or.inl ⟨hyG, ht⟩), indicator_of_mem ht]
                · rw [indicator_of_notMem (by rintro (⟨_, ht'⟩ | ⟨hf', _⟩) <;> tauto),
                    indicator_of_notMem ht]
              rw [heq, integral_indicator measurableSet_Ioo, hg_Ioo, indicator_of_mem hyK]
              linarith [le_abs_self ⟪φ (Φ (y, L)), e⟫, neg_abs_le ⟪φ (Φ (y, -L)), e⟫,
                hg_abs L, hg_abs (-L)]
            · have hyK : y ∈ K := hG'_diff (Or.inl ⟨hyF, hyG⟩)
              have heq : (fun t : ℝ ↦ S_L.indicator drV (y, t)) =
                  (Ioo (-L) L)ᶜ.indicator (fun t : ℝ ↦ drV (y, t)) := by
                ext t; by_cases ht : t ∈ Ioo (-L) L
                · rw [indicator_of_notMem (by rintro (⟨hg', _⟩ | ⟨_, hnt⟩) <;> tauto),
                    indicator_of_notMem (by simpa using ht)]
                · rw [indicator_of_mem (Or.inr ⟨hyF, ht⟩), indicator_of_mem ht]
              have hcomp_int : Integrable (fun t : ℝ ↦ drV (y, t)) volume :=
                (hg_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hg_cpt.deriv
              have hcompl_eq : ∫ t : ℝ in (Ioo (-L) L)ᶜ, drV (y, t) =
                  -(∫ t : ℝ in Ioo (-L) L, drV (y, t)) := by
                linarith [integral_add_compl (s := Ioo (-L) L) measurableSet_Ioo hcomp_int]
              rw [heq, integral_indicator measurableSet_Ioo.compl, hcompl_eq, hg_Ioo,
                indicator_of_mem hyK]
              linarith [neg_abs_le ⟪φ (Φ (y, L)), e⟫, le_abs_self ⟪φ (Φ (y, -L)), e⟫,
                hg_abs L, hg_abs (-L)]
            · have heq : (fun t : ℝ ↦ S_L.indicator drV (y, t)) = fun _ ↦ 0 := by
                ext t; rw [indicator_of_notMem (by rintro (⟨hg', _⟩ | ⟨hf', _⟩) <;> tauto)]
              rw [heq, integral_zero]; by_cases hyK : y ∈ K <;> simp [hyK]
          have hK_int : Integrable (K.indicator (fun _ : H ↦ (2 : ℝ))) volume :=
            (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
          calc ∫ y : H, ∫ t : ℝ, S_L.indicator drV (y, t)
              ≤ ∫ y : H, K.indicator (fun _ : H ↦ (2 : ℝ)) y :=
                integral_mono hind_int.integral_prod_left hK_int hpt
            _ = 2 * (volume K).toReal := by
                rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
                rfl
        calc ENNReal.ofReal (∫ x in T_L, divergenceCLM φ x)
            = ENNReal.ofReal ((∫ p in S_L, trH p ∂(volume.prod volume)) +
                (∫ p in S_L, drV p ∂(volume.prod volume))) := by rw [hchange, hsum_int]
          _ ≤ ENNReal.ofReal ((2 * L) * (perimeter volume U G').toReal +
                2 * (perimeter volume U F).toReal + 2 * (volume K).toReal) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (2 * L) * perimeter volume U G' +
                ENNReal.ofReal 2 * perimeter volume U F + ENNReal.ofReal 2 * volume K := by
              have h1 : ENNReal.ofReal ((2 * L) * (perimeter volume U G').toReal) =
                  ENNReal.ofReal (2 * L) * perimeter volume U G' := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGtop]
              have h2 : ENNReal.ofReal (2 * (perimeter volume U F).toReal) =
                  ENNReal.ofReal 2 * perimeter volume U F := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hU_fin]
              have h3 : ENNReal.ofReal (2 * (volume K).toReal) = ENNReal.ofReal 2 * volume K := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hK.measure_lt_top.ne]
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_add (by positivity) (by positivity), h1, h2, h3]
      have hcomb : ENNReal.ofReal (2 * L) * perimeter volume U F +
            ENNReal.ofReal 2 * perimeter volume U F ≤
          (ENNReal.ofReal (2 * L) * perimeter volume U G' + ENNReal.ofReal 2 * volume K) +
            ENNReal.ofReal 2 * perimeter volume U F := by
        calc ENNReal.ofReal (2 * L) * perimeter volume U F +
              ENNReal.ofReal 2 * perimeter volume U F
            = perimeter volume W (cylinderSet e he F) := hlhs.symm
          _ ≤ perimeter volume W T_L := hmin_L
          _ ≤ ENNReal.ofReal (2 * L) * perimeter volume U G' +
                ENNReal.ofReal 2 * perimeter volume U F + ENNReal.ofReal 2 * volume K := hrhs
          _ = (ENNReal.ofReal (2 * L) * perimeter volume U G' + ENNReal.ofReal 2 * volume K) +
                ENNReal.ofReal 2 * perimeter volume U F := by ac_rfl
      exact (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU_fin)).mp hcomb
    have hdiv (k : ℕ) : perimeter volume U F ≤
        perimeter volume U G' + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) * volume K := by
      have h1 := hL_ineq (k + 1 : ℝ) (by positivity)
      set a := ENNReal.ofReal (2 * (k + 1 : ℝ))
      have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hat : a ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
      have h2 : a⁻¹ * (a * perimeter volume U F) ≤
          a⁻¹ * (a * perimeter volume U G' + ENNReal.ofReal 2 * volume K) := by gcongr
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul, mul_add, ← mul_assoc,
        ENNReal.inv_mul_cancel ha0 hat, one_mul, ← mul_assoc] at h2
      refine h2.trans_eq ?_
      congr 2
      dsimp only [a]
      rw [← ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 * (k + 1 : ℝ) by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    have htend : Tendsto (fun k : ℕ ↦
        perimeter volume U G' + ENNReal.ofReal ((k + 1 : ℝ)⁻¹) * volume K) atTop
        (𝓝 (perimeter volume U G' + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hK.measure_lt_top.ne)
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hdiv)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : H)
  let V_n : ℕ → Opens H := fun k ↦ V ⊓ ⟨ball (0 : H) (max R₀ 0 + (k + 1 : ℝ)), isOpen_ball⟩
  have hdir : Directed (· ≤ ·) V_n := fun i j ↦ ⟨max i j,
    inf_le_inf_left V (ball_subset_ball (by gcongr; exact le_max_left i j)),
    inf_le_inf_left V (ball_subset_ball (by gcongr; exact le_max_right i j))⟩
  have hsup : (⨆ k : ℕ, V_n k) = V := by
    apply Opens.ext; ext y
    simp only [Opens.coe_iSup, mem_iUnion, V_n, Opens.coe_inf, mem_inter_iff, Opens.coe_mk,
      mem_ball, dist_zero_right]
    refine ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    exact ⟨k, hy, by linarith [le_max_right R₀ 0]⟩
  conv_lhs => rw [← hsup, perimeter_iSup hdir]
  refine iSup_le fun k ↦ ?_
  have hKU : K ⊆ (V_n k : Set H) := fun y hy ↦ ⟨hKV hy, by
    have hny : ‖y‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hy
    simp only [Opens.coe_mk, mem_ball, dist_zero_right]; linarith [le_max_left R₀ 0]⟩
  have hU_cpt : IsCompact (closure (V_n k : Set H)) :=
    (isCompact_closedBall (0 : H) (max R₀ 0 + (k + 1 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨W', hW'_sub, hW'_fin⟩ :=
    hlocF.exists_opens_totalVariationOn_ne_top hU_cpt (subset_univ _)
  have hU_fin : perimeter volume (V_n k) F ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hW'_fin (by
      rw [← perimeter_def]; exact perimeter_mono (subset_closure.trans hW'_sub))
  exact (hbound_U (V_n k) hKU hU_fin).trans (perimeter_mono inf_le_left)

/-- If the origin lies in `perimeterSupport ⊤ (cylinderSet e he F)`, then it lies in
`perimeterSupport ⊤ F`. -/
theorem zero_mem_perimeterSupport_of_cylinderSet {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ}
    (hF : NullMeasurableSet F volume)
    (h0 : (0 : E) ∈ perimeterSupport (⊤ : Opens E) (cylinderSet e he F)) :
    (0 : (ℝ ∙ e)ᗮ) ∈ perimeterSupport (⊤ : Opens (ℝ ∙ e)ᗮ) F := by
  let H := (ℝ ∙ e)ᗮ
  let Φ := orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  have hcyl_nm : NullMeasurableSet (cylinderSet e he F) volume :=
    (hF.prod MeasurableSet.univ.nullMeasurableSet).preimage
      (hmp.symm Φ.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving
  have hball_sub (r : ℝ) : Φ ⁻¹' ball (0 : E) r ⊆ ball (0 : H) r ×ˢ Ioo (-r) r := by
    rintro ⟨y, t⟩ hmem
    rw [mem_preimage, mem_ball, dist_zero_right] at hmem
    have hy : ‖y‖ < r := by
      have h1 := norm_orthogonalLineEquiv_symm_fst_le he (Φ (y, t))
      rw [Φ.symm_apply_apply] at h1; exact h1.trans_lt hmem
    have ht : |t| < r := by
      have h1 : t = ⟪e, Φ (y, t)⟫ := by
        rw [← orthogonalLineEquiv_symm_snd e he (Φ (y, t)), Φ.symm_apply_apply]
      rw [h1]; exact (abs_real_inner_le_norm _ _).trans_lt (by rw [he, one_mul]; exact hmem)
    exact ⟨by rwa [mem_ball, dist_zero_right], abs_lt.mp ht⟩
  refine ⟨trivial, fun r hr ↦ ⟨?_, ?_⟩⟩
  · have hpos := (h0.2 r hr).1
    have hpre : Φ ⁻¹' (cylinderSet e he F ∩ ball (0 : E) r) ⊆
        (F ∩ ball (0 : H) r) ×ˢ Ioo (-r) r := by
      rintro ⟨y, t⟩ ⟨h1, h2⟩; have hb := hball_sub r h2
      exact ⟨⟨(orthogonalLineEquiv_mem_cylinderSet_iff he y t).mp h1, hb.1⟩, hb.2⟩
    have hmeas : volume (cylinderSet e he F ∩ ball (0 : E) r) ≤
        volume (F ∩ ball (0 : H) r) * volume (Ioo (-r) r) := by
      rw [← hmp.measure_preimage (hcyl_nm.inter isOpen_ball.measurableSet.nullMeasurableSet)]
      exact (measure_mono hpre).trans_eq (Measure.prod_prod _ _)
    by_contra hnot
    have h0' : volume (F ∩ ball (0 : H) r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    rw [h0', zero_mul] at hmeas; exact hpos.not_ge hmeas
  · have hpos := (h0.2 r hr).2
    have hpre : Φ ⁻¹' (ball (0 : E) r \ cylinderSet e he F) ⊆
        (ball (0 : H) r \ F) ×ˢ Ioo (-r) r := by
      rintro ⟨y, t⟩ ⟨h1, h2⟩; have hb := hball_sub r h1
      exact ⟨⟨hb.1, fun hyF ↦ h2 ((orthogonalLineEquiv_mem_cylinderSet_iff he y t).mpr hyF)⟩, hb.2⟩
    have hmeas : volume (ball (0 : E) r \ cylinderSet e he F) ≤
        volume (ball (0 : H) r \ F) * volume (Ioo (-r) r) := by
      rw [← hmp.measure_preimage (isOpen_ball.measurableSet.nullMeasurableSet.diff hcyl_nm)]
      exact (measure_mono hpre).trans_eq (Measure.prod_prod _ _)
    by_contra hnot
    have h0' : volume (ball (0 : H) r \ F) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    rw [h0', zero_mul] at hmeas; exact hpos.not_ge hmeas

/-- Cone invariance transfers from a cylinder `cylinderSet e he F` to its base `F ⊆ (ℝ ∙ e)ᗮ`. -/
theorem ae_eq_preimage_smul_of_cylinderSet {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ}
    {t : ℝ} (hcone : ((t • ·) ⁻¹' cylinderSet e he F : Set E) =ᵐ[volume] cylinderSet e he F) :
    ((t • ·) ⁻¹' F : Set (ℝ ∙ e)ᗮ) =ᵐ[volume] F := by
  let H := (ℝ ∙ e)ᗮ
  let Φ := orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    measurePreserving_orthogonalLineEquiv e he
  have hpre_smul : ((t • ·) ⁻¹' cylinderSet e he F : Set E) = cylinderSet e he ((t • ·) ⁻¹' F) := by
    ext x; simp only [mem_preimage, mem_cylinderSet_iff, map_smul, Prod.smul_fst]
  rw [hpre_smul] at hcone
  have hpull := hmp.quasiMeasurePreserving.preimage_ae_eq hcone
  have hsymm0 : (volume.prod volume)
      (((((t • ·) ⁻¹' F : Set H) ∆ F) ×ˢ (Ioo (0 : ℝ) 1))) = 0 := by
    refine measure_mono_null ?_ (measure_symmDiff_eq_zero_iff.mpr hpull)
    rintro ⟨y, s⟩ ⟨hy, _⟩
    simp only [Φ, mem_symmDiff, mem_preimage, orthogonalLineEquiv_mem_cylinderSet_iff he] at hy ⊢
    exact hy
  rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at hsymm0
  exact measure_symmDiff_eq_zero_iff.mp hsymm0

/-- If `F ⊆ (ℝ ∙ e)ᗮ` agrees a.e. with a half-space `{y | ⟪y, w⟫ < c}`, then `cylinderSet e he F`
agrees a.e. with the ambient half-space `{x | ⟪x, (w : E)⟫ < c}`. -/
theorem cylinderSet_ae_eq_setOf_inner_lt {e : E} (he : ‖e‖ = 1) {F : Set (ℝ ∙ e)ᗮ}
    {w : (ℝ ∙ e)ᗮ} {c : ℝ} (hF : F =ᵐ[volume] {y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < c}) :
    cylinderSet e he F =ᵐ[volume] {x : E | ⟪x, (w : E)⟫ < c} := by
  let Φ := orthogonalLineEquiv e he
  have hmp_symm : MeasurePreserving Φ.symm volume (volume.prod volume) :=
    (measurePreserving_orthogonalLineEquiv e he).symm Φ.toHomeomorph.toMeasurableEquiv
  have hprod_ae : F ×ˢ (univ : Set ℝ) =ᵐ[volume.prod volume]
      {y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < c} ×ˢ (univ : Set ℝ) := by
    refine measure_symmDiff_eq_zero_iff.mp ?_
    have hsub : (F ×ˢ (univ : Set ℝ)) ∆ ({y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < c} ×ˢ (univ : Set ℝ)) =
        (F ∆ {y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < c}) ×ˢ (univ : Set ℝ) := by
      ext ⟨y, t⟩; simp [mem_symmDiff]
    rw [hsub, Measure.prod_prod, measure_symmDiff_eq_zero_iff.mpr hF, zero_mul]
  have hpull := hmp_symm.quasiMeasurePreserving.preimage_ae_eq hprod_ae
  suffices h : Φ.symm ⁻¹' ({y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < c} ×ˢ (univ : Set ℝ)) =
      {x : E | ⟪x, (w : E)⟫ < c} by rwa [h] at hpull
  ext x; simp only [mem_preimage, mem_prod, mem_ofPred_eq, mem_univ, and_true]
  have hx : x = ((Φ.symm x).1 : E) + (Φ.symm x).2 • e :=
    (Φ.apply_symm_apply x).symm.trans (orthogonalLineEquiv_apply e he _ _)
  conv_rhs => rw [hx]
  have horth : ⟪e, (w : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero]; rfl

end CylinderSplitting

end TauCeti

