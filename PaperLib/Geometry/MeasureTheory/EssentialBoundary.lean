module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Ball
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.LineSection
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.Rectifiability
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate Tangent Hyperplanes, Federer's Essential-Boundary Theorem, and Euclidean Balls

This module completes De Giorgi's structure theorem with strict countable `(n - 1)`-rectifiability
and the approximate tangent hyperplane of `TauCeti.reducedBoundary` (over
`MeasureTheory.IsApproximateTangentPlaneAt`), proves Federer's essential-boundary theorem in
dimensions `n ≥ 2` for `HasLocallyFinitePerimeterOn`, and computes the essential interior of open
Euclidean balls and the exact reduced boundary of closed Euclidean balls (complementing
`TauCeti.reducedBoundary_ball` and `TauCeti.outerNormal_ball` in
`TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball`):

1. **Strict countable `(n - 1)`-rectifiability and approximate tangent `(n - 1)`-plane
   (`TauCeti.isCountableLipschitzImage_reducedBoundary`,
   `TauCeti.isApproximateTangentPlaneAt_reducedBoundary`,
   `TauCeti.ae_approxTangentPlane_reducedBoundary`,
   `TauCeti.approxTangentPlane_reducedBoundary_of_finrank_le_two`)**:
   `TauCeti.reducedBoundary μ Ω s` is strictly countably `(n - 1)`-rectifiable for every additive
   Haar measure `μ`, and whenever `1 ≤ Module.finrank ℝ E`,
   `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ`
   is an approximate tangent `(n - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at *every*
   `x ∈ TauCeti.reducedBoundary volume Ω s` and is the unique approximate tangent `(n - 1)`-plane at
   `μHE[n - 1]`-almost every point (and at every point when `Module.finrank ℝ E ≤ 2`).
2. **Federer's essential-boundary theorem (`2 ≤ Module.finrank ℝ E`)**: containment
   `TauCeti.reducedBoundary μ Ω s ⊆ TauCeti.essentialBoundary μ s ∩ Ω`, vanishing
   `μHE[Module.finrank ℝ E - 1]`-measure of `(∂ᵉs ∩ Ω) \ ∂*(s; Ω)`, countable `(n - 1)`-
   rectifiability of `∂ᵉs ∩ Ω`, and `P(s; Ω) = μHE[n - 1](∂ᵉs ∩ Ω)`.
3. **Euclidean balls (`1 ≤ Module.finrank ℝ E`, `0 < R`)**:
   `TauCeti.essentialInterior volume (Metric.ball c R) = Metric.ball c R` and
   `∂*(B̄(c, R); E) = ∂B(c, R)` (while `∂*(B(c, R); E) = ∂B(c, R)` and
   `ν_{B(c, R)}(x) = R⁻¹ • (x - c)` are provided upstream by `TauCeti.reducedBoundary_ball` and
   `TauCeti.outerNormal_ball`).

## Main declarations

- `TauCeti.isCountableLipschitzImage_reducedBoundary`,
  `TauCeti.isApproximateTangentPlaneAt_reducedBoundary`,
  `TauCeti.ae_approxTangentPlane_reducedBoundary`,
  `TauCeti.approxTangentPlane_reducedBoundary_of_finrank_le_two`
- `TauCeti.reducedBoundary_subset_essentialBoundary_inter`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
  `euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary`,
  `essentialBoundary_inter_ae_eq_reducedBoundary`,
  `countablyRectifiable_essentialBoundary_inter`,
  `perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`
- `PaperLib.Geometry.MeasureTheory.essentialInterior_ball`,
  `TauCeti.reducedBoundary_closedBall`

## References

- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  doi:10.1007/978-3-642-62010-2.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Studies in
  Advanced Mathematics **135**, Cambridge University Press, 2012,
  doi:10.1017/CBO9781139108133.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition,
  Chapman and Hall/CRC, Boca Raton, FL, 2015, doi:10.1201/b18333.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Approximate Tangent Hyperplane of the Reduced Boundary -/

section ApproximateTangentPlane

private lemma infDist_orthogonal_span_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (w : E) :
    infDist w ((ℝ ∙ ν)ᗮ : Set E) = |⟪w, ν⟫| := by
  have hp : w - ⟪w, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  refine le_antisymm ((infDist_le_dist_of_mem hp).trans_eq <| by
      rw [dist_self_sub_right, norm_smul, Real.norm_eq_abs, hν, mul_one]) <|
    (le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun p hp' ↦ ?_
  calc |⟪w, ν⟫| = |⟪w - p, ν⟫| := by
        rw [inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hp', sub_zero]
    _ ≤ ‖w - p‖ * ‖ν‖ := abs_real_inner_le_norm _ _
    _ = dist w p := by rw [hν, mul_one, dist_eq_norm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isApproximateTangentPlaneAt_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hk0 : finrank ℝ E - 1 = 0 := by omega
  set R := reducedBoundary volume Ω s
  set ν := outerNormal volume Ω s x
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_outerNormal hx]; exact one_ne_zero)
  have : Fact (finrank ℝ E = 0 + 1) := ⟨h1⟩
  have hdim0 : finrank ℝ (ℝ ∙ ν)ᗮ = 0 := Submodule.finrank_orthogonal_span_singleton hν0
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  have hfin_r0 : ((R ∩ closedBall x r₀) \ {x}).Finite := by
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s
      (isCompact_closedBall x r₀) hr₀Ω
    rw [hk0, Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      Measure.count_apply_lt_top] at hlt
    exact hlt.sdiff
  have hev_iso : ∀ᶠ r in 𝓝[>] (0 : ℝ), R ∩ closedBall x r = {x} := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_closedBall_subset (hfin_r0.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)),
      Ioo_mem_nhdsGT hr₀] with r hr_miss hr_lt
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hzR, hzcb⟩ ↦ of_not_not fun hzx ↦
      hr_miss hzcb ⟨⟨hzR, closedBall_subset_closedBall hr_lt.2.le hzcb⟩, hzx⟩,
      fun hzx ↦ ⟨hzx ▸ hx, hzx ▸ mem_closedBall_self hr_lt.1.le⟩⟩
  rw [hk0, MeasureTheory.isApproximateTangentPlaneAt_iff]
  have hvol0 {r : ℝ} (hr : 0 < r) :
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r) = 1 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
      Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = {0} by
        ext y; simp [Subsingleton.elim y 0, hr.le],
      Measure.count_singleton]
  refine ⟨hdim0, ?_, fun ε _ ↦ ?_⟩
  · have ht1 : Tendsto (fun r ↦ μHE[0] (R ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_iso, self_mem_nhdsWithin] with r hr_eq (hr : 0 < r)
      rw [hr_eq, Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
        Measure.count_singleton, hvol0 hr, div_one]
    rw [ht1.limsup_eq]; exact zero_lt_one
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_iso] with r hr_eq
    have hempty : {z ∈ R ∩ closedBall x r |
        ε * dist z x < infDist (z - x) ((ℝ ∙ ν)ᗮ : Set E)} = ∅ := by
      rw [hr_eq]; ext z
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      rintro rfl
      rw [dist_self, mul_zero, sub_self, infDist_orthogonal_span_singleton (norm_outerNormal hx),
        inner_zero_left, abs_zero]
    rw [hempty, measure_empty, ENNReal.zero_div]

/-- **Approximate tangent `(n - 1)`-plane of the reduced boundary.** Whenever
`1 ≤ Module.finrank ℝ E`, at *every* point `x ∈ TauCeti.reducedBoundary volume Ω s`, the orthogonal
complement `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is an approximate tangent
`(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at `x`. -/
theorem isApproximateTangentPlaneAt_reducedBoundary (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  rcases eq_or_lt_of_le h1 with h_eq1 | hn2
  · exact isApproximateTangentPlaneAt_of_finrank_eq_one h_eq1.symm hx
  · have htan := isApproximateTangentPlane_reducedBoundary hn2 hx
    exact ⟨htan.finrank_eq, htan.limsup_pos,
      densityZeroOutsideCones_iff.mp htan.densityZeroOutsideCones⟩

end ApproximateTangentPlane

/-! ### 2. Federer's Essential-Boundary Theorem -/

section FedererEssentialBoundary

private lemma tendsto_zero_or_one_of_tendsto_min {θ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcont : ContinuousOn θ (Ioi 0))
    (hmin : Tendsto (fun r ↦ min (θ r) (1 - θ r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto θ (𝓝[>] 0) (𝓝 0) ∨ Tendsto θ (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hmin.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  let δ := min δ₁ r₀
  have hδ : 0 < δ := lt_min hδ₁ hr₀
  have hgap : ∀ r ∈ Ioo 0 δ, θ r < 1 / 3 ∨ 2 / 3 < θ r := fun r hr ↦ by
    have hm : min (θ r) (1 - θ r) < 1 / 3 := hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    rcases min_cases (θ r) (1 - θ r) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (by linarith [h ▸ hm])
  by_cases hex : ∃ r₁ ∈ Ioo 0 δ, θ r₁ < 1 / 3
  · obtain ⟨r₁, hr₁, hθ₁⟩ := hex
    have hall : ∀ r ∈ Ioo 0 δ, θ r < 1 / 3 := fun r hr ↦
      (hgap r hr).resolve_right fun hgt ↦ by
        obtain ⟨z, hz, hθz⟩ := isPreconnected_Ioo.intermediate_value hr₁ hr
          (hcont.mono Ioo_subset_Ioi_self)
          (show (1 / 2 : ℝ) ∈ Icc (θ r₁) (θ r) from ⟨by linarith, by linarith⟩)
        rcases hgap z hz with h1 | h2 <;> linarith
    refine Or.inl (hmin.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact min_eq_left (by linarith [hall r hr])
  · push Not at hex
    have hall : ∀ r ∈ Ioo 0 δ, 2 / 3 < θ r := fun r hr ↦
      (hgap r hr).resolve_left (not_lt.mpr (hex r hr))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hmin
    rw [sub_zero] at h1
    refine Or.inr (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [min_eq_right (by linarith [hall r hr])]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma continuousOn_volumeReal_inter_ball (s : Set E) (x : E) :
    ContinuousOn (fun r : ℝ ↦ (volume : Measure E).real (s ∩ ball x r)) (Ioi 0) := by
  classical
  intro r₀ (hr₀ : 0 < r₀)
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((Measure.hasDerivAt_measureReal_ball (volume : Measure E) x hr₀).continuousAt) (ε / 2)
    (half_pos hε)
  refine ⟨min δ (r₀ / 2), lt_min hδ_pos (half_pos hr₀), fun r hr ↦ ?_⟩
  have hd_ball : |(volume : Measure E).real (ball x r) - (volume : Measure E).real (ball x r₀)| <
      ε / 2 := by simpa [Real.dist_eq] using hδ (hr.trans_le (min_le_left _ _))
  have hmono_diff {a b : ℝ} (hab : a ≤ b) :
      0 ≤ (volume : Measure E).real (s ∩ ball x b) - (volume : Measure E).real (s ∩ ball x a) ∧
      (volume : Measure E).real (s ∩ ball x b) - (volume : Measure E).real (s ∩ ball x a) ≤
        (volume : Measure E).real (ball x b) - (volume : Measure E).real (ball x a) := by
    have hfin_a : volume (s ∩ ball x a) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hfin_b : volume (s ∩ ball x b) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have h1' : (volume : Measure E).real (s ∩ ball x a) ≤
        (volume : Measure E).real (s ∩ ball x b) :=
      ENNReal.toReal_mono hfin_b (measure_mono (inter_subset_inter_right s (ball_subset_ball hab)))
    have hsub : s ∩ ball x b ⊆ (s ∩ ball x a) ∪ (ball x b \ ball x a) := fun z ⟨hzs, hzb⟩ ↦
      if hza : z ∈ ball x a then Or.inl ⟨hzs, hza⟩ else Or.inr ⟨hzb, hza⟩
    have hle_enn : volume (s ∩ ball x b) ≤
        volume (s ∩ ball x a) + volume (ball x b \ ball x a) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hsdiff_fin : volume (ball x b \ ball x a) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
    have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_a, hsdiff_fin⟩) hle_enn
    rw [ENNReal.toReal_add hfin_a hsdiff_fin, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, measureReal_sdiff (ball_subset_ball hab) measurableSet_ball
        measure_ball_lt_top.ne] at hle_real
    exact ⟨by linarith, by linarith⟩
  rcases le_total r r₀ with hle | hge
  · have ⟨h0, h1'⟩ := hmono_diff hle
    have hb_mono : (volume : Measure E).real (ball x r) ≤ (volume : Measure E).real (ball x r₀) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hle))
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)] at hd_ball; linarith
  · have ⟨h0, h1'⟩ := hmono_diff hge
    have hb_mono : (volume : Measure E).real (ball x r₀) ≤ (volume : Measure E).real (ball x r) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hge))
    rw [Real.dist_eq, abs_of_nonneg h0]
    rw [abs_of_nonneg (by linarith)] at hd_ball; linarith

/-- **Containment of the reduced boundary in the localized essential boundary.** When
`2 ≤ Module.finrank ℝ E` and `μ` is an additive Haar measure,
`TauCeti.reducedBoundary μ Ω s ⊆ TauCeti.essentialBoundary μ s ∩ Ω`. -/
theorem reducedBoundary_subset_essentialBoundary_inter {μ : Measure E} [μ.IsAddHaarMeasure]
    (hn : 2 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    reducedBoundary μ Ω s ⊆ essentialBoundary μ s ∩ Ω :=
  subset_inter (reducedBoundary_subset_essentialBoundary hn) reducedBoundary_subset

private lemma ofReal_volumeReal_inter_ball_div_eq [Nontrivial E] (s : Set E) (x : E) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal ((volume : Measure E).real (s ∩ ball x r) /
      (volume : Measure E).real (ball x r)) =
      volume (s ∩ closedBall x r) / volume (closedBall x r) := by
  have hsp : volume (sphere x r) = 0 := Measure.addHaar_sphere volume x r
  have hscb : volume (s ∩ closedBall x r) = volume (s ∩ ball x r) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right s ball_subset_closedBall))
    have hsub : s ∩ closedBall x r ⊆ (s ∩ ball x r) ∪ sphere x r := fun z ⟨hzs, hz⟩ ↦ by
      rcases eq_or_lt_of_le (mem_closedBall.mp hz) with heq | hlt
      · exact Or.inr heq
      · exact Or.inl ⟨hzs, hlt⟩
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hsp, add_zero])
  have hbcb : volume (closedBall x r) = volume (ball x r) :=
    Measure.addHaar_closedBall_eq_addHaar_ball volume x r
  have hB_pos : 0 < (volume : Measure E).real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hf1 : volume (s ∩ ball x r) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  rw [hscb, hbcb, ENNReal.ofReal_div_of_pos hB_pos, ofReal_measureReal hf1,
    ofReal_measureReal measure_ball_lt_top.ne]

private lemma notMem_essentialBoundary_of_tendsto_perimeter_div_zero (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {x : E} (hxΩ : x ∈ Ω)
    (hP0 : Tendsto (fun r ↦ perimeter volume ⟨ball x r, isOpen_ball⟩ s /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) (𝓝 0)) :
    x ∉ essentialBoundary volume s := by
  intro hx_eb
  set n := finrank ℝ E
  set k := n - 1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  let ωn : ℝ := (volume : Measure E).real (ball 0 1)
  have hωn_pos : 0 < ωn :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let ωk : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hωk_pos : 0 < ωk.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let θ (r : ℝ) : ℝ :=
    (volume : Measure E).real (s ∩ ball x r) / (volume : Measure E).real (ball x r)
  have hθ_cont : ContinuousOn θ (Ioi 0) :=
    (continuousOn_volumeReal_inter_ball s x).div
      (fun r (hr : 0 < r) ↦ (Measure.hasDerivAt_measureReal_ball (volume : Measure E) x hr)
        |>.continuousAt.continuousWithinAt)
      fun r (hr : 0 < r) ↦
        (ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
  let C_iso : ℝ := 2 ^ (n + 1) / ωn ^ (n : ℝ)⁻¹
  have hC_nn : 0 ≤ C_iso := by positivity
  have hP_real : Tendsto (fun r : ℝ ↦
      (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP0
    simpa [Function.comp_def] using ht
  have hmin_rpow : Tendsto (fun r : ℝ ↦ min (θ r) (1 - θ r) ^ (1 - (n : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    set fac : ℝ := C_iso * ωk.toReal / ωn ^ (1 - (n : ℝ)⁻¹)
    have hfac_lim : Tendsto (fun r : ℝ ↦ fac *
        (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hP_real.const_mul fac
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfac_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hr₀] with r _
      have hθ0 : 0 ≤ θ r := div_nonneg measureReal_nonneg measureReal_nonneg
      have hθ1 : θ r ≤ 1 := div_le_one_of_le₀
        (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right))
        measureReal_nonneg
      exact Real.rpow_nonneg (le_min hθ0 (sub_nonneg.mpr hθ1)) _
    · filter_upwards [Ioo_mem_nhdsGT hr₀, hP0.eventually (Iio_mem_nhds one_pos)] with r hr hP_lt1
      have hr_pos : 0 < r := hr.1
      have hb_sub : ball x r ⊆ Ω := (ball_subset_ball hr.2.le).trans hr₀Ω
      have hs_ball : NullMeasurableSet s (volume.restrict (ball x r)) :=
        hs.nullMeasurableSet_restrict.mono (Measure.restrict_mono hb_sub le_rfl)
      have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := volume) hn hs_ball
        (Ω := ⟨ball x r, isOpen_ball⟩) subset_rfl
      have hvol_k : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
          ENNReal.ofReal (r ^ k) * ωk := by
        rw [Measure.addHaar_closedBall volume _ hr_pos.le, finrank_euclideanSpace_fin]
      have hP_fin : perimeter volume ⟨ball x r, isOpen_ball⟩ s ≠ ∞ := fun htop ↦ by
        rw [htop, ENNReal.top_div_of_lt_top measure_closedBall_lt_top] at hP_lt1
        exact not_top_lt hP_lt1
      have hB_pos : 0 < (volume : Measure E).real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
      have hB_eq : (volume : Measure E).real (ball x r) = r ^ n * ωn :=
        Measure.addHaar_real_ball_of_pos _ _ hr_pos
      have hsdiff_eq : (volume : Measure E).real (ball x r \ s) =
          (volume : Measure E).real (ball x r) - (volume : Measure E).real (s ∩ ball x r) := by
        have h1 := measure_add_measure_compl₀ (μ := volume.restrict (ball x r)) hs_ball
        rw [Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet,
          Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet,
          Measure.restrict_apply_univ, inter_comm sᶜ, ← Set.sdiff_eq] at h1
        have hf1 : volume (s ∩ ball x r) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
        have hf2 : volume (ball x r \ s) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
        have htr := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add hf1 hf2] at htr
        simp only [measureReal_def] at htr ⊢; linarith
      have h1_sub_θ : 1 - θ r =
          (volume : Measure E).real (ball x r \ s) / (volume : Measure E).real (ball x r) := by
        dsimp only [θ]; rw [hsdiff_eq, sub_div, div_self hB_pos.ne']
      have hiso_real := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_fin) hiso
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_rpow] at hiso_real
      have hmin_tr : (min (volume (s ∩ ball x r)) (volume (ball x r \ s))).toReal =
          min ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) := by
        have hf_int : volume (s ∩ ball x r) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
        have hf_sd : volume (ball x r \ s) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
        rcases min_choice (volume (s ∩ ball x r)) (volume (ball x r \ s)) with hm | hm
        · have hle := min_le_right (volume (s ∩ ball x r)) (volume (ball x r \ s))
          rw [hm] at hle ⊢; exact (min_eq_left (ENNReal.toReal_mono hf_sd hle)).symm
        · have hle := min_le_left (volume (s ∩ ball x r)) (volume (ball x r \ s))
          rw [hm] at hle ⊢; exact (min_eq_right (ENNReal.toReal_mono hf_int hle)).symm
      rw [hmin_tr] at hiso_real
      have hBrpow : (volume : Measure E).real (ball x r) ^ (1 - (n : ℝ)⁻¹) =
          r ^ k * ωn ^ (1 - (n : ℝ)⁻¹) := by
        rw [hB_eq, Real.mul_rpow (pow_nonneg hr_pos.le n) hωn_pos.le,
          ← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le]
        have hexp_eq : (n : ℝ) * (1 - (n : ℝ)⁻¹) = (k : ℝ) := by
          have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
        rw [hexp_eq, Real.rpow_natCast]
      have hdiv_min : min (θ r) (1 - θ r) =
          min ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) /
          (volume : Measure E).real (ball x r) := by
        rw [h1_sub_θ]; dsimp only [θ]
        rcases le_total ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) with hle | hge
        · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hB_pos.le)]
        · rw [min_eq_right hge, min_eq_right (div_le_div_of_nonneg_right hge hB_pos.le)]
      have hPratio_tr : (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal =
          (perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal / (r ^ k * ωk.toReal) := by
        rw [ENNReal.toReal_div, hvol_k, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr_pos.le k)]
      rw [hdiv_min, Real.div_rpow (le_min measureReal_nonneg measureReal_nonneg) hB_pos.le,
        hBrpow, hPratio_tr]
      calc min ((volume : Measure E).real (s ∩ ball x r))
              ((volume : Measure E).real (ball x r \ s)) ^ (1 - (n : ℝ)⁻¹) /
            (r ^ k * ωn ^ (1 - (n : ℝ)⁻¹))
          ≤ (C_iso * (perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal) /
              (r ^ k * ωn ^ (1 - (n : ℝ)⁻¹)) := by gcongr
        _ = fac * ((perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal /
              (r ^ k * ωk.toReal)) := by
            dsimp only [fac]
            field_simp [hωk_pos.ne', (pow_pos hr_pos k).ne',
              (Real.rpow_pos_of_pos hωn_pos (1 - (n : ℝ)⁻¹)).ne']
  have hmin0 : Tendsto (fun r : ℝ ↦ min (θ r) (1 - θ r)) (𝓝[>] 0) (𝓝 0) := by
    have hpow_inv := ((Real.continuous_rpow_const (inv_nonneg.mpr hexp_pos.le)).tendsto 0).comp
      hmin_rpow
    rw [Real.zero_rpow (inv_pos.mpr hexp_pos).ne'] at hpow_inv
    refine hpow_inv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r _
    have hθ0 : 0 ≤ θ r := div_nonneg measureReal_nonneg measureReal_nonneg
    have hθ1 : θ r ≤ 1 := div_le_one_of_le₀
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right))
      measureReal_nonneg
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (le_min hθ0 (sub_nonneg.mpr hθ1)), mul_inv_cancel₀ hexp_pos.ne',
      Real.rpow_one]
  have hθ_eq_cb {r : ℝ} (hr : 0 < r) := ofReal_volumeReal_inter_ball_div_eq s x hr
  rcases tendsto_zero_or_one_of_tendsto_min hr₀ hθ_cont hmin0 with h0 | h1
  · refine (mem_essentialBoundary.mp hx_eb).2 ?_
    rw [mem_essentialExterior, hasDensityAt_iff]
    have he := ENNReal.tendsto_ofReal h0; rw [ENNReal.ofReal_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr; exact hθ_eq_cb hr
  · refine (mem_essentialBoundary.mp hx_eb).1 ?_
    rw [mem_essentialInterior, hasDensityAt_iff]
    have he := ENNReal.tendsto_ofReal h1; rw [ENNReal.ofReal_one] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr; exact hθ_eq_cb hr

end FedererEssentialBoundary

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section FedererEssentialBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HasLocallyFinitePerimeterOn

/-- **Federer's essential-boundary theorem (null difference).** When `2 ≤ Module.finrank ℝ E` and
`s` has locally finite perimeter in `Ω` with respect to Lebesgue measure, the set
`(TauCeti.essentialBoundary volume s ∩ Ω) \ TauCeti.reducedBoundary volume Ω s` has vanishing
`(Module.finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    μHE[finrank ℝ E - 1]
      ((essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s) = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  set k := finrank ℝ E - 1
  set lam := variationMeasure volume Ω (s.indicator 1)
  set μ := Measure.map ((↑) : Ω → E) lam
  set R := reducedBoundary volume Ω s
  let Z_m (m : ℕ) : Set E :=
    {x ∈ (Ω : Set E) \ R | ∃ᶠ r in 𝓝[>] 0,
      ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r)}
  have hZm_null (m : ℕ) : μHE[k] (Z_m m) = 0 := by
    let KΩ := CompactExhaustion.choice Ω
    let U_j (j : ℕ) : Set E := ((↑) : Ω → E) '' interior (KΩ (j + 1))
    have hZ_sub : Z_m m ⊆ ⋃ j : ℕ, Z_m m ∩ U_j j := fun x hx ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ (⟨x, hx.1.1⟩ : Ω))
      exact mem_iUnion.mpr ⟨j, hx, ⟨x, hx.1.1⟩, KΩ.subset_interior_succ j hj, rfl⟩
    refine measure_mono_null hZ_sub (measure_iUnion_null_iff.mpr fun j ↦ ?_)
    have hUj_open : IsOpen (U_j j) := Ω.isOpen.isOpenMap_subtypeVal _ isOpen_interior
    set ν := μ.restrict (U_j j)
    have hν_fin : ν Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ,
        Measure.map_apply measurable_subtypeVal hUj_open.measurableSet,
        preimage_image_eq _ Subtype.val_injective]
      exact (measure_mono interior_subset).trans_lt (KΩ.isCompact (j + 1)).measure_lt_top
    have : IsFiniteMeasure ν := ⟨hν_fin⟩
    have hle := Measure.mul_euclideanHausdorffMeasure_le_measure ν k
      (c := ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞)) (A := Z_m m ∩ U_j j) fun x ⟨hxZ, hxU⟩ ↦ by
        have hev_sub : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ U_j j :=
          eventually_nhdsWithin_of_eventually_nhds
            (eventually_closedBall_subset (hUj_open.mem_nhds hxU))
        refine (hxZ.2.and_eventually hev_sub).mono fun r ⟨hr_ge, hrU⟩ ↦ ?_
        rwa [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_eq_left.mpr hrU]
    have hνZ0 : ν (Z_m m ∩ U_j j) = 0 := by
      refine measure_mono_null (t := Rᶜ) (fun _ hx ↦ hx.1.1.2) ?_
      rw [Measure.restrict_apply measurableSet_reducedBoundary_measurability.compl]
      refine measure_mono_null inter_subset_left ?_
      rw [Measure.map_apply measurable_subtypeVal
        measurableSet_reducedBoundary_measurability.compl]
      exact ae_iff.mp ae_mem_reducedBoundary
    rw [hνZ0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  let Z : Set E := ⋃ m : ℕ, Z_m m
  have hZ_null : μHE[k] Z = 0 := measure_iUnion_null_iff.mpr hZm_null
  refine measure_mono_null (fun x ⟨⟨hx_eb, hxΩ⟩, hxR⟩ ↦ ?_) hZ_null
  by_contra hxZ
  have hμ_zero : Tendsto (fun r ↦ μ (closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ε.toReal⁻¹
    have hm_le : ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact le_top
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      rw [← ENNReal.ofReal_toReal hε_top]
      have h1 : (((m : ℝ) + 1)⁻¹) < ε.toReal := inv_lt_of_inv_lt₀ hε_pos (by linarith)
      have h2 : (((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞)) = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
        rw [← ENNReal.coe_inv (Nat.cast_add_one_ne_zero m), ← ENNReal.ofReal_coe_nnreal]
        simp
      exact h2 ▸ ENNReal.ofReal_le_ofReal h1.le
    have hnot_freq : ¬ ∃ᶠ r in 𝓝[>] 0,
        ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r) :=
      fun hf ↦ hxZ (mem_iUnion.mpr ⟨m, ⟨hxΩ, hxR⟩, hf⟩)
    rw [Filter.not_frequently] at hnot_freq
    filter_upwards [hnot_freq] with r hr_lt
    exact (ENNReal.div_le_of_le_mul (not_le.mp hr_lt).le).trans hm_le
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  have hP0 : Tendsto (fun r ↦ perimeter volume ⟨ball x r, isOpen_ball⟩ s /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_zero
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    gcongr
    have hb_sub : ball x r ⊆ Ω := (ball_subset_ball hr.2.le).trans hr₀Ω
    rw [perimeter_def, ← variationMeasure_preimage_coe hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top)
      (U := ⟨ball x r, isOpen_ball⟩) hb_sub, Opens.coe_mk,
      Measure.map_apply measurable_subtypeVal isClosed_closedBall.measurableSet]
    exact measure_mono (preimage_mono ball_subset_closedBall)
  exact notMem_essentialBoundary_of_tendsto_perimeter_div_zero hn hs hxΩ hP0 hx_eb

/-- **Almost-everywhere equality of the essential and reduced boundaries.** When
`2 ≤ Module.finrank ℝ E` and `s` has locally finite perimeter in `Ω`,
`TauCeti.essentialBoundary volume s ∩ Ω =ᵐ[μHE[Module.finrank ℝ E - 1]]
TauCeti.reducedBoundary volume Ω s`. -/
theorem essentialBoundary_inter_ae_eq_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    (essentialBoundary volume s ∩ Ω : Set E) =ᵐ[μHE[finrank ℝ E - 1]]
      reducedBoundary volume Ω s := by
  rw [Filter.eventuallyEqSet_iff]
  have hsub := reducedBoundary_subset_essentialBoundary_inter (μ := volume) hn Ω s
  have hnull := hs.euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary hn
  have hset : {x : E | ¬ (x ∉ (essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s)} =
      (essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s := by
    ext x; exact not_not
  filter_upwards [ae_iff.mpr (hset ▸ hnull)] with x hx
  exact ⟨fun hxE ↦ of_not_not fun hxR ↦ hx ⟨hxE, hxR⟩, fun hxR ↦ hsub hxR⟩

/-- **Countable `(n - 1)`-rectifiability of the localized essential boundary.** When
`2 ≤ Module.finrank ℝ E` and `s` has locally finite perimeter in `Ω`,
`TauCeti.essentialBoundary volume s ∩ Ω` is countably `(Module.finrank ℝ E - 1)`-rectifiable. -/
theorem countablyRectifiable_essentialBoundary_inter
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    CountablyRectifiable (finrank ℝ E - 1) (essentialBoundary volume s ∩ Ω) :=
  (countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)).congr
    (hs.essentialBoundary_inter_ae_eq_reducedBoundary hn).symm

/-- **Perimeter via the essential boundary.** When `2 ≤ Module.finrank ℝ E` and `s` has locally
finite perimeter in `Ω`, `P(s; Ω) = μHE[n - 1](∂ᵉs ∩ Ω)`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    perimeter volume Ω s = μHE[finrank ℝ E - 1] (essentialBoundary volume s ∩ Ω) := by
  rw [hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  exact measure_congr (hs.essentialBoundary_inter_ae_eq_reducedBoundary hn).symm

end HasLocallyFinitePerimeterOn

end FedererEssentialBoundary

section BallEssentialInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure-theoretic essential interior of an open Euclidean ball `ball c r` (`r > 0`) in
dimension `n ≥ 1` equals `ball c r`. -/
theorem essentialInterior_ball (h1 : 1 ≤ finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    essentialInterior volume (ball c r) = ball c r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    interior_subset_essentialInterior
      ((isOpen_ball (α := E) (x := c) (ε := r)).interior_eq.symm ▸ hx)
  have hcl : dist x c ≤ r := mem_closedBall.mp
    (closure_ball c hr.ne' ▸ essentialInterior_subset_closure hx)
  have hne : dist x c ≠ r := fun h ↦
    (mem_essentialBoundary.mp
      ((essentialBoundary_ball (μ := volume) (c := c) hr.ne').symm ▸ mem_sphere.mpr h)).1 hx
  exact mem_ball.mpr (lt_of_le_of_ne hcl hne)

end BallEssentialInterior

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 3. Exact Reduced Boundary of Closed Euclidean Balls -/

section BallReducedBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact reduced boundary of a closed Euclidean ball.** In any finite-dimensional real inner
product space `E` with `1 ≤ Module.finrank ℝ E`, for every `c : E` and `0 < R`,
`TauCeti.reducedBoundary volume ⊤ (Metric.closedBall c R) = Metric.sphere c R`. -/
theorem reducedBoundary_closedBall (h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) :
    reducedBoundary volume (⊤ : Opens E) (closedBall c R) = sphere c R := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  rw [reducedBoundary_congr_ae (ae_restrict_of_ae
    (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume c R hR.ne')),
    reducedBoundary_ball hR]

end BallReducedBoundary

/-! ### 4. Strict Countable Rectifiability and Canonical Approximate Tangent Bridges -/

section CanonicalApproxTangentBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strict countable `(n - 1)`-rectifiability of the reduced boundary.** For every additive Haar
measure `μ` on `E`, open set `Ω ⊆ E`, and subset `s ⊆ E`, `TauCeti.reducedBoundary μ Ω s` is
strictly countably `(Module.finrank ℝ E - 1)`-rectifiable
(`MeasureTheory.IsCountableLipschitzImage`). -/
theorem isCountableLipschitzImage_reducedBoundary {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (s : Set E) :
    MeasureTheory.IsCountableLipschitzImage (finrank ℝ E - 1) (reducedBoundary μ Ω s) :=
  MeasureTheory.isCountableLipschitzImage_iff.mpr (exists_lipschitzWith_cover_reducedBoundary Ω s)

/-- **Almost-everywhere uniqueness and canonical approximate tangent hyperplane of the reduced
boundary.** Whenever `1 ≤ Module.finrank ℝ E`, for `μHE[Module.finrank ℝ E - 1]`-almost every
`x ∈ TauCeti.reducedBoundary volume Ω s`, `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is the unique
approximate tangent `(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at `x`
and coincides with `MeasureTheory.approxTangentPlane (Module.finrank ℝ E - 1)
(TauCeti.reducedBoundary volume Ω s) x`. -/
theorem ae_approxTangentPlane_reducedBoundary (h1 : 1 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ reducedBoundary volume Ω s →
      (∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
          (reducedBoundary volume Ω s) x P →
          P = (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
        MeasureTheory.approxTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x =
          (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hrect : CountablyRectifiable (finrank ℝ E - 1) (reducedBoundary volume Ω s) :=
    countablyRectifiable_reducedBoundary
  filter_upwards [hrect.ae_unique_isApproximateTangentPlaneAt] with x huniq hx
  have htan := isApproximateTangentPlaneAt_reducedBoundary h1 hx
  have hP : ∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x P → P = (ℝ ∙ outerNormal volume Ω s x)ᗮ :=
    fun P hP ↦ huniq hx P _ hP htan
  exact ⟨hP, MeasureTheory.approxTangentPlane_eq_of_unique htan hP⟩

/-- **Pointwise uniqueness and canonical approximate tangent hyperplane of the reduced boundary in
dimensions `1` and `2`.** Whenever `1 ≤ Module.finrank ℝ E` and `Module.finrank ℝ E ≤ 2`, at *every*
point `x ∈ TauCeti.reducedBoundary volume Ω s`, `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is the
unique approximate tangent `(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s`
at `x` and coincides with `MeasureTheory.approxTangentPlane (Module.finrank ℝ E - 1)
(TauCeti.reducedBoundary volume Ω s) x`. -/
theorem approxTangentPlane_reducedBoundary_of_finrank_le_two (h1 : 1 ≤ finrank ℝ E)
    (h2 : finrank ℝ E ≤ 2) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) :
    (∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
        (reducedBoundary volume Ω s) x P →
        P = (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
      MeasureTheory.approxTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x =
        (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have htan := isApproximateTangentPlaneAt_reducedBoundary h1 hx
  have hP : ∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x P → P = (ℝ ∙ outerNormal volume Ω s x)ᗮ :=
    fun P hP ↦ hP.unique_of_le_one (by omega) htan
  exact ⟨hP, MeasureTheory.approxTangentPlane_eq_of_unique htan hP⟩

end CanonicalApproxTangentBridges

end TauCeti
