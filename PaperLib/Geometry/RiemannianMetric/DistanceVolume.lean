module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cone
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Geodesic Distance Determination, Comparison, and Volume Density Ratios

For `g : ContMDiffRiemannianMetric I n E (TangentSpace I)` on a `C¹` manifold `M`, this module
defines `g.edist` and `g.volume` without installing a global `RiemannianBundle` instance on `M`,
proves atomlessness under `[Nontrivial E]` (`volume_singleton_zeroDim_eq_one` showing sharpness),
recovers `g` along coordinate rays (`g₁.edist = g₂.edist ↔ g₁ = g₂`), establishes quadratic
comparison and uniform convergence on compact manifolds in `frameTopology`, and constructs the
positive `C^n` Radon–Nikodym volume ratio `g₁.volumeRatio g₂`.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.edist`, `Bundle.ContMDiffRiemannianMetric.volume`
* `TauCeti.nullSingletonClass_riemannianVolume`, `nullSingletonClass_volume`,
  `volume_singleton_zeroDim_eq_one`, `tendsto_edist_extChartAt_ray_div`, `edist_eq_iff`
* `mul_edist_le_of_forall_inner_le`, `edist_le_mul_of_forall_inner_le`,
  `eventually_inner_le_of_tendsto_frameTopology`, `eventually_edist_le_of_tendsto_frameTopology`,
  `isClopen_setOf_edist_lt_top`, `exists_toReal_edist_le_of_compactSpace`
* `volumeRatio`, `volumeRatio_eq_chartVolumeDensity_div`, `contMDiff_volumeRatio`,
  `volume_eq_withDensity_volumeRatio`, `integral_volume_eq_integral_volumeRatio_smul`,
  `tendstoUniformly_volumeRatio_of_tendsto_frameTopology`

## References

* Susovan Pal, *Identifiability and Consistent Recovery for the Unnormalized Graph Laplace
  Operators*, arXiv:2610.17032 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

/-! ### 1. Bundled metric geodesic extended distance & Riemannian volume measure -/

section EDistAndVolume
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Intrinsic geodesic extended distance of a bundled metric. -/
def edist (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) : ℝ≥0∞ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist I x y

theorem edist_def (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    g.edist x y = (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist I x y) := by rw [edist]

private lemma riemannianEDist_map_le {A B : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [RiemannianBundle (fun z : A ↦ TangentSpace I z)] [TopologicalSpace B] [ChartedSpace H B]
    [RiemannianBundle (fun z : B ↦ TangentSpace I z)]
    (f : A → B) (hf : ContMDiff I I 1 f)
    (hiso : ∀ z (v : TangentSpace I z), ‖mfderiv I I f z v‖ = ‖v‖) (a b : A) :
    Manifold.riemannianEDist I (f a) (f b) ≤ Manifold.riemannianEDist I a b := by
  have huniq : UniqueMDiffOn 𝓘(ℝ) (Icc (0 : ℝ) 1) := fun t ht ↦
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  refine (Manifold.riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ)
    (by simp [h0]) (by simp [h1]) zero_le_one).trans_eq ?_
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hv := DFunLike.congr_fun (mfderiv_comp_mfderivWithin t
    ((hf (γ t)).mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiableOn one_ne_zero t ht) (huniq t ht)) 1
  simp [eNorm, nnNorm, hv, hiso]

/-- `g.edist x y` coincides with `Manifold.riemannianEDist` on `TauCeti.WithMetric g`. -/
theorem edist_eq_riemannianEDist_withMetric [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    g.edist x y =
      Manifold.riemannianEDist I (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  rw [edist]; refine le_antisymm ?_ ?_
  · simpa using riemannianEDist_map_le (WithMetric.ofWithMetric : WithMetric g → M)
      (WithMetric.contMDiff_ofWithMetric (k := 1)) (fun z v ↦ by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def]; rfl)
      (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)
  · exact riemannianEDist_map_le (WithMetric.toWithMetric g : M → WithMetric g)
      (WithMetric.contMDiff_toWithMetric (k := 1)) (fun z v ↦ by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
          WithMetric.ofWithMetric_toWithMetric,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl) x y

@[simp, grind =]
theorem edist_self (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.edist x x = 0 := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_self

/-- Symmetry of the Riemannian extended distance `g.edist`. -/
theorem edist_comm (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x y : M) : g.edist x y = g.edist y x := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact Manifold.riemannianEDist_comm

/-- Triangle inequality for the Riemannian extended distance `g.edist`. -/
theorem edist_triangle (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x y z : M) : g.edist x z ≤ g.edist x y + g.edist y z := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun w : M ↦ TangentSpace I w) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact Manifold.riemannianEDist_triangle

/-- `g.edist x y < ⊤` iff `y` lies in `connectedComponent x`. -/
theorem edist_lt_top_iff_mem_connectedComponent
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {x y : M} :
    g.edist x y < ⊤ ↔ y ∈ connectedComponent x := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun w : M ↦ TangentSpace I w) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact TauCeti.Manifold.riemannianEDist_lt_top_iff_mem_connectedComponent I

/-- On a regular `T₀` manifold, `g.edist x y = 0 ↔ x = y`. -/
@[simp, grind =]
theorem edist_eq_zero_iff [RegularSpace M] [T0Space M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {x y : M} :
    g.edist x y = 0 ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ g.edist_self x⟩
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun w : M ↦ TangentSpace I w) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  by_contra hne; obtain ⟨c, hc, hsub⟩ :=
    setOfPred_riemannianEDist_lt_subset_nhds' I (isClosed_singleton.isOpen_compl.mem_nhds hne)
  exact hsub (show g.edist x y < c from hxy ▸ hc) rfl

section Volume
variable [FiniteDimensional ℝ E] [MeasurableSpace M] [LindelofSpace M]

/-- Intrinsic Riemannian Borel volume measure of a bundled metric. -/
def volume
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) : Measure M :=
  (TauCeti.riemannianVolume I (WithMetric g)).map WithMetric.ofWithMetric

theorem volume_def
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    g.volume = (TauCeti.riemannianVolume I (WithMetric g)).map WithMetric.ofWithMetric := by
  rw [volume]

variable [BorelSpace M]

omit [FiniteDimensional ℝ E] [LindelofSpace M] in
private lemma measurableEmbedding_ofWithMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    MeasurableEmbedding (WithMetric.ofWithMetric : WithMetric g → M) := by
  simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph g).measurableEmbedding

/-- Agreement of `g.volume` with installed `riemannianVolume`. -/
theorem volume_eq_riemannianVolume
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    g.volume = (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
      TauCeti.riemannianVolume I M) := by
  rw [volume]; exact (WithMetric.measurePreserving_ofWithMetric g).map_eq

/-- Local finiteness of the Riemannian Borel volume measure `g.volume`. -/
instance isLocallyFiniteMeasure_volume
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    IsLocallyFiniteMeasure g.volume := ⟨fun x ↦ by
  obtain ⟨s, hs, hfin⟩ := (TauCeti.riemannianVolume I (WithMetric g)).finiteAt_nhds
    (WithMetric.toWithMetric g x)
  refine ⟨WithMetric.toWithMetric g ⁻¹' s,
    WithMetric.continuous_toWithMetric.continuousAt.preimage_mem_nhds hs, ?_⟩
  rwa [volume_def, (measurableEmbedding_ofWithMetric g).map_apply,
    show WithMetric.ofWithMetric ⁻¹' (WithMetric.toWithMetric g ⁻¹' s) = s by ext; simp]⟩

/-- Finiteness of the Riemannian Borel volume measure `g.volume` on a compact manifold. -/
instance isFiniteMeasure_volume [CompactSpace M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    IsFiniteMeasure g.volume := inferInstance

/-- Strict positivity on nonempty open sets for the Riemannian Borel volume measure `g.volume`. -/
instance isOpenPosMeasure_volume
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    Measure.IsOpenPosMeasure g.volume := by
  rw [volume_def]; exact WithMetric.continuous_ofWithMetric.isOpenPosMeasure_map
    (by simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph g).surjective)

/-- Transport of Lebesgue integration against `g.volume` to `WithMetric g`. -/
theorem lintegral_volume (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (φ : M → ℝ≥0∞) :
    ∫⁻ x, φ x ∂g.volume = ∫⁻ x, φ x.ofWithMetric ∂TauCeti.riemannianVolume I (WithMetric g) := by
  rw [volume, (measurableEmbedding_ofWithMetric g).lintegral_map]

/-- Transport of Bochner integration against `g.volume` to `WithMetric g`. -/
theorem integral_volume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (φ : M → F) :
    ∫ x, φ x ∂g.volume = ∫ x, φ x.ofWithMetric ∂TauCeti.riemannianVolume I (WithMetric g) := by
  rw [volume, (measurableEmbedding_ofWithMetric g).integral_map]

/-- Atomlessness of `g.volume` in positive dimension. -/
instance nullSingletonClass_volume [Nontrivial E]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    NullSingletonClass g.volume where
  measure_singleton x := by
    rw [volume_def, (measurableEmbedding_ofWithMetric g).map_apply,
      show WithMetric.ofWithMetric ⁻¹' ({x} : Set M) = {WithMetric.toWithMetric g x} by
        ext z; simp [← WithMetric.ofWithMetric_inj]]
    exact measure_singleton (WithMetric.toWithMetric g x)

end Volume
end EDistAndVolume

/-- Sharpness witness in dimension `0`: on `EuclideanSpace ℝ (Fin 0)`, `{0}` has volume `1 ≠ 0`,
demonstrating that `[Nontrivial E]` is essential for atomlessness. -/
theorem volume_singleton_zeroDim_eq_one :
    (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 0))).volume
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) {0} = 1 := by
  let E0 := EuclideanSpace ℝ (Fin 0); let g0 := riemannianMetricVectorSpace E0
  let p0 : WithMetric (I := 𝓘(ℝ, E0)) g0 := WithMetric.toWithMetric g0 0
  have hpre : WithMetric.ofWithMetric (I := 𝓘(ℝ, E0)) (g := g0) ⁻¹' ({(0 : E0)} : Set E0) = univ :=
    eq_univ_of_forall fun z ↦ Subsingleton.elim z.ofWithMetric 0
  have himg : (extChartAt 𝓘(ℝ, E0) p0) '' (univ ∩ (extChartAt 𝓘(ℝ, E0) p0).source) = univ :=
    eq_univ_of_forall fun y ↦
      ⟨p0, ⟨trivial, mem_extChartAt_source (I := 𝓘(ℝ, E0)) p0⟩, Subsingleton.elim _ y⟩
  rw [volume_def (I := 𝓘(ℝ, E0)), (measurableEmbedding_ofWithMetric (I := 𝓘(ℝ, E0)) g0).map_apply,
    hpre, TauCeti.riemannianVolume_apply_of_subset (I := 𝓘(ℝ, E0)) (α := p0)
      (fun z _ ↦ by rw [WithMetric.mem_chartAt_source_iff (I := 𝓘(ℝ, E0))]; simp),
    TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ, E0)) p0 MeasurableSet.univ, himg]
  have hfin : Module.finrank ℝ E0 = 0 := by simp [E0]
  have _ : IsEmpty (Fin (Module.finrank ℝ E0)) :=
    ⟨fun i ↦ Nat.not_lt_zero i.val (i.isLt.trans_eq hfin)⟩
  have hdens : ∀ y : E0,
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E0)) p0 ((extChartAt 𝓘(ℝ, E0) p0).symm y) = 1 :=
    fun _ ↦ by rw [TauCeti.chartVolumeDensity_def, Matrix.det_isEmpty, Real.sqrt_one]
  simp_rw [hdens, ENNReal.ofReal_one, lintegral_const, Measure.restrict_univ, one_mul]
  let _ : MeasurableSpace E0 := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E0 := TauCeti.extChartAtBorelSpaceE
  rw [(Module.finBasis ℝ E0).addHaar_eq_dirac, Measure.dirac_apply_of_mem (mem_univ 0)]

/-! ### 2. Infinitesimal recovery & metric determination by geodesic extended distance -/

section MetricDetermination
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma inner_nonneg_self (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0; · subst hv; simp
  exact (g.pos x v hv).le

private lemma polarization_inner
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    2 * g.inner x v w = g.inner x (v + w) (v + w) - g.inner x v v - g.inner x w w := by
  have h1 : g.inner x (v + w) (v + w) =
      g.inner x v v + g.inner x w v + (g.inner x v w + g.inner x w w) := by
    simp only [map_add, add_apply]
  rw [h1, g.symm x w v]; ring

/-- Finiteness of `g.edist` along short coordinate rays. -/
theorem eventually_edist_extChartAt_ray_lt_top
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (v : TangentSpace I x₀) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, g.edist x₀ ((extChartAt I x₀).symm
      (extChartAt I x₀ x₀ + s • mvfderiv I (extChartAt I x₀) x₀ v)) < ⊤ := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let u : E := mvfderiv I (extChartAt I x₀) x₀ v
  have h2 : ContinuousAt (extChartAt I x₀).symm (extChartAt I x₀ x₀ + (0 : ℝ) • u) := by
    simpa using continuousAt_extChartAt_symm (I := I) x₀
  have hray_cont : ContinuousAt
      (fun s : ℝ ↦ (extChartAt I x₀).symm (extChartAt I x₀ x₀ + s • u)) 0 :=
    ContinuousAt.comp (g := (extChartAt I x₀).symm) h2
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have hev : {y : M | Manifold.riemannianEDist I x₀ y < 1} ∈ 𝓝 x₀ :=
    eventually_riemannianEDist_lt I x₀ zero_lt_one
  have hev' : {y : M | Manifold.riemannianEDist I x₀ y < 1} ∈
      𝓝 ((extChartAt I x₀).symm (extChartAt I x₀ x₀ + (0 : ℝ) • u)) := by simpa using hev
  filter_upwards [nhdsWithin_le_nhds (hray_cont.eventually hev')] with s hs
  exact hs.trans_le le_top

private lemma edist_extChartAt_ray_ge
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x₀ : M) (v : TangentSpace I x₀) (hv_pos : 0 < ‖v‖)
    {δ s : ℝ} (h1mδ_pos : 0 < 1 - δ) (hs_pos : 0 < s)
    {V : Set M} (hV_src : V ⊆ (extChartAt I x₀).source)
    (hV_op : ∀ z ∈ V,
      ‖((trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀).comp
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ z)‖ < (1 - δ)⁻¹)
    {c : ℝ≥0∞} (hc_sub : {y : M | Manifold.riemannianEDist I x₀ y < c} ⊆ V)
    (hmem_tgt : extChartAt I x₀ x₀ + s • mvfderiv I (extChartAt I x₀) x₀ v ∈
      (extChartAt I x₀).target)
    (hed_lt_c : Manifold.riemannianEDist I x₀ ((extChartAt I x₀).symm
      (extChartAt I x₀ x₀ + s • mvfderiv I (extChartAt I x₀) x₀ v)) < c) :
    ENNReal.ofReal (s * (1 - δ) * ‖v‖) ≤
      Manifold.riemannianEDist I x₀ ((extChartAt I x₀).symm
        (extChartAt I x₀ x₀ + s • mvfderiv I (extChartAt I x₀) x₀ v)) := by
  set u : E := mvfderiv I (extChartAt I x₀) x₀ v
  let T := trivializationAt E (TangentSpace I) x₀
  have hx₀_base : x₀ ∈ T.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hu_eq : u = T.continuousLinearMapAt ℝ x₀ v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x₀)]
    exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (extChartAt I x₀) x₀ v).trans
      (NormedSpace.fromTangentSpace_apply _ _)
  have hsymm_u : T.symmL ℝ x₀ u = v := by
    rw [hu_eq, Trivialization.symmL_apply _ hx₀_base, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply]; simp [hx₀_base]
  have h1mδ : 0 ≤ 1 - δ := h1mδ_pos.le
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, hγ0, hγ1, hγ_smooth, hγ_len⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (lt_min hr hed_lt_c)
  refine lt_of_le_of_lt ?_ (hγ_len.trans_le (min_le_left r c))
  have hγ_in_V : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦ hc_sub <|
    (Manifold.riemannianEDist_le_pathELength (hγ_smooth.mono (Icc_subset_Icc le_rfl ht.2))
      hγ0 rfl ht.1).trans_lt
      ((Manifold.pathELength_mono le_rfl ht.2).trans_lt (hγ_len.trans_le (min_le_right r c)))
  let ℓ : E →L[ℝ] ℝ := (‖v‖⁻¹ : ℝ) • ((innerSL ℝ v).comp (T.symmL ℝ x₀))
  have hℓ_u : ℓ u = ‖v‖ := by
    simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hsymm_u,
      real_inner_self_eq_norm_sq, smul_eq_mul]; field_simp [hv_pos.ne']
  have hℓ_le : ∀ w : E, ‖ℓ w‖ ≤ ‖T.symmL ℝ x₀ w‖ := fun w ↦ by
    simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, norm_mul,
      Real.norm_eq_abs, abs_inv, abs_norm, innerSL_apply_apply]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v _)
      (inv_nonneg.mpr hv_pos.le)).trans_eq (inv_mul_cancel_left₀ hv_pos.ne' _)
  let φ : ℝ → ℝ := ℓ ∘ (extChartAt I x₀ ∘ γ)
  have hφ_smooth : ContDiffOn ℝ 1 φ (Icc 0 1) :=
    ℓ.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp <|
      contMDiffOn_extChartAt.comp hγ_smooth fun t ht ↦ by
        change γ t ∈ (chartAt H x₀).source
        rw [← extChartAt_source (I := I)]; exact hV_src (hγ_in_V t ht))
  have hftc := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hφ_smooth zero_le_one
  have hsub_eq : ‖φ 1 - φ 0‖ₑ = ENNReal.ofReal (s * ‖v‖) := by
    simp only [φ, Function.comp_apply, hγ0, hγ1, (extChartAt I x₀).right_inv hmem_tgt,
      map_add, map_smul, smul_eq_mul, hℓ_u, add_sub_cancel_left, ← ofReal_norm,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs_pos.le (norm_nonneg v))]
  rw [hsub_eq] at hftc
  calc ENNReal.ofReal (s * (1 - δ) * ‖v‖)
      = ENNReal.ofReal (1 - δ) * ENNReal.ofReal (s * ‖v‖) := by
        rw [← ENNReal.ofReal_mul h1mδ]; ring_nf
    _ ≤ ENNReal.ofReal (1 - δ) * ∫⁻ t in Icc 0 1, ‖derivWithin φ (Icc 0 1) t‖ₑ := by gcongr
    _ = ∫⁻ t in Ioo 0 1, ENNReal.ofReal (1 - δ) * ‖derivWithin φ (Icc 0 1) t‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_Ioo_eq_restrict_Icc]
    _ ≤ ∫⁻ t in Ioo 0 1, ‖mfderiv 𝓘(ℝ) I γ t 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hV_t := hγ_in_V t (Ioo_subset_Icc_self ht)
        have hy_good := hV_op (γ t) hV_t
        have hnhds_Icc : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hγ_mdiff := ((hγ_smooth t (Ioo_subset_Icc_self ht)).contMDiffAt
          hnhds_Icc).mdifferentiableAt one_ne_zero
        have hy_src : γ t ∈ (chartAt H x₀).source := by
          simpa only [extChartAt_source] using hV_src hV_t
        have he_mdiff := mdifferentiableAt_extChartAt (I := I) hy_src
        let vt := mfderiv 𝓘(ℝ) I γ t 1
        have hderiv_eq : derivWithin φ (Icc 0 1) t =
            ℓ (T.continuousLinearMapAt ℝ (γ t) vt) := by
          rw [derivWithin_of_mem_nhds hnhds_Icc]
          have hvel := TauCeti.Manifold.hasDerivAt_comp_curve
            (ℓ.mdifferentiableAt.comp (γ t) he_mdiff)
            (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_mdiff)
          change deriv ((ℓ ∘ extChartAt I x₀) ∘ γ) t = _
          rw [hvel.deriv, ℓ.mvfderiv_comp_apply he_mdiff, TauCeti.Manifold.curveVelocity_apply,
            mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
            ← TangentBundle.continuousLinearMapAt_trivializationAt hy_src]; rfl
        rw [← ofReal_norm, ← ENNReal.ofReal_mul h1mδ, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_; rw [hderiv_eq]
        calc (1 - δ) * ‖ℓ (T.continuousLinearMapAt ℝ (γ t) vt)‖
            ≤ (1 - δ) * ‖((T.symmL ℝ x₀).comp (T.continuousLinearMapAt ℝ (γ t))) vt‖ :=
              mul_le_mul_of_nonneg_left (hℓ_le _) h1mδ
          _ ≤ (1 - δ) * (‖(T.symmL ℝ x₀).comp (T.continuousLinearMapAt ℝ (γ t))‖ * ‖vt‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ vt) h1mδ
          _ ≤ (1 - δ) * ((1 - δ)⁻¹ * ‖vt‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hy_good.le (norm_nonneg vt)) h1mδ
          _ = ‖vt‖ := mul_inv_cancel_left₀ h1mδ_pos.ne' ‖vt‖
    _ = Manifold.pathELength I γ 0 1 := Manifold.pathELength_eq_lintegral_mfderiv_Ioo.symm

section Boundaryless
variable [I.Boundaryless] [RegularSpace M]

/-- **Infinitesimal recovery of the metric along coordinate rays**. -/
theorem tendsto_edist_extChartAt_ray_div
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (v : TangentSpace I x₀) :
    Tendsto (fun s : ℝ ↦ (g.edist x₀ ((extChartAt I x₀).symm
        (extChartAt I x₀ x₀ + s • mvfderiv I (extChartAt I x₀) x₀ v))).toReal / s)
      (𝓝[>] 0) (𝓝 (Real.sqrt (g.inner x₀ v v))) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let u : E := mvfderiv I (extChartAt I x₀) x₀ v
  let ray (s : ℝ) : M := (extChartAt I x₀).symm (extChartAt I x₀ x₀ + s • u)
  let T := trivializationAt E (TangentSpace I) x₀
  have hu_eq : u = T.continuousLinearMapAt ℝ x₀ v := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x₀)]
    exact (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (extChartAt I x₀) x₀ v).trans
      (NormedSpace.fromTangentSpace_apply _ _)
  have hnorm_v : ‖v‖ = Real.sqrt (g.inner x₀ v v) := norm_eq_sqrt_real_inner v
  rw [← hnorm_v]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_cases hv0 : ‖v‖ = 0
  · have hu_zero : u = 0 := by rw [hu_eq, norm_eq_zero.mp hv0, map_zero]
    filter_upwards [self_mem_nhdsWithin] with s _
    have hpt : ray s = x₀ := by
      simp only [ray, hu_zero, smul_zero, add_zero]
      exact (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
    change dist ((g.edist x₀ (ray s)).toReal / s) ‖v‖ < ε
    rw [hpt, g.edist_self, ENNReal.toReal_zero, zero_div, hv0, dist_self]; exact hε
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    let δ : ℝ := min (1 / 2) (ε / (2 * ‖v‖))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have h1pδ_gt : (1 : ℝ) < 1 + δ := by linarith
    have h1mδ_lt : 1 - δ < 1 := by linarith
    have h1mδ_pos : 0 < 1 - δ := by linarith [(min_le_left _ _ : δ ≤ 1 / 2)]
    have h1mδ : 0 ≤ 1 - δ := h1mδ_pos.le
    have hδv : δ * ‖v‖ < ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)).trans_lt
        (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']; exact half_lt_self hε)
    have hnhds_M := Filter.inter_mem (chart_source_mem_nhds H x₀) <| Filter.inter_mem
      (eventually_norm_symmL_trivializationAt_comp_self_lt E (fun x : M ↦ TangentSpace I x)
        x₀ h1pδ_gt)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) x₀
        ((one_lt_inv₀ h1mδ_pos).mpr h1mδ_lt))
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp <|
      Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
        ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds <| by
          rwa [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)])
    let V : Set M :=
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball (extChartAt I x₀ x₀) r
    obtain ⟨c, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I
      (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
        ((continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
          (Metric.ball_mem_nhds (extChartAt I x₀ x₀) hr_pos)))
    have hlim_zero : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s * (1 + δ) * ‖v‖)) (𝓝 0) (𝓝 0) :=
      (ENNReal.continuous_ofReal.comp ((continuous_id.mul continuous_const).mul continuous_const) :
        Continuous fun s : ℝ ↦ ENNReal.ofReal (s * (1 + δ) * ‖v‖)).tendsto' 0 0 (by simp)
    have hlim_r : Tendsto (fun s : ℝ ↦ s * ‖u‖) (𝓝 0) (𝓝 0) :=
      (continuous_id.mul continuous_const : Continuous fun s : ℝ ↦ s * ‖u‖).tendsto'
        0 0 (zero_mul ‖u‖)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hlim_zero.eventually (gt_mem_nhds hc_pos)),
      nhdsWithin_le_nhds (hlim_r.eventually (gt_mem_nhds hr_pos))] with s hs_pos hs_c hs_r
    have hs_pos' : (0 : ℝ) < s := hs_pos
    let η (τ : ℝ) : E := extChartAt I x₀ x₀ + (τ * s) • u
    let γs : ℝ → M := (extChartAt I x₀).symm ∘ η
    have hη_ball : ∀ τ ∈ Icc (0 : ℝ) 1, η τ ∈ Metric.ball (extChartAt I x₀ x₀) r := fun τ hτ ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hτ.1 hs_pos'.le)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs_pos'.le hτ.2)
        (norm_nonneg u)).trans_lt hs_r
    have hγs_smooth : ContMDiffOn 𝓘(ℝ) I 1 γs (Icc 0 1) :=
      (contMDiffOn_extChartAt_symm x₀).comp (contMDiffOn_iff_contDiffOn.mpr
        (contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)).contDiffOn)
        fun τ hτ ↦ (hball (hη_ball τ hτ)).1
    have hed_up : g.edist x₀ (ray s) ≤ ENNReal.ofReal (s * (1 + δ) * ‖v‖) := by
      refine (Manifold.riemannianEDist_le_pathELength hγs_smooth (by simp [γs, η])
        (by simp [γs, η, ray]) zero_le_one).trans ?_
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (s * (1 + δ) * ‖v‖))
        measurableSet_Ioo fun τ hτ ↦ ?_).trans_eq ?_
      · have hzτ := hball (hη_ball τ (Ioo_subset_Icc_self hτ))
        have hη_deriv : HasDerivAt η (s • u) τ :=
          (((hasDerivAt_id τ).mul_const s |>.congr_deriv (one_mul s)).smul_const u).const_add _
        have he_diff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (η τ) := by
          have hw := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x₀) hzτ.1
          rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at hw
        let Lτ := mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm (η τ)
        have hv_τ : mfderiv 𝓘(ℝ) I γs τ 1 = s • Lτ u :=
          (TauCeti.Manifold.curveVelocity_apply (I := I) (γ := γs) (t := τ)).symm.trans
            ((he_diff.curveVelocity_comp_mfderiv hη_deriv).trans (Lτ.map_smul s u))
        have hsymmL_eq : Lτ u = ((T.symmL ℝ ((extChartAt I x₀).symm (η τ))).comp
            (T.continuousLinearMapAt ℝ x₀)) v := by
          have hsymm_triv := TangentBundle.symmL_trivializationAt (I := I) hzτ.2.1
          rw [(extChartAt I x₀).right_inv hzτ.1, I.range_eq_univ, mfderivWithin_univ] at hsymm_triv
          rw [ContinuousLinearMap.comp_apply, ← hu_eq]; exact DFunLike.congr_fun hsymm_triv.symm u
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        rw [hv_τ, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos', hsymmL_eq]
        exact ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) hs_pos'.le).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzτ.2.2.1.le (norm_nonneg v))
            hs_pos'.le)).trans_eq (by ring)
      · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.ofReal_one, mul_one]
    have hη1 : extChartAt I x₀ x₀ + s • u ∈ Metric.ball (extChartAt I x₀ x₀) r := by
      simpa only [η, one_mul] using hη_ball 1 ⟨zero_le_one, le_rfl⟩
    have hed_lo : ENNReal.ofReal (s * (1 - δ) * ‖v‖) ≤ g.edist x₀ (ray s) := by
      refine edist_extChartAt_ray_ge x₀ v hv_pos h1mδ_pos hs_pos'
        inter_subset_left (fun z hz ↦ ?_) hc_sub (hball hη1).1 (hed_up.trans_lt hs_c)
      have hgt := (hball hz.2).2.2.2; rwa [(extChartAt I x₀).left_inv hz.1] at hgt
    let d : ℝ := (g.edist x₀ (ray s)).toReal
    have htoReal_up : d ≤ s * (1 + δ) * ‖v‖ := by
      simpa [d, ENNReal.toReal_ofReal (by positivity : 0 ≤ s * (1 + δ) * ‖v‖)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_up
    have htoReal_lo : s * (1 - δ) * ‖v‖ ≤ d := by
      simpa [d, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hs_pos'.le h1mδ) (norm_nonneg v))]
        using ENNReal.toReal_mono (hed_up.trans_lt ENNReal.ofReal_lt_top).ne hed_lo
    have hdiv_up : d / s ≤ (1 + δ) * ‖v‖ := (div_le_iff₀ hs_pos').mpr (by linarith)
    have hdiv_lo : (1 - δ) * ‖v‖ ≤ d / s := (le_div_iff₀ hs_pos').mpr (by linarith)
    change dist (d / s) ‖v‖ < ε; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Metric determination by geodesic extended distance**. -/
@[simp, grind =]
theorem edist_eq_iff {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} :
    g₁.edist = g₂.edist ↔ g₁ = g₂ := by
  refine ⟨fun hed ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdiag (x₀ : M) (v : TangentSpace I x₀) : g₁.inner x₀ v v = g₂.inner x₀ v v := by
    have hlim₁ := g₁.tendsto_edist_extChartAt_ray_div x₀ v; rw [hed] at hlim₁
    have hsq := congrArg (· ^ 2)
      (tendsto_nhds_unique hlim₁ (g₂.tendsto_edist_extChartAt_ray_div x₀ v))
    simpa only [Real.sq_sqrt (inner_nonneg_self g₁ x₀ v),
      Real.sq_sqrt (inner_nonneg_self g₂ x₀ v)] using hsq
  refine ext fun x v w ↦ ?_
  have hp₁ := polarization_inner g₁ x v w; have hp₂ := polarization_inner g₂ x v w
  rw [hdiag x (v + w), hdiag x v, hdiag x w] at hp₁; linarith

end Boundaryless
end MetricDetermination

/-! ### 3. Quadratic comparison & uniform convergence on compact manifolds -/

section QuadraticComparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

@[instance_reducible]
private def metricENorm (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (z : M) : ENorm (TangentSpace I z) :=
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩; inferInstance

private lemma metricENorm_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (z : M) (v : TangentSpace I z) :
    @ENorm.eNorm _ (metricENorm g z) v = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  change ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v))
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]; rfl

private lemma edist_le_pathELength_metricENorm
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {x y : M} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    g.edist x y ≤ @Manifold.pathELength E _ _ H _ I M _ _ (metricENorm g) γ 0 1 := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one

private lemma le_edist_of_forall_le_pathELength_metricENorm
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) {x y : M} {r : ℝ≥0∞}
    (h : ∀ γ : ℝ → M, γ 0 = x → γ 1 = y → ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) →
      r ≤ @Manifold.pathELength E _ _ H _ I M _ _ (metricENorm g) γ 0 1) : r ≤ g.edist x y := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  exact TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength h

/-- **Lower quadratic comparison of geodesic extended distances**. -/
theorem mul_edist_le_of_forall_inner_le
    {g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x v, c ^ 2 * g.inner x v v ≤ g'.inner x v v) (x y : M) :
    ENNReal.ofReal c * g.edist x y ≤ g'.edist x y := by
  refine g'.le_edist_of_forall_le_pathELength_metricENorm fun γ h0 h1 hγ ↦
    (mul_le_mul_right (g.edist_le_pathELength_metricENorm hγ h0 h1) _).trans ?_
  rw [@Manifold.pathELength_eq_lintegral_mfderiv_Ioo E _ _ H _ I M _ _ (metricENorm g),
    @Manifold.pathELength_eq_lintegral_mfderiv_Ioo E _ _ H _ I M _ _ (metricENorm g'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
  let vt : TangentSpace I (γ t) := mfderiv 𝓘(ℝ) I γ t 1
  rw [metricENorm_apply g (γ t) vt, metricENorm_apply g' (γ t) vt, ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal
    ((Real.le_sqrt (mul_nonneg hc (Real.sqrt_nonneg _)) (inner_nonneg_self g' (γ t) vt)).mpr ?_)
  rw [mul_pow, Real.sq_sqrt (inner_nonneg_self g (γ t) vt)]; exact h (γ t) vt

/-- **Upper quadratic comparison of geodesic extended distances**. -/
theorem edist_le_mul_of_forall_inner_le
    {g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {c : ℝ}
    (hc : 0 < c) (h : ∀ x v, g'.inner x v v ≤ c ^ 2 * g.inner x v v) (x y : M) :
    g'.edist x y ≤ ENNReal.ofReal c * g.edist x y := by
  have hlo := mul_edist_le_of_forall_inner_le (inv_nonneg.mpr hc.le)
    (fun z v ↦ (mul_le_mul_of_nonneg_left (h z v) (sq_nonneg _)).trans_eq
      (by field_simp [hc.ne'])) x y
  calc g'.edist x y = (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) * g'.edist x y := by
        rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * g'.edist x y) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal c * g.edist x y := mul_le_mul_right hlo _

/-- Same-component upper quadratic comparison for `c ≥ 0`. -/
theorem edist_le_mul_of_forall_inner_le_of_mem_connectedComponent
    {g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x v, g'.inner x v v ≤ c ^ 2 * g.inner x v v) {x y : M}
    (hxy : y ∈ connectedComponent x) : g'.edist x y ≤ ENNReal.ofReal c * g.edist x y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt
      (g.edist_lt_top_iff_mem_connectedComponent.mpr hxy)
    refine le_antisymm ((g'.edist_le_pathELength_metricENorm hγ h0 h1).trans ?_) bot_le
    rw [@Manifold.pathELength_eq_lintegral_mfderiv_Ioo E _ _ H _ I M _ _ (metricENorm g')]
    have hzero : ∀ t, @ENorm.eNorm _ (metricENorm g' (γ t)) (mfderiv 𝓘(ℝ) I γ t 1) = 0 := fun t ↦ by
      rw [metricENorm_apply,
        le_antisymm ((h (γ t) _).trans (by simp)) (inner_nonneg_self g' (γ t) _)]; simp
    simp_rw [hzero, lintegral_zero]; exact le_rfl
  · exact edist_le_mul_of_forall_inner_le hc_pos h x y

/-- Clopenness of same-component pairs `{p | g.edist p.1 p.2 < ⊤}`. -/
theorem isClopen_setOf_edist_lt_top
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    IsClopen {p : M × M | g.edist p.1 p.2 < ⊤} := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hstep {a b c d : M} (ha : g.edist a b < ⊤) (hc : g.edist b c < ⊤) (hd : g.edist c d < ⊤) :
      g.edist a d < ⊤ := (g.edist_triangle a b d).trans_lt <| ENNReal.add_lt_top.mpr
    ⟨ha, (g.edist_triangle b c d).trans_lt (ENNReal.add_lt_top.mpr ⟨hc, hd⟩)⟩
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
  · rintro ⟨x₀, y₀⟩ htop
    filter_upwards [prod_mem_nhds (eventually_riemannianEDist_lt I x₀ zero_lt_one)
      (eventually_riemannianEDist_lt I y₀ zero_lt_one)] with ⟨x, y⟩ ⟨hx', hy'⟩ hfin
    exact htop (hstep (lt_of_lt_of_le hx' le_top) hfin
      (g.edist_comm y y₀ ▸ lt_of_lt_of_le hy' le_top))
  · rintro ⟨x₀, y₀⟩ hfin
    filter_upwards [prod_mem_nhds (eventually_riemannianEDist_lt I x₀ zero_lt_one)
      (eventually_riemannianEDist_lt I y₀ zero_lt_one)] with ⟨x, y⟩ ⟨hx', hy'⟩
    exact hstep (g.edist_comm x x₀ ▸ lt_of_lt_of_le hx' le_top) hfin (lt_of_lt_of_le hy' le_top)

/-- Continuity of `(g.edist p.1 p.2).toReal` on `{p | g.edist p.1 p.2 < ⊤}`. -/
theorem continuousOn_toReal_edist
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    ContinuousOn (fun p : M × M ↦ (g.edist p.1 p.2).toReal)
      {p : M × M | g.edist p.1 p.2 < ⊤} := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have htri3 {a b c d : M} (h1 : g.edist a b ≠ ⊤) (h2 : g.edist b c ≠ ⊤) (h3 : g.edist c d ≠ ⊤) :
      (g.edist a d).toReal ≤ (g.edist a b).toReal + ((g.edist b c).toReal + (g.edist c d).toReal) :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.add_ne_top.mpr ⟨h2, h3⟩⟩)
      ((g.edist_triangle a b d).trans (add_le_add_right (g.edist_triangle b c d) _))).trans_eq
      (by rw [ENNReal.toReal_add h1 (ENNReal.add_ne_top.mpr ⟨h2, h3⟩), ENNReal.toReal_add h2 h3])
  rintro ⟨x₀, y₀⟩ hfin
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_)
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  filter_upwards [prod_mem_nhds (eventually_riemannianEDist_lt I x₀ hε2)
    (eventually_riemannianEDist_lt I y₀ hε2),
    g.isClopen_setOf_edist_lt_top.2.mem_nhds hfin] with ⟨x, y⟩ ⟨hx', hy'⟩ hxy_fin
  have hx_eb : g.edist x₀ x < ENNReal.ofReal (ε / 2) := hx'
  have hy_eb : g.edist y₀ y < ENNReal.ofReal (ε / 2) := hy'
  have hx_lt := ENNReal.toReal_lt_of_lt_ofReal hx_eb
  have hy_lt := ENNReal.toReal_lt_of_lt_ofReal hy_eb
  have h1 := htri3 (g.edist_comm x x₀ ▸ (hx_eb.trans ENNReal.ofReal_lt_top).ne) hfin.ne
    (hy_eb.trans ENNReal.ofReal_lt_top).ne
  have h2 := htri3 (hx_eb.trans ENNReal.ofReal_lt_top).ne hxy_fin.ne
    (g.edist_comm y y₀ ▸ (hy_eb.trans ENNReal.ofReal_lt_top).ne)
  rw [g.edist_comm x x₀] at h1; rw [g.edist_comm y y₀] at h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Uniform boundedness of `(g.edist x y).toReal` across finite-distance pairs on compact
manifolds. -/
theorem exists_toReal_edist_le_of_compactSpace [CompactSpace M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, g.edist x y < ⊤ → (g.edist x y).toReal ≤ C := by
  obtain ⟨B, hB⟩ :=
    g.isClopen_setOf_edist_lt_top.1.isCompact.bddAbove_image g.continuousOn_toReal_edist
  exact ⟨max B 0, le_max_right B 0, fun x y hxy ↦ (hB ⟨(x, y), hxy, rfl⟩).trans (le_max_left B 0)⟩

section FrameTopology
variable {k : ℕ∞ω} [FiniteDimensional ℝ E] [CompactSpace M]
  [IsManifold I k M] [ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I] {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
    (π (symmetricBilinearMaps ℝ E ℝ) (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Uniform quadratic comparison under convergence in `frameTopology`**. -/
theorem eventually_inner_le_of_tendsto_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {P : Type*} {l : Filter P}
    {g_l : P → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    (htend : @Tendsto _ _ g_l l (@nhds _ (frameTopology I k e U hU) g)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l, ∀ (x : M) (v : TangentSpace I x),
      (1 - ε) * g.inner x v v ≤ (g_l p).inner x v v ∧
        (g_l p).inner x v v ≤ (1 + ε) * g.inner x v v := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := k) e U hU
  let _ := frameTopology I k e U hU
  let _ := ContMDiffSection.isTopologicalAddGroup_frameTopology (I := I) (n := k) e U hU
  let _ := ContMDiffSection.continuousSMul_frameTopology (𝕜 := ℝ) (I := I) (n := k) e U hU
  have hcone : IsOpen (TauCeti.Manifold.positiveDefiniteSymmetricSections I k E (TangentSpace I)) :=
    TauCeti.Manifold.isOpen_positiveDefiniteSymmetricSections_frameTopology e U hU hcover
  have hσ : Tendsto (fun p ↦ (g_l p).toSymmetricSection) l (𝓝 g.toSymmetricSection) :=
    (tendsto_frameTopology_iff e U hU).mp htend
  have heval_smul (a : ℝ) (σ : Cₛ^k⟮I; symmetricBilinearMaps ℝ E ℝ,
      fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ⟯) (x : M) (v : TangentSpace I x) :
      ((a • σ) x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v =
        a * (σ x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v := by simp
  have heval_sub (σ₁ σ₂ : Cₛ^k⟮I; symmetricBilinearMaps ℝ E ℝ,
      fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ⟯) (x : M) (v : TangentSpace I x) :
      ((σ₁ - σ₂) x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v =
        (σ₁ x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v -
          (σ₂ x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) v v := by simp
  have hmem_ε : ε • g.toSymmetricSection ∈
      TauCeti.Manifold.positiveDefiniteSymmetricSections I k E (TangentSpace I) := by
    rw [TauCeti.Manifold.mem_positiveDefiniteSymmetricSections]
    intro x v hv; rw [heval_smul, coe_toSymmetricSection_apply]; exact mul_pos hε (g.pos x v hv)
  have hlo : Tendsto (fun p ↦ (g_l p).toSymmetricSection - (1 - ε) • g.toSymmetricSection) l
      (𝓝 (ε • g.toSymmetricSection)) :=
    (by module : g.toSymmetricSection - (1 - ε) • g.toSymmetricSection =
      ε • g.toSymmetricSection) ▸ hσ.sub tendsto_const_nhds
  have hup : Tendsto (fun p ↦ (1 + ε) • g.toSymmetricSection - (g_l p).toSymmetricSection) l
      (𝓝 (ε • g.toSymmetricSection)) :=
    (by module : (1 + ε) • g.toSymmetricSection - g.toSymmetricSection =
      ε • g.toSymmetricSection) ▸ tendsto_const_nhds.sub hσ
  filter_upwards [hlo.eventually (hcone.mem_nhds hmem_ε),
    hup.eventually (hcone.mem_nhds hmem_ε)] with p hp_lo hp_up x v
  by_cases hv : v = 0; · subst hv; simp
  have h1 := (TauCeti.Manifold.mem_positiveDefiniteSymmetricSections _).mp hp_lo x v hv
  have h2 := (TauCeti.Manifold.mem_positiveDefiniteSymmetricSections _).mp hp_up x v hv
  rw [heval_sub, heval_smul, coe_toSymmetricSection_apply, coe_toSymmetricSection_apply,
    sub_pos] at h1 h2
  exact ⟨h1.le, h2.le⟩

/-- **Uniform geodesic distance comparison under convergence in `frameTopology`**. -/
theorem eventually_edist_le_of_tendsto_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {P : Type*} {l : Filter P}
    {g_l : P → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    (htend : @Tendsto _ _ g_l l (@nhds _ (frameTopology I k e U hU) g))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ p in l, ∀ x y : M,
      ENNReal.ofReal (Real.sqrt (1 - ε)) * g.edist x y ≤ (g_l p).edist x y ∧
        (g_l p).edist x y ≤ ENNReal.ofReal (Real.sqrt (1 + ε)) * g.edist x y := by
  have h1m : 0 ≤ 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  filter_upwards [eventually_inner_le_of_tendsto_frameTopology e U hU hcover htend hε0]
    with p hp x y
  refine ⟨mul_edist_le_of_forall_inner_le (Real.sqrt_nonneg _) (fun z v ↦ ?_) x y,
    edist_le_mul_of_forall_inner_le (Real.sqrt_pos.mpr h1p) (fun z v ↦ ?_) x y⟩
  · rw [Real.sq_sqrt h1m]; exact (hp z v).1
  · rw [Real.sq_sqrt h1p.le]; exact (hp z v).2

end FrameTopology
end QuadraticComparison

/-! ### 4. Volume density ratios, Radon–Nikodym theorem, and uniform convergence -/

section VolumeRatio
open scoped MatrixOrder
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private abbrev chartDens (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (α y : M) : ℝ :=
  TauCeti.chartVolumeDensity (I := I) (WithMetric.toWithMetric g α) (WithMetric.toWithMetric g y)

/-- Pointwise **volume density ratio** `g₁.volumeRatio g₂ : M → ℝ`. -/
def volumeRatio (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : ℝ := chartDens g₂ x x / chartDens g₁ x x

theorem volumeRatio_def (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : g₁.volumeRatio g₂ x =
      TauCeti.chartVolumeDensity (I := I)
        (WithMetric.toWithMetric g₂ x) (WithMetric.toWithMetric g₂ x) /
      TauCeti.chartVolumeDensity (I := I)
        (WithMetric.toWithMetric g₁ x) (WithMetric.toWithMetric g₁ x) := by rw [volumeRatio]

omit [FiniteDimensional ℝ E] in
private lemma toWithMetric_mem_baseSet
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {α y : M} (hy : y ∈ (chartAt H α).source) :
    WithMetric.toWithMetric g y ∈
      (trivializationAt E (TangentSpace I) (WithMetric.toWithMetric g α)).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]; exact (WithMetric.mem_chartAt_source_iff _ _).mpr hy

/-- **Chart invariance of the volume density ratio**. -/
theorem volumeRatio_eq_chartVolumeDensity_div
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source) :
    g₁.volumeRatio g₂ y =
      TauCeti.chartVolumeDensity (I := I)
        (WithMetric.toWithMetric g₂ α) (WithMetric.toWithMetric g₂ y) /
      TauCeti.chartVolumeDensity (I := I)
        (WithMetric.toWithMetric g₁ α) (WithMetric.toWithMetric g₁ y) := by
  have hy_self : y ∈ (chartAt H y).source := mem_chart_source H y
  have htrans (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
      tangentCoordChange I (WithMetric.toWithMetric g y) (WithMetric.toWithMetric g α)
        (WithMetric.toWithMetric g y) = tangentCoordChange I y α y := by
    simp only [tangentCoordChange_def, WithMetric.extChartAt_apply]; congr 1; funext z
    rw [Function.comp_apply, Function.comp_apply, WithMetric.extChartAt_symm_apply,
      WithMetric.extChartAt_apply, WithMetric.ofWithMetric_toWithMetric,
      WithMetric.ofWithMetric_toWithMetric]
  have hch₁ := TauCeti.chartVolumeDensity_changeChart (I := I) (WithMetric.toWithMetric g₁ y)
    (WithMetric.toWithMetric g₁ α) (toWithMetric_mem_baseSet g₁ hy_self)
    (toWithMetric_mem_baseSet g₁ hy)
  have hch₂ := TauCeti.chartVolumeDensity_changeChart (I := I) (WithMetric.toWithMetric g₂ y)
    (WithMetric.toWithMetric g₂ α) (toWithMetric_mem_baseSet g₂ hy_self)
    (toWithMetric_mem_baseSet g₂ hy)
  rw [htrans g₁] at hch₁; rw [htrans g₂] at hch₂
  have hρ₁_pos := TauCeti.chartVolumeDensity_pos (I := I) _ (toWithMetric_mem_baseSet g₁ hy_self)
  have hdet_ne : |(tangentCoordChange I y α y).det| ≠ 0 := fun h0 ↦ by
    rw [hch₁, h0, zero_mul] at hρ₁_pos; exact lt_irrefl 0 hρ₁_pos
  rw [volumeRatio_def, hch₂, hch₁, mul_div_mul_left _ _ hdet_ne]

/-- Strict positivity of the Riemannian volume ratio `g₁.volumeRatio g₂ x`. -/
theorem volumeRatio_pos (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : 0 < g₁.volumeRatio g₂ x :=
  div_pos (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g₂ (mem_chart_source H x)))
    (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g₁ (mem_chart_source H x)))

/-- Nonnegativity of the Riemannian volume ratio `g₁.volumeRatio g₂ x`. -/
theorem volumeRatio_nonneg (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : 0 ≤ g₁.volumeRatio g₂ x := (g₁.volumeRatio_pos g₂ x).le

@[simp, grind =]
theorem volumeRatio_self (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : g.volumeRatio g x = 1 :=
  div_self
    (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g (mem_chart_source H x))).ne'

/-- Cocycle multiplicativity of the Riemannian volume ratio. -/
theorem volumeRatio_trans
    (g₁ g₂ g₃ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g₁.volumeRatio g₃ x = g₁.volumeRatio g₂ x * g₂.volumeRatio g₃ x := by
  have hne :=
    (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g₂ (mem_chart_source H x))).ne'
  rw [volumeRatio_def, volumeRatio_def, volumeRatio_def]; field_simp [hne]

/-- Reciprocity of the Riemannian volume ratio. -/
theorem volumeRatio_symm (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) : g₂.volumeRatio g₁ x = (g₁.volumeRatio g₂ x)⁻¹ := by
  rw [volumeRatio_def, volumeRatio_def, inv_div]

private lemma inner_chartLocalFrame_withMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    Riemannian.Tensor.chartGramMatrix (I := I)
        (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g x) i j =
      g.inner x (Riemannian.Tensor.chartLocalFrame (I := I) x i x)
        (Riemannian.Tensor.chartLocalFrame (I := I) x j x) := by
  rw [Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame]

@[simp]
theorem volumeRatio_ofLE (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {m : ℕ∞ω} (hm : m ≤ n) (x : M) :
    (g₁.ofLE hm).volumeRatio (g₂.ofLE hm) x = g₁.volumeRatio g₂ x := by
  have hdens (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
      chartDens (g.ofLE hm) x x = chartDens g x x := by
    rw [chartDens, chartDens, TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def]
    congr 2; ext i j
    rw [inner_chartLocalFrame_withMetric, inner_chartLocalFrame_withMetric, ofLE_inner]
  rw [volumeRatio, volumeRatio, hdens g₁, hdens g₂]

/-- Smoothness (`C^n`) of `g₁.volumeRatio g₂` on a `C^(n + 1)` manifold. -/
theorem contMDiff_volumeRatio [IsManifold I (n + 1) M]
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I 𝓘(ℝ) n (g₁.volumeRatio g₂) := fun x₀ ↦ by
  have hρ (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
      ContMDiffOn I 𝓘(ℝ) n (chartDens g x₀) (chartAt H x₀).source :=
    (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := n)
      (M := WithMetric g) (WithMetric.toWithMetric g x₀)).comp
      (WithMetric.contMDiff_toWithMetric (g := g) (k := n)).contMDiffOn
      fun _ hy ↦ toWithMetric_mem_baseSet g hy
  have hdiv := (hρ g₂).div₀ (hρ g₁) fun _ hy ↦
    (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g₁ hy)).ne'
  exact ((hdiv.congr fun y hy ↦ g₁.volumeRatio_eq_chartVolumeDensity_div g₂ x₀ hy) x₀
    (mem_chart_source H x₀)).contMDiffAt ((chartAt H x₀).open_source.mem_nhds
      (mem_chart_source H x₀))

/-- Continuity of `g₁.volumeRatio g₂` on any `C¹` manifold. -/
theorem continuous_volumeRatio
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    Continuous (g₁.volumeRatio g₂) := by
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  exact ((g₁.ofLE (zero_le : 0 ≤ n)).contMDiff_volumeRatio
    (g₂.ofLE (zero_le : 0 ≤ n))).continuous.congr fun x ↦ volumeRatio_ofLE g₁ g₂ (zero_le : 0 ≤ n) x

/-- Loewner Gram determinant lower bound on `volumeRatio`. -/
theorem rpow_le_volumeRatio_of_forall_inner_le
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x v, a * g₁.inner x v v ≤ g₂.inner x v v) (x : M) :
    a ^ ((Module.finrank ℝ E : ℝ) / 2) ≤ g₁.volumeRatio g₂ x := by
  let x₁ := WithMetric.toWithMetric g₁ x; let x₂ := WithMetric.toWithMetric g₂ x
  let G₁ := Riemannian.Tensor.chartGramMatrix (I := I) x₁ x₁
  let G₂ := Riemannian.Tensor.chartGramMatrix (I := I) x₂ x₂
  have hG₁_psd := (Riemannian.Tensor.posDef_chartGramMatrix (I := I) x₁
    (toWithMetric_mem_baseSet g₁ (mem_chart_source H x))).posSemidef
  have hdiff_psd : (G₂ - a • G₁).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        star_trivial, smul_eq_mul, G₁, G₂, Riemannian.Tensor.chartGramMatrix_apply,
        real_inner_comm], fun w ↦ ?_⟩
    let v : TangentSpace I x := ∑ i, w i • Riemannian.Tensor.chartLocalFrame (I := I) x i x
    have hv (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
        star w ⬝ᵥ (Riemannian.Tensor.chartGramMatrix (I := I)
          (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g x)).mulVec w =
          g.inner x v v := by
      simp only [v, star_trivial, dotProduct, Matrix.mulVec, inner_chartLocalFrame_withMetric,
        map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hv g₁, hv g₂, sub_nonneg]; exact h x v
  have hdet_le := (hG₁_psd.smul ha).det_le_det (Matrix.le_iff.mpr hdiff_psd)
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
  have hrpow : Real.sqrt (a ^ Module.finrank ℝ E) = a ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a, ← Real.rpow_mul ha]; congr 1; ring
  rw [volumeRatio_def, le_div_iff₀ (TauCeti.chartVolumeDensity_pos _
      (toWithMetric_mem_baseSet g₁ (mem_chart_source H x))),
    TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def, ← hrpow,
    ← Real.sqrt_mul (pow_nonneg ha _)]
  exact Real.sqrt_le_sqrt hdet_le

/-- Loewner Gram determinant upper bound on `volumeRatio`. -/
theorem volumeRatio_le_rpow_of_forall_inner_le
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {b : ℝ}
    (hb : 0 < b) (h : ∀ x v, g₂.inner x v v ≤ b * g₁.inner x v v) (x : M) :
    g₁.volumeRatio g₂ x ≤ b ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hlo := rpow_le_volumeRatio_of_forall_inner_le (inv_nonneg.mpr hb.le)
    (fun z v ↦ (mul_le_mul_of_nonneg_left (h z v) (inv_nonneg.mpr hb.le)).trans_eq
      (inv_mul_cancel_left₀ hb.ne' _)) x
  rw [Real.inv_rpow hb.le, volumeRatio_symm] at hlo
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hb _) (g₁.volumeRatio_pos g₂ x)).mp hlo

section RadonNikodym
variable [LindelofSpace M]

private theorem riemannianVolume_withMetric_eq_map_withDensity
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    TauCeti.riemannianVolume I (WithMetric g₂) =
      ((TauCeti.riemannianVolume I (WithMetric g₁)).withDensity fun x ↦
          ENNReal.ofReal (g₁.volumeRatio g₂ x.ofWithMetric)).map
        fun x ↦ WithMetric.toWithMetric g₂ x.ofWithMetric := by
  set ι : WithMetric g₁ → WithMetric g₂ := fun x ↦ WithMetric.toWithMetric g₂ x.ofWithMetric
  have hι : Measurable ι :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  symm; refine TauCeti.eq_riemannianVolume_iff.2 fun β ↦ ?_
  obtain ⟨β⟩ := β; ext s hs
  have hS := hs.inter (chartAt H (WithMetric.toWithMetric g₂ β)).open_source.measurableSet
  have hsub : ι ⁻¹' (s ∩ (chartAt H (WithMetric.toWithMetric g₂ β)).source) ⊆
      (chartAt H (WithMetric.toWithMetric g₁ β)).source := fun x hx ↦
    (WithMetric.mem_chartAt_source_iff _ x).2 ((WithMetric.mem_chartAt_source_iff _ (ι x)).1 hx.2)
  rw [Measure.restrict_apply hs, Measure.map_apply hι hS, withDensity_apply _ (hι hS),
    TauCeti.setLIntegral_riemannianVolume_of_subset hsub (hι hS),
    TauCeti.chartRiemannianVolume_apply _ hs]
  have himage : extChartAt I (WithMetric.toWithMetric g₁ β) ''
      (ι ⁻¹' (s ∩ (chartAt H (WithMetric.toWithMetric g₂ β)).source)) =
      extChartAt I (WithMetric.toWithMetric g₂ β) ''
        (s ∩ (extChartAt I (WithMetric.toWithMetric g₂ β)).source) := by
    rw [extChartAt_source]; ext y; constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨ι x, hx, by rw [WithMetric.extChartAt_apply, WithMetric.extChartAt_apply]⟩
    · exact ⟨WithMetric.toWithMetric g₁ x.ofWithMetric, hx,
        by rw [WithMetric.extChartAt_apply, WithMetric.extChartAt_apply]⟩
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  rw [himage]; refine setLIntegral_congr_fun
    ((hs.inter (isOpen_extChartAt_source _).measurableSet).image_extChartAt _ inter_subset_right)
    fun y hy ↦ ?_
  rcases hy with ⟨z, hz, rfl⟩
  have hz_src : z.ofWithMetric ∈ (chartAt H β).source :=
    (WithMetric.mem_chartAt_source_iff _ z).1 (by simpa only [extChartAt_source] using hz.2)
  have hsymm_eq (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
      (extChartAt I (WithMetric.toWithMetric g β)).symm
        (extChartAt I (WithMetric.toWithMetric g₂ β) z) =
      WithMetric.toWithMetric g z.ofWithMetric := by
    rw [WithMetric.extChartAt_apply, WithMetric.extChartAt_symm_apply,
      WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric,
      (extChartAt I β).left_inv (by rwa [extChartAt_source])]
  rw [hsymm_eq g₁, hsymm_eq g₂, WithMetric.ofWithMetric_toWithMetric,
    g₁.volumeRatio_eq_chartVolumeDensity_div g₂ β hz_src,
    ← ENNReal.ofReal_mul (TauCeti.chartVolumeDensity_nonneg _ _),
    mul_div_cancel₀ _ (TauCeti.chartVolumeDensity_pos _ (toWithMetric_mem_baseSet g₁ hz_src)).ne']

variable [MeasurableSpace M] [BorelSpace M]

/-- **Radon–Nikodym identity for Riemannian volumes**. -/
theorem volume_eq_withDensity_volumeRatio
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    g₂.volume = g₁.volume.withDensity (fun x ↦ ENNReal.ofReal (g₁.volumeRatio g₂ x)) := by
  have hemb₁ := measurableEmbedding_ofWithMetric g₁
  have hemb₂ := measurableEmbedding_ofWithMetric g₂
  have hι_meas : Measurable (fun x : WithMetric g₁ ↦ WithMetric.toWithMetric g₂ x.ofWithMetric) :=
    (WithMetric.continuous_toWithMetric (g := g₂).comp
      WithMetric.continuous_ofWithMetric).measurable
  ext s hs; rw [volume_def, riemannianVolume_withMetric_eq_map_withDensity g₁ g₂,
    Measure.map_map hemb₂.measurable hι_meas,
    show (WithMetric.ofWithMetric ∘ fun x : WithMetric g₁ ↦
      WithMetric.toWithMetric g₂ x.ofWithMetric) = WithMetric.ofWithMetric from rfl,
    hemb₁.map_apply, withDensity_apply _ (hemb₁.measurable hs),
    ← lintegral_indicator (hemb₁.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, g₁.lintegral_volume]; rfl

/-- **Lebesgue integration against `g₂.volume` via `g₁.volumeRatio g₂`**. -/
theorem lintegral_volume_eq_lintegral_volumeRatio_mul
    (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (φ : M → ℝ≥0∞) :
    ∫⁻ x, φ x ∂g₂.volume = ∫⁻ x, ENNReal.ofReal (g₁.volumeRatio g₂ x) * φ x ∂g₁.volume := by
  rw [g₁.volume_eq_withDensity_volumeRatio g₂,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (g₁.continuous_volumeRatio g₂).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]; rfl

/-- **Bochner integration against `g₂.volume` via `g₁.volumeRatio g₂`**. -/
theorem integral_volume_eq_integral_volumeRatio_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (φ : M → F) : ∫ x, φ x ∂g₂.volume = ∫ x, g₁.volumeRatio g₂ x • φ x ∂g₁.volume := by
  rw [g₁.volume_eq_withDensity_volumeRatio g₂, integral_withDensity_eq_integral_toReal_smul
      (g₁.continuous_volumeRatio g₂).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (g₁.volumeRatio_nonneg g₂ x)])

end RadonNikodym

section UniformConvergence
variable {k : ℕ∞ω} [CompactSpace M]
  [IsManifold I k M] [ContMDiffVectorBundle k E (TangentSpace I : M → Type _) I] {ι : Type*}
  (e : ι → Trivialization (symmetricBilinearMaps ℝ E ℝ)
    (π (symmetricBilinearMaps ℝ E ℝ) (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ)))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Uniform convergence of the volume density ratio on compact manifolds**. -/
theorem tendstoUniformly_volumeRatio_of_tendsto_frameTopology
    (hcover : ∀ x, ∃ i, x ∈ U i) {P : Type*} {l : Filter P}
    {g_l : P → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
    (htend : @Tendsto _ _ g_l l (@nhds _ (frameTopology I k e U hU) g)) :
    TendstoUniformly (fun p x ↦ g.volumeRatio (g_l p) x) (fun _ ↦ 1) l := by
  let q : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have hcont_lo : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ q) 0 :=
    ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
      (Or.inl (by norm_num))
  have hcont_up : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ q) 0 :=
    ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
      (Or.inl (by norm_num))
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hlim_lo : ∀ᶠ δ : ℝ in 𝓝 0, 1 - ε < (1 - δ) ^ q :=
    hcont_lo.tendsto.eventually (Ioi_mem_nhds (by
      change 1 - ε < (1 - (0 : ℝ)) ^ q; rw [sub_zero, Real.one_rpow]; linarith))
  have hlim_up : ∀ᶠ δ : ℝ in 𝓝 0, (1 + δ) ^ q < 1 + ε :=
    hcont_up.tendsto.eventually (Iio_mem_nhds (by
      change (1 + (0 : ℝ)) ^ q < 1 + ε; rw [add_zero, Real.one_rpow]; linarith))
  obtain ⟨r₁, hr₁_pos, hb₁⟩ := Metric.eventually_nhds_iff_ball.mp (hlim_lo.and hlim_up)
  let δ : ℝ := min (1 / 2) (r₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr₁_pos)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨hδ_lo, hδ_up⟩ := hb₁ δ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
  filter_upwards [eventually_inner_le_of_tendsto_frameTopology e U hU hcover htend hδ_pos]
    with p hp x
  have hlo := rpow_le_volumeRatio_of_forall_inner_le (by linarith) (fun z v ↦ (hp z v).1) x
  have hup := volumeRatio_le_rpow_of_forall_inner_le (by linarith) (fun z v ↦ (hp z v).2) x
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end UniformConvergence
end VolumeRatio

end Bundle.ContMDiffRiemannianMetric
