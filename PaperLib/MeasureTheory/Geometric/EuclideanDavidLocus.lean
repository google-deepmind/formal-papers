module

public import PaperLib.MeasureTheory.Geometric.AlbertiDichotomy
public import PaperLib.MeasureTheory.Geometric.EuclideanDavidOpenness

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Curve-Locus Density Measures and Good-Cone Extraction for Alberti Representations

This module develops the curve-locus density measure and good-cone secant extraction infrastructure
for bounded `[1, M]`-bi-Lipschitz Alberti representations into `ℝ^n`:

1. **Curve-locus density measures (`curveDensityEst`, `curveLocusMeasure`)**: measurable empirical
   density of each fiber measure `𝒜.slice γ` with respect to `volume ⌊ γ.dom`, Radon–Nikodym
   identification `ae_curveDensityEst_eq_rnDeriv`, domination `curveLocusMeasure_le_measure`, and
   monotone exhaustion along secant-differentiability and parameter-Lebesgue-density loci.
2. **Good-cone secant extraction (`exists_good_alberti_cone_loci`)**: given `n` `2ζ`-separated
   cone-directed `BoundedBiLipAlbertiRep`s on sets `S i ⊇ A` with positive directional speed along
   a `C_lip`-Lipschitz map `f : K → ℝ^n`, extracts a positive-measure compact subset
   `K_good ⊆ K_base ⊆ A`, `2ζ`-separated secant vectors `w i`, and measurable high-density curve
   loci `S₁ i ⊆ S₀ i` supporting quantitative `1`-dimensional window chaining.
3. **`[Nontrivial]` witness (`curveDensityEst_witness_unitInterval`)** on `[0, 1] ⊆ ℝ`.

## Main declarations

- `MeasureTheory.curveDensityEst`, `MeasureTheory.measurable_curveDensityEst`
- `MeasureTheory.curveLocusMeasure`, `MeasureTheory.curveLocusMeasure_apply`,
  `MeasureTheory.curveLocusMeasure_le_measure`
- `MeasureTheory.exists_good_alberti_cone_loci`
- `MeasureTheory.curveDensityEst_witness_unitInterval`

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Curve-Locus Density Estimator and Measure -/

section CurveLocusMeasure

private lemma isClosed_boundedBiLipCurve_incidence_ball {K : Type*} [MetricSpace K]
    (M Lmax r : ℝ) :
    IsClosed {q : (BoundedBiLipCurve K M Lmax × ℝ) × K |
      ∃ s ∈ q.1.1.dom, s ∈ closedBall q.1.2 r ∧ q.1.1.extendFun s = q.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  choose s hs_dom hs_cb hs_eq using hu
  obtain ⟨s₀, -, φ, hφ, hsφ⟩ := isCompact_Icc.tendsto_subseq
    (fun k ↦ (u k).1.1.dom_subset (hs_dom k))
  have hpφ := hp.comp hφ.tendsto_atTop
  have hγ_tend := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hpφ
  have hs₀_dom : s₀ ∈ p.1.1.dom :=
    (isClosed_boundedBiLipCurve_incidence M Lmax).mem_of_tendsto
      (hγ_tend.prodMk_nhds hsφ) (Eventually.of_forall fun k ↦ hs_dom (φ k))
  have hs₀_cb : s₀ ∈ closedBall p.1.2 r := mem_closedBall.mpr (le_of_tendsto
    (hsφ.dist ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hpφ))
    (Eventually.of_forall fun k ↦ hs_cb (φ k)))
  have h1 : Tendsto (fun k ↦ (u (φ k)).1.1.extendFun (s (φ k))) atTop
      (𝓝 (p.1.1.extendFun s₀)) :=
    (continuousOn_extendFun_incidence M Lmax (p.1.1, s₀) hs₀_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hγ_tend.prodMk_nhds hsφ)
        (Eventually.of_forall fun k ↦ hs_dom (φ k)))
  rw [show (fun k ↦ (u (φ k)).1.1.extendFun (s (φ k))) = fun k ↦ (u (φ k)).2 from
    funext fun k ↦ hs_eq (φ k)] at h1
  exact ⟨s₀, hs₀_dom, hs₀_cb, tendsto_nhds_unique h1
    (continuous_snd.continuousAt.tendsto.comp hpφ)⟩

private lemma isFiniteMeasure_restrict_dom {K : Type*} [MetricSpace K] {M Lmax : ℝ}
    (γ : BoundedBiLipCurve K M Lmax) : IsFiniteMeasure (volume.restrict γ.dom) :=
  ⟨by rw [Measure.restrict_apply .univ, univ_inter]
      exact (measure_mono γ.dom_subset).trans_lt isCompact_Icc.measure_lt_top⟩

private lemma slice_image_compl_eq_zero {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) (γ : BoundedBiLipCurve K M Lmax) :
    𝒜.slice γ (γ.image)ᶜ = 0 :=
  𝒜.absolutelyContinuous_slice γ <| by
    rw [Measure.restrict_apply γ.isCompact_image.isClosed.measurableSet.compl,
      compl_inter_self, measure_empty]

private lemma slice_map_invParam_apply {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) (γ : BoundedBiLipCurve K M Lmax)
    {T : Set ℝ} (hT : MeasurableSet T) :
    ((𝒜.slice γ).map γ.invParam) T = 𝒜.slice γ (γ.extendFun '' (γ.dom ∩ T)) := by
  rw [Measure.map_apply (measurable_boundedBiLipCurve_invParam γ) hT]
  have heq : γ.invParam ⁻¹' T ∩ γ.image = γ.extendFun '' (γ.dom ∩ T) := by
    ext x; constructor
    · rintro ⟨ht, ⟨t, rfl⟩⟩
      exact ⟨t.val, ⟨t.property, by simpa [γ.invParam_apply t] using ht⟩, γ.extendFun_apply
          t.property⟩
    · rintro ⟨t, ⟨ht_dom, htT⟩, rfl⟩; rw [γ.extendFun_apply ht_dom]
      exact ⟨by simpa [γ.invParam_apply ⟨t, ht_dom⟩] using htT, ⟨⟨t, ht_dom⟩, rfl⟩⟩
  rw [← measure_inter_add_sdiff (γ.invParam ⁻¹' T) γ.isCompact_image.isClosed.measurableSet,
    measure_mono_null (s := γ.invParam ⁻¹' T \ γ.image) (fun _ hx ↦ hx.2)
      (slice_image_compl_eq_zero 𝒜 γ), add_zero, heq]

private lemma withDensity_rnDeriv_restrict {K : Type*} [MetricSpace K] {M Lmax : ℝ}
    (γ : BoundedBiLipCurve K M Lmax) (σ_γ : Measure ℝ) [IsFiniteMeasure σ_γ]
    (hγ_ac : σ_γ ≪ volume.restrict γ.dom) {s : Set ℝ} (hs : MeasurableSet s)
    (hs_dom : s ⊆ γ.dom) :
    σ_γ s = ∫⁻ t in s, σ_γ.rnDeriv (volume.restrict γ.dom) t ∂volume := by
  have := isFiniteMeasure_restrict_dom γ
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq σ_γ (volume.restrict γ.dom) hγ_ac]
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hs_dom]

/-- Measurability of `{p | p.2 ∈ p.1.dom ∧ p.1(p.2) ∈ E}` for any Borel set `E ⊆ K`. -/
theorem measurableSet_projInc {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] (M Lmax : ℝ) {E : Set K} (hE : MeasurableSet E) :
    MeasurableSet {p : BoundedBiLipCurve K M Lmax × ℝ |
      p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ E} := by
  let Inc : Set (BoundedBiLipCurve K M Lmax × ℝ) := {p | p.2 ∈ p.1.dom}
  have hF_cont : Continuous (fun q : Inc ↦ q.val.1.extendFun q.val.2) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_extendFun_incidence M Lmax)
  rw [show {p : BoundedBiLipCurve K M Lmax × ℝ | p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ E} =
      Subtype.val '' ((fun q : Inc ↦ q.val.1.extendFun q.val.2) ⁻¹' E) by
    ext ⟨γ, t⟩; simp [Inc, and_comm]]
  exact (MeasurableEmbedding.subtypeVal
    (isClosed_boundedBiLipCurve_incidence (K := K) M Lmax).measurableSet).measurableSet_image.mpr
    (hE.preimage hF_cont.measurable)

/-- Measurability of the parameter slice `{t | (γ, t) ∈ U ∧ γ.extendFun t ∈ B}`. -/
theorem measurable_gamma_slice {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {M Lmax : ℝ} {U : Set (BoundedBiLipCurve K M Lmax × ℝ)}
    (hU : MeasurableSet U) {B : Set K} (hB : MeasurableSet B)
    (γ : BoundedBiLipCurve K M Lmax) :
    MeasurableSet {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B} :=
  (hU.preimage (measurable_const.prodMk measurable_id)).inter
    (hB.preimage γ.measurable_extendFun)

private lemma measurable_volume_inter_closedBall_of_sub {K : Type*} [MetricSpace K] {M Lmax : ℝ}
    {S₀ : Set (BoundedBiLipCurve K M Lmax × ℝ)} (hS₀ : MeasurableSet S₀)
    (hS₀_sub : S₀ ⊆ {p | p.2 ∈ p.1.dom}) (r : ℝ) :
    Measurable fun p : BoundedBiLipCurve K M Lmax × ℝ ↦
      volume ({t' : ℝ | (p.1, t') ∈ S₀} ∩ closedBall p.2 r) := by
  let D : Set ((BoundedBiLipCurve K M Lmax × ℝ) × ℝ) :=
    {z | (z.1.1, z.2) ∈ S₀ ∧ z.2 ∈ closedBall z.1.2 r}
  have hD : MeasurableSet D :=
    (hS₀.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (isClosed_le (continuous_snd.dist (continuous_snd.comp continuous_fst))
        continuous_const).measurableSet
  have heq : (fun p : BoundedBiLipCurve K M Lmax × ℝ ↦
      volume ({t' : ℝ | (p.1, t') ∈ S₀} ∩ closedBall p.2 r)) =
      fun p ↦ ∫⁻ t' : ℝ, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, t')
        ∂(volume.restrict (Icc (0 : ℝ) Lmax)) := by
    ext p
    have hm : MeasurableSet ({t' : ℝ | (p.1, t') ∈ S₀} ∩ closedBall p.2 r) :=
      (hS₀.preimage (measurable_const.prodMk measurable_id)).inter measurableSet_closedBall
    rw [← Set.inter_eq_self_of_subset_left (inter_subset_left.trans fun _ ht ↦ p.1.dom_subset
      (hS₀_sub ht)), ← Measure.restrict_apply hm, ← lintegral_indicator_one hm]
    refine lintegral_congr fun t' ↦ ?_
    by_cases ht' : t' ∈ {t' : ℝ | (p.1, t') ∈ S₀} ∩ closedBall p.2 r
    · rw [Set.indicator_of_mem ht', Set.indicator_of_mem (⟨ht'.1, ht'.2⟩ : (p, t') ∈ D)]; rfl
    · rw [Set.indicator_of_notMem ht',
        Set.indicator_of_notMem fun h : (p, t') ∈ D ↦ ht' ⟨h.1, h.2⟩]
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) Lmax)) :=
    ⟨by rw [Measure.restrict_apply .univ, univ_inter]; exact isCompact_Icc.measure_lt_top⟩
  rw [heq]; exact (measurable_const.indicator hD).lintegral_prod_right'

private lemma measurable_curveLocus_inner {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {M Lmax : ℝ} (w_est : BoundedBiLipCurve K M Lmax × ℝ → ℝ≥0∞)
    (hw : Measurable w_est) {U : Set (BoundedBiLipCurve K M Lmax × ℝ)} (hU : MeasurableSet U)
    (hU_sub : U ⊆ {p | p.2 ∈ p.1.dom}) {B : Set K} (hB : MeasurableSet B) :
    Measurable fun γ : BoundedBiLipCurve K M Lmax ↦
      ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B}, w_est (γ, t) ∂volume := by
  let E := U ∩ {p | p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ B}
  have hE : MeasurableSet E := hU.inter (measurableSet_projInc M Lmax hB)
  have heq : (fun γ : BoundedBiLipCurve K M Lmax ↦
      ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B}, w_est (γ, t) ∂volume) =
      fun γ ↦ ∫⁻ t : ℝ, E.indicator w_est (γ, t)
        ∂(volume.restrict (Icc (0 : ℝ) Lmax)) := by
    ext γ
    have hset : {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B} = {t : ℝ | (γ, t) ∈ E} := by
      ext t
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hU_sub h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hEm : MeasurableSet {t : ℝ | (γ, t) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [hset, ← lintegral_indicator (f := fun t ↦ w_est (γ, t)) hEm,
      ← lintegral_indicator (f := fun t ↦ E.indicator w_est (γ, t)) measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : (γ, t) ∈ E
    · simp [ht, γ.dom_subset (hU_sub ht.1)]
    · simp [ht, Set.indicator_apply]
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) Lmax)) :=
    ⟨by rw [Measure.restrict_apply .univ, univ_inter]; exact isCompact_Icc.measure_lt_top⟩
  rw [heq]; exact (hw.indicator hE).lintegral_prod_right'

/-- Measure on `K` reconstructing a weighted curve-parameter locus `U` under `𝒜.prob`. -/
noncomputable def curveLocusMeasure {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (w_est : BoundedBiLipCurve K M Lmax × ℝ → ℝ≥0∞) (hw : Measurable w_est)
    {U : Set (BoundedBiLipCurve K M Lmax × ℝ)} (hU : MeasurableSet U)
    (hU_sub : U ⊆ {p | p.2 ∈ p.1.dom}) : Measure K :=
  Measure.ofMeasurable
    (fun B _ ↦ ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B},
      w_est (γ, t) ∂volume ∂𝒜.prob) (by simp) fun f hf hdisj ↦ by
    have heq (γ) :
        ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ ⋃ k, f k},
            w_est (γ, t) ∂volume =
          ∑' k, ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ f k},
            w_est (γ, t) ∂volume := by
      rw [show {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ ⋃ k, f k} =
          ⋃ k, {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ f k} by ext; simp,
        lintegral_iUnion (fun k ↦ measurable_gamma_slice hU (hf k) γ)
          fun _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            Set.disjoint_left.mp (hdisj hab) h1.2 h2.2]
    simp_rw [heq]
    exact lintegral_tsum fun k ↦
      (measurable_curveLocus_inner w_est hw hU hU_sub (hf k)).aemeasurable

/-- Evaluation of `curveLocusMeasure` on a measurable set `B : Set K`. -/
theorem curveLocusMeasure_apply {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (w_est : BoundedBiLipCurve K M Lmax × ℝ → ℝ≥0∞) (hw : Measurable w_est)
    {U : Set (BoundedBiLipCurve K M Lmax × ℝ)} (hU : MeasurableSet U)
    (hU_sub : U ⊆ {p | p.2 ∈ p.1.dom}) {B : Set K} (hB : MeasurableSet B) :
    curveLocusMeasure 𝒜 w_est hw hU hU_sub B =
      ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B},
        w_est (γ, t) ∂volume ∂𝒜.prob :=
  Measure.ofMeasurable_apply _ hB

private lemma tendsto_curveLocusMeasure_iUnion {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (w_est : BoundedBiLipCurve K M Lmax × ℝ → ℝ≥0∞) (hw : Measurable w_est)
    {U : ℕ → Set (BoundedBiLipCurve K M Lmax × ℝ)} (hU_meas : ∀ k, MeasurableSet (U k))
    (hU_sub : ∀ k, U k ⊆ {p | p.2 ∈ p.1.dom}) (hU_mono : Monotone U)
    {B : Set K} (hB : MeasurableSet B) :
    Tendsto (fun k ↦ curveLocusMeasure 𝒜 w_est hw (hU_meas k) (hU_sub k) B) atTop
      (𝓝 (curveLocusMeasure 𝒜 w_est hw (MeasurableSet.iUnion hU_meas)
        (iUnion_subset hU_sub) B)) := by
  have h_iSup : (⨆ k, curveLocusMeasure 𝒜 w_est hw (hU_meas k) (hU_sub k) B) =
      curveLocusMeasure 𝒜 w_est hw (MeasurableSet.iUnion hU_meas) (iUnion_subset hU_sub) B := by
    simp_rw [curveLocusMeasure_apply _ _ _ _ _ hB]
    rw [← lintegral_iSup
      (fun k ↦ measurable_curveLocus_inner w_est hw (hU_meas k) (hU_sub k) hB)
      (fun a b hab γ ↦ lintegral_mono_set fun t ht ↦ ⟨hU_mono hab ht.1, ht.2⟩)]
    refine lintegral_congr fun γ ↦ ?_
    rw [show {t : ℝ | (γ, t) ∈ ⋃ k, U k ∧ γ.extendFun t ∈ B} =
        ⋃ k, {t : ℝ | (γ, t) ∈ U k ∧ γ.extendFun t ∈ B} by ext; simp,
      ← setLIntegral_iUnion_of_directed _ (Monotone.directed_le
        (f := fun k ↦ {t : ℝ | (γ, t) ∈ U k ∧ γ.extendFun t ∈ B})
        fun a b hab t ht ↦ ⟨hU_mono hab ht.1, ht.2⟩)]
  exact h_iSup ▸ tendsto_atTop_iSup fun a b hab ↦ by
    simp_rw [curveLocusMeasure_apply _ _ _ _ _ hB]
    exact lintegral_mono fun γ ↦ lintegral_mono_set fun t ht ↦ ⟨hU_mono hab ht.1, ht.2⟩

private noncomputable def finSlice {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (p : BoundedBiLipCurve K M Lmax × ℝ) : Measure K :=
  if 𝒜.slice p.1 univ < ⊤ then 𝒜.slice p.1 else 0

private lemma measurable_finSlice_apply {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) (B : Set K) (hB : MeasurableSet B) :
    Measurable fun p ↦ finSlice 𝒜 p B := by
  rw [show (fun p ↦ finSlice 𝒜 p B) =
      fun p ↦ if 𝒜.slice p.1 univ < ⊤ then 𝒜.slice p.1 B else 0
    by ext p; dsimp [finSlice]; split_ifs <;> simp]
  exact Measurable.ite (measurableSet_lt ((𝒜.measurable_slice_apply univ .univ).comp
    measurable_fst) measurable_const) ((𝒜.measurable_slice_apply B hB).comp measurable_fst)
    measurable_const

/-- Empirical parameter-density estimator of `𝒜.slice γ` with respect to `volume ⌊ γ.dom`. -/
noncomputable def curveDensityEst {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (p : BoundedBiLipCurve K M Lmax × ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun k : ℕ ↦
    (if 𝒜.slice p.1 univ < ⊤ then 𝒜.slice p.1 else 0)
      {x | (p, x) ∈ {q : (BoundedBiLipCurve K M Lmax × ℝ) × K |
        ∃ s ∈ q.1.1.dom,
          s ∈ closedBall q.1.2 (1 / ((k : ℝ) + 1)) ∧ q.1.1.extendFun s = q.2}} /
      volume (p.1.dom ∩ closedBall p.2 (1 / ((k : ℝ) + 1)))) atTop

/-- Joint Borel measurability of `curveDensityEst 𝒜`. -/
theorem measurable_curveDensityEst {K : Type*} [MetricSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) : Measurable (curveDensityEst 𝒜) := by
  unfold curveDensityEst
  refine Measurable.liminf fun k ↦ Measurable.div ?_ ?_
  · exact measurable_prod_slice_apply (finSlice 𝒜) (measurable_finSlice_apply 𝒜)
      (fun p ↦ by dsimp [finSlice]; split_ifs with h <;> [exact h; simp])
      (isClosed_boundedBiLipCurve_incidence_ball M Lmax (1 / ((k : ℝ) + 1))).measurableSet
  · exact measurable_volume_inter_closedBall_of_sub
      (isClosed_boundedBiLipCurve_incidence (K := K) M Lmax).measurableSet Subset.rfl _

private lemma ae_curveDensityEst_eq_rnDeriv {K : Type*} [MetricSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
    [IsFiniteMeasure μ] {S : Set K} {M Lmax : ℝ} (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) :
    ∀ᵐ γ ∂𝒜.prob, 𝒜.slice γ univ < ⊤ ∧
      (∀ᵐ t : ℝ ∂volume.restrict γ.dom, curveDensityEst 𝒜 (γ, t) =
        (((𝒜.slice γ).map γ.invParam).rnDeriv (volume.restrict γ.dom)) t) ∧
      ((𝒜.slice γ).map γ.invParam) ≪ volume.restrict γ.dom := by
  filter_upwards [ae_lt_top (𝒜.measurable_slice_apply univ .univ)
    (by rw [𝒜.lintegral_slice_eq univ .univ, inter_univ]; exact (measure_lt_top μ S).ne)]
    with γ hγ_fin
  have : IsFiniteMeasure (𝒜.slice γ) := ⟨hγ_fin⟩
  let σ_γ : Measure ℝ := (𝒜.slice γ).map γ.invParam
  have : IsFiniteMeasure σ_γ := Measure.isFiniteMeasure_map _ _
  have := isFiniteMeasure_restrict_dom γ
  have hσ_ac : σ_γ ≪ volume.restrict γ.dom :=
    Measure.AbsolutelyContinuous.mk fun E hE hE_vol ↦ by
      rw [slice_map_invParam_apply 𝒜 γ hE]
      refine 𝒜.absolutelyContinuous_slice γ (nonpos_iff_eq_zero.mp ?_)
      rw [Measure.restrict_apply' γ.isCompact_image.isClosed.measurableSet]
      have hlip : LipschitzOnWith ⟨max 0 M, le_max_left 0 M⟩ γ.extendFun γ.dom :=
        fun s hs t ht ↦ by
          rw [γ.extendFun_apply hs, γ.extendFun_apply ht]
          simpa [Subtype.edist_eq] using γ.lipschitzWith.edist_le_mul ⟨s, hs⟩ ⟨t, ht⟩
      have hvol : μH[1] (γ.dom ∩ E) = 0 := by
        rw [Measure.restrict_apply' γ.dom_isCompact.isClosed.measurableSet,
          Set.inter_comm _ γ.dom] at hE_vol
        rwa [hausdorffMeasure_real]
      exact (measure_mono inter_subset_left).trans
        (((hlip.mono inter_subset_left).hausdorffMeasure_image_le zero_le_one).trans_eq
          (by rw [hvol, mul_zero]))
  refine ⟨hγ_fin, ?_, hσ_ac⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv σ_γ (volume.restrict γ.dom)] with t ht_rn
  unfold curveDensityEst
  have h_ratio (k : ℕ) :
      (if 𝒜.slice γ univ < ⊤ then 𝒜.slice γ else 0) {x | ((γ, t), x) ∈
        {q : (BoundedBiLipCurve K M Lmax × ℝ) × K |
          ∃ s ∈ q.1.1.dom,
            s ∈ closedBall q.1.2 (1 / ((k : ℝ) + 1)) ∧ q.1.1.extendFun s = q.2}} /
        volume (γ.dom ∩ closedBall t (1 / ((k : ℝ) + 1))) =
      σ_γ (closedBall t (1 / ((k : ℝ) + 1))) /
        (volume.restrict γ.dom) (closedBall t (1 / ((k : ℝ) + 1))) := by
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hγ_fin hn,
      slice_map_invParam_apply 𝒜 γ measurableSet_closedBall,
      Measure.restrict_apply measurableSet_closedBall, Set.inter_comm _ γ.dom]
    congr 2; ext x; simp only [mem_ofPred_eq, mem_image, mem_inter_iff]
    exact ⟨fun ⟨s, hs1, hs2, hs3⟩ ↦ ⟨s, ⟨hs1, hs2⟩, hs3⟩,
      fun ⟨s, ⟨hs1, hs2⟩, hs3⟩ ↦ ⟨s, hs1, hs2, hs3⟩⟩
  exact ((ht_rn.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦
      mem_Ioi.mpr (by positivity)))).congr fun k ↦ (h_ratio k).symm).liminf_eq

/-- Domination of `curveLocusMeasure 𝒜 (curveDensityEst 𝒜)` by `μ`. -/
theorem curveLocusMeasure_le_measure {K : Type*} [MetricSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] {S : Set K}
    {M Lmax : ℝ} (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    {U : Set (BoundedBiLipCurve K M Lmax × ℝ)} (hU : MeasurableSet U)
    (hU_sub : U ⊆ {p | p.2 ∈ p.1.dom}) :
    curveLocusMeasure 𝒜 (curveDensityEst 𝒜)
      (measurable_curveDensityEst 𝒜) hU hU_sub ≤ μ :=
  Measure.le_iff.mpr fun B hB ↦ by
    rw [curveLocusMeasure_apply _ _ _ _ _ hB]
    refine (lintegral_mono_ae ((ae_curveDensityEst_eq_rnDeriv 𝒜).mono
        fun γ ⟨hγ_fin, hγ_w, hγ_ac⟩ ↦ ?_)).trans
      (by rw [𝒜.lintegral_slice_eq B hB]; exact measure_mono inter_subset_right)
    have : IsFiniteMeasure (𝒜.slice γ) := ⟨hγ_fin⟩
    let σ_γ : Measure ℝ := (𝒜.slice γ).map γ.invParam
    have : IsFiniteMeasure σ_γ := Measure.isFiniteMeasure_map _ _
    have := isFiniteMeasure_restrict_dom γ
    let S_γ := γ.dom ∩ γ.extendFun ⁻¹' B
    have hSγ_meas : MeasurableSet S_γ :=
      γ.dom_isCompact.isClosed.measurableSet.inter (hB.preimage γ.measurable_extendFun)
    calc ∫⁻ t in {t : ℝ | (γ, t) ∈ U ∧ γ.extendFun t ∈ B},
          curveDensityEst 𝒜 (γ, t) ∂volume
        ≤ ∫⁻ t in S_γ, curveDensityEst 𝒜 (γ, t) ∂volume :=
          lintegral_mono_set fun t ht ↦ ⟨hU_sub ht.1, ht.2⟩
      _ = ∫⁻ t in S_γ, σ_γ.rnDeriv (volume.restrict γ.dom) t ∂volume := by
          rw [← lintegral_indicator hSγ_meas, ← lintegral_indicator hSγ_meas,
            ae_restrict_iff' γ.dom_isCompact.isClosed.measurableSet] at *
          refine lintegral_congr_ae (hγ_w.mono fun t ht ↦ ?_)
          by_cases hts : t ∈ S_γ
          · rw [Set.indicator_of_mem hts, Set.indicator_of_mem hts]; exact ht hts.1
          · rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem hts]
      _ = σ_γ S_γ :=
          (withDensity_rnDeriv_restrict γ σ_γ hγ_ac hSγ_meas inter_subset_left).symm
      _ ≤ 𝒜.slice γ B := by
          rw [slice_map_invParam_apply 𝒜 γ hSγ_meas]
          exact measure_mono (by rintro _ ⟨t, ⟨_, htS⟩, rfl⟩; exact htS.2)

end CurveLocusMeasure

/-! ### Part 2: Good-Cone Secant and Parameter-Density Extraction -/

section GoodConeExtraction

private lemma isBounded_albertiCone_slice {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (σ δ_spd R : ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin n) |
      v ∈ albertiCone e σ ∧ δ_spd ≤ ⟪v, e⟫_ℝ ∧ ‖v‖ ≤ R} := by
  have hcl :
      IsClosed (albertiCone e σ ∩ ({v | δ_spd ≤ ⟪v, e⟫_ℝ} ∩ {v | ‖v‖ ≤ R})) :=
    (isClosed_albertiCone e σ).inter ((isClosed_le continuous_const
      ((continuous_id : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ v).inner
        continuous_const)).inter (isClosed_le continuous_norm continuous_const))
  rw [show {v | v ∈ albertiCone e σ ∧ δ_spd ≤ ⟪v, e⟫_ℝ ∧ ‖v‖ ≤ R} =
      albertiCone e σ ∩ ({v | δ_spd ≤ ⟪v, e⟫_ℝ} ∩ {v | ‖v‖ ≤ R}) by ext; simp]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset hcl
    fun _ hv ↦ by simpa [mem_closedBall, dist_zero_right] using hv.2.2

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (B : Set α) :
    (∑ v ∈ s, ν v) B = ∑ v ∈ s, ν v B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

private lemma tendsto_U_base_measure {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} {μ : Measure K} [IsFiniteMeasure μ]
    {A S : Set K} (hA_comp : IsCompact A) (hAS : A ⊆ S)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : EuclideanSpace ℝ (Fin n)} {σ δ_spd ρ : ℝ}
    {W : Finset (EuclideanSpace ℝ (Fin n))}
    (hW_cov : {v | v ∈ albertiCone e σ ∧ δ_spd ≤ ⟪v, e⟫_ℝ ∧
        ‖v‖ ≤ (C_lip : ℝ) * max 0 M} ⊆ ⋃ w ∈ W, ball w (ρ / 2))
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax)
    (hcone : ∀ᵐ γ ∂𝒜.prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone e σ)
    (hspd : ∀ᵐ γ ∂𝒜.prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e⟫_ℝ)
    (hρ : 0 < ρ) (U_base : ℕ → Set (BoundedBiLipCurve K M Lmax × ℝ))
    (hU_def : ∀ N, U_base N =
      {p | p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ A} ∩
        {p | ((N : ℝ≥0∞) + 1)⁻¹ ≤ curveDensityEst 𝒜 p} ∩
        {p | curveDensityEst 𝒜 p ≤ (N : ℝ≥0∞) + 1} ∩
          ⋃ w ∈ W, secantLocus f M Lmax w ρ N)
    (hU_meas : ∀ N, MeasurableSet (U_base N))
    (hU_sub : ∀ N, U_base N ⊆ {p | p.2 ∈ p.1.dom}) (hU_mono : Monotone U_base) :
    Tendsto (fun N ↦
        curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
          (hU_meas N) (hU_sub N) A) atTop (𝓝 (μ A)) := by
  let U_lim := ⋃ N : ℕ, U_base N
  have hU_lim_sub : U_lim ⊆ {p | p.2 ∈ p.1.dom} := iUnion_subset hU_sub
  have h_sup : curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
      (MeasurableSet.iUnion hU_meas) hU_lim_sub A = μ A := by
    rw [curveLocusMeasure_apply _ _ _ _ _ hA_comp.isClosed.measurableSet,
      𝒜.measure_eq_lintegral_of_subset hA_comp.isClosed.measurableSet hAS]
    refine lintegral_congr_ae ((hcone.and hspd).and (ae_curveDensityEst_eq_rnDeriv 𝒜)
      |>.mono fun γ ⟨⟨hγ_cone, hγ_spd⟩, hγ_fin, hγ_w, hγ_ac⟩ ↦ ?_)
    have : IsFiniteMeasure (𝒜.slice γ) := ⟨hγ_fin⟩
    let σ_γ : Measure ℝ := (𝒜.slice γ).map γ.invParam
    have : IsFiniteMeasure σ_γ := Measure.isFiniteMeasure_map _ _
    have := isFiniteMeasure_restrict_dom γ
    let S_A := {t : ℝ | t ∈ γ.dom ∧ γ.extendFun t ∈ A}
    let S_lim := {t : ℝ | (γ, t) ∈ U_lim ∧ γ.extendFun t ∈ A}
    have hSA_meas : MeasurableSet S_A := γ.dom_isCompact.isClosed.measurableSet.inter
      (hA_comp.isClosed.measurableSet.preimage γ.measurable_extendFun)
    have hfin_rn :
        ∀ᵐ t ∂(volume.restrict γ.dom), σ_γ.rnDeriv (volume.restrict γ.dom) t < ⊤ :=
      ae_lt_top (Measure.measurable_rnDeriv _ _) (by
        rw [← setLIntegral_univ, ← withDensity_apply _ .univ,
          Measure.withDensity_rnDeriv_eq _ _ hγ_ac]
        exact (measure_lt_top σ_γ univ).ne)
    have hae_dom :=
      hγ_w.and (hfin_rn.and (ae_mem_iUnion_secantLocus hf γ hγ_cone hγ_spd hρ hW_cov))
    rw [ae_restrict_iff' γ.dom_isCompact.isClosed.measurableSet] at hae_dom
    have h_eq_int : ∫⁻ t in S_lim, curveDensityEst 𝒜 (γ, t) ∂volume =
        ∫⁻ t in S_A, σ_γ.rnDeriv (volume.restrict γ.dom) t ∂volume := by
      rw [← lintegral_indicator (measurable_gamma_slice (MeasurableSet.iUnion hU_meas)
        hA_comp.isClosed.measurableSet γ), ← lintegral_indicator hSA_meas]
      refine lintegral_congr_ae (hae_dom.mono fun t ht ↦ ?_)
      by_cases ht_dom : t ∈ γ.dom
      · obtain ⟨hw, hlt, w, m, hwW, hsec_m⟩ := ht ht_dom
        by_cases htA : γ.extendFun t ∈ A
        · by_cases hr0 : σ_γ.rnDeriv (volume.restrict γ.dom) t = 0
          · have ht_slim : t ∉ S_lim := fun ⟨hmem, _⟩ ↦ by
              obtain ⟨N, hN⟩ := mem_iUnion.mp hmem; rw [hU_def N] at hN
              have hlo : ((N : ℝ≥0∞) + 1)⁻¹ ≤ curveDensityEst 𝒜 (γ, t) := hN.1.1.2
              rw [hw, hr0] at hlo; simp at hlo
            rw [Set.indicator_of_notMem (s := S_lim) ht_slim,
              Set.indicator_of_mem (s := S_A) ⟨ht_dom, htA⟩, hr0]
          · obtain ⟨k₁, hk₁⟩ := ENNReal.exists_inv_nat_lt
              (by rw [hw]; exact hr0 : curveDensityEst 𝒜 (γ, t) ≠ 0)
            obtain ⟨k₂, hk₂⟩ := ENNReal.exists_nat_gt
              (by rw [hw]; exact hlt.ne : curveDensityEst 𝒜 (γ, t) ≠ ⊤)
            let N := max (max k₁ k₂) m
            have hleN (k : ℕ) (hk : k ≤ max k₁ k₂) :
                (k : ℝ≥0∞) ≤ (N : ℝ≥0∞) + 1 :=
              (Nat.cast_le.mpr (hk.trans (le_max_left _ m))).trans (le_add_right le_rfl)
            have ht_slim : t ∈ S_lim := ⟨mem_iUnion.mpr ⟨N, by
              rw [hU_def N]
              exact ⟨⟨⟨⟨ht_dom, htA⟩,
                (ENNReal.inv_le_inv.mpr (hleN k₁ (le_max_left _ _))).trans hk₁.le⟩,
                (hleN k₂ (le_max_right _ _)).trans' hk₂.le⟩,
                mem_iUnion₂.mpr ⟨w, hwW, hsec_m.1, fun t' ht' hlt' ↦ hsec_m.2 t' ht'
                  (hlt'.trans_le (one_div_le_one_div_of_le (by positivity)
                    (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)))⟩⟩⟩, htA⟩
            rw [Set.indicator_of_mem (s := S_lim) ht_slim,
              Set.indicator_of_mem (s := S_A) ⟨ht_dom, htA⟩, hw]
        · rw [Set.indicator_of_notMem (s := S_lim) fun h ↦ htA h.2,
            Set.indicator_of_notMem (s := S_A) fun h ↦ htA h.2]
      · rw [Set.indicator_of_notMem (s := S_lim) fun h ↦ ht_dom (hU_lim_sub h.1),
          Set.indicator_of_notMem (s := S_A) fun h ↦ ht_dom h.1]
    have heq_img : γ.extendFun '' (γ.dom ∩ S_A) = A ∩ γ.image := by
      ext x; constructor
      · rintro ⟨t, ⟨ht, _, hxA⟩, rfl⟩
        rw [γ.extendFun_apply ht] at hxA ⊢; exact ⟨hxA, ⟨t, ht⟩, rfl⟩
      · rintro ⟨hxA, ⟨t, rfl⟩⟩
        exact ⟨t.val, ⟨t.property, t.property, by rwa [γ.extendFun_apply t.property]⟩,
            γ.extendFun_apply t.property⟩
    change ∫⁻ t in S_lim, curveDensityEst 𝒜 (γ, t) ∂volume = 𝒜.slice γ A
    rw [h_eq_int,
      ← withDensity_rnDeriv_restrict γ σ_γ hγ_ac hSA_meas fun _ (h : _ ∈ S_A) ↦ h.1,
      slice_map_invParam_apply 𝒜 γ hSA_meas, heq_img,
      ← measure_inter_add_sdiff A γ.isCompact_image.isClosed.measurableSet,
      measure_mono_null (s := A \ γ.image) (fun _ hx ↦ hx.2) (slice_image_compl_eq_zero 𝒜 γ),
      add_zero]
  exact h_sup ▸ tendsto_curveLocusMeasure_iUnion 𝒜 (curveDensityEst 𝒜)
    (measurable_curveDensityEst 𝒜) hU_meas hU_sub hU_mono hA_comp.isClosed.measurableSet

private lemma tendsto_S₁_measure {K : Type*} [MetricSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} {S : Set K} {M Lmax : ℝ}
    (𝒜 : BoundedBiLipAlbertiRep μ S M Lmax) {ε₁ : ℝ} (hε₁ : ε₁ ∈ Ioo 0 1)
    {K_base : Set K} (hK_base : IsCompact K_base)
    {S₀ : Set (BoundedBiLipCurve K M Lmax × ℝ)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_sub : S₀ ⊆ {p | p.2 ∈ p.1.dom})
    (S₁_of : ℕ → Set (BoundedBiLipCurve K M Lmax × ℝ))
    (hS₁_def : ∀ m₁, S₁_of m₁ =
      S₀ ∩ ⋂ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((m₁ : ℝ) + 1)},
        {p | ENNReal.ofReal ((1 - ε₁) * (2 * (q : ℝ))) ≤
          volume ({t' : ℝ | (p.1, t') ∈ S₀} ∩ closedBall p.2 (q : ℝ))})
    (hS₁_meas : ∀ m₁, MeasurableSet (S₁_of m₁))
    (hS₁_sub : ∀ m₁, S₁_of m₁ ⊆ {p | p.2 ∈ p.1.dom}) (hS₁_mono : Monotone S₁_of) :
    Tendsto (fun m₁ ↦
        curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
          (hS₁_meas m₁) (hS₁_sub m₁) K_base) atTop
      (𝓝 (curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
        hS₀_meas hS₀_sub K_base)) := by
  let S₁_lim := ⋃ m₁ : ℕ, S₁_of m₁
  have hS₁_lim_meas : MeasurableSet S₁_lim := MeasurableSet.iUnion hS₁_meas
  have h_eq_lim : curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
      hS₁_lim_meas (iUnion_subset hS₁_sub) K_base =
      curveLocusMeasure 𝒜 (curveDensityEst 𝒜) (measurable_curveDensityEst 𝒜)
        hS₀_meas hS₀_sub K_base := by
    rw [curveLocusMeasure_apply _ _ _ _ _ hK_base.isClosed.measurableSet,
      curveLocusMeasure_apply _ _ _ _ _ hK_base.isClosed.measurableSet]
    refine lintegral_congr fun γ ↦ ?_
    let A_γ := {t' : ℝ | (γ, t') ∈ S₀}
    have h_ae_t : ∀ᵐ t ∂volume, t ∈ A_γ → ∃ m₁ : ℕ, (γ, t) ∈ S₁_of m₁ := by
      have hAγ_meas : MeasurableSet A_γ :=
        hS₀_meas.preimage (measurable_const.prodMk measurable_id)
      have hdens := (ae_restrict_iff' hAγ_meas).mp
        (Besicovitch.ae_tendsto_measure_inter_div volume A_γ)
      filter_upwards [hdens] with t ht htA
      have h1_lt : ENNReal.ofReal (1 - ε₁) < 1 := ENNReal.ofReal_one ▸
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [hε₁.1])
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp
          ((tendsto_order.mp (ht htA)).1 (ENNReal.ofReal (1 - ε₁)) h1_lt)
      obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨m₁, ?_⟩; rw [hS₁_def m₁]; refine ⟨htA, mem_iInter.mpr fun q ↦ ?_⟩
      have hmul := (ENNReal.lt_div_iff_mul_lt
        (Or.inl (by rw [Real.volume_closedBall]
                    exact (ENNReal.ofReal_pos.mpr (by linarith [q.property.1])).ne'))
        (Or.inl (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))).mp
        (hδ ⟨q.property.1, q.property.2.trans hm₁⟩)
      rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (sub_pos.mpr hε₁.2).le] at hmul
      exact hmul.le
    let B₁ := {t : ℝ | (γ, t) ∈ S₁_lim ∧ γ.extendFun t ∈ K_base}
    let B₀ := {t : ℝ | (γ, t) ∈ S₀ ∧ γ.extendFun t ∈ K_base}
    rw [← lintegral_indicator
        (measurable_gamma_slice hS₁_lim_meas hK_base.isClosed.measurableSet γ),
      ← lintegral_indicator (measurable_gamma_slice hS₀_meas hK_base.isClosed.measurableSet γ)]
    refine lintegral_congr_ae (h_ae_t.mono fun t ht ↦ ?_)
    by_cases ht0 : (γ, t) ∈ S₀
    · obtain ⟨m₁, hm₁⟩ := ht ht0
      by_cases htk : γ.extendFun t ∈ K_base
      · rw [Set.indicator_of_mem (s := B₁) ⟨mem_iUnion.mpr ⟨m₁, hm₁⟩, htk⟩,
          Set.indicator_of_mem (s := B₀) ⟨ht0, htk⟩]
      · rw [Set.indicator_of_notMem (s := B₁) fun h ↦ htk h.2,
          Set.indicator_of_notMem (s := B₀) fun h ↦ htk h.2]
    · have ht1 : (γ, t) ∉ S₁_lim := fun h ↦ by
        obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp h; rw [hS₁_def m₁] at hm₁; exact ht0 hm₁.1
      rw [Set.indicator_of_notMem (s := B₁) fun h ↦ ht1 h.1,
        Set.indicator_of_notMem (s := B₀) fun h ↦ ht0 h.1]
  exact h_eq_lim ▸ tendsto_curveLocusMeasure_iUnion 𝒜 (curveDensityEst 𝒜)
    (measurable_curveDensityEst 𝒜) hS₁_meas hS₁_sub hS₁_mono hK_base.isClosed.measurableSet

private lemma exists_albertiCone_net {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (σ δ_spd R ρ : ℝ) (hρ : 0 < ρ) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ w ∈ W, w ∈ albertiCone e σ ∧ δ_spd ≤ ⟪w, e⟫_ℝ ∧ ‖w‖ ≤ R) ∧
      {v | v ∈ albertiCone e σ ∧ δ_spd ≤ ⟪v, e⟫_ℝ ∧ ‖v‖ ≤ R} ⊆
        ⋃ w ∈ W, ball w (ρ / 2) := by
  obtain ⟨_, htS, ht_fin, ht_cov⟩ :=
    (isBounded_albertiCone_slice e σ δ_spd R).elim_finite_subcover_image
      (fun (v : EuclideanSpace ℝ (Fin n)) _ ↦ isOpen_ball)
      (fun v hv ↦ mem_iUnion₂.mpr ⟨v, hv, mem_ball_self (half_pos hρ)⟩)
  exact ⟨ht_fin.toFinset, fun w hw ↦ htS (ht_fin.mem_toFinset.mp hw),
    fun v hv ↦ by simpa [ht_fin.mem_toFinset] using ht_cov hv⟩

private lemma exists_good_finset_rnDeriv_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} {μ : Measure K} [IsFiniteMeasure μ] {A' : Set K}
    (hA'_comp : IsCompact A') (hA'_pos : 0 < μ A')
    {W_net : Fin n → Finset (EuclideanSpace ℝ (Fin n))}
    {ν_N : Fin n → Measure K} {ν_w : Fin n → EuclideanSpace ℝ (Fin n) → Measure K}
    (hν_N_le : ∀ i, ν_N i ≤ μ) (hν_w_le : ∀ i v, ν_w i v ≤ μ)
    (hν_sum : ∀ i, ν_N i ≤ ∑ v ∈ W_net i, ν_w i v)
    (hA'_rn : ∀ i, ∀ x ∈ A', ENNReal.ofReal (1 / 2) ≤ (ν_N i).rnDeriv μ x) :
    let c_rep : ℝ :=
      1 / (4 * (((Finset.univ.sup fun i : Fin n ↦ (W_net i).card : ℕ) : ℝ) + 1))
    ∃ (w : Fin n → EuclideanSpace ℝ (Fin n)) (K_base : Set K),
      (∀ i, w i ∈ W_net i) ∧ IsCompact K_base ∧ K_base ⊆ A' ∧ 0 < μ K_base ∧
      ∀ i, ∀ x ∈ K_base, ENNReal.ofReal c_rep ≤ (ν_w i (w i)).rnDeriv μ x := by
  classical
  let W_card_max : ℕ := Finset.univ.sup fun i : Fin n ↦ (W_net i).card
  let c_rep : ℝ := 1 / (4 * ((W_card_max : ℝ) + 1))
  have hc_rep_pos : 0 < c_rep := by positivity
  have (i : Fin n) := isFiniteMeasure_of_le μ (hν_N_le i)
  have (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) := isFiniteMeasure_of_le μ (hν_w_le i v)
  let P_good (x : K) : Prop := x ∈ A' → ∃ w : Fin n → EuclideanSpace ℝ (Fin n),
    (∀ i, w i ∈ W_net i) ∧ ∀ i, ENNReal.ofReal c_rep ≤ (ν_w i (w i)).rnDeriv μ x
  have h_ae_w : ∀ᵐ x ∂μ, P_good x := by
    have h_ae_i (i : Fin n) :
        ∀ᵐ x ∂μ, (ν_N i).rnDeriv μ x ≤ ∑ v ∈ W_net i, (ν_w i v).rnDeriv μ x :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        fun B hB _ ↦ by
          rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq _ _
            (Measure.absolutelyContinuous_of_le (hν_N_le i))]
          refine (hν_sum i B).trans (by
            rw [measure_finset_sum_apply, lintegral_finsetSum' _
              fun v _ ↦ (Measure.measurable_rnDeriv _ _).aemeasurable]
            exact Finset.sum_le_sum fun v _ ↦ by
              rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq _ _
                (Measure.absolutelyContinuous_of_le (hν_w_le i v))])
    filter_upwards [ae_all_iff.mpr h_ae_i] with x hx hxA'
    have hex (i : Fin n) : ∃ v ∈ W_net i, ENNReal.ofReal c_rep ≤ (ν_w i v).rnDeriv μ x := by
      by_contra! hlt
      have hsum_lt :
          ∑ v ∈ W_net i, (ν_w i v).rnDeriv μ x ≤ (W_net i).card * ENNReal.ofReal c_rep :=
        (Finset.sum_le_sum fun v hv ↦ (hlt v hv).le).trans_eq (by simp [nsmul_eq_mul])
      have hmul_lt :
          ((W_net i).card : ℝ≥0∞) * ENNReal.ofReal c_rep < ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
        have hcard : ((W_net i).card : ℝ) ≤ W_card_max := Nat.cast_le.mpr
          (Finset.le_sup (f := fun j : Fin n ↦ (W_net j).card) (Finset.mem_univ i))
        have hc : ((W_card_max : ℝ) + 1) * c_rep = 1 / 4 := by dsimp [c_rep]; field_simp
        nlinarith
      exact not_lt_of_ge (((hA'_rn i x hxA').trans (hx i)).trans hsum_lt) hmul_lt
    exact (Classical.skolem.mp hex).imp fun w hw ↦ ⟨fun i ↦ (hw i).1, fun i ↦ (hw i).2⟩
  let W_prod := Fintype.piFinset fun i : Fin n ↦ W_net i
  let goodSet (w : Fin n → EuclideanSpace ℝ (Fin n)) : Set K :=
    A' ∩ ⋂ i, {x | ENNReal.ofReal c_rep ≤ (ν_w i (w i)).rnDeriv μ x}
  obtain ⟨w, hw_prod, hAw_pos⟩ : ∃ w ∈ W_prod, 0 < μ (goodSet w) := by
    by_contra! hall
    refine hA'_pos.ne' (measure_mono_null (s := A')
      (t := (⋃ w ∈ W_prod, goodSet w) ∪ {x | ¬ P_good x}) (fun x hxA' ↦ ?_)
      (measure_union_null ((measure_biUnion_null_iff W_prod.countable_toSet).mpr fun w hw ↦
        nonpos_iff_eq_zero.mp (hall w hw)) (ae_iff.mp h_ae_w)))
    by_cases hx_good : P_good x
    · obtain ⟨w, hw1, hw2⟩ := hx_good hxA'
      exact Or.inl
        (mem_iUnion₂.mpr ⟨w, Fintype.mem_piFinset.mpr hw1, hxA', mem_iInter.mpr hw2⟩)
    · exact Or.inr hx_good
  have hAw_meas : MeasurableSet (goodSet w) :=
    hA'_comp.isClosed.measurableSet.inter
      (MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _))
  obtain ⟨K_base, hK_base_sub, hK_base_comp, hK_base_lt⟩ := hAw_meas.exists_isCompact_lt_add
    (measure_ne_top μ (goodSet w))
    (ENNReal.div_pos hAw_pos.ne' (ENNReal.ofNat_ne_top (n := 2))).ne'
  have hK_base_pos : 0 < μ K_base := by
    by_contra! hle; rw [nonpos_iff_eq_zero.mp hle, zero_add] at hK_base_lt
    exact (ENNReal.half_le_self.trans_lt hK_base_lt).false
  exact ⟨w, K_base, fun i ↦ Fintype.mem_piFinset.mp hw_prod i, hK_base_comp,
    hK_base_sub.trans inter_subset_left, hK_base_pos,
    fun i x hx ↦ mem_iInter.mp (hK_base_sub hx).2 i⟩

/-- **Good-cone secant and parameter-density locus extraction**: given `n` `2ζ`-separated
cone-directed `BoundedBiLipAlbertiRep`s on sets `S i ⊇ A` with positive speed along `f`,
extracts `2ζ`-separated secant vectors `w i`, positive-measure compact `K_good ⊆ K_base ⊆ A`,
and measurable curve loci `S₁ i ⊆ S₀ i` with bounded empirical curve density, secant control,
parameter Lebesgue density `≥ 1 - ε₁`, and Radon–Nikodym lower/upper bounds on `μ`. -/
theorem exists_good_alberti_cone_loci {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure K} [IsFiniteMeasure μ] {A : Set K} (hA_comp : IsCompact A) (hA_pos : 0 < μ A)
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} {e : Fin n → EuclideanSpace ℝ (Fin n)} {σ : Fin n → ℝ}
    {ζ δ_spd : ℝ} (hδ_spd : 0 < δ_spd)
    (hsep : AreXiSeparatedCones (2 * ζ) (fun i ↦ albertiCone (e i) (σ i)))
    {S : Fin n → Set K} (hAS : ∀ i, A ⊆ S i)
    (𝒜 : ∀ i, BoundedBiLipAlbertiRep μ (S i) M Lmax)
    (hcone : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone (e i) (σ i))
    (hspd : ∀ i, ∀ᵐ γ ∂(𝒜 i).prob, ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e i⟫_ℝ)
    {ρ ε₁ : ℝ} (hρ : 0 < ρ) (hε₁ : ε₁ ∈ Ioo 0 1) :
    ∃ (N₀ m₀ m₁ : ℕ) (c_rep : ℝ) (w : Fin n → EuclideanSpace ℝ (Fin n))
      (K_base K_good : Set K)
      (S₀ S₁ : Fin n → Set (BoundedBiLipCurve K M Lmax × ℝ)),
      0 < c_rep ∧ IsCompact K_base ∧ IsCompact K_good ∧
      K_good ⊆ K_base ∧ K_base ⊆ A ∧ 0 < μ K_good ∧
      (∀ i, w i ∈ albertiCone (e i) (σ i) \ {0} ∧ δ_spd ≤ ⟪w i, e i⟫_ℝ ∧
        ‖w i‖ ≤ (C_lip : ℝ) * max 0 M) ∧
      AreXiSeparatedVectors (2 * ζ) w ∧
      (∀ i, MeasurableSet (S₀ i) ∧ MeasurableSet (S₁ i) ∧ S₁ i ⊆ S₀ i) ∧
      (∀ i p, p ∈ S₀ i → p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ K_base ∧
        ((N₀ : ℝ≥0∞) + 1)⁻¹ ≤ curveDensityEst (𝒜 i) p ∧
        curveDensityEst (𝒜 i) p ≤ (N₀ : ℝ≥0∞) + 1 ∧
        p ∈ secantLocus f M Lmax (w i) ρ m₀) ∧
      (∀ i γ t, (γ, t) ∈ S₁ i → (γ, t) ∈ S₀ i ∧
        ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((m₁ : ℝ) + 1) →
          ENNReal.ofReal ((1 - ε₁) * (2 * (q : ℝ))) ≤
            volume ({t' : ℝ | (γ, t') ∈ S₀ i} ∩ closedBall t (q : ℝ))) ∧
      (∀ i {B : Set K}, MeasurableSet B → B ⊆ K_good →
        ENNReal.ofReal (c_rep / 2) * μ B ≤
          ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ S₁ i ∧ γ.extendFun t ∈ B},
            curveDensityEst (𝒜 i) (γ, t) ∂volume ∂(𝒜 i).prob) ∧
      (∀ i {B : Set K}, MeasurableSet B →
        ∫⁻ γ, ∫⁻ t in {t : ℝ | (γ, t) ∈ S₀ i ∧ γ.extendFun t ∈ B},
          curveDensityEst (𝒜 i) (γ, t) ∂volume ∂(𝒜 i).prob ≤ μ B) := by
  classical
  have : CompleteSpace K := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  choose W_net hW_sub hW_cov using fun i ↦
    exists_albertiCone_net (e i) (σ i) δ_spd ((C_lip : ℝ) * max 0 M) ρ hρ
  let Inc : Set (BoundedBiLipCurve K M Lmax × ℝ) := {p | p.2 ∈ p.1.dom}
  let w_est (i : Fin n) := curveDensityEst (𝒜 i)
  have hw_est_meas (i : Fin n) : Measurable (w_est i) := measurable_curveDensityEst (𝒜 i)
  let ν_of (i : Fin n) (U : Set (BoundedBiLipCurve K M Lmax × ℝ)) (hU : MeasurableSet U)
      (hU_sub : U ⊆ Inc) := curveLocusMeasure (𝒜 i) (w_est i) (hw_est_meas i) hU hU_sub
  have hν_of_le (i : Fin n) {U} (hU : MeasurableSet U) (hU_sub : U ⊆ Inc) :
      ν_of i U hU hU_sub ≤ μ := curveLocusMeasure_le_measure (𝒜 i) hU hU_sub
  let U_base (i : Fin n) (N : ℕ) : Set (BoundedBiLipCurve K M Lmax × ℝ) :=
    {p | p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ A} ∩
      {p | ((N : ℝ≥0∞) + 1)⁻¹ ≤ w_est i p} ∩
      {p | w_est i p ≤ (N : ℝ≥0∞) + 1} ∩ ⋃ w ∈ W_net i, secantLocus f M Lmax w ρ N
  have hU_base_meas (i : Fin n) (N : ℕ) : MeasurableSet (U_base i N) :=
    (((measurableSet_projInc M Lmax hA_comp.isClosed.measurableSet).inter
      (measurableSet_le measurable_const (hw_est_meas i))).inter
      (measurableSet_le (hw_est_meas i) measurable_const)).inter (MeasurableSet.biUnion
        (W_net i).countable_toSet fun w _ ↦
          (isClosed_secantLocus hf.continuous M Lmax w ρ N).measurableSet)
  have hU_base_sub (i : Fin n) (N : ℕ) : U_base i N ⊆ Inc := fun _ h ↦ h.1.1.1.1
  have hU_base_mono (i : Fin n) : Monotone (U_base i) :=
    fun a b hab p ⟨⟨⟨hp1, hp3⟩, hp4⟩, hpW⟩ ↦
      let ⟨w, hwW, hp5, hp6⟩ := mem_iUnion₂.mp hpW
      ⟨⟨⟨hp1,
          (ENNReal.inv_le_inv.mpr
            (add_le_add ((Nat.cast_le (α := ℝ≥0∞)).mpr hab) le_rfl)).trans hp3⟩,
        hp4.trans (add_le_add ((Nat.cast_le (α := ℝ≥0∞)).mpr hab) le_rfl)⟩,
        mem_iUnion₂.mpr ⟨w, hwW, hp5, fun t' ht' hlt ↦ hp6 t' ht' (hlt.trans_le
          (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hab) le_rfl)))⟩⟩
  have (i : Fin n) (N : ℕ) :=
    isFiniteMeasure_of_le μ (hν_of_le i (hU_base_meas i N) (hU_base_sub i N))
  obtain ⟨N₀, A', hA'_comp, hA'_sub, hA'_pos, hA'_rn⟩ := exists_rnDeriv_threshold_compact hn
    hA_comp hA_pos (fun i N ↦ hν_of_le i (hU_base_meas i N) (hU_base_sub i N)) (fun _ ↦ le_rfl)
    one_pos (fun _ _ _ _ ↦ by rw [ENNReal.ofReal_one, one_mul]) fun i ↦
      tendsto_U_base_measure hA_comp (hAS i) hf (hW_cov i) (𝒜 i) (hcone i) (hspd i) hρ
        (U_base i) (fun _ ↦ rfl) (hU_base_meas i) (hU_base_sub i) (hU_base_mono i)
  let U_w (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :=
    U_base i N₀ ∩ secantLocus f M Lmax v ρ N₀
  have hU_w_meas (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) : MeasurableSet (U_w i v) :=
    (hU_base_meas i N₀).inter (isClosed_secantLocus hf.continuous M Lmax v ρ N₀).measurableSet
  have hU_w_sub (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) : U_w i v ⊆ Inc :=
    inter_subset_left.trans (hU_base_sub i N₀)
  have hν_N_le_sum (i : Fin n) :
      ν_of i (U_base i N₀) (hU_base_meas i N₀) (hU_base_sub i N₀) ≤
        ∑ v ∈ W_net i, ν_of i (U_w i v) (hU_w_meas i v) (hU_w_sub i v) :=
    Measure.le_iff.mpr fun B hB ↦ by
      dsimp only [ν_of]; rw [measure_finset_sum_apply, curveLocusMeasure_apply _ _ _ _ _ hB]
      simp_rw [curveLocusMeasure_apply _ _ _ _ _ hB]
      rw [← lintegral_finsetSum _ fun v _ ↦
        measurable_curveLocus_inner (w_est i) (hw_est_meas i) (hU_w_meas i v) (hU_w_sub i v) hB]
      refine lintegral_mono fun γ ↦ ?_
      let D_w (v : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
        {t : ℝ | (γ, t) ∈ U_w i v ∧ γ.extendFun t ∈ B}
      have hmw (v : EuclideanSpace ℝ (Fin n)) : MeasurableSet (D_w v) :=
        measurable_gamma_slice (hU_w_meas i v) hB γ
      have hg : Measurable fun t : ℝ ↦ w_est i (γ, t) :=
        (hw_est_meas i).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator (f := fun t ↦ w_est i (γ, t))
        (measurable_gamma_slice (hU_base_meas i N₀) hB γ)]
      have h_rhs :
          (∑ v ∈ W_net i, ∫⁻ t in D_w v, w_est i (γ, t) ∂volume) =
            ∫⁻ t, ∑ v ∈ W_net i, (D_w v).indicator (fun t ↦ w_est i (γ, t)) t ∂volume := by
        calc (∑ v ∈ W_net i, ∫⁻ t in D_w v, w_est i (γ, t) ∂volume)
            = ∑ v ∈ W_net i, ∫⁻ t, (D_w v).indicator (fun t ↦ w_est i (γ, t)) t ∂volume :=
              Finset.sum_congr rfl fun v _ ↦
                (lintegral_indicator (f := fun t ↦ w_est i (γ, t)) (hmw v)).symm
          _ = ∫⁻ t, ∑ v ∈ W_net i, (D_w v).indicator (fun t ↦ w_est i (γ, t)) t ∂volume :=
              (lintegral_finsetSum (W_net i) fun v _ ↦ hg.indicator (hmw v)).symm
      rw [h_rhs]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ {t : ℝ | (γ, t) ∈ U_base i N₀ ∧ γ.extendFun t ∈ B}
      · obtain ⟨v, hvW, hvsec⟩ := mem_iUnion₂.mp (ht.1 : (γ, t) ∈ U_base i N₀).2
        rw [Set.indicator_of_mem ht]
        have hmem_w : t ∈ D_w v := ⟨⟨ht.1, hvsec⟩, ht.2⟩
        calc w_est i (γ, t)
            = (D_w v).indicator (fun t ↦ w_est i (γ, t)) t :=
              (Set.indicator_of_mem hmem_w (fun t ↦ w_est i (γ, t))).symm
          _ ≤ ∑ x ∈ W_net i, (D_w x).indicator (fun t ↦ w_est i (γ, t)) t :=
              Finset.single_le_sum
                (f := fun x ↦ (D_w x).indicator (fun t ↦ w_est i (γ, t)) t)
                (fun _ _ ↦ bot_le) hvW
      · simp [ht]
  let c_rep : ℝ :=
    1 / (4 * (((Finset.univ.sup fun i : Fin n ↦ (W_net i).card : ℕ) : ℝ) + 1))
  have hc_rep_pos : 0 < c_rep := by positivity
  obtain ⟨w, K_base, hwW, hK_base_comp, hK_base_sub, hK_base_pos, hK_base_rn⟩ :=
    exists_good_finset_rnDeriv_compact hA'_comp hA'_pos (fun i ↦ hν_of_le i _ _)
      (fun i v ↦ hν_of_le i _ _) hν_N_le_sum hA'_rn
  let S₀ (i : Fin n) := {p ∈ U_w i (w i) | p.1.extendFun p.2 ∈ K_base}
  have hS₀_meas (i : Fin n) : MeasurableSet (S₀ i) := by
    rw [show S₀ i = U_w i (w i) ∩ {p | p.2 ∈ p.1.dom ∧ p.1.extendFun p.2 ∈ K_base} by
      ext p
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hU_w_sub i _ h1, h2⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩⟩]
    exact (hU_w_meas i (w i)).inter
      (measurableSet_projInc M Lmax hK_base_comp.isClosed.measurableSet)
  have hS₀_sub (i : Fin n) : S₀ i ⊆ Inc := fun _ hp ↦ hU_w_sub i (w i) hp.1
  let S₁_of (i : Fin n) (m₁ : ℕ) :=
    S₀ i ∩ ⋂ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((m₁ : ℝ) + 1)},
      {p | ENNReal.ofReal ((1 - ε₁) * (2 * (q : ℝ))) ≤
        volume ({t' : ℝ | (p.1, t') ∈ S₀ i} ∩ closedBall p.2 (q : ℝ))}
  have hS₁_meas (i : Fin n) (m₁ : ℕ) : MeasurableSet (S₁_of i m₁) := (hS₀_meas i).inter
    (MeasurableSet.iInter fun q ↦ measurableSet_le measurable_const
      (measurable_volume_inter_closedBall_of_sub (hS₀_meas i) (hS₀_sub i) q.val))
  have hS₁_sub (i : Fin n) (m₁ : ℕ) : S₁_of i m₁ ⊆ Inc :=
    inter_subset_left.trans (hS₀_sub i)
  have hS₁_mono (i : Fin n) : Monotone (S₁_of i) := fun a b hab p hp ↦
    ⟨hp.1, mem_iInter.mpr fun q ↦ (mem_iInter.mp hp.2) ⟨q.val, q.property.1, q.property.2.trans_le
      (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hab) le_rfl))⟩⟩
  have h_hi (i : Fin n) {E : Set K} (hE : MeasurableSet E) (hEK : E ⊆ K_base) :
      ENNReal.ofReal c_rep * μ E ≤ ν_of i (S₀ i) (hS₀_meas i) (hS₀_sub i) E := by
    have hEq : ν_of i (S₀ i) (hS₀_meas i) (hS₀_sub i) E =
        ν_of i (U_w i (w i)) (hU_w_meas i (w i)) (hU_w_sub i (w i)) E := by
      simp_rw [ν_of, curveLocusMeasure_apply _ _ _ _ _ hE]
      exact lintegral_congr fun γ ↦ by
        rw [show {t : ℝ | (γ, t) ∈ S₀ i ∧ γ.extendFun t ∈ E} =
            {t : ℝ | (γ, t) ∈ U_w i (w i) ∧ γ.extendFun t ∈ E} by
          ext t
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hEK h2⟩, h2⟩⟩]
    have : IsFiniteMeasure (ν_of i (U_w i (w i)) (hU_w_meas i (w i)) (hU_w_sub i (w i))) :=
      isFiniteMeasure_of_le μ (hν_of_le i _ _)
    rw [hEq, ← Measure.withDensity_rnDeriv_eq _ μ (Measure.absolutelyContinuous_of_le
      (hν_of_le i _ _)), withDensity_apply _ hE]
    exact (setLIntegral_mono' hE fun x hx ↦ hK_base_rn i x (hEK hx)).trans_eq'
      (setLIntegral_const _ _)
  have hS₁_le_S₀ (i : Fin n) (m₁ : ℕ) :
      ν_of i (S₁_of i m₁) (hS₁_meas i m₁) (hS₁_sub i m₁) ≤
        ν_of i (S₀ i) (hS₀_meas i) (hS₀_sub i) :=
    Measure.le_iff.mpr fun B hB ↦ by
      rw [curveLocusMeasure_apply _ _ _ _ _ hB, curveLocusMeasure_apply _ _ _ _ _ hB]
      exact lintegral_mono fun γ ↦ lintegral_mono_set fun t ht ↦ ⟨ht.1.1, ht.2⟩
  have (i : Fin n) (m₁ : ℕ) :=
    isFiniteMeasure_of_le μ (hν_of_le i (hS₁_meas i m₁) (hS₁_sub i m₁))
  have (i : Fin n) := isFiniteMeasure_of_le μ (hν_of_le i (hS₀_meas i) (hS₀_sub i))
  obtain ⟨m₁, K_good, hKg_comp, hKg_sub, hKg_pos, hKg_rn⟩ :=
    exists_rnDeriv_threshold_compact hn hK_base_comp hK_base_pos hS₁_le_S₀
      (fun i ↦ hν_of_le i _ _) hc_rep_pos h_hi fun i ↦
        tendsto_S₁_measure (𝒜 i) hε₁ hK_base_comp (hS₀_meas i) (hS₀_sub i) (S₁_of i)
          (fun _ ↦ rfl) (hS₁_meas i) (hS₁_sub i) (hS₁_mono i)
  have hw_ne (i : Fin n) : w i ∉ ({0} : Set (EuclideanSpace ℝ (Fin n))) := fun h0 ↦ by
    have h0_le := (hW_sub i (w i) (hwW i)).2.1
    rw [mem_singleton_iff.mp h0, inner_zero_left] at h0_le; linarith
  refine ⟨N₀, N₀, m₁, c_rep, w, K_base, K_good, S₀, fun i ↦ S₁_of i m₁,
    hc_rep_pos, hK_base_comp, hKg_comp, hKg_sub, hK_base_sub.trans hA'_sub, hKg_pos,
    fun i ↦ ⟨⟨(hW_sub i (w i) (hwW i)).1, hw_ne i⟩,
      (hW_sub i (w i) (hwW i)).2.1, (hW_sub i (w i) (hwW i)).2.2⟩,
    hsep w fun j ↦ ⟨(hW_sub j (w j) (hwW j)).1, hw_ne j⟩,
    fun i ↦ ⟨hS₀_meas i, hS₁_meas i m₁, inter_subset_left⟩,
    fun i p hp ↦ ⟨hU_w_sub i (w i) hp.1, hp.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.2⟩,
    fun i γ t ht ↦ ⟨ht.1, fun q hq0 hq1 ↦ (mem_iInter.mp ht.2) ⟨q, hq0, hq1⟩⟩,
    fun i {B} hB hBK ↦ ?_, fun i {B} hB ↦ ?_⟩
  · let ν₁_i := ν_of i (S₁_of i m₁) (hS₁_meas i m₁) (hS₁_sub i m₁)
    rw [← curveLocusMeasure_apply (𝒜 i) (w_est i) (hw_est_meas i) (hS₁_meas i m₁)
      (hS₁_sub i m₁) hB]
    change ENNReal.ofReal (c_rep / 2) * μ B ≤ ν₁_i B
    rw [← Measure.withDensity_rnDeriv_eq ν₁_i μ
        (Measure.absolutelyContinuous_of_le (hν_of_le i _ _)), withDensity_apply _ hB]
    exact (setLIntegral_mono' hB fun x hx ↦ hKg_rn i x (hBK hx)).trans_eq'
      (setLIntegral_const _ _)
  · rw [← curveLocusMeasure_apply (𝒜 i) (w_est i) (hw_est_meas i)
      (hS₀_meas i) (hS₀_sub i) hB]
    exact hν_of_le i (hS₀_meas i) (hS₀_sub i) B

end GoodConeExtraction

/-! ### Part 3: `[Nontrivial]` Witness -/

section Witness

/-- Non-vacuity witness: `curveDensityEst` for `volumeIccZeroOneBoundedBiLipAlbertiRep` at the
midpoint `(unitIntervalBoundedBiLipCurve, 1 / 2)` equals `1`. -/
theorem curveDensityEst_witness_unitInterval :
    Nontrivial ℝ ∧
      curveDensityEst volumeIccZeroOneBoundedBiLipAlbertiRep
        (unitIntervalBoundedBiLipCurve, (1 / 2 : ℝ)) = 1 := by
  classical
  refine ⟨inferInstance, ?_⟩
  unfold curveDensityEst
  have hev : ∀ᶠ k : ℕ in atTop,
      (if volumeIccZeroOneBoundedBiLipAlbertiRep.slice unitIntervalBoundedBiLipCurve univ < ⊤
        then volumeIccZeroOneBoundedBiLipAlbertiRep.slice unitIntervalBoundedBiLipCurve else 0)
        {x | ∃ s ∈ unitIntervalBoundedBiLipCurve.dom,
          s ∈ closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) ∧
            unitIntervalBoundedBiLipCurve.extendFun s = x} /
        volume (unitIntervalBoundedBiLipCurve.dom ∩
          closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1))) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hr_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hcb_sub : closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) ⊆ Icc 0 1 := fun s hs ↦ by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr_le : 1 / ((k : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [mem_closedBall, Real.dist_eq, abs_le] at hs
      exact ⟨by linarith, by linarith⟩
    have h1 : unitIntervalBoundedBiLipCurve.dom ∩ closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) =
        closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) :=
      Set.inter_eq_self_of_subset_right hcb_sub
    have hslice_eq : volumeIccZeroOneBoundedBiLipAlbertiRep.slice unitIntervalBoundedBiLipCurve =
        volume.restrict (Icc 0 1) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hslice_fin :
        volumeIccZeroOneBoundedBiLipAlbertiRep.slice unitIntervalBoundedBiLipCurve univ < ⊤ := by
      rw [hslice_eq, Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hset : {x : ℝ | ∃ s ∈ unitIntervalBoundedBiLipCurve.dom,
          s ∈ closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) ∧
            unitIntervalBoundedBiLipCurve.extendFun s = x} =
        closedBall (1 / 2 : ℝ) (1 / ((k : ℝ) + 1)) := by
      ext x; simp only [mem_ofPred_eq]
      refine ⟨fun ⟨s, hs_dom, hs_cb, hs_eq⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rw [← hs_eq, unitIntervalBoundedBiLipCurve.extendFun_apply hs_dom]; exact hs_cb
      · exact ⟨x, hcb_sub hx, hx, unitIntervalBoundedBiLipCurve.extendFun_apply (hcb_sub hx)⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hslice_fin hn, hslice_eq, hset, h1,
      Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hcb_sub, Real.volume_closedBall]
    exact ENNReal.div_self (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  exact (Filter.liminf_congr hev).trans (liminf_const (1 : ℝ≥0∞))

end Witness

end MeasureTheory
