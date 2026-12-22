module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.TranslationalTiling.UniformDensity

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Tiling and Fuglede's Lattice Tiling Theorem

Foundations of weak tiling of complements in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and
$\mathbb{R}$, together with Fuglede's lattice tiling theorem (`[Fug74]`), and positive/negative
witnesses (`[0, 1)^d`, `∅`, `{x}`, and `[0, 1) ∪ [2, 4)`).

## Main declarations

* `MeasureTheory.WeaklyTilesComplementWith`, `MeasureTheory.WeaklyTilesComplement`,
  `MeasureTheory.WeaklyTilesComplementRealWith`, `MeasureTheory.WeaklyTilesComplementReal`,
  `MeasureTheory.weaklyTilesComplementRealWith_iff_finOne`,
  `MeasureTheory.weaklyTilesComplementReal_iff_finOne`,
  `MeasureTheory.WeaklyTilesComplementWith.congr_ae`,
  `MeasureTheory.WeaklyTilesComplement.congr_ae`,
  `MeasureTheory.weaklyTilesComplement_congr_ae`,
  `MeasureTheory.WeaklyTilesComplementReal.congr_ae`,
  `MeasureTheory.WeaklyTilesComplement.vadd_iff`,
  `MeasureTheory.WeaklyTilesComplement.neg_iff`,
  `MeasureTheory.WeaklyTilesComplementReal.vadd_iff`,
  `MeasureTheory.WeaklyTilesComplementReal.neg_iff`,
  `MeasureTheory.WeaklyTilesComplement.volume_pos`,
  `MeasureTheory.WeaklyTilesComplementReal.volume_pos`
* `MeasureTheory.isSpectralPair_of_isAddFundamentalDomain_zLattice`,
  `MeasureTheory.isSpectralPair_of_tilesAtLevelAE_zLattice`,
  `MeasureTheory.isSpectralSet_of_tilesAtLevelAE_zLattice`,
  `MeasureTheory.isSpectralPairReal_of_tilesAtLevelAEReal_int`
* `MeasureTheory.weaklyTilesComplement_unitCubeIco`,
  `MeasureTheory.not_weaklyTilesComplement_empty`,
  `MeasureTheory.not_weaklyTilesComplement_singleton`,
  `MeasureTheory.not_weaklyTilesComplementReal_gappedSlab`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set
open scoped ENNReal Pointwise FourierTransform ContDiff
  InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Weak Tiling Definitions and Basic API -/

section WeakTilingDefs

private abbrev finOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma finOne_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private def finOneHomeo : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).symm

private def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma finOne_image_eq_preimage (S : Set ℝ) :
    finOne '' S = finOneMeasEquiv ⁻¹' S := by
  ext x; simp only [Set.mem_image, Set.mem_preimage, finOneMeasEquiv]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦ ⟨x 0, hx, finOne_ext rfl⟩⟩

private lemma measurable_finOne : Measurable finOne := finOneHomeo.continuous.measurable

/-- A Borel set $\Omega \subseteq \mathbb{R}^d$ **weakly tiles its complement with** a locally
finite Borel measure $\mu$ if $\mu\{y : x - y \in \Omega\} = \mathbf{1}_{\Omega^c}(x)$ for
Lebesgue-almost every $x \in \mathbb{R}^d$. -/
def WeaklyTilesComplementWith {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ IsFiniteMeasureOnCompacts μ ∧
    ∀ᵐ x ∂volume, μ {y | x - y ∈ Ω} = Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x

lemma weaklyTilesComplementWith_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplementWith Ω μ = (MeasurableSet Ω ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ᵐ x ∂volume, μ {y | x - y ∈ Ω} = Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := by rfl

@[simp, grind =] lemma weaklyTilesComplementWith_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    WeaklyTilesComplementWith Ω μ ↔ MeasurableSet Ω ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ᵐ x ∂volume, μ {y | x - y ∈ Ω} = Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := Iff.rfl

section Projections
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}

lemma WeaklyTilesComplementWith.measurableSet (h : WeaklyTilesComplementWith Ω μ) :
    MeasurableSet Ω := h.1

lemma WeaklyTilesComplementWith.isFiniteMeasureOnCompacts
    (h : WeaklyTilesComplementWith Ω μ) : IsFiniteMeasureOnCompacts μ := h.2.1

lemma WeaklyTilesComplementWith.ae_measure_eq (h : WeaklyTilesComplementWith Ω μ) :
    ∀ᵐ x ∂volume, μ {y | x - y ∈ Ω} = Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := h.2.2

end Projections

/-- A Borel set $\Omega \subseteq \mathbb{R}^d$ **weakly tiles its complement** if there exists
a locally finite Borel measure $\mu$ witnessing `WeaklyTilesComplementWith Ω μ`. -/
def WeaklyTilesComplement {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ, WeaklyTilesComplementWith Ω μ

lemma weaklyTilesComplement_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplement Ω = ∃ μ, WeaklyTilesComplementWith Ω μ := by rfl

@[simp, grind =] lemma weaklyTilesComplement_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    WeaklyTilesComplement Ω ↔ ∃ μ, WeaklyTilesComplementWith Ω μ := Iff.rfl

/-- A Borel set $E \subseteq \mathbb{R}$ **weakly tiles its complement with** a locally finite
Borel measure $\mu$ on $\mathbb{R}$ if $\mu\{y : x - y \in E\} = \mathbf{1}_{E^c}(x)$ for
almost every $x \in \mathbb{R}$. -/
def WeaklyTilesComplementRealWith (E : Set ℝ) (μ : Measure ℝ) : Prop :=
  MeasurableSet E ∧ IsFiniteMeasureOnCompacts μ ∧
    ∀ᵐ x ∂volume, μ {y | x - y ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x

lemma weaklyTilesComplementRealWith_def (E : Set ℝ) (μ : Measure ℝ) :
    WeaklyTilesComplementRealWith E μ = (MeasurableSet E ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ᵐ x ∂volume, μ {y | x - y ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := by rfl

@[simp, grind =] lemma weaklyTilesComplementRealWith_iff {E : Set ℝ} {μ : Measure ℝ} :
    WeaklyTilesComplementRealWith E μ ↔ MeasurableSet E ∧ IsFiniteMeasureOnCompacts μ ∧
      ∀ᵐ x ∂volume, μ {y | x - y ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := Iff.rfl

section RealProjections
variable {E : Set ℝ} {μ : Measure ℝ}

lemma WeaklyTilesComplementRealWith.measurableSet (h : WeaklyTilesComplementRealWith E μ) :
    MeasurableSet E := h.1

lemma WeaklyTilesComplementRealWith.isFiniteMeasureOnCompacts
    (h : WeaklyTilesComplementRealWith E μ) : IsFiniteMeasureOnCompacts μ := h.2.1

lemma WeaklyTilesComplementRealWith.ae_measure_eq (h : WeaklyTilesComplementRealWith E μ) :
    ∀ᵐ x ∂volume, μ {y | x - y ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := h.2.2

end RealProjections

/-- A Borel set $E \subseteq \mathbb{R}$ **weakly tiles its complement** if there exists a
locally finite Borel measure $\mu$ on $\mathbb{R}$ witnessing
`WeaklyTilesComplementRealWith E μ`. -/
def WeaklyTilesComplementReal (E : Set ℝ) : Prop :=
  ∃ μ, WeaklyTilesComplementRealWith E μ

lemma weaklyTilesComplementReal_def (E : Set ℝ) :
    WeaklyTilesComplementReal E = ∃ μ, WeaklyTilesComplementRealWith E μ := by rfl

@[simp, grind =] lemma weaklyTilesComplementReal_iff {E : Set ℝ} :
    WeaklyTilesComplementReal E ↔ ∃ μ, WeaklyTilesComplementRealWith E μ := Iff.rfl

private lemma preimage_finOne_sub_mem (E : Set ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    finOne ⁻¹' {y | x - y ∈ finOne '' E} = {t : ℝ | x 0 - t ∈ E} := by
  ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ht ↦ ⟨x 0 - t, ht, finOne_ext rfl⟩⟩
  have h0 : s = x 0 - t := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  exact h0 ▸ hs

/-- Equivalence between `WeaklyTilesComplementRealWith E μ` and `WeaklyTilesComplementWith`
along the isometric embedding $t \mapsto (t)$ into $\mathbb{R}^1$. -/
theorem weaklyTilesComplementRealWith_iff_finOne (E : Set ℝ) (μ : Measure ℝ) :
    WeaklyTilesComplementRealWith E μ ↔
      WeaklyTilesComplementWith ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E)
        (μ.map (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) := by
  have himg := finOne_image_eq_preimage E
  have hmeas_iff : MeasurableSet (finOne '' E) ↔ MeasurableSet E :=
    himg ▸ finOneMeasEquiv.measurableSet_preimage
  have hmp := volume_preserving_finOneMeasEquiv
  have hind : ∀ x : EuclideanSpace ℝ (Fin 1), (finOne '' E)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (finOneMeasEquiv x) := fun x ↦ by rw [himg]; rfl
  rw [weaklyTilesComplementRealWith_iff, weaklyTilesComplementWith_iff]
  refine ⟨fun ⟨hmeas, hfin, hae⟩ ↦ ?_, fun ⟨hmeas', hfin', hae'⟩ ↦ ?_⟩
  · have hmeas' := hmeas_iff.mpr hmeas
    refine ⟨hmeas', ⟨fun K hK ↦ by
      rw [Measure.map_apply measurable_finOne hK.measurableSet]
      exact (finOneHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
    have hm : MeasurableSet {y | x - y ∈ finOne '' E} :=
      hmeas'.preimage (measurable_const.sub measurable_id)
    change (μ.map finOne) {y | x - y ∈ finOne '' E} = _
    rw [Measure.map_apply measurable_finOne hm, preimage_finOne_sub_mem, hind]
    exact hx
  · refine ⟨hmeas_iff.mp hmeas', ⟨fun K hK ↦ ?_⟩, ?_⟩
    · have hK' : IsCompact (finOne '' K) := hK.image finOneHomeo.continuous
      rw [show K = finOne ⁻¹' (finOne '' K) from (finOneHomeo.injective.preimage_image K).symm,
        ← Measure.map_apply measurable_finOne hK'.measurableSet]
      exact hK'.measure_lt_top
    · filter_upwards [hmp.symm.quasiMeasurePreserving.ae hae'] with t ht
      have hm : MeasurableSet {y | finOneMeasEquiv.symm t - y ∈ finOne '' E} :=
        hmeas'.preimage (measurable_const.sub measurable_id)
      change (μ.map finOne) {y | finOneMeasEquiv.symm t - y ∈ finOne '' E} = _ at ht
      rw [Measure.map_apply measurable_finOne hm, preimage_finOne_sub_mem, hind,
        finOneMeasEquiv.apply_symm_apply] at ht
      exact ht

/-- Equivalence between `WeaklyTilesComplementReal E` and `WeaklyTilesComplement` in
dimension $1$. -/
theorem weaklyTilesComplementReal_iff_finOne (E : Set ℝ) :
    WeaklyTilesComplementReal E ↔
      WeaklyTilesComplement ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E) := by
  rw [weaklyTilesComplementReal_iff, weaklyTilesComplement_iff]
  refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ.map finOne, (weaklyTilesComplementRealWith_iff_finOne E μ).mp hμ⟩,
    fun ⟨ν, hν⟩ ↦ ⟨ν.map finOneMeasEquiv, (weaklyTilesComplementRealWith_iff_finOne E _).mpr ?_⟩⟩
  have hcomp : (ν.map finOneMeasEquiv).map finOne = ν := by
    rw [Measure.map_map measurable_finOne finOneMeasEquiv.measurable]
    convert Measure.map_id (μ := ν) using 2; ext x i; fin_cases i; rfl
  rwa [hcomp]

private lemma measure_sub_mem_ae_zero_of_volume_zero {d : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : IsFiniteMeasureOnCompacts μ) (hΔ : MeasurableSet Δ) (hvol : volume Δ = 0) :
    ∀ᵐ x ∂volume, μ {y | x - y ∈ Δ} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | p.1 - p.2 ∈ Δ}
  have hS : MeasurableSet S := hΔ.preimage (measurable_fst.sub measurable_snd)
  have hK_null : ∀ K : ℕ, ∀ᵐ x ∂volume, μ ({y | x - y ∈ Δ} ∩ closedBall 0 K) = 0 := fun K ↦ by
    let νK := μ.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) K)
    have : IsFiniteMeasure νK :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall 0 K).measure_lt_top⟩
    have hlhs : (∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂νK ∂volume) =
        ∫⁻ x, νK {y | x - y ∈ Δ} ∂volume := lintegral_congr fun x ↦ by
      have hm : MeasurableSet {y | x - y ∈ Δ} := hΔ.preimage (measurable_const.sub measurable_id)
      rw [show (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          {y | x - y ∈ Δ}.indicator (fun _ ↦ 1) from rfl, lintegral_indicator hm, setLIntegral_one]
    have hrhs : (∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume ∂νK) = 0 :=
      (lintegral_eq_zero_iff'
          ((measurable_const.indicator hS).lintegral_prod_left'.aemeasurable)).mpr
        (ae_of_all νK fun y ↦ by
          have hm : MeasurableSet {x | x - y ∈ Δ} :=
            hΔ.preimage (measurable_id.sub measurable_const)
          have hsub : {x | x - y ∈ Δ} = y +ᵥ Δ := by
            ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
          change (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume) = 0
          rw [show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
              {x | x - y ∈ Δ}.indicator (fun _ ↦ 1) from rfl,
            lintegral_indicator hm, setLIntegral_one, hsub, measure_vadd, hvol])
    have hswap : (∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂νK ∂volume) =
        ∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume ∂νK :=
      lintegral_lintegral_swap (f := fun x y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y))
        (measurable_const.indicator hS).aemeasurable
    have hzero := (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mp
      (hlhs.symm.trans (hswap.trans hrhs))
    filter_upwards [hzero] with x hx
    exact (Measure.restrict_apply (hΔ.preimage (measurable_const.sub measurable_id))).symm.trans hx
  filter_upwards [ae_all_iff.mpr hK_null] with x hx
  rw [show {y | x - y ∈ Δ} = ⋃ K : ℕ, {y | x - y ∈ Δ} ∩ closedBall 0 K by
    ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hy ↦ ⟨⌈‖y‖⌉₊, hy, Nat.le_ceil _⟩, fun ⟨_, hy, _⟩ ↦ hy⟩]
  exact measure_iUnion_null hx

/-- Null-set modification preserves `WeaklyTilesComplementWith`. -/
theorem WeaklyTilesComplementWith.congr_ae {d : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : WeaklyTilesComplementWith Ω μ) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    WeaklyTilesComplementWith Ω' μ := by
  obtain ⟨hmeas₀, hfin, hae₀⟩ := weaklyTilesComplementWith_iff.mp h
  refine weaklyTilesComplementWith_iff.mpr ⟨hmeas, hfin, ?_⟩
  have hΔ_vol : volume (symmDiff Ω Ω') = 0 := by
    rw [ae_eq_set] at hae; exact measure_union_null hae.1 hae.2
  have hΔ_ae := measure_sub_mem_ae_zero_of_volume_zero hfin (hmeas₀.symmDiff hmeas) hΔ_vol
  have hcompl_ae : Ωᶜ =ᵐ[volume] Ω'ᶜ :=
    ae_eq_set.mpr ⟨by simpa [Set.sdiff_eq_compl_inter] using (ae_eq_set.mp hae).2,
      by simpa [Set.sdiff_eq_compl_inter] using (ae_eq_set.mp hae).1⟩
  filter_upwards [hae₀, hΔ_ae, hcompl_ae] with x hx hΔx hcx
  have hset : {y | x - y ∈ Ω} =ᵐ[μ] {y | x - y ∈ Ω'} :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hy ↦ Or.inl hy) hΔx,
      measure_mono_null (fun _ hy ↦ Or.inr hy) hΔx⟩
  rw [← measure_congr hset, hx]
  by_cases h1 : x ∈ Ωᶜ <;> simp [h1, hcx.mp, mt hcx.mpr]

/-- Null-set modification preserves `WeaklyTilesComplement`. -/
theorem WeaklyTilesComplement.congr_ae {d : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} (h : WeaklyTilesComplement Ω)
    (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') : WeaklyTilesComplement Ω' :=
  let ⟨μ, hμ⟩ := h; ⟨μ, hμ.congr_ae hmeas hae⟩

/-- Two Borel sets coinciding almost everywhere weakly tile their complements simultaneously. -/
theorem weaklyTilesComplement_congr_ae {d : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    WeaklyTilesComplement Ω ↔ WeaklyTilesComplement Ω' :=
  ⟨fun h ↦ h.congr_ae hmeas' hae, fun h ↦ h.congr_ae hmeas hae.symm⟩

/-- Null-set modification preserves `WeaklyTilesComplementReal`. -/
theorem WeaklyTilesComplementReal.congr_ae {E E' : Set ℝ}
    (h : WeaklyTilesComplementReal E) (hmeas : MeasurableSet E') (hae : E =ᵐ[volume] E') :
    WeaklyTilesComplementReal E' := by
  rw [weaklyTilesComplementReal_iff_finOne] at h ⊢
  rw [finOne_image_eq_preimage E']
  refine h.congr_ae (finOneMeasEquiv.measurableSet_preimage.mpr hmeas) ?_
  rw [finOne_image_eq_preimage E]
  exact volume_preserving_finOneMeasEquiv.quasiMeasurePreserving.preimage_ae_eq hae

private lemma WeaklyTilesComplement.vadd {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : WeaklyTilesComplement Ω) (a : EuclideanSpace ℝ (Fin d)) :
    WeaklyTilesComplement (a +ᵥ Ω) := by
  obtain ⟨μ, hmeas, hfin, hae⟩ := h
  refine ⟨μ, hmeas.const_vadd a, hfin, ?_⟩
  filter_upwards [(measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) a).quasiMeasurePreserving.ae hae] with x hx
  have hset : {y | x - y ∈ a +ᵥ Ω} = {y | (x - a) - y ∈ Ω} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun h1 ↦ by convert h1 using 1; abel, fun h1 ↦ by convert h1 using 1; abel⟩
  have hind : (a +ᵥ Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - a) := by
    have hmem : x ∈ a +ᵥ Ω ↔ x - a ∈ Ω := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases hxmem : x ∈ a +ᵥ Ω <;> simp [hxmem, hmem.mp, mt hmem.mpr]
  rwa [hset, hind]

/-- Translation invariance of `WeaklyTilesComplement`. -/
theorem WeaklyTilesComplement.vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplement (a +ᵥ Ω) ↔ WeaklyTilesComplement Ω :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

private lemma WeaklyTilesComplement.neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : WeaklyTilesComplement Ω) : WeaklyTilesComplement (-Ω) := by
  obtain ⟨μ, hmeas, hfin, hae⟩ := h
  refine ⟨μ.map Neg.neg, hmeas.neg, ⟨fun K hK ↦ by
    rw [Measure.map_apply measurable_neg hK.measurableSet]; exact hK.neg.measure_lt_top⟩, ?_⟩
  have hneg_mp :
      MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → _) volume volume :=
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).measurePreserving
  filter_upwards [hneg_mp.quasiMeasurePreserving.ae hae] with x hx
  have hm : MeasurableSet {y | x - y ∈ -Ω} :=
    hmeas.neg.preimage (measurable_const.sub measurable_id)
  have hset : Neg.neg ⁻¹' {y | x - y ∈ -Ω} = {z | (-x) - z ∈ Ω} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_neg]
    exact ⟨fun h1 ↦ by convert h1 using 1; abel, fun h1 ↦ by convert h1 using 1; abel⟩
  have hind : (-Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-x) := by
    by_cases hxmem : -x ∈ Ω <;> simp [Set.mem_neg, hxmem]
  rw [Measure.map_apply measurable_neg hm, hset, hind]
  exact hx

/-- Reflection invariance of `WeaklyTilesComplement`. -/
theorem WeaklyTilesComplement.neg_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    WeaklyTilesComplement (-Ω) ↔ WeaklyTilesComplement Ω :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Translation invariance of `WeaklyTilesComplementReal`. -/
theorem WeaklyTilesComplementReal.vadd_iff (a : ℝ) (E : Set ℝ) :
    WeaklyTilesComplementReal (a +ᵥ E) ↔ WeaklyTilesComplementReal E := by
  rw [weaklyTilesComplementReal_iff_finOne, weaklyTilesComplementReal_iff_finOne]
  have himg : finOne '' (a +ᵥ E) = finOne a +ᵥ (finOne '' E) := by
    ext x; simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨-a + t, by simpa using ht, finOne_ext (by simp)⟩,
      fun ⟨s, hs, hseq⟩ ↦ ⟨x 0, ?_, finOne_ext rfl⟩⟩
    have h0 : s = -a + x 0 := by
      simpa [PiLp.add_apply, PiLp.neg_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hseq
    exact h0 ▸ hs
  rw [himg, WeaklyTilesComplement.vadd_iff]

/-- Reflection invariance of `WeaklyTilesComplementReal`. -/
theorem WeaklyTilesComplementReal.neg_iff (E : Set ℝ) :
    WeaklyTilesComplementReal (-E) ↔ WeaklyTilesComplementReal E := by
  rw [weaklyTilesComplementReal_iff_finOne, weaklyTilesComplementReal_iff_finOne]
  have himg : finOne '' (-E) = -(finOne '' E) := by
    ext x; simp only [Set.mem_image, Set.mem_neg]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨-t, by simpa using ht, finOne_ext (by simp)⟩,
      fun ⟨s, hs, hseq⟩ ↦ ⟨x 0, ?_, finOne_ext rfl⟩⟩
    have h0 : s = -x 0 := by
      simpa [PiLp.neg_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hseq
    exact h0 ▸ hs
  rw [himg, WeaklyTilesComplement.neg_iff]

/-- Every set that weakly tiles its complement has strictly positive Lebesgue measure. -/
theorem WeaklyTilesComplement.volume_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : WeaklyTilesComplement Ω) : 0 < volume Ω := by
  obtain ⟨μ, hmeas, hfin, hae⟩ := h
  by_contra hle
  have hvol0 : volume Ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hc_univ : Ωᶜ =ᵐ[volume] Set.univ :=
    ae_eq_set.mpr ⟨by simp, by simpa [Set.sdiff_eq_compl_inter] using hvol0⟩
  have hbot : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), False := by
    filter_upwards [hae, measure_sub_mem_ae_zero_of_volume_zero (d := d) hfin hmeas hvol0,
      hc_univ] with x hx h0 hcx
    have h1 : μ {y | x - y ∈ Ω} = 1 := by simpa [hcx.mpr (Set.mem_univ x)] using hx
    have : (0 : ℝ≥0∞) = 1 := h0.symm.trans h1
    norm_num at this
  exact hbot.exists.elim fun _ ↦ id

/-- Every set $E \subseteq \mathbb{R}$ that weakly tiles its complement has strictly positive
Lebesgue measure. -/
theorem WeaklyTilesComplementReal.volume_pos {E : Set ℝ}
    (h : WeaklyTilesComplementReal E) : 0 < volume E := by
  rw [weaklyTilesComplementReal_iff_finOne] at h
  have hpos := h.volume_pos
  rwa [finOne_image_eq_preimage, volume_preserving_finOneMeasEquiv.measure_preimage_emb
    finOneMeasEquiv.measurableEmbedding] at hpos

end WeakTilingDefs

/-! ### 2. Fuglede's Lattice Tiling Theorem (`[Fug74]`) -/

section FugledeLattice

private lemma expChar_zLatticeVec_zLatticeVec {d : ℕ} (k m : Fin d → ℤ) :
    expChar (zLatticeVec k) (zLatticeVec m) = 1 := by
  rw [expChar_def, PiLp.inner_apply]
  have hint : (∑ i : Fin d, inner ℝ (zLatticeVec k i) (zLatticeVec m i)) =
      ((∑ i : Fin d, k i * m i : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp [zLatticeVec_apply, mul_comm]
  rw [hint, Complex.exp_eq_one_iff]
  exact ⟨-(∑ i : Fin d, k i * m i), by push_cast; ring⟩

private lemma unique_of_tsum_indicator_one_eq_one {ι : Type*} {p : ι → Prop}
    [∀ i, Decidable (p i)] (hsumm : Summable fun i ↦ if p i then (1 : ℝ) else 0)
    (hsum : (∑' i, if p i then (1 : ℝ) else 0) = 1) : ∃! i, p i := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, p i := by
    by_contra hnone; push Not at hnone
    have hz : (∑' i, if p i then (1 : ℝ) else 0) = 0 :=
      (tsum_congr fun i ↦ ite_eq_right_iff.mpr fun hi ↦ absurd hi (hnone i)).trans tsum_zero
    linarith
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hle := hsumm.sum_le_tsum ({i₀, i} : Finset ι) fun j _ ↦ by split_ifs <;> norm_num
  rw [Finset.sum_pair (Ne.symm hne), hsum] at hle
  simp [hi₀, hi] at hle; linarith

/-- **Fuglede `[Fug74]`**: if a measurable set $\Omega \subseteq \mathbb{R}^d$ tiles
$\mathbb{R}^d$ almost everywhere at level $1$ by $\mathbb{Z}^d$, then $\mathrm{vol}(\Omega) = 1$
and $(\mathrm{vol}|_\Omega, \mathbb{Z}^d)$ is a spectral pair. -/
theorem isSpectralPair_of_tilesAtLevelAE_zLattice {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (htile : TilesAtLevelAE (Ω.indicator 1) (Set.range (zLatticeVec (d := d))) 1) :
    volume Ω = 1 ∧ IsSpectralPair (volume.restrict Ω) (Set.range (zLatticeVec (d := d))) := by
  classical
  have hdens := hasUniformDensity_of_tilesAtLevelAE
    (measurable_const.indicator hmeas).aestronglyMeasurable
    (ae_of_all volume fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (Set.countable_range _) htile
  have huniq : (∫⁻ x, ENNReal.ofReal (Ω.indicator 1 x) ∂volume)⁻¹.toReal = 1 :=
    hdens.unique (hasUniformDensity_range_zLatticeVec d)
  have hlint : (∫⁻ x, ENNReal.ofReal (Ω.indicator 1 x) ∂volume) = volume Ω := by
    rw [show (fun x ↦ ENNReal.ofReal (Ω.indicator 1 x)) = Ω.indicator fun _ ↦ (1 : ℝ≥0∞) from
      funext fun x ↦ by by_cases hx : x ∈ Ω <;> simp [hx], lintegral_indicator hmeas,
      setLIntegral_one]
  rw [hlint] at huniq
  have hvol : volume Ω = 1 := ENNReal.inv_eq_one.mp <| by
    have hne0 : (volume Ω)⁻¹ ≠ 0 := fun h ↦ by simp [h] at huniq
    have hne_top : (volume Ω)⁻¹ ≠ ⊤ := fun h ↦ by simp [h] at huniq
    rw [← ENNReal.ofReal_toReal hne_top, huniq, ENNReal.ofReal_one]
  refine ⟨hvol, ?_⟩
  have hprob : IsProbabilityMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCubeIco d)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
  obtain ⟨b, hb⟩ :=
    (isSpectralPair_iff_exists_hilbertBasis ν (Set.range (zLatticeVec (d := d)))).mp
      (isSpectralPair_restrict_unitCubeIco d)
  let u : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator (expChar ξ)
  let P : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∑' m : Fin d → ℤ, u (y + zLatticeVec m)
  let e : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) :=
    Equiv.ofInjective zLatticeVec (zLatticeVec_injective d)
  have hP_ae : ∀ᵐ y ∂volume, ∃! m : Fin d → ℤ, y + zLatticeVec m ∈ Ω := by
    filter_upwards [htile] with y ⟨hsumm, hsum⟩
    let eneg : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) :=
      (Equiv.neg (Fin d → ℤ)).trans e
    have hfun : (fun m : Fin d → ℤ ↦ Ω.indicator 1 (y - (eneg m).val)) =
        fun m : Fin d → ℤ ↦ if y + zLatticeVec m ∈ Ω then (1 : ℝ) else 0 := funext fun m ↦ by
      change Ω.indicator 1 (y - zLatticeVec (-m)) = _
      rw [zLatticeVec_neg, sub_neg_eq_add]
      by_cases hm : y + zLatticeVec m ∈ Ω <;> simp [hm]
    rw [← eneg.summable_iff, Function.comp_def, hfun] at hsumm
    rw [← eneg.tsum_eq, hfun] at hsum
    exact unique_of_tsum_indicator_one_eq_one hsumm hsum
  have hP_norm : ∀ᵐ y ∂volume, ‖P y‖ = 1 := hP_ae.mono fun y ⟨m₀, hm₀, huniq_m⟩ ↦ by
    have htsum : P y = u (y + zLatticeVec m₀) := tsum_eq_single m₀ fun m hm ↦
      Set.indicator_of_notMem (fun hmem ↦ hm (huniq_m m hmem)) _
    rw [htsum, show u (y + zLatticeVec m₀) = expChar ξ (y + zLatticeVec m₀) from
      Set.indicator_of_mem hm₀ _, norm_expChar]
  let Bbox : ℕ → Finset (Fin d → ℤ) := fun n ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hP_meas : AEStronglyMeasurable P ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n (y : EuclideanSpace ℝ (Fin d)) ↦ ∑ m ∈ Bbox n, u (y + zLatticeVec m))
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
        ((measurable_expChar ξ).indicator hmeas).comp
          (measurable_id.add measurable_const) |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae hP_ae] with y ⟨m₀, _, huniq_m⟩
    refine tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨∑ i : Fin d, (m₀ i).natAbs, fun n hn ↦ ?_⟩)
    have hm₀_mem : m₀ ∈ Bbox n := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| by
      have hi := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hn
      exact ⟨by omega, by omega⟩
    dsimp only
    rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ Set.indicator_of_notMem
        (fun hmem ↦ hm (huniq_m m hmem)) _) (fun hnm ↦ absurd hm₀_mem hnm)]
    change (∑' m, u (y + zLatticeVec m)) = _
    rw [tsum_eq_single m₀ fun m hm ↦ Set.indicator_of_notMem (fun hmem ↦ hm (huniq_m m hmem)) _]
  have hP_memLp : MemLp P 2 ν :=
    MemLp.of_bound hP_meas 1 (ae_restrict_of_ae (hP_norm.mono fun _ h ↦ h.le))
  let PLp : Lp ℂ 2 ν := hP_memLp.toLp P
  have hPLp_norm : ‖PLp‖ ^ 2 = 1 := by
    have h1 : eLpNorm P 2 ν = eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) 2 ν :=
      eLpNorm_congr_norm_ae hP_meas aestronglyMeasurable_const
        (ae_restrict_of_ae (hP_norm.mono fun y hy ↦ by simp [hy]))
    rw [Lp.norm_def, eLpNorm_congr_ae hP_memLp.coeFn_toLp, h1,
      eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero ν)]
    simp [ν]
  have hinner : ∀ k : Fin d → ℤ,
      ⟪b (e k), PLp⟫_ℂ = fourierMeasure (volume.restrict Ω) (ξ - zLatticeVec k) := fun k ↦ by
    let F : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
      expChar (ξ - zLatticeVec k) x * Ω.indicator (fun _ ↦ (1 : ℂ)) x
    have h1 : ⟪b (e k), PLp⟫_ℂ = ∫ y in unitCubeIco d, ∑' m : Fin d → ℤ, F (y + zLatticeVec m) := by
      rw [hb (e k), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [expCharLp_ae_eq ν (e k).val, hP_memLp.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2, RCLike.inner_apply, ← Complex.star_def, star_expChar, mul_comm]
      dsimp only [P]; rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : y + zLatticeVec m ∈ Ω
      · have hlat : expChar (-zLatticeVec k) y = expChar (-zLatticeVec k) (y + zLatticeVec m) := by
          rw [expChar_add_right, ← zLatticeVec_neg, expChar_zLatticeVec_zLatticeVec, mul_one]
        dsimp only [u, F]
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, mul_one]
        change expChar (-zLatticeVec k) y * expChar ξ (y + zLatticeVec m) = _
        rw [hlat, ← expChar_add_left, neg_add_eq_sub]
      · simp [u, F, hm]
    have hu_int :
        ∑' m : Fin d → ℤ, ∫⁻ y in unitCubeIco d, ‖F (y + zLatticeVec m)‖ₑ ∂volume ≠ ⊤ := by
      have hterm : ∀ m : Fin d → ℤ, (∫⁻ y in unitCubeIco d, ‖F (y + zLatticeVec m)‖ₑ ∂volume) =
          ∫⁻ y in unitCubeIco d, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y + zLatticeVec m) :=
        fun m ↦ lintegral_congr fun y ↦ by
          by_cases hm : y + zLatticeVec m ∈ Ω <;> simp [F, hm, ← ofReal_norm, norm_expChar]
      simp_rw [hterm]
      let f_ind : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := Ω.indicator fun _ ↦ 1
      have hf_dom := (isAddFundamentalDomain_unitCubeIco d).lintegral_eq_tsum'' f_ind
      have heq_z : (∑' m : Fin d → ℤ, ∫⁻ y in unitCubeIco d, f_ind (y + zLatticeVec m) ∂volume) =
          ∑' g : zLattice d, ∫⁻ y in unitCubeIco d, f_ind (g +ᵥ y) ∂volume := by
        rw [← (zLatticeEquiv d).tsum_eq]
        refine tsum_congr fun m ↦ lintegral_congr fun y ↦ ?_
        change f_ind (y + zLatticeVec m) = f_ind (zLatticeVec m + y); rw [add_comm]
      rw [heq_z, ← hf_dom, lintegral_indicator hmeas, setLIntegral_one, hvol]
      exact ENNReal.one_ne_top
    have h2 : (∫ y in unitCubeIco d, ∑' m : Fin d → ℤ, F (y + zLatticeVec m)) =
        ∑' m : Fin d → ℤ, ∫ y in unitCubeIco d, F (y + zLatticeVec m) :=
      integral_tsum (fun m ↦ ((measurable_expChar _).mul (measurable_const.indicator hmeas)).comp
        (measurable_id.add measurable_const) |>.aestronglyMeasurable.restrict) hu_int
    have hF_int : Integrable F volume := Integrable.mono'
      ((integrableOn_const (C := (1 : ℝ))
        (hs := by rw [hvol]; exact ENNReal.one_ne_top)).integrable_indicator hmeas)
      ((measurable_expChar _).mul (measurable_const.indicator hmeas)).aestronglyMeasurable
      (ae_of_all volume fun x ↦ by by_cases hx : x ∈ Ω <;> simp [F, hx, norm_expChar])
    have h3 : (∑' m : Fin d → ℤ, ∫ y in unitCubeIco d, F (y + zLatticeVec m)) = ∫ x, F x := by
      rw [(isAddFundamentalDomain_unitCubeIco d).integral_eq_tsum'' F hF_int,
        ← (zLatticeEquiv d).tsum_eq]
      exact tsum_congr fun m ↦ setIntegral_congr_fun (measurableSet_unitCubeIco d) fun y _ ↦
        congrArg F (add_comm y (zLatticeVec m))
    have h4 : ∫ x, F x = fourierMeasure (volume.restrict Ω) (ξ - zLatticeVec k) := by
      rw [fourierMeasure_def, ← setIntegral_univ]
      have hF_ind : ∀ x, F x = Ω.indicator (expChar (ξ - zLatticeVec k)) x := fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [F, hx]
      simp_rw [hF_ind, setIntegral_indicator hmeas, Set.univ_inter]
    exact h1.trans (h2.trans (h3.trans h4))
  have hparseval := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner PLp PLp)
  have hterm : ∀ l : Set.range (zLatticeVec (d := d)),
      (⟪PLp, b l⟫_ℂ * ⟪b l, PLp⟫_ℂ).re = ‖⟪b l, PLp⟫_ℂ‖ ^ 2 := fun l ↦ by
    rw [← inner_conj_symm PLp (b l), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm_inner : (⟪PLp, PLp⟫_ℂ).re = 1 := by
    have hn := @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ PLp
    rwa [hPLp_norm, eq_comm] at hn
  simp only [Complex.reCLM_apply, hterm, hnorm_inner] at hparseval
  have hsum_neg : (∑' l : Set.range (zLatticeVec (d := d)),
      ‖fourierMeasure (volume.restrict Ω) (ξ + l.val)‖ ^ 2) =
      ∑' k : Fin d → ℤ, ‖⟪b (e k), PLp⟫_ℂ‖ ^ 2 := by
    let eneg : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) := (Equiv.neg (Fin d → ℤ)).trans e
    rw [← eneg.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    change ‖fourierMeasure (volume.restrict Ω) (ξ + zLatticeVec (-k))‖ ^ 2 = _
    rw [zLatticeVec_neg, ← sub_eq_add_neg, hinner k]
  rw [spectralSum_def, hsum_neg, e.tsum_eq (fun l ↦ ‖⟪b l, PLp⟫_ℂ‖ ^ 2)]
  exact hparseval.tsum_eq

/-- **Fuglede `[Fug74]`** (fundamental domain version): if $\Omega \subseteq \mathbb{R}^d$ is a
measurable additive fundamental domain for $\mathbb{Z}^d$ of measure $1$, then
$(\mathrm{vol}|_\Omega, \mathbb{Z}^d)$ is a spectral pair. -/
theorem isSpectralPair_of_isAddFundamentalDomain_zLattice {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω) (_ : volume Ω = 1)
    (hfund : IsAddFundamentalDomain (zLattice d) Ω volume) :
    IsSpectralPair (volume.restrict Ω) (Set.range (zLatticeVec (d := d))) := by
  have htile : TilesAtLevelAE (Ω.indicator 1) (Set.range (zLatticeVec (d := d))) 1 := by
    rw [tilesAtLevelAE_iff]
    let e : (Fin d → ℤ) ≃ Set.range (zLatticeVec (d := d)) :=
      Equiv.ofInjective zLatticeVec (zLatticeVec_injective d)
    let Over := ⋃ m₁ : Fin d → ℤ, ⋃ m₂ : Fin d → ℤ, ⋃ (_ : m₁ ≠ m₂),
      ((-zLatticeVec m₁) +ᵥ Ω) ∩ ((-zLatticeVec m₂) +ᵥ Ω)
    have hOver : volume Over = 0 :=
      measure_iUnion_null fun m₁ ↦ measure_iUnion_null fun m₂ ↦ measure_iUnion_null fun hne ↦ by
        have hdisj : AEDisjoint volume
            ((-(zLatticeEquiv d m₁) : zLattice d) +ᵥ Ω)
            ((-(zLatticeEquiv d m₂) : zLattice d) +ᵥ Ω) :=
          hfund.aedisjoint fun heq ↦ hne (zLatticeVec_injective d
            (neg_injective (congrArg Subtype.val heq)))
        exact hdisj
    have hOver_ae : ∀ᵐ x ∂volume, x ∉ Over := ae_iff.mpr (by simpa using hOver)
    filter_upwards [hfund.ae_covers, hOver_ae] with x ⟨⟨_, m₀, hm₀⟩, hx₀⟩ hnot
    have hx₀_add : zLatticeVec m₀ + x ∈ Ω := by simpa [← hm₀] using hx₀
    have huniq : ∀ s : Set.range (zLatticeVec (d := d)), x - s.val ∈ Ω → s = e (-m₀) := by
      rintro ⟨_, m, rfl⟩ hm; by_contra hne
      have hne_m : m₀ ≠ -m := fun heq ↦
        hne (Subtype.ext (congrArg zLatticeVec (neg_eq_iff_eq_neg.mpr heq).symm))
      exact hnot (Set.mem_iUnion.mpr ⟨m₀, Set.mem_iUnion.mpr ⟨-m, Set.mem_iUnion.mpr ⟨hne_m,
        by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hx₀_add,
        by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, zLatticeVec_neg, sub_eq_add_neg,
          add_comm] using hm⟩⟩⟩)
    refine ⟨summable_of_ne_finset_zero (s := {e (-m₀)}) fun s hs ↦
      Set.indicator_of_notMem (fun hm ↦ hs (Finset.mem_singleton.mpr (huniq s hm))) _, ?_⟩
    have hx₀' : x - (e (-m₀)).val ∈ Ω := by
      change x - zLatticeVec (-m₀) ∈ Ω; rwa [zLatticeVec_neg, sub_neg_eq_add, add_comm]
    rw [tsum_eq_single (e (-m₀)) fun s hs ↦ Set.indicator_of_notMem
      (fun hm ↦ hs (huniq s hm)) _, Set.indicator_of_mem hx₀']; rfl
  exact (isSpectralPair_of_tilesAtLevelAE_zLattice hmeas htile).2

/-- **Fuglede `[Fug74]`** (spectral set version): if a measurable set
$\Omega \subseteq \mathbb{R}^d$ tiles $\mathbb{R}^d$ almost everywhere at level $1$ by
$\mathbb{Z}^d$, then $\Omega$ is a spectral set. -/
theorem isSpectralSet_of_tilesAtLevelAE_zLattice {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (htile : TilesAtLevelAE (Ω.indicator 1) (Set.range (zLatticeVec (d := d))) 1) :
    IsSpectralSet Ω := by
  obtain ⟨hvol, hpair⟩ := isSpectralPair_of_tilesAtLevelAE_zLattice hmeas htile
  rw [isSpectralSet_iff, hvol, inv_one, one_smul]
  exact ⟨hmeas, zero_lt_one, ENNReal.one_lt_top, _, hpair⟩

/-- **Fuglede `[Fug74]`** (1D version): if a measurable set $E \subseteq \mathbb{R}$ tiles
$\mathbb{R}$ almost everywhere at level $1$ by $\mathbb{Z}$, then $\mathrm{vol}(E) = 1$ and
$(\mathrm{vol}|_E, \mathbb{Z})$ is a spectral pair in $\mathbb{R}^1$. -/
theorem isSpectralPairReal_of_tilesAtLevelAEReal_int {E : Set ℝ}
    (hmeas : MeasurableSet E)
    (htile : TilesAtLevelAEReal (E.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1) :
    volume E = 1 ∧
      IsSpectralPair
        (volume.restrict ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' E))
        ((fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) ''
          Set.range (Int.cast : ℤ → ℝ)) := by
  have himg_E := finOne_image_eq_preimage E
  have hmeas' : MeasurableSet (finOne '' E) := by
    rw [himg_E]; exact finOneMeasEquiv.measurableSet_preimage.mpr hmeas
  have himg_Z : finOne '' Set.range (Int.cast : ℤ → ℝ) = Set.range (zLatticeVec (d := 1)) := by
    ext x; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨fun _ ↦ k, h ▸ finOne_ext rfl⟩,
      fun ⟨k, hk⟩ ↦ ⟨(k 0 : ℝ), ⟨k 0, rfl⟩, hk ▸ finOne_ext rfl⟩⟩
  have htile' : TilesAtLevelAE ((finOne '' E).indicator 1)
      (Set.range (zLatticeVec (d := 1))) 1 := by
    have hind : (finOne '' E).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) =
        fun ξ ↦ E.indicator (1 : ℝ → ℝ) (ξ 0) := funext fun ξ ↦ by
      rw [himg_E]
      by_cases hx : ξ 0 ∈ E <;> simp [finOneMeasEquiv, hx]
    rw [hind, ← himg_Z]
    exact (tilesAtLevelAE_finOne_iff (E.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1).mpr htile
  obtain ⟨hvol', hpair⟩ := isSpectralPair_of_tilesAtLevelAE_zLattice hmeas' htile'
  have hvol : volume E = 1 := by
    rwa [himg_E, volume_preserving_finOneMeasEquiv.measure_preimage_emb
      finOneMeasEquiv.measurableEmbedding] at hvol'
  exact ⟨hvol, by rwa [himg_Z]⟩

end FugledeLattice

/-! ### 3. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- The half-open unit cube $[0, 1)^d$ weakly tiles its complement in every dimension $d$. -/
theorem weaklyTilesComplement_unitCubeIco (d : ℕ) : WeaklyTilesComplement (unitCubeIco d) := by
  classical
  let L : Set (EuclideanSpace ℝ (Fin d)) := Set.range (zLatticeVec (d := d))
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (Measure.count.restrict L).restrict ({0}ᶜ)
  have hμ_fin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦
      Finset.Icc (-((⌈R⌉₊ + 1 : ℕ) : ℤ)) ((⌈R⌉₊ + 1 : ℕ) : ℤ)
    have hsub : K ∩ L ⊆ zLatticeVec '' (B : Set (Fin d → ℤ)) := by
      rintro y ⟨hyK, k, rfl⟩
      refine ⟨k, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
      have hni : |(k i : ℝ)| ≤ R := by
        have h1 : ‖zLatticeVec k‖ ≤ R := by
          simpa [mem_closedBall, dist_zero_right] using hR hyK
        simpa [zLatticeVec_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (zLatticeVec k) i).trans h1
      have := abs_le.mp (hni.trans (Nat.le_ceil R))
      exact Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (by push_cast; linarith : (-((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ k i),
         by exact_mod_cast (by push_cast; linarith : (k i : ℝ) ≤ (⌈R⌉₊ + 1 : ℕ))⟩
    calc μ K ≤ (Measure.count.restrict L) K := Measure.restrict_le_self K
      _ = Measure.count (K ∩ L) := by
        rw [Measure.restrict_apply' (Set.countable_range _).measurableSet]
      _ ≤ Measure.count (zLatticeVec '' (B : Set (Fin d → ℤ))) := measure_mono hsub
      _ < ⊤ := by
        rw [Measure.count_apply_finite _ (B.finite_toSet.image _)]
        exact ENNReal.coe_lt_top⟩
  refine ⟨μ, measurableSet_unitCubeIco d, hμ_fin, ae_of_all volume fun x ↦ ?_⟩
  let k₀ : Fin d → ℤ := fun i ↦ ⌊x i⌋
  have hk_eq : ∀ k, x - zLatticeVec k ∈ unitCubeIco d → k = k₀ := fun k hy ↦ funext fun i ↦
    (Int.floor_eq_iff.mpr ⟨by have h1 := (hy i).1; simp [zLatticeVec_apply] at h1; linarith,
      by have h2 := (hy i).2; simp [zLatticeVec_apply] at h2; linarith⟩).symm
  have hmem : x - zLatticeVec k₀ ∈ unitCubeIco d := fun i ↦ by
    simp only [PiLp.sub_apply, zLatticeVec_apply, k₀, Set.mem_Ico]
    exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩
  have hinter : {y | x - y ∈ unitCubeIco d} ∩ L ∩ ({0}ᶜ) =
      if x ∈ unitCubeIco d then ∅ else {zLatticeVec k₀} := by
    ext y
    by_cases hx : x ∈ unitCubeIco d
    · have hk₀ : k₀ = 0 := funext fun i ↦
        Int.floor_eq_iff.mpr ⟨by simpa using (hx i).1, by simpa using (hx i).2⟩
      simp only [hx, ↓reduceIte, Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_singleton_iff, not_and]
      rintro ⟨hy_mem, k, rfl⟩ hy0; exact hy0 (by rw [hk_eq k hy_mem, hk₀, zLatticeVec_zero])
    · have hk₀_ne : zLatticeVec k₀ ≠ 0 := fun hz ↦ hx (by simpa [hz] using hmem)
      simp only [hx, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hy_mem, k, hk⟩, _⟩ ↦ by rw [← hk] at hy_mem; rw [← hk, hk_eq k hy_mem],
        fun hy ↦ by rw [hy]; exact ⟨⟨hmem, k₀, rfl⟩, hk₀_ne⟩⟩
  have hm_sub : MeasurableSet {y | x - y ∈ unitCubeIco d} :=
    (measurableSet_unitCubeIco d).preimage (measurable_const.sub measurable_id)
  rw [show μ {y | x - y ∈ unitCubeIco d} = Measure.count ({y | x - y ∈ unitCubeIco d} ∩ L ∩ {0}ᶜ) by
    dsimp only [μ]
    rw [Measure.restrict_apply hm_sub,
      Measure.restrict_apply (hm_sub.inter (measurableSet_singleton 0).compl)]
    congr 1; ext y; simp [and_comm, and_left_comm], hinter]
  by_cases hx : x ∈ unitCubeIco d <;> simp [hx]

/-- The empty set does not weakly tile its complement. -/
theorem not_weaklyTilesComplement_empty {d : ℕ} :
    ¬ WeaklyTilesComplement (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have := h.volume_pos; simp at this

/-- In positive dimension $d \ge 1$, no singleton $\{x\}$ weakly tiles its complement. -/
theorem not_weaklyTilesComplement_singleton {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ¬ WeaklyTilesComplement ({x} : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have := h.volume_pos; simp at this

/-- Sharpness witness in $\mathbb{R}$: the gapped slab $[0, 1) \cup [2, 4)$ does not weakly tile
its complement. -/
theorem not_weaklyTilesComplementReal_gappedSlab :
    ¬ WeaklyTilesComplementReal (Set.Ico (0 : ℝ) 1 ∪ Set.Ico (2 : ℝ) 4) := by
  let E : Set ℝ := Set.Ico (0 : ℝ) 1 ∪ Set.Ico (2 : ℝ) 4
  rintro ⟨μ, hmeas, hfin, hae⟩
  have hE_vol : volume E = 3 := by
    have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico (2 : ℝ) 4) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [show E = Set.Ico (0 : ℝ) 1 ∪ Set.Ico (2 : ℝ) 4 from rfl,
      measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]; norm_num
  have hvol_pos : ∀ y ∈ Set.Ioo (-4 : ℝ) 4, 0 < volume {x | x ∈ E ∧ x - y ∈ E} :=
      fun y ⟨hy1, hy2⟩ ↦ by
    have hIco : ∀ a b : ℝ, a < b → Set.Ico a b ⊆ {x | x ∈ E ∧ x - y ∈ E} →
        0 < volume {x | x ∈ E ∧ x - y ∈ E} := fun a b hab hsub ↦
      ((by rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab) :
        0 < volume (Set.Ico a b))).trans_le (measure_mono hsub)
    by_cases h1 : y < -1
    · refine hIco (max 0 (y + 2)) (min 1 (y + 4)) (by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) fun x ⟨hx1, hx2⟩ ↦ ?_
      simp only [max_le_iff, lt_min_iff] at hx1 hx2
      exact ⟨Or.inl ⟨hx1.1, hx2.1⟩, Or.inr ⟨by linarith, by linarith⟩⟩
    · by_cases h2 : y ≤ 1
      · refine hIco (max 2 (y + 2)) (min 4 (y + 4)) (by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) fun x ⟨hx1, hx2⟩ ↦ ?_
        simp only [max_le_iff, lt_min_iff] at hx1 hx2
        exact ⟨Or.inr ⟨hx1.1, hx2.1⟩, Or.inr ⟨by linarith, by linarith⟩⟩
      · refine hIco (max 2 y) (min 4 (y + 1)) (by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) fun x ⟨hx1, hx2⟩ ↦ ?_
        simp only [max_le_iff, lt_min_iff] at hx1 hx2
        exact ⟨Or.inr ⟨hx1.1, hx2.1⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ E ∧ p.1 - p.2 ∈ E}
  have hS_meas : MeasurableSet S :=
    (hmeas.preimage measurable_fst).inter (hmeas.preimage (measurable_fst.sub measurable_snd))
  let ν1 : Measure ℝ := volume.restrict E
  let ν2 : Measure ℝ := μ.restrict (Set.Ioo (-4 : ℝ) 4)
  have : IsFiniteMeasure ν1 := ⟨by rw [Measure.restrict_apply_univ, hE_vol]; norm_num⟩
  have : IsFiniteMeasure ν2 := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hton : ∫⁻ y, volume {x | x ∈ E ∧ x - y ∈ E} ∂ν2 = 0 := by
    have hprod := lintegral_lintegral_swap
      (f := fun y x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y))
      ((measurable_const.indicator hS_meas).comp measurable_swap).aemeasurable (μ := ν2) (ν := ν1)
    have hlhs : (∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν1 ∂ν2) =
        ∫⁻ y, volume {x | x ∈ E ∧ x - y ∈ E} ∂ν2 := lintegral_congr fun y ↦ by
      have hm : MeasurableSet {x | x ∈ E ∧ x - y ∈ E} :=
        hmeas.inter (hmeas.preimage (measurable_id.sub measurable_const))
      rw [show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          {x | x ∈ E ∧ x - y ∈ E}.indicator (fun _ ↦ 1) from rfl,
        lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm]
      congr 1; ext x; simp
    have hrhs : (∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν2 ∂ν1) = 0 := by
      refine (lintegral_eq_zero_iff'
        ((measurable_const.indicator hS_meas).lintegral_prod_right'.aemeasurable)).mpr ?_
      filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hae] with x hxE hμx
      have hm : MeasurableSet {y | x - y ∈ E} := hmeas.preimage (measurable_const.sub measurable_id)
      rw [show (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          {y | x - y ∈ E}.indicator (fun _ ↦ 1) from funext fun y ↦ by
            by_cases hy : x - y ∈ E <;> simp [S, hxE, hy],
        lintegral_indicator hm, setLIntegral_one]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
        (hμx.trans (Set.indicator_of_notMem (not_not.mpr hxE) _)))
    rw [← hlhs, hprod, hrhs]
  have hμ_null : μ (Set.Ioo (-4 : ℝ) 4) = 0 := by
    have hmeas_y : Measurable fun y : ℝ ↦ volume {x | x ∈ E ∧ x - y ∈ E} := by
      have heq : (fun y : ℝ ↦ volume {x | x ∈ E ∧ x - y ∈ E}) =
          fun y ↦ ν1 {x | (y, x) ∈ {p : ℝ × ℝ | p.2 ∈ E ∧ p.2 - p.1 ∈ E}} := funext fun y ↦ by
        have hm : MeasurableSet {x | x ∈ E ∧ x - y ∈ E} :=
          hmeas.inter (hmeas.preimage (measurable_id.sub measurable_const))
        rw [show {x | (y, x) ∈ {p : ℝ × ℝ | p.2 ∈ E ∧ p.2 - p.1 ∈ E}} = {x | x ∈ E ∧ x - y ∈ E}
            from rfl, Measure.restrict_apply hm]
        congr 1; ext x; simp
      rw [heq]; exact measurable_measure_prodMk_left (hS_meas.preimage measurable_swap)
    have hzero_set : ν2 {y | volume {x | x ∈ E ∧ x - y ∈ E} ≠ 0} = 0 :=
      ae_iff.mp ((lintegral_eq_zero_iff' hmeas_y.aemeasurable).mp hton)
    rw [Measure.restrict_apply' measurableSet_Ioo] at hzero_set
    have hmono : μ (Set.Ioo (-4 : ℝ) 4) ≤
        μ ({y | volume {x | x ∈ E ∧ x - y ∈ E} ≠ 0} ∩ Set.Ioo (-4 : ℝ) 4) :=
      measure_mono fun y hy ↦ ⟨(hvol_pos y hy).ne', hy⟩
    exact nonpos_iff_eq_zero.mp (hmono.trans_eq hzero_set)
  have h12_null : ∀ x ∈ Set.Ioo (1 : ℝ) 2, μ {y | x - y ∈ E} = 0 := fun x ⟨hx1, hx2⟩ ↦
    nonpos_iff_eq_zero.mp ((measure_mono fun y hy ↦ by
      dsimp only [Set.mem_ofPred_eq, E] at hy
      rcases hy with ⟨h0, h1⟩ | ⟨h2, h4⟩ <;> exact ⟨by linarith, by linarith⟩).trans_eq hμ_null)
  have hbot : ∀ᵐ x ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), False := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with x hx12 hμx
    have hxEc : x ∈ Eᶜ := by rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith [hx12.1, hx12.2]
    have : (0 : ℝ≥0∞) = 1 :=
      (h12_null x hx12).symm.trans (hμx.trans (Set.indicator_of_mem hxEc _))
    norm_num at this
  have hvol12 : volume (Set.Ioo (1 : ℝ) 2) = 1 := by rw [Real.volume_Ioo]; norm_num
  rw [ae_iff] at hbot; simp [hvol12] at hbot

end Witnesses

end MeasureTheory
