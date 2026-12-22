module

public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumExtension
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Translational Tiling, Dirac Combs, and Spectral Pair Measures

Harmonic-analytic infrastructure for relative translational tilings (`MeasureTheory.TilesBy`,
`MeasureTheory.TilesSpaceBy`), discrete Dirac comb measures (`MeasureTheory.diracComb`),
finite-measure exponential spectra and the Jorgensen–Pedersen Parseval criterion on real inner
product spaces (`MeasureTheory.genPosExpChar`, `MeasureTheory.genFourierMeasure`,
`MeasureTheory.HasMeasureSpectrum`, `MeasureTheory.HasSetSpectrum`), and Pedersen's spectral pair
measures $(L^2(\Omega) \simeq L^2(\mu))$ on possibly unbounded domains
(`MeasureTheory.HasSpectralPairMeasure`, `MeasureTheory.IsUnboundedSpectralSet`,
`MeasureTheory.spectralPairFourierEquiv`).

## Main declarations

* `MeasureTheory.TilesBy`, `MeasureTheory.TilesSpaceBy`, `MeasureTheory.TilesBy.congr_ae_left`,
  `MeasureTheory.TilesBy.congr_ae_right`, `MeasureTheory.TilesSpaceBy.congr_ae`,
  `MeasureTheory.tilesBy_singleton_zero`,
  `MeasureTheory.isTranslationalTile_iff_exists_tilesSpaceBy`
* `MeasureTheory.diracComb`, `MeasureTheory.diracComb_empty`, `MeasureTheory.diracComb_singleton`,
  `MeasureTheory.diracComb_finset_eq_sum_dirac`, `MeasureTheory.lintegral_diracComb`,
  `MeasureTheory.integral_diracComb`, `MeasureTheory.memLp_two_diracComb_iff`,
  `MeasureTheory.integral_norm_sq_diracComb`, `MeasureTheory.isLocallyFiniteMeasure_diracComb`
* `MeasureTheory.genPosExpChar`, `MeasureTheory.genFourierMeasure`,
  `MeasureTheory.genFourierMeasure_conv`, `MeasureTheory.genFourierMeasure_restrict_eq_fourier`,
  `MeasureTheory.HasMeasureSpectrum`, `MeasureTheory.HasSetSpectrum`,
  `MeasureTheory.hasSetSpectrum_euclideanSpace_iff`,
  `MeasureTheory.hasMeasureSpectrum_iff_tsum_norm_genFourierMeasure_sq`,
  `MeasureTheory.HasMeasureSpectrum.finite_inter_of_isCompact`,
  `MeasureTheory.HasMeasureSpectrum.isLocallyFiniteMeasure_diracComb`
* `MeasureTheory.HasSpectralPairMeasure`, `MeasureTheory.IsUnboundedSpectralSet`,
  `MeasureTheory.spectralPairFourierEquiv`,
  `MeasureTheory.coeFn_spectralPairFourierEquiv_of_integrableOn`,
  `MeasureTheory.coeFn_spectralPairFourierEquiv_of_le_smul_volume`,
  `MeasureTheory.hasSpectralPairMeasure_univ`, `MeasureTheory.hasSpectralPairMeasure_empty`,
  `MeasureTheory.HasSetSpectrum.hasSpectralPairMeasure_diracComb`,
  `MeasureTheory.HasSpectralPairMeasure.exists_hasSetSpectrum_of_volume_lt_top`,
  `MeasureTheory.isSpectralSet_iff_isUnboundedSpectralSet`

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. General translational tiling -/

section TranslationalTiling
section Base
variable {E : Type*} [AddCommGroup E] [MeasureSpace E]
/-- A measurable set `Ω₀` **tiles** a measurable set `Ω` by a countable translation set `T` if the
translates `{t +ᵥ Ω₀ : t ∈ T}` are pairwise almost disjoint and cover `Ω` up to volume zero. -/
@[expose] def TilesBy (Ω₀ Ω T : Set E) : Prop :=
  MeasurableSet Ω₀ ∧ MeasurableSet Ω ∧ T.Countable ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω₀) ∩ (t₂ +ᵥ Ω₀)) = 0) ∧
    ((⋃ t ∈ T, t +ᵥ Ω₀) : Set E) =ᵐ[volume] Ω
lemma tilesBy_def (Ω₀ Ω T : Set E) :
    TilesBy Ω₀ Ω T = (MeasurableSet Ω₀ ∧ MeasurableSet Ω ∧ T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω₀) ∩ (t₂ +ᵥ Ω₀)) = 0) ∧
      ((⋃ t ∈ T, t +ᵥ Ω₀) : Set E) =ᵐ[volume] Ω) := rfl
@[grind =] lemma tilesBy_iff {Ω₀ Ω T : Set E} :
    TilesBy Ω₀ Ω T ↔ MeasurableSet Ω₀ ∧ MeasurableSet Ω ∧ T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω₀) ∩ (t₂ +ᵥ Ω₀)) = 0) ∧
      ((⋃ t ∈ T, t +ᵥ Ω₀) : Set E) =ᵐ[volume] Ω := Iff.rfl
/-- A measurable set `Ω` **tiles the ambient space** by `T` if `Ω` tiles `Set.univ` by `T`. -/
@[expose] def TilesSpaceBy (Ω T : Set E) : Prop := TilesBy Ω Set.univ T
lemma tilesSpaceBy_def (Ω T : Set E) : TilesSpaceBy Ω T = TilesBy Ω Set.univ T := rfl
@[grind =] lemma tilesSpaceBy_iff {Ω T : Set E} : TilesSpaceBy Ω T ↔ TilesBy Ω Set.univ T := Iff.rfl
lemma TilesBy.measurableSet_left {Ω₀ Ω T : Set E} (h : TilesBy Ω₀ Ω T) : MeasurableSet Ω₀ := h.1
lemma TilesBy.measurableSet_right {Ω₀ Ω T : Set E} (h : TilesBy Ω₀ Ω T) : MeasurableSet Ω := h.2.1
lemma TilesBy.countable {Ω₀ Ω T : Set E} (h : TilesBy Ω₀ Ω T) : T.Countable := h.2.2.1
lemma TilesBy.aedisjoint {Ω₀ Ω T : Set E} (h : TilesBy Ω₀ Ω T) {t₁ t₂ : E} (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) : volume ((t₁ +ᵥ Ω₀) ∩ (t₂ +ᵥ Ω₀)) = 0 :=
  h.2.2.2.1 t₁ ht₁ t₂ ht₂ hne
lemma TilesBy.iUnion_ae_eq {Ω₀ Ω T : Set E} (h : TilesBy Ω₀ Ω T) :
    ((⋃ t ∈ T, t +ᵥ Ω₀) : Set E) =ᵐ[volume] Ω := h.2.2.2.2
lemma TilesSpaceBy.measurableSet {Ω T : Set E} (h : TilesSpaceBy Ω T) : MeasurableSet Ω := h.1
lemma TilesSpaceBy.countable {Ω T : Set E} (h : TilesSpaceBy Ω T) : T.Countable := h.2.2.1
lemma TilesSpaceBy.aedisjoint {Ω T : Set E} (h : TilesSpaceBy Ω T) {t₁ t₂ : E} (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) : volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 :=
  h.2.2.2.1 t₁ ht₁ t₂ ht₂ hne
lemma TilesSpaceBy.iUnion_ae_eq {Ω T : Set E} (h : TilesSpaceBy Ω T) :
    ((⋃ t ∈ T, t +ᵥ Ω) : Set E) =ᵐ[volume] (Set.univ : Set E) := h.2.2.2.2
/-- Whole-space tiling characterized via vanishing measure of the uncovered complement. -/
theorem tilesSpaceBy_iff_sdiff_null {Ω T : Set E} :
    TilesSpaceBy Ω T ↔ MeasurableSet Ω ∧ T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := by
  rw [tilesSpaceBy_iff, tilesBy_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, hcnt, hdisj, hae⟩ ↦ ⟨hcnt, hdisj, (ae_eq_set.mp hae).2⟩,
    fun ⟨hcnt, hdisj, hcov⟩ ↦ ⟨MeasurableSet.univ, hcnt, hdisj, ae_eq_set.mpr ⟨by simp, hcov⟩⟩⟩
/-- When `Ω` tiles the whole space by `T`, the uncovered complement has measure zero. -/
theorem TilesSpaceBy.volume_univ_sdiff {Ω T : Set E} (h : TilesSpaceBy Ω T) :
    volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := (tilesSpaceBy_iff_sdiff_null.mp h).2.2.2
/-- Modifying the tiled target set `Ω` on a null set preserves `TilesBy`. -/
theorem TilesBy.congr_ae_right {Ω₀ Ω Ω' T : Set E} (h : TilesBy Ω₀ Ω T)
    (hΩ' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') : TilesBy Ω₀ Ω' T :=
  ⟨h.measurableSet_left, hΩ', h.countable, h.2.2.2.1, h.iUnion_ae_eq.trans hae⟩
/-- Every measurable set tiles itself by the singleton translation set `{0}`. -/
theorem tilesBy_singleton_zero {Ω : Set E} (hΩ : MeasurableSet Ω) :
    TilesBy Ω Ω ({(0 : E)} : Set E) :=
  ⟨hΩ, hΩ, Set.countable_singleton 0, fun _ ht₁ _ ht₂ hne ↦
    absurd ((Set.mem_singleton_iff.mp ht₁).trans (Set.mem_singleton_iff.mp ht₂).symm) hne,
    by simp only [Set.biUnion_singleton, zero_vadd]; exact EventuallyEqSet.rfl⟩
end Base
section Invariant
variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [VAddInvariantMeasure E E volume]
private lemma vadd_ae_eq_vadd_gen {s₁ s₂ : Set E} (hae : s₁ =ᵐ[volume] s₂) (t : E) :
    (t +ᵥ s₁ : Set E) =ᵐ[volume] (t +ᵥ s₂ : Set E) := by
  have hs : ∀ a b : Set E, (t +ᵥ a) \ (t +ᵥ b) = t +ᵥ (a \ b) := fun _ _ ↦ by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae
/-- Modifying the prototile `Ω₀` on a null set preserves `TilesBy` when `volume` is translation
invariant. -/
theorem TilesBy.congr_ae_left {Ω₀ Ω₀' Ω T : Set E} (h : TilesBy Ω₀ Ω T)
    (hΩ₀' : MeasurableSet Ω₀') (hae : Ω₀ =ᵐ[volume] Ω₀') : TilesBy Ω₀' Ω T := by
  refine ⟨hΩ₀', h.measurableSet_right, h.countable, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, ?_⟩
  · rw [measure_congr ((vadd_ae_eq_vadd_gen hae t₁).symm.inter (vadd_ae_eq_vadd_gen hae t₂).symm)]
    exact h.aedisjoint ht₁ ht₂ hne
  · refine (ae_eq_set.mpr ⟨?_, ?_⟩).trans h.iUnion_ae_eq
    · refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) ((measure_biUnion_null_iff h.countable).mpr
        fun t _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd_gen hae t)).2)
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx₁
      exact Set.mem_iUnion₂.mpr ⟨t, ht, hxt, fun hxt₀ ↦ hx₂ (Set.mem_iUnion₂.mpr ⟨t, ht, hxt₀⟩)⟩
    · refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) ((measure_biUnion_null_iff h.countable).mpr
        fun t _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd_gen hae t)).1)
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx₁
      exact Set.mem_iUnion₂.mpr ⟨t, ht, hxt, fun hxt' ↦ hx₂ (Set.mem_iUnion₂.mpr ⟨t, ht, hxt'⟩)⟩
/-- Modifying `Ω` on a null set preserves `TilesSpaceBy` when `volume` is translation invariant. -/
theorem TilesSpaceBy.congr_ae {Ω Ω' T : Set E} (h : TilesSpaceBy Ω T)
    (hΩ' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') : TilesSpaceBy Ω' T :=
  TilesBy.congr_ae_left h hΩ' hae
end Invariant
/-- On `EuclideanSpace ℝ (Fin d)`, `IsTranslationalTile Ω` holds if and only if `Ω` has positive
finite volume and tiles the whole space by some translation set `T`. -/
theorem isTranslationalTile_iff_exists_tilesSpaceBy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔ 0 < volume Ω ∧ volume Ω < ⊤ ∧ ∃ T, TilesSpaceBy Ω T := by
  rw [isTranslationalTile_iff]
  exact ⟨fun ⟨hm, hp, hf, T, hc, hd, hv⟩ ↦
      ⟨hp, hf, T, tilesSpaceBy_iff_sdiff_null.mpr ⟨hm, hc, hd, hv⟩⟩,
    fun ⟨hp, hf, T, hT⟩ ↦ let ⟨hm, hc, hd, hv⟩ := tilesSpaceBy_iff_sdiff_null.mp hT
      ⟨hm, hp, hf, T, hc, hd, hv⟩⟩
end TranslationalTiling

/-! ### 2. Dirac comb measure -/

section DiracComb
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma finite_inter_of_isClosed_discrete {E : Type*} [TopologicalSpace E] {Γ K : Set E}
    (hclosed : IsClosed Γ) (hdisc : DiscreteTopology Γ) (hK : IsCompact K) : (K ∩ Γ).Finite := by
  have hKc : IsCompact ((Subtype.val : Γ → E) ⁻¹' K) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range,
      Subtype.range_coe]
    exact hK.inter_right hclosed
  have hsub : (Subtype.val : Γ → E) '' ((Subtype.val : Γ → E) ⁻¹' K) = K ∩ Γ := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact hsub ▸ hKc.finite_of_discrete.image Subtype.val
section Measurable
variable {E : Type*} [MeasurableSpace E]
/-- The **Dirac comb measure** on `Γ : Set E`, defined as the pushforward of counting measure on
the subtype `Γ` along `Subtype.val : Γ → E`. -/
@[expose] def diracComb (Γ : Set E) : Measure E := Measure.count.map (Subtype.val : Γ → E)
lemma diracComb_def (Γ : Set E) : diracComb Γ = Measure.count.map (Subtype.val : Γ → E) := rfl
/-- The Dirac comb on `Γ` equals the measure-theoretic sum of unit Dirac masses at points of `Γ`. -/
theorem diracComb_eq_sum_dirac (Γ : Set E) :
    diracComb Γ = Measure.sum (fun x : Γ ↦ Measure.dirac x.val) := by
  ext s hs
  rw [diracComb_def, Measure.map_apply measurable_subtypeVal hs, Measure.count,
    Measure.sum_apply _ (hs.preimage measurable_subtypeVal), Measure.sum_apply _ hs]
  congr 1; ext x
  rw [Measure.dirac_apply' _ (hs.preimage measurable_subtypeVal), Measure.dirac_apply' _ hs]; rfl
@[simp] theorem diracComb_empty : diracComb (∅ : Set E) = 0 := by simp [diracComb_eq_sum_dirac]
/-- The Dirac comb of a singleton `{x}` is the Dirac measure `Measure.dirac x`. -/
theorem diracComb_singleton (x : E) : diracComb ({x} : Set E) = Measure.dirac x := by
  ext s hs
  rw [diracComb_eq_sum_dirac, Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_unique]; rfl
/-- The Dirac comb of a finite set `s : Finset E` is the finite sum `∑ x ∈ s, Measure.dirac x`. -/
theorem diracComb_finset_eq_sum_dirac (s : Finset E) :
    diracComb (s : Set E) = ∑ x ∈ s, Measure.dirac x := by
  classical
  ext t ht
  rw [diracComb_eq_sum_dirac, Measure.sum_apply _ ht, tsum_fintype, finset_sum_measure_apply]
  exact Finset.sum_coe_sort s (fun x ↦ Measure.dirac x t)
end Measurable
section SingletonMeasurable
variable {E F : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
/-- Lebesgue integral against `diracComb Γ` reduces to the series over `Γ`. -/
theorem lintegral_diracComb (Γ : Set E) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂diracComb Γ = ∑' x : Γ, f x.val := by
  rw [diracComb_eq_sum_dirac, lintegral_sum_measure]; simp
section Normed
variable [NormedAddCommGroup F]
private lemma aestronglyMeasurable_diracComb_of_countable {Γ : Set E} (hΓ : Γ.Countable)
    (f : E → F) : AEStronglyMeasurable f (diracComb Γ) := by
  have : Countable Γ := hΓ.to_subtype
  rw [diracComb_eq_sum_dirac, aestronglyMeasurable_sum_measure_iff]
  exact fun _ ↦ aestronglyMeasurable_const.congr (ae_eq_dirac f).symm
/-- Bochner integral against `diracComb Γ` for a countable set `Γ` and finite-dimensional target. -/
theorem integral_diracComb [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Γ : Set E}
    (hΓ : Γ.Countable) (f : E → F) : ∫ x, f x ∂diracComb Γ = ∑' x : Γ, f x.val := by
  have : Countable Γ := hΓ.to_subtype
  have hsum : diracComb Γ = Measure.sum (fun x : Γ ↦ (1 : ℝ≥0∞) • Measure.dirac x.val) := by
    simp [diracComb_eq_sum_dirac]
  rw [hsum, integral_sum_dirac (fun _ ↦ ENNReal.one_ne_top)]; simp
/-- Bochner integral against `diracComb Γ` for any integrable function `f`. -/
theorem Integrable.integral_diracComb [NormedSpace ℝ F] [CompleteSpace F] {Γ : Set E} {f : E → F}
    (hf : Integrable f (diracComb Γ)) : ∫ x, f x ∂diracComb Γ = ∑' x : Γ, f x.val := by
  rw [diracComb_eq_sum_dirac] at hf ⊢; rw [integral_sum_measure hf]; simp
/-- For an a.e.-strongly-measurable function `f`, `MemLp f 2 (diracComb Γ)` holds if and only if
`x ↦ ‖f x‖ ^ 2` is summable on `Γ`. -/
theorem memLp_two_diracComb_iff_of_aestronglyMeasurable {Γ : Set E} {f : E → F}
    (hf : AEStronglyMeasurable f (diracComb Γ)) :
    MemLp f 2 (diracComb Γ) ↔ Summable (fun x : Γ ↦ ‖f x.val‖ ^ 2) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, lintegral_diracComb]
  have heq : (fun x : Γ ↦ ‖f x.val‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (‖f x.val‖ ^ 2) :=
    funext fun x ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq]
  refine ⟨fun hlt ↦ summable_of_sum_le (c := (∑' x : Γ, ENNReal.ofReal (‖f x.val‖ ^ 2)).toReal)
    (fun _ ↦ sq_nonneg _) fun s ↦ ?_, fun hs ↦ ?_⟩
  · have hle : ENNReal.ofReal (∑ x ∈ s, ‖f x.val‖ ^ 2) ≤
        ∑' x : Γ, ENNReal.ofReal (‖f x.val‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]; exact sum_le_tsum s
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      ENNReal.toReal_mono hlt.ne hle
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]; exact ENNReal.ofReal_lt_top
/-- For a countable set `Γ`, `MemLp f 2 (diracComb Γ)` holds if and only if `x ↦ ‖f x‖ ^ 2` is
summable on `Γ`. -/
theorem memLp_two_diracComb_iff {Γ : Set E} (hΓ : Γ.Countable) {f : E → F} :
    MemLp f 2 (diracComb Γ) ↔ Summable (fun x : Γ ↦ ‖f x.val‖ ^ 2) :=
  memLp_two_diracComb_iff_of_aestronglyMeasurable
    (aestronglyMeasurable_diracComb_of_countable hΓ f)
/-- For a countable set `Γ`, the integral of `‖f x‖ ^ 2` against `diracComb Γ` equals the series
`∑' x : Γ, ‖f x.1‖ ^ 2`. -/
theorem integral_norm_sq_diracComb {Γ : Set E} (hΓ : Γ.Countable) (f : E → F) :
    ∫ x, ‖f x‖ ^ 2 ∂diracComb Γ = ∑' x : Γ, ‖f x.val‖ ^ 2 :=
  integral_diracComb hΓ (fun x ↦ ‖f x‖ ^ 2)
/-- For any `f` in `L^2(diracComb Γ)`, the integral of `‖f x‖ ^ 2` against `diracComb Γ` equals
the series `∑' x : Γ, ‖f x.1‖ ^ 2`. -/
theorem MemLp.integral_norm_sq_diracComb {Γ : Set E} {f : E → F} (hf : MemLp f 2 (diracComb Γ)) :
    ∫ x, ‖f x‖ ^ 2 ∂diracComb Γ = ∑' x : Γ, ‖f x.val‖ ^ 2 :=
  (hf.integrable_norm_pow two_ne_zero).integral_diracComb
end Normed
end SingletonMeasurable
section LocallyFinite
variable {E : Type*} [TopologicalSpace E] [WeaklyLocallyCompactSpace E] [T2Space E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
/-- If `Γ` meets every compact subset of `E` in a finite set, then `diracComb Γ` is locally
finite. -/
theorem isLocallyFiniteMeasure_diracComb {Γ : Set E}
    (hfin : ∀ K : Set E, IsCompact K → (K ∩ Γ).Finite) : IsLocallyFiniteMeasure (diracComb Γ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine ⟨K, hKx, ?_⟩
  rw [diracComb_def, Measure.map_apply measurable_subtypeVal hKm,
    Measure.count_apply_lt_top' (hKm.preimage measurable_subtypeVal)]
  have hsub : (Subtype.val : Γ → E) '' ((Subtype.val : Γ → E) ⁻¹' K) = K ∩ Γ := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact (Set.finite_image_iff Subtype.coe_injective.injOn).mp (hsub ▸ hfin K hK)
/-- If `Γ` is closed and carries the discrete subspace topology, then `diracComb Γ` is locally
finite. -/
theorem isLocallyFiniteMeasure_diracComb_of_isClosed_discrete {Γ : Set E}
    (hclosed : IsClosed Γ) (hdisc : DiscreteTopology Γ) :
    IsLocallyFiniteMeasure (diracComb Γ) :=
  isLocallyFiniteMeasure_diracComb fun _ hK ↦ finite_inter_of_isClosed_discrete hclosed hdisc hK
end LocallyFinite
end DiracComb

/-! ### 3. General finite-measure spectra and the Jorgensen–Pedersen criterion -/

section GeneralSpectra
section GenPosExpChar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The positive-frequency exponential character `x ↦ exp (2πi ⟪lam, x⟫)` on `E`. -/
@[expose] def genPosExpChar (lam x : E) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I) * (⟪lam, x⟫_ℝ : ℂ))
lemma genPosExpChar_def (lam x : E) :
    genPosExpChar lam x = Complex.exp ((2 * Real.pi * Complex.I) * (⟪lam, x⟫_ℝ : ℂ)) := rfl
@[simp] theorem norm_genPosExpChar (lam x : E) : ‖genPosExpChar lam x‖ = 1 := by
  rw [genPosExpChar_def, show (2 * (Real.pi : ℂ) * Complex.I) * (⟪lam, x⟫_ℝ : ℂ) =
    ((2 * Real.pi * ⟪lam, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
@[simp] theorem genPosExpChar_ne_zero (lam x : E) : genPosExpChar lam x ≠ 0 :=
  Complex.exp_ne_zero _
@[simp] theorem genPosExpChar_zero_left (x : E) : genPosExpChar 0 x = 1 := by
  simp [genPosExpChar_def]
@[simp] theorem genPosExpChar_zero_right (lam : E) : genPosExpChar lam 0 = 1 := by
  simp [genPosExpChar_def]
theorem genPosExpChar_comm (lam x : E) : genPosExpChar lam x = genPosExpChar x lam := by
  simp [genPosExpChar_def, real_inner_comm]
@[simp] theorem star_genPosExpChar (lam x : E) :
    star (genPosExpChar lam x) = genPosExpChar (-lam) x := by
  rw [genPosExpChar_def, genPosExpChar_def, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [inner_neg_left, Complex.ofReal_neg, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]; ring
theorem genPosExpChar_neg_left (lam x : E) :
    genPosExpChar (-lam) x = star (genPosExpChar lam x) := (star_genPosExpChar lam x).symm
theorem genPosExpChar_neg_right (lam x : E) :
    genPosExpChar lam (-x) = star (genPosExpChar lam x) := by
  rw [genPosExpChar_comm, genPosExpChar_neg_left, genPosExpChar_comm]
theorem genPosExpChar_add_left (lam₁ lam₂ x : E) :
    genPosExpChar (lam₁ + lam₂) x = genPosExpChar lam₁ x * genPosExpChar lam₂ x := by
  simp only [genPosExpChar_def, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
theorem genPosExpChar_add_right (lam x₁ x₂ : E) :
    genPosExpChar lam (x₁ + x₂) = genPosExpChar lam x₁ * genPosExpChar lam x₂ := by
  simp only [genPosExpChar_def, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
@[fun_prop] theorem continuous_genPosExpChar (lam : E) : Continuous (genPosExpChar lam) := by
  unfold genPosExpChar; fun_prop
private lemma genFourierIntegrand_eq (ξ x : E) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) = genPosExpChar (-ξ) x := by
  simp [genPosExpChar_def]
end GenPosExpChar
section GeneralMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
/-- The Fourier transform `ξ ↦ ∫ x, exp (-2πi ⟪ξ, x⟫) ∂μ` of a measure `μ` on `E`. -/
@[expose] def genFourierMeasure (μ : Measure E) (ξ : E) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μ
lemma genFourierMeasure_def (μ : Measure E) (ξ : E) :
    genFourierMeasure μ ξ =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) ∂μ := rfl
/-- Bridge between `genFourierMeasure` and Mathlib's `charFun`. -/
theorem genFourierMeasure_eq_charFun (μ : Measure E) (ξ : E) :
    genFourierMeasure μ ξ = charFun μ (-(2 * Real.pi) • ξ) := by
  rw [genFourierMeasure_def, charFun_apply]; congr 1; ext x
  rw [neg_smul, inner_neg_right, inner_smul_right, real_inner_comm]; congr 1; push_cast; ring
@[simp] theorem genFourierMeasure_zero (μ : Measure E) :
    genFourierMeasure μ 0 = (μ.real Set.univ : ℂ) := by
  rw [genFourierMeasure_eq_charFun, smul_zero, charFun_zero]
@[simp] theorem genFourierMeasure_zero_measure (ξ : E) :
    genFourierMeasure (0 : Measure E) ξ = 0 := by simp [genFourierMeasure_def]
theorem norm_genFourierMeasure_le (μ : Measure E) (ξ : E) :
    ‖genFourierMeasure μ ξ‖ ≤ μ.real Set.univ := by
  rw [genFourierMeasure_eq_charFun]; exact norm_charFun_le _
theorem genFourierMeasure_neg (μ : Measure E) (ξ : E) :
    genFourierMeasure μ (-ξ) = star (genFourierMeasure μ ξ) := by
  rw [genFourierMeasure_eq_charFun, genFourierMeasure_eq_charFun, smul_neg, charFun_neg]; rfl
theorem genFourierMeasure_smul (c : ℝ≥0∞) (μ : Measure E) (ξ : E) :
    genFourierMeasure (c • μ) ξ = (c.toReal : ℂ) * genFourierMeasure μ ξ := by
  simp only [genFourierMeasure_def, integral_smul_measure, Complex.real_smul]
/-- A finite nonzero measure `μ` on `E` has **spectrum** `Λ` if the normalized positive exponential
characters `{μ(E)^{-1/2} e_λ : λ ∈ Λ}` represent a `HilbertBasis` of `Lp ℂ 2 μ`. -/
@[expose] def HasMeasureSpectrum (μ : Measure E) (Λ : Set E) : Prop :=
  IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 μ),
    ∀ l : Λ, (b l : E → ℂ) =ᵐ[μ] fun x ↦ ((μ.real Set.univ).sqrt : ℂ)⁻¹ * genPosExpChar l.val x
lemma hasMeasureSpectrum_def (μ : Measure E) (Λ : Set E) :
    HasMeasureSpectrum μ Λ = (IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 μ),
      ∀ l : Λ, (b l : E → ℂ) =ᵐ[μ]
        fun x ↦ ((μ.real Set.univ).sqrt : ℂ)⁻¹ * genPosExpChar l.val x) := rfl
@[grind =] lemma hasMeasureSpectrum_iff {μ : Measure E} {Λ : Set E} :
    HasMeasureSpectrum μ Λ ↔ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 μ),
      ∀ l : Λ, (b l : E → ℂ) =ᵐ[μ]
        fun x ↦ ((μ.real Set.univ).sqrt : ℂ)⁻¹ * genPosExpChar l.val x := Iff.rfl
lemma HasMeasureSpectrum.isFiniteMeasure {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) : IsFiniteMeasure μ := h.1
lemma HasMeasureSpectrum.ne_zero {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) : μ ≠ 0 := h.2.1
end GeneralMeasure
section SetSpectrum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
/-- A measurable set `Ω` of positive finite volume has **spectrum** `Λ` if `volume.restrict Ω` has
measure spectrum `Λ`. -/
@[expose] def HasSetSpectrum (Ω Λ : Set E) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ HasMeasureSpectrum (volume.restrict Ω) Λ
lemma hasSetSpectrum_def (Ω Λ : Set E) :
    HasSetSpectrum Ω Λ = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      HasMeasureSpectrum (volume.restrict Ω) Λ) := rfl
@[grind =] lemma hasSetSpectrum_iff {Ω Λ : Set E} :
    HasSetSpectrum Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      HasMeasureSpectrum (volume.restrict Ω) Λ := Iff.rfl
lemma HasSetSpectrum.measurableSet {Ω Λ : Set E} (h : HasSetSpectrum Ω Λ) : MeasurableSet Ω := h.1
lemma HasSetSpectrum.volume_pos {Ω Λ : Set E} (h : HasSetSpectrum Ω Λ) : 0 < volume Ω := h.2.1
lemma HasSetSpectrum.volume_lt_top {Ω Λ : Set E} (h : HasSetSpectrum Ω Λ) :
    volume Ω < ⊤ := h.2.2.1
lemma HasSetSpectrum.hasMeasureSpectrum {Ω Λ : Set E} (h : HasSetSpectrum Ω Λ) :
    HasMeasureSpectrum (volume.restrict Ω) Λ := h.2.2.2
end SetSpectrum
section OpensMeasurable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
@[fun_prop] theorem measurable_genPosExpChar (lam : E) : Measurable (genPosExpChar lam) :=
  (continuous_genPosExpChar lam).measurable
private lemma integrable_genFourierIntegrand {μ : Measure E} [IsFiniteMeasure μ] (ξ : E) :
    Integrable (fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))) μ := by
  simp_rw [genFourierIntegrand_eq]
  exact (integrable_const (1 : ℝ)).mono' (measurable_genPosExpChar (-ξ)).aestronglyMeasurable
    (ae_of_all μ fun _ ↦ by simp)
/-- The Fourier transform of any finite Borel-measurable measure on `E` is continuous. -/
@[fun_prop] theorem continuous_genFourierMeasure (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (genFourierMeasure μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun ξ ↦ (integrable_genFourierIntegrand ξ).aestronglyMeasurable)
    (fun _ ↦ ae_of_all μ fun x ↦ by rw [genFourierIntegrand_eq]; simp)
    (integrable_const 1) (ae_of_all μ fun x ↦ ?_)
  have heq : (fun ξ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))) =
      genPosExpChar (-x) := funext fun ξ ↦ by
    rw [genFourierIntegrand_eq, genPosExpChar_comm, genPosExpChar_neg_right,
      ← genPosExpChar_neg_left]
  rw [heq]; exact continuous_genPosExpChar (-x)
/-- The Fourier transform of a Dirac measure at `x` is `ξ ↦ genPosExpChar (-ξ) x`. -/
theorem genFourierMeasure_dirac (x ξ : E) :
    genFourierMeasure (Measure.dirac x) ξ = genPosExpChar (-ξ) x := by
  rw [genFourierMeasure_def, integral_dirac, genFourierIntegrand_eq]
/-- Additivity of `genFourierMeasure` on finite measures. -/
theorem genFourierMeasure_add {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : E) :
    genFourierMeasure (μ + ν) ξ = genFourierMeasure μ ξ + genFourierMeasure ν ξ :=
  integral_add_measure (integrable_genFourierIntegrand ξ) (integrable_genFourierIntegrand ξ)
/-- The Fourier transform of a finite weighted sum of Dirac measures on `E`. -/
theorem genFourierMeasure_finset_sum_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (hw : ∀ i ∈ s, w i ≠ ⊤) (x : ι → E) (ξ : E) :
    genFourierMeasure (∑ i ∈ s, w i • Measure.dirac (x i)) ξ =
      ∑ i ∈ s, (w i).toReal * genPosExpChar (-ξ) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hws : ∀ i ∈ s, w i ≠ ⊤ := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have : IsFiniteMeasure (w a • Measure.dirac (x a)) :=
      ⟨by simp [lt_top_iff_ne_top, hw a (Finset.mem_insert_self a s)]⟩
    have : IsFiniteMeasure (∑ i ∈ s, w i • Measure.dirac (x i)) := by
      refine ⟨?_⟩; rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun i hi ↦ by simp [lt_top_iff_ne_top, hws i hi]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, genFourierMeasure_add, genFourierMeasure_smul,
      genFourierMeasure_dirac, ih hws]
/-- Every spectrum `Λ` of a finite nonzero measure `μ` is uniformly separated in `E`. -/
theorem HasMeasureSpectrum.exists_pos_le_dist {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) :
    ∃ δ > 0, ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  obtain ⟨b, hb⟩ := h.2.2
  let m : ℝ := μ.real Set.univ
  have hm_pos : 0 < m :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr h.ne_zero) (measure_ne_top μ Set.univ)
  have horth : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → genFourierMeasure μ (l₁ - l₂) = 0 := by
    intro l₁ hl₁ l₂ hl₂ hne
    have h0 : ⟪b ⟨l₁, hl₁⟩, b ⟨l₂, hl₂⟩⟫_ℂ = 0 :=
      b.orthonormal.2 fun heq ↦ hne (congrArg Subtype.val heq)
    rw [L2.inner_def] at h0
    have hcongr : ∫ x, ⟪(b ⟨l₁, hl₁⟩ : E → ℂ) x, (b ⟨l₂, hl₂⟩ : E → ℂ) x⟫_ℂ ∂μ =
        (m : ℂ)⁻¹ * genFourierMeasure μ (l₁ - l₂) := by
      rw [genFourierMeasure_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hb ⟨l₁, hl₁⟩, hb ⟨l₂, hl₂⟩] with x hx₁ hx₂
      rw [hx₁, hx₂, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal,
        ← Complex.star_def, star_genPosExpChar, genFourierIntegrand_eq, neg_sub]
      have hsq : ((m.sqrt : ℂ)⁻¹ * (m.sqrt : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le]
      calc (m.sqrt : ℂ)⁻¹ * genPosExpChar l₂ x * ((m.sqrt : ℂ)⁻¹ * genPosExpChar (-l₁) x)
          = ((m.sqrt : ℂ)⁻¹ * (m.sqrt : ℂ)⁻¹) * (genPosExpChar l₂ x * genPosExpChar (-l₁) x) := by
            ring
        _ = (m : ℂ)⁻¹ * genPosExpChar (l₂ - l₁) x := by
            rw [hsq, ← genPosExpChar_add_left, sub_eq_add_neg]
    rw [hcongr] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_genFourierMeasure μ).continuousAt (m / 2) (by linarith)
  refine ⟨δ, hδ, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hclose := hball (by simpa [dist_eq_norm] using hlt : dist (l₁ - l₂) 0 < δ)
  rw [horth l₁ hl₁ l₂ hl₂ hne, genFourierMeasure_zero, dist_zero_left, Complex.norm_real,
    Real.norm_of_nonneg hm_pos.le] at hclose
  linarith
/-- Every spectrum `Λ` of a finite nonzero measure `μ` is closed in `E`. -/
theorem HasMeasureSpectrum.isClosed {μ : Measure E} {Λ : Set E} (h : HasMeasureSpectrum μ Λ) :
    IsClosed Λ := by
  obtain ⟨δ, hδ, hsep⟩ := h.exists_pos_le_dist
  rw [← closure_subset_iff_isClosed]; intro x hx; by_contra hxΛ
  obtain ⟨l₁, hl₁, hxl₁⟩ := Metric.mem_closure_iff.mp hx (δ / 2) (half_pos hδ)
  have hr : 0 < min (δ / 2) (dist x l₁) :=
    lt_min (half_pos hδ) (dist_pos.mpr fun heq ↦ hxΛ (heq ▸ hl₁))
  obtain ⟨l₂, hl₂, hxl₂⟩ := Metric.mem_closure_iff.mp hx (min (δ / 2) (dist x l₁)) hr
  have hl₁₂ : l₁ ≠ l₂ := fun heq ↦ (lt_min_iff.mp hxl₂).2.ne (heq ▸ rfl)
  have hlt : dist l₁ l₂ < δ := calc
    dist l₁ l₂ ≤ dist l₁ x + dist x l₂ := dist_triangle l₁ x l₂
    _ = dist x l₁ + dist x l₂ := by rw [dist_comm l₁ x]
    _ < δ / 2 + δ / 2 := add_lt_add hxl₁ (lt_min_iff.mp hxl₂).1
    _ = δ := add_halves δ
  exact hlt.not_ge (hsep l₁ hl₁ l₂ hl₂ hl₁₂)
/-- Every spectrum `Λ` of a finite nonzero measure `μ` has the discrete subspace topology. -/
theorem HasMeasureSpectrum.discreteTopology {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) : DiscreteTopology Λ := by
  obtain ⟨δ, hδ, hsep⟩ := h.exists_pos_le_dist
  rw [discreteTopology_iff_isOpen_singleton]; intro l
  have heq : ({l} : Set Λ) = Metric.ball l δ := by
    ext y; refine ⟨by rintro rfl; simpa using hδ, fun hy ↦ ?_⟩
    by_contra hne; exact (hsep y.val y.property l.val l.property fun hv ↦ hne
        (Subtype.ext hv)).not_gt hy
  rw [heq]; exact Metric.isOpen_ball
/-- Every spectrum `Λ` of a finite nonzero measure `μ` meets each compact set `K ⊆ E` in a finite
set. -/
theorem HasMeasureSpectrum.finite_inter_of_isCompact {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) {K : Set E} (hK : IsCompact K) : (K ∩ Λ).Finite :=
  finite_inter_of_isClosed_discrete h.isClosed h.discreteTopology hK
end OpensMeasurable
section EuclideanBridges
variable {d : ℕ}
@[simp] theorem genPosExpChar_euclideanSpace_eq (lam x : EuclideanSpace ℝ (Fin d)) :
    genPosExpChar lam x = posExpChar lam x := (posExpChar_eq_exp lam x).symm
@[simp] theorem genFourierMeasure_euclideanSpace_eq
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    genFourierMeasure μ ξ = fourierMeasure μ ξ := rfl
/-- On `EuclideanSpace ℝ (Fin d)`, `HasSetSpectrum Ω Λ` coincides with `HasLebesgueSpectrum Ω Λ`. -/
theorem hasSetSpectrum_euclideanSpace_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasSetSpectrum Ω Λ ↔ HasLebesgueSpectrum Ω Λ := by
  rw [hasSetSpectrum_iff, hasLebesgueSpectrum_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hpos ↦ and_congr_right fun hfin ↦ ?_
  have hfin_m : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hne_m : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hpos.ne'
  rw [hasMeasureSpectrum_iff, and_iff_right hfin_m, and_iff_right hne_m]
  have hvol_eq : (volume.restrict Ω).real Set.univ = volume.real Ω := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  refine exists_congr fun b ↦ forall_congr' fun l ↦ ?_
  rw [Lp.ext_iff, hvol_eq]
  have hrhs : ((((volume.real Ω).sqrt : ℂ)⁻¹ • posExpCharLp Ω l.val :
      Lp ℂ 2 (volume.restrict Ω)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ ((volume.real Ω).sqrt : ℂ)⁻¹ * genPosExpChar l.val x := by
    filter_upwards [Lp.coeFn_smul ((volume.real Ω).sqrt : ℂ)⁻¹ (posExpCharLp Ω l.val),
      posExpCharLp_ae_eq hfin l.val] with x h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, genPosExpChar_euclideanSpace_eq]
  exact ⟨fun h ↦ h.trans hrhs.symm, fun h ↦ h.trans hrhs⟩
end EuclideanBridges
section TransportHelpers
private def hilbertBasisTransport {ι ι' H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (b : HilbertBasis ι ℂ H₁) (e : ι' ≃ ι) (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    HilbertBasis ι' ℂ H₂ := by
  let v : ι' → H₂ := fun i ↦ U (b (e i))
  have horth : Orthonormal ℂ v :=
    U.toLinearIsometry.orthonormal_comp_iff.mpr (b.orthonormal.comp e e.injective)
  have hcl : (⊤ : Submodule ℂ H₂) ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [Submodule.topologicalClosure_eq_top_iff.mpr]
    rw [Submodule.eq_bot_iff]; intro g hg
    have hUg0 : U.symm g = 0 := by
      apply b.repr.injective; ext j; rw [HilbertBasis.repr_apply_apply]
      have hm := (Submodule.mem_orthogonal _ _).mp hg (v (e.symm j))
        (Submodule.subset_span ⟨e.symm j, rfl⟩)
      simpa [v, e.apply_symm_apply, U.inner_map_eq_flip] using hm
    exact U.symm.injective (by simpa using hUg0)
  exact HilbertBasis.mk horth hcl
private lemma hilbertBasisTransport_apply {ι ι' H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (b : HilbertBasis ι ℂ H₁) (e : ι' ≃ ι) (U : H₁ ≃ₗᵢ[ℂ] H₂) (i : ι') :
    hilbertBasisTransport b e U i = U (b (e i)) := by
  unfold hilbertBasisTransport; exact congrFun (HilbertBasis.coe_mk _ _) i
private lemma transport_fwd_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (e : α ≃ᵐ β) (h₀ : μ Set.univ ≠ 0) (f : Lp ℂ 2 μ) :
    MemLp (fun y ↦ ((μ.real Set.univ).sqrt : ℂ) * (f : α → ℂ) (e.symm y)) 2
      ((μ Set.univ)⁻¹ • μ.map e) := by
  have hmp : MeasurePreserving e.symm (μ.map e) μ :=
    ⟨e.symm.measurable, by rw [Measure.map_map e.symm.measurable e.measurable,
      show (e.symm ∘ e : α → α) = id from funext e.symm_apply_apply, Measure.map_id]⟩
  exact (((Lp.memLp f).comp_measurePreserving hmp).const_mul _).smul_measure
    (ENNReal.inv_ne_top.mpr h₀)
private lemma transport_inv_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (e : α ≃ᵐ β) (h₀ : μ Set.univ ≠ 0) (ht : μ Set.univ ≠ ⊤)
    (g : Lp ℂ 2 ((μ Set.univ)⁻¹ • μ.map e)) :
    MemLp (fun x ↦ ((μ.real Set.univ).sqrt : ℂ)⁻¹ * (g : β → ℂ) (e x)) 2 μ := by
  let gf : β → ℂ := g
  have hmap_eq : μ.map e = μ Set.univ • ((μ Set.univ)⁻¹ • μ.map e) := by
    rw [smul_smul, ENNReal.mul_inv_cancel h₀ ht, one_smul]
  have hmem_map : MemLp (fun y ↦ ((μ.real Set.univ).sqrt : ℂ)⁻¹ * gf y) 2 (μ.map e) := by
    rw [hmap_eq]; exact ((Lp.memLp g).const_mul _).smul_measure ht
  exact hmem_map.comp_measurePreserving ⟨e.measurable, rfl⟩
private def transportProbLpEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (h₀ : μ Set.univ ≠ 0) (ht : μ Set.univ ≠ ⊤) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ((μ Set.univ)⁻¹ • μ.map e) := by
  let c : ℝ := (μ.real Set.univ).sqrt
  have hm_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos h₀ ht
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne'
  have hmp₁ : MeasurePreserving e μ (μ.map e) := ⟨e.measurable, rfl⟩
  have hmp₂ : MeasurePreserving e.symm (μ.map e) μ :=
    ⟨e.symm.measurable, by rw [Measure.map_map e.symm.measurable e.measurable,
      show (e.symm ∘ e : α → α) = id from funext e.symm_apply_apply, Measure.map_id]⟩
  have hmap_eq : μ.map e = μ Set.univ • ((μ Set.univ)⁻¹ • μ.map e) := by
    rw [smul_smul, ENNReal.mul_inv_cancel h₀ ht, one_smul]
  let L : Lp ℂ 2 μ ≃ₗ[ℂ] Lp ℂ 2 ((μ Set.univ)⁻¹ • μ.map e) :=
    { toFun := fun f ↦ (transport_fwd_memLp e h₀ f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]; apply MemLp.toLp_congr
        have hc := hmp₂.quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)
        filter_upwards [ae_iff.mpr (by rw [smul_apply, ae_iff.mp hc, smul_zero])] with y hy
        simp only [Pi.add_apply] at hy ⊢; rw [hy, mul_add]
      map_smul' := fun z f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; apply MemLp.toLp_congr
        have hc := hmp₂.quasiMeasurePreserving.ae (Lp.coeFn_smul z f)
        filter_upwards [ae_iff.mpr (by rw [smul_apply, ae_iff.mp hc, smul_zero])] with y hy
        simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢; rw [hy]; ring
      invFun := fun g ↦ (transport_inv_memLp e h₀ ht g).toLp _
      left_inv := fun f ↦ Lp.ext <| by
        let tf : β → ℂ := (transport_fwd_memLp e h₀ f).toLp _
        have hae_map : ∀ᵐ y ∂(μ.map e), tf y = (c : ℂ) * (f : α → ℂ) (e.symm y) := by
          rw [hmap_eq]
          exact ae_iff.mpr (by
            rw [smul_apply, ae_iff.mp (transport_fwd_memLp e h₀ f).coeFn_toLp, smul_zero])
        filter_upwards [(transport_inv_memLp e h₀ ht _).coeFn_toLp,
          hmp₁.quasiMeasurePreserving.ae hae_map] with x hx₁ hx₂
        change ((transport_inv_memLp e h₀ ht _).toLp _ : α → ℂ) x = f x
        rw [hx₁]; change (c : ℂ)⁻¹ * tf (e x) = f x
        rw [hx₂, e.symm_apply_apply, inv_mul_cancel_left₀ hc_ne]
      right_inv := fun g ↦ Lp.ext <| by
        have hae_inv := hmp₂.quasiMeasurePreserving.ae (transport_inv_memLp e h₀ ht g).coeFn_toLp
        filter_upwards [(transport_fwd_memLp e h₀ _).coeFn_toLp,
          ae_iff.mpr (by rw [smul_apply, ae_iff.mp hae_inv, smul_zero])] with y hy₁ hy₂
        change ((transport_fwd_memLp e h₀ _).toLp _ : β → ℂ) y = g y
        rw [hy₁, hy₂, e.apply_symm_apply, mul_inv_cancel_left₀ hc_ne] }
  refine L.isometryOfInner fun f₁ f₂ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  have hint : ∫ y, ⟪(L f₁ : β → ℂ) y, (L f₂ : β → ℂ) y⟫_ℂ ∂((μ Set.univ)⁻¹ • μ.map e) =
      ∫ y, ((c ^ 2 : ℝ) : ℂ) * ⟪(f₁ : α → ℂ) (e.symm y), (f₂ : α → ℂ) (e.symm y)⟫_ℂ
        ∂((μ Set.univ)⁻¹ • μ.map e) := by
    refine integral_congr_ae ?_
    filter_upwards [(transport_fwd_memLp e h₀ f₁).coeFn_toLp,
      (transport_fwd_memLp e h₀ f₂).coeFn_toLp] with y h₁ h₂
    change ⟪((transport_fwd_memLp e h₀ f₁).toLp _ : β → ℂ) y,
      ((transport_fwd_memLp e h₀ f₂).toLp _ : β → ℂ) y⟫_ℂ = _
    rw [h₁, h₂, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hint, integral_smul_measure, integral_const_mul, Complex.real_smul, ENNReal.toReal_inv,
    ← Measure.real_def, Real.sq_sqrt hm_pos.le]
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm_pos.ne'), one_mul]
  exact hmp₂.integral_comp e.symm.measurableEmbedding (fun x ↦ ⟪(f₁ : α → ℂ) x, (f₂ : α → ℂ) x⟫_ℂ)
end TransportHelpers
section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- On a finite-dimensional real inner product space, `genFourierMeasure` converts convolution of
finite Borel measures into pointwise multiplication. -/
theorem genFourierMeasure_conv {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : E) :
    genFourierMeasure (μ ∗ ν) ξ = genFourierMeasure μ ξ * genFourierMeasure ν ξ := by
  rw [genFourierMeasure_eq_charFun, genFourierMeasure_eq_charFun, genFourierMeasure_eq_charFun,
    charFun_conv]
private lemma fourier_indicator_genPosExpChar {Ω : Set E} (hΩ : MeasurableSet Ω) (lam ξ : E) :
    𝓕 (Ω.indicator (genPosExpChar lam)) ξ = genFourierMeasure (volume.restrict Ω) (ξ - lam) := by
  rw [Real.fourier_eq', genFourierMeasure_def, ← integral_indicator hΩ]; congr 1; ext x
  by_cases hx : x ∈ Ω
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, genPosExpChar_def, inner_sub_left,
      real_inner_comm x ξ, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [Set.indicator_of_notMem hx]
/-- For a measurable set `Ω ⊆ E`, the measure Fourier transform of `volume.restrict Ω` equals the
Fourier integral of `Ω.indicator 1`. -/
theorem genFourierMeasure_restrict_eq_fourier {Ω : Set E} (hΩ : MeasurableSet Ω) (ξ : E) :
    genFourierMeasure (volume.restrict Ω) ξ = 𝓕 (Ω.indicator (1 : E → ℂ)) ξ := by
  have h0 := fourier_indicator_genPosExpChar hΩ 0 ξ
  have h1 : (genPosExpChar (0 : E) : E → ℂ) = 1 := funext genPosExpChar_zero_left
  rw [h1, sub_zero] at h0; exact h0.symm
/-- Every spectrum `Λ` of a finite nonzero Borel measure on `E` is countable. -/
theorem HasMeasureSpectrum.countable {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) : Λ.Countable := by
  have : DiscreteTopology Λ := h.discreteTopology
  exact (TopologicalSpace.separableSpace_iff_countable (α := Λ)).mp inferInstance
/-- For any spectrum `Λ` of a finite nonzero Borel measure on `E`, `diracComb Λ` is locally
finite. -/
theorem HasMeasureSpectrum.isLocallyFiniteMeasure_diracComb {μ : Measure E} {Λ : Set E}
    (h : HasMeasureSpectrum μ Λ) : IsLocallyFiniteMeasure (diracComb Λ) :=
  MeasureTheory.isLocallyFiniteMeasure_diracComb fun _ hK ↦ h.finite_inter_of_isCompact hK
/-- **Jorgensen–Pedersen Criterion** on a finite-dimensional real inner product space: a finite
nonzero Borel measure `μ` has spectrum `Λ` if and only if
`∑' l : Λ, ‖genFourierMeasure μ (t + l.1)‖ ^ 2 = (μ.real Set.univ) ^ 2` for every `t : E`. -/
theorem hasMeasureSpectrum_iff_tsum_norm_genFourierMeasure_sq {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (Λ : Set E) :
    HasMeasureSpectrum μ Λ ↔
      ∀ t : E, ∑' l : Λ, ‖genFourierMeasure μ (t + l.val)‖ ^ 2 = (μ.real Set.univ) ^ 2 := by
  let d := Module.finrank ℝ E
  let Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let eM : E ≃ᵐ EuclideanSpace ℝ (Fin d) := Φ.toMeasurableEquiv
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (μ Set.univ)⁻¹ • μ.map eM
  have hμ₀ : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
  have hμ_lt : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  let m : ℝ := μ.real Set.univ
  have hm_pos : 0 < m := ENNReal.toReal_pos hμ₀ hμ_lt.ne
  have : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, Measure.map_apply eM.measurable MeasurableSet.univ, Set.preimage_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel hμ₀ hμ_lt.ne]⟩
  have hfour : ∀ ξ : E, fourierMeasure ν (Φ ξ) = (m : ℂ)⁻¹ * genFourierMeasure μ ξ := fun ξ ↦ by
    rw [fourierMeasure_smul, ENNReal.toReal_inv, ← Measure.real_def, Complex.ofReal_inv,
      fourierMeasure_def, integral_map eM.measurable.aemeasurable
        (measurable_expChar (Φ ξ)).aestronglyMeasurable, genFourierMeasure_def]
    congr 2; ext x; rw [expChar_def, LinearIsometryEquiv.coe_toMeasurableEquiv, Φ.inner_map_map]
  let Λ' : Set (EuclideanSpace ℝ (Fin d)) := Φ '' Λ
  have hsum_eq : (∀ ξ' : EuclideanSpace ℝ (Fin d), spectralSum ν Λ' ξ' = 1) ↔
      ∀ t : E, ∑' l : Λ, ‖genFourierMeasure μ (t + l.val)‖ ^ 2 = m ^ 2 := by
    let eΦ : Λ ≃ Λ' := Equiv.Set.image Φ Λ Φ.injective
    have key : ∀ t : E, spectralSum ν Λ' (Φ t) =
        m⁻¹ ^ 2 * ∑' l : Λ, ‖genFourierMeasure μ (t + l.val)‖ ^ 2 := fun t ↦ by
      rw [spectralSum_def, ← eΦ.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun l ↦ ?_
      change ‖fourierMeasure ν (Φ t + Φ l.val)‖ ^ 2 = _
      rw [← map_add Φ, hfour (t + l.val), norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hm_pos.le, mul_pow]
    refine ⟨fun h t ↦ ?_, fun h ξ' ↦ ?_⟩
    · have ht := (key t).symm.trans (h (Φ t))
      exact (mul_right_injective₀ (pow_ne_zero 2 (inv_ne_zero hm_pos.ne'))).eq_iff.mp
        (by rw [ht, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne')])
    · rw [← Φ.apply_symm_apply ξ', key (Φ.symm ξ'), h (Φ.symm ξ'), inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne')]
  rw [← hsum_eq, ← isSpectralPair_iff_spectralSum_eq_one ν Λ', ← isSpectralPair_neg ν Λ',
    isSpectralPair_iff_exists_hilbertBasis ν (-Λ'), hasMeasureSpectrum_iff,
    and_iff_right (inferInstance : IsFiniteMeasure μ), and_iff_right hμ]
  let U := transportProbLpEquiv eM μ hμ₀ hμ_lt.ne
  have hmp₂ : MeasurePreserving eM.symm (μ.map eM) μ :=
    ⟨eM.symm.measurable, by rw [Measure.map_map eM.symm.measurable eM.measurable,
      show (eM.symm ∘ eM : E → E) = id from funext eM.symm_apply_apply, Measure.map_id]⟩
  have hmp₁ : MeasurePreserving eM μ (μ.map eM) := ⟨eM.measurable, rfl⟩
  let eNeg : Λ ≃ (-Λ' : Set (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun l ↦ ⟨-Φ l.val, Set.neg_mem_neg.mpr ⟨l.val, l.property, rfl⟩⟩
      invFun := fun y ↦ ⟨Φ.symm (-y.val), by
        obtain ⟨z, hz, hzy⟩ := Set.mem_neg.mp y.property; simpa [hzy.symm] using hz⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  have hc_ne : ((m.sqrt : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne'
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨hilbertBasisTransport b eNeg.symm U, fun y ↦ Lp.ext ?_⟩
    rw [hilbertBasisTransport_apply]
    have hcomp := hmp₂.quasiMeasurePreserving.ae (hb (eNeg.symm y))
    filter_upwards [(transport_fwd_memLp eM hμ₀ (b (eNeg.symm y))).coeFn_toLp,
      ae_iff.mpr (by rw [smul_apply, ae_iff.mp hcomp, smul_zero]),
      expCharLp_ae_eq ν y.val] with z hzU hzc hze
    change ((transport_fwd_memLp eM hμ₀ (b (eNeg.symm y))).toLp _ :
      EuclideanSpace ℝ (Fin d) → ℂ) z = _
    rw [hzU, hzc, LinearIsometryEquiv.coe_symm_toMeasurableEquiv, mul_inv_cancel_left₀ hc_ne,
      hze, genPosExpChar_def, expChar_def]
    have heNeg : Φ (eNeg.symm y).val = -y.val := by simp [eNeg]
    rw [← Φ.inner_map_map (eNeg.symm y).val (Φ.symm z), heNeg, Φ.apply_symm_apply, inner_neg_left,
      Complex.ofReal_neg, mul_neg, neg_mul]
  · rintro ⟨b', hb'⟩
    refine ⟨hilbertBasisTransport b' eNeg U.symm, fun l ↦ ?_⟩
    rw [hilbertBasisTransport_apply, hb' (eNeg l)]
    have hmap_eq : μ.map eM = μ Set.univ • ν := by
      dsimp only [ν]; rw [smul_smul, ENNReal.mul_inv_cancel hμ₀ hμ_lt.ne, one_smul]
    have hexp_ae : ∀ᵐ z ∂(μ.map eM),
        (expCharLp ν (eNeg l).val : EuclideanSpace ℝ (Fin d) → ℂ) z = expChar (eNeg l).val z := by
      rw [hmap_eq]
      exact ae_iff.mpr (by rw [smul_apply, ae_iff.mp (expCharLp_ae_eq ν (eNeg l).val), smul_zero])
    filter_upwards [(transport_inv_memLp eM hμ₀ hμ_lt.ne (expCharLp ν (eNeg l).val)).coeFn_toLp,
      hmp₁.quasiMeasurePreserving.ae hexp_ae] with x hx₁ hx₂
    change ((transport_inv_memLp eM hμ₀ hμ_lt.ne (expCharLp ν (eNeg l).val)).toLp _ : E → ℂ) x = _
    have heNeg : (eNeg l).val = -Φ l.val := rfl
    rw [hx₁, hx₂, LinearIsometryEquiv.coe_toMeasurableEquiv, expChar_def, genPosExpChar_def,
      heNeg, inner_neg_left, Φ.inner_map_map, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
end FiniteDimensional
end GeneralSpectra

/-! ### 4. General spectral pair measures for possibly unbounded domains -/

section SpectralPairMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- A measurable set `Ω ⊆ E` and a locally finite Borel measure `μ` on `E` form a **spectral pair**
if `f ↦ 𝓕 (Ω.indicator f)` maps `L^1(Ω) ∩ L^2(Ω)` isometrically into `L^2(μ)` with dense range. -/
@[expose] def HasSpectralPairMeasure (Ω : Set E) (μ : Measure E) : Prop :=
  MeasurableSet Ω ∧ IsLocallyFiniteMeasure μ ∧
    (∀ f : E → ℂ, IntegrableOn f Ω volume → MemLp f 2 (volume.restrict Ω) →
      MemLp (𝓕 (Ω.indicator f)) 2 μ ∧
        ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂μ = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume) ∧
    Dense {g : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)}
lemma hasSpectralPairMeasure_def (Ω : Set E) (μ : Measure E) :
    HasSpectralPairMeasure Ω μ = (MeasurableSet Ω ∧ IsLocallyFiniteMeasure μ ∧
      (∀ f : E → ℂ, IntegrableOn f Ω volume → MemLp f 2 (volume.restrict Ω) →
        MemLp (𝓕 (Ω.indicator f)) 2 μ ∧
          ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂μ = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume) ∧
      Dense {g : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
        MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)}) := rfl
@[grind =] lemma hasSpectralPairMeasure_iff {Ω : Set E} {μ : Measure E} :
    HasSpectralPairMeasure Ω μ ↔ MeasurableSet Ω ∧ IsLocallyFiniteMeasure μ ∧
      (∀ f : E → ℂ, IntegrableOn f Ω volume → MemLp f 2 (volume.restrict Ω) →
        MemLp (𝓕 (Ω.indicator f)) 2 μ ∧
          ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂μ = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume) ∧
      Dense {g : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
        MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)} := Iff.rfl
lemma HasSpectralPairMeasure.measurableSet {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) : MeasurableSet Ω := h.1
lemma HasSpectralPairMeasure.isLocallyFiniteMeasure {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) : IsLocallyFiniteMeasure μ := h.2.1
lemma HasSpectralPairMeasure.memLp_fourier {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) {f : E → ℂ} (hf₁ : IntegrableOn f Ω volume)
    (hf₂ : MemLp f 2 (volume.restrict Ω)) : MemLp (𝓕 (Ω.indicator f)) 2 μ := (h.2.2.1 f hf₁ hf₂).1
lemma HasSpectralPairMeasure.integral_norm_fourier_sq {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) {f : E → ℂ} (hf₁ : IntegrableOn f Ω volume)
    (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂μ = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume := (h.2.2.1 f hf₁ hf₂).2
lemma HasSpectralPairMeasure.dense {Ω : Set E} {μ : Measure E} (h : HasSpectralPairMeasure Ω μ) :
    Dense {g : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)} := h.2.2.2
/-- A subset `Ω ⊆ E` is an **(unbounded) spectral set** if it admits a spectral pair measure `μ`. -/
@[expose] def IsUnboundedSpectralSet (Ω : Set E) : Prop :=
  ∃ μ : Measure E, HasSpectralPairMeasure Ω μ
lemma isUnboundedSpectralSet_def (Ω : Set E) :
    IsUnboundedSpectralSet Ω = ∃ μ : Measure E, HasSpectralPairMeasure Ω μ := rfl
@[grind =] lemma isUnboundedSpectralSet_iff {Ω : Set E} :
    IsUnboundedSpectralSet Ω ↔ ∃ μ : Measure E, HasSpectralPairMeasure Ω μ := Iff.rfl
lemma HasSpectralPairMeasure.isUnboundedSpectralSet {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) : IsUnboundedSpectralSet Ω := ⟨μ, h⟩
private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change Complex.reCLM (∫ a, ⟪(u : α → ℂ) a, (u : α → ℂ) a⟫_ℂ ∂ν) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, RCLike.inner_apply, RCLike.mul_conj]; norm_cast
private lemma memLp_toLp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_integrable_memLp_approx {ν : Measure E}
    (hB_lt : ∀ n : ℕ, ν (Metric.closedBall 0 n) < ⊤) (u : Lp ℂ 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E → ℂ) (_ : Integrable f ν) (hf₂ : MemLp f 2 ν), dist u (hf₂.toLp f) < ε := by
  let B : ℕ → Set E := fun n ↦ Metric.closedBall 0 n
  let fn : ℕ → E → ℂ := fun n ↦ (B n).indicator (u : E → ℂ)
  have hmem₂ : ∀ n, MemLp (fn n) 2 ν := fun n ↦
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      ((Lp.memLp u).restrict (B n))
  have hmem₁ : ∀ n, Integrable (fn n) ν := fun n ↦ by
    rw [integrable_indicator_iff measurableSet_closedBall]
    have : IsFiniteMeasure (ν.restrict (B n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB_lt n⟩
    exact ((Lp.memLp u).restrict (B n)).integrable one_le_two
  have hasm : ∀ n, AEStronglyMeasurable (fun x ↦ ‖(u : E → ℂ) x - fn n x‖ ^ 2) ν := fun n ↦ by
    have hd : AEStronglyMeasurable (fun x ↦ (u : E → ℂ) x - fn n x) ν :=
      (Lp.aestronglyMeasurable u).sub (hmem₂ n).aestronglyMeasurable
    exact (continuous_pow 2).comp_aestronglyMeasurable
      (continuous_norm.comp_aestronglyMeasurable hd)
  have htend : Tendsto (fun n ↦ ∫ x, ‖(u : E → ℂ) x - fn n x‖ ^ 2 ∂ν)
      atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(u : E → ℂ) x‖ ^ 2) hasm
      ((Lp.memLp u).integrable_norm_pow two_ne_zero)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ B n <;> simp [fn, hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.mem_atTop (Nat.ceil ‖x‖)] with n hn
      have hx : x ∈ B n := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn)
      simp [fn, Set.indicator_of_mem hx]
  rw [integral_zero] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (ε ^ 2) (sq_pos_of_pos hε)).exists
  refine ⟨fn n, hmem₁ n, hmem₂ n, ?_⟩
  have hdist_sq : dist u ((hmem₂ n).toLp (fn n)) ^ 2 = ∫ x, ‖(u : E → ℂ) x - fn n x‖ ^ 2 ∂ν := by
    rw [dist_eq_norm, lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u ((hmem₂ n).toLp (fn n)), (hmem₂ n).coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, Pi.sub_apply, hx₂]
  nlinarith [dist_nonneg (x := u) (y := (hmem₂ n).toLp (fn n))]
private def l1InterL2Submodule (Ω : Set E) : Submodule ℂ (E → ℂ) where
  carrier := {f | IntegrableOn f Ω volume ∧ MemLp f 2 (volume.restrict Ω)}
  zero_mem' := ⟨integrableOn_zero, MemLp.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, hf.2.const_smul c⟩
private def l1InterL2ToLp (Ω : Set E) :
    l1InterL2Submodule Ω →ₗ[ℂ] Lp ℂ 2 (volume.restrict Ω) where
  toFun f := f.property.2.toLp f.val
  map_add' _ _ := by rw [← MemLp.toLp_add]; rfl
  map_smul' _ _ := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl
private lemma denseRange_l1InterL2ToLp (Ω : Set E) : DenseRange (l1InterL2ToLp Ω) := by
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨f, hf₁, hf₂, hdist⟩ := exists_integrable_memLp_approx
    (fun n ↦ (Measure.restrict_le_self _).trans_lt (isCompact_closedBall (0 : E) n).measure_lt_top)
    u hε
  exact ⟨l1InterL2ToLp Ω ⟨f, hf₁, hf₂⟩, ⟨⟨f, hf₁, hf₂⟩, rfl⟩, hdist⟩
private def fourierIndicatorLinear {Ω : Set E} {μ : Measure E} (h : HasSpectralPairMeasure Ω μ) :
    l1InterL2Submodule Ω →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (h.memLp_fourier f.property.1 f.property.2).toLp (𝓕 (Ω.indicator f.val))
  map_add' f g := by
    rw [← MemLp.toLp_add]; apply MemLp.toLp_congr; refine EventuallyEq.of_eq ?_
    have hind : Ω.indicator (f + g : l1InterL2Submodule Ω).val =
        Ω.indicator f.val + Ω.indicator g.val := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hind]
    exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂
      ((integrable_indicator_iff h.measurableSet).mpr f.property.1)
      ((integrable_indicator_iff h.measurableSet).mpr g.property.1)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; apply MemLp.toLp_congr
    refine EventuallyEq.of_eq ?_
    have hind : Ω.indicator (c • f : l1InterL2Submodule Ω).val = c • Ω.indicator f.val := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hind]; exact VectorFourier.fourierIntegral_const_smul _ _ _ _ c
private lemma norm_fourierIndicatorLinear {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) (f : l1InterL2Submodule Ω) :
    ‖fourierIndicatorLinear h f‖ = ‖l1InterL2ToLp Ω f‖ := by
  have hsq : ‖fourierIndicatorLinear h f‖ ^ 2 = ‖l1InterL2ToLp Ω f‖ ^ 2 := by
    rw [fourierIndicatorLinear, LinearMap.coe_mk, AddHom.coe_mk, memLp_toLp_norm_sq_eq_integral,
      l1InterL2ToLp, LinearMap.coe_mk, AddHom.coe_mk, memLp_toLp_norm_sq_eq_integral,
      h.integral_norm_fourier_sq f.property.1 f.property.2]
  nlinarith [norm_nonneg (fourierIndicatorLinear h f), norm_nonneg (l1InterL2ToLp Ω f)]
/-- The canonical unitary equivalence `Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` extending
`f ↦ 𝓕 (Ω.indicator f)` from the dense subspace `L^1(Ω) ∩ L^2(Ω)`. -/
def spectralPairFourierEquiv {Ω : Set E} {μ : Measure E} (h : HasSpectralPairMeasure Ω μ) :
    Lp ℂ 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let L : Lp ℂ 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    (fourierIndicatorLinear h).extendOfIsometry (denseRange_l1InterL2ToLp Ω)
      (norm_fourierIndicatorLinear h)
  have hsurj : Function.Surjective L := by
    intro y
    have hsub : {g : Lp ℂ 2 μ | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
        MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)} ⊆ Set.range L := by
      rintro g ⟨f, hf₁, hf₂, hae⟩
      refine ⟨l1InterL2ToLp Ω ⟨f, hf₁, hf₂⟩, ?_⟩
      have hL := LinearMap.extendOfIsometry_eq (f := fourierIndicatorLinear h)
        (denseRange_l1InterL2ToLp Ω) (norm_fourierIndicatorLinear h) ⟨f, hf₁, hf₂⟩
      exact hL.trans (Lp.ext ((h.memLp_fourier hf₁ hf₂).coeFn_toLp.trans hae.symm))
    have hy : y ∈ closure (Set.range L) := (h.dense.mono hsub) y
    rwa [L.isometry.isUniformInducing.isComplete_range.isClosed.closure_eq] at hy
  exact LinearIsometryEquiv.ofSurjective L hsurj
/-- On `L^1(Ω) ∩ L^2(Ω)`, `spectralPairFourierEquiv h` agrees `μ`-almost everywhere with the
classical Fourier integral `𝓕 (Ω.indicator f)`. -/
theorem coeFn_spectralPairFourierEquiv_of_integrableOn {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) {f : E → ℂ} (hf₁ : IntegrableOn f Ω volume)
    (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    (spectralPairFourierEquiv h (hf₂.toLp f) : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f) := by
  have heq : spectralPairFourierEquiv h (hf₂.toLp f) = fourierIndicatorLinear h ⟨f, hf₁, hf₂⟩ :=
    LinearMap.extendOfIsometry_eq (f := fourierIndicatorLinear h)
      (denseRange_l1InterL2ToLp Ω) (norm_fourierIndicatorLinear h) ⟨f, hf₁, hf₂⟩
  rw [heq]; exact (h.memLp_fourier hf₁ hf₂).coeFn_toLp
private lemma indicator_ae_eq_of_restrict_ae_eq {Ω : Set E} (hΩ : MeasurableSet Ω)
    {f g : E → ℂ} (hfg : f =ᵐ[volume.restrict Ω] g) :
    Ω.indicator f =ᵐ[volume] Ω.indicator g := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : E | ¬ Ω.indicator f x = Ω.indicator g x} = {x : E | ¬ f x = g x} ∩ Ω := by
    ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hsub, ← Measure.restrict_apply' hΩ]; exact ae_iff.mp hfg
/-- Whenever `μ ≤ c • volume` for a finite constant `c ≠ ⊤`, `spectralPairFourierEquiv h f` agrees
`μ`-almost everywhere with the `L^2(E)` Plancherel Fourier transform of
`TauCeti.extendByZeroRestrict ℂ volume h.measurableSet.nullMeasurableSet f`. -/
theorem coeFn_spectralPairFourierEquiv_of_le_smul_volume {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ_le : μ ≤ c • volume)
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    (spectralPairFourierEquiv h f : E → ℂ) =ᵐ[μ]
      (𝓕 (TauCeti.extendByZeroRestrict ℂ (volume : Measure E)
        h.measurableSet.nullMeasurableSet f) : Lp ℂ 2 (volume : Measure E)) := by
  let ext : Lp ℂ 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    TauCeti.extendByZeroRestrict ℂ (volume : Measure E) h.measurableSet.nullMeasurableSet
  let R : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 μ := Lp.LpToLpOfMeasureLeSMul hc hμ_le
  let T₁ : Lp ℂ 2 (volume.restrict Ω) → Lp ℂ 2 μ := spectralPairFourierEquiv h
  let T₂ : Lp ℂ 2 (volume.restrict Ω) → Lp ℂ 2 μ := fun u ↦ R (𝓕 (ext u))
  have hT₁ : Continuous T₁ := (spectralPairFourierEquiv h).continuous
  have hT₂ : Continuous T₂ := R.continuous.comp
    ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp ext.continuous)
  have hac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    nonpos_iff_eq_zero.mp ((hμ_le s).trans (by simp [hs0]))
  have heq : T₁ f = T₂ f := by
    refine (denseRange_l1InterL2ToLp Ω).induction_on f (isClosed_eq hT₁ hT₂) ?_
    rintro ⟨g, hg₁, hg₂⟩; apply Lp.ext
    have hind_int : Integrable (Ω.indicator g) volume :=
      (integrable_indicator_iff h.measurableSet).mpr hg₁
    have hind_mem : MemLp (Ω.indicator g) 2 volume :=
      (memLp_indicator_iff_restrict h.measurableSet.nullMeasurableSet).mpr hg₂
    have hext_eq : ext (hg₂.toLp g) = hind_mem.toLp (Ω.indicator g) :=
      Lp.ext <| (TauCeti.coeFn_extendByZeroRestrict ℂ h.measurableSet.nullMeasurableSet
        (hg₂.toLp g)).trans <|
        (indicator_ae_eq_of_restrict_ae_eq h.measurableSet hg₂.coeFn_toLp).trans
          hind_mem.coeFn_toLp.symm
    have hfour_ae : ((𝓕 (ext (hg₂.toLp g)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator g) := by
      rw [hext_eq]; exact ae_iff.mpr (hac (ae_iff.mp (hind_int.coeFn_fourier_toLp hind_mem)))
    exact (coeFn_spectralPairFourierEquiv_of_integrableOn h hg₁ hg₂).trans
      (hfour_ae.symm.trans (Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ_le _).symm)
  exact (Lp.ext_iff.mp heq).trans (Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ_le _)
/-- Modifying `Ω` on a Lebesgue null set preserves `HasSpectralPairMeasure Ω μ`. -/
theorem HasSpectralPairMeasure.congr_ae {Ω Ω' : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) (hΩ' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    HasSpectralPairMeasure Ω' μ := by
  have hrest : (volume : Measure E).restrict Ω' = volume.restrict Ω :=
    Measure.restrict_congr_set hae.symm
  have hind : ∀ f : E → ℂ, 𝓕 (Ω'.indicator f) = 𝓕 (Ω.indicator f) := fun f ↦ by
    ext ξ; refine Real.fourier_congr_ae ?_ ξ
    have h0 := ae_eq_set.mp hae
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0.1 h0.2))
    by_cases hxΩ : x ∈ Ω <;> by_cases hxΩ' : x ∈ Ω' <;> simp_all
  refine ⟨hΩ', h.isLocallyFiniteMeasure, fun f hf₁ hf₂ ↦ ?_, ?_⟩
  · rw [IntegrableOn, hrest] at hf₁; rw [hrest] at hf₂; rw [hind f, hrest]
    exact h.2.2.1 f hf₁ hf₂
  · convert h.dense using 1; ext g; simp only [Set.mem_ofPred_eq, IntegrableOn, hrest, hind]
/-- Modifying `Ω` on a Lebesgue null set preserves `IsUnboundedSpectralSet Ω`. -/
theorem IsUnboundedSpectralSet.congr_ae {Ω Ω' : Set E} (h : IsUnboundedSpectralSet Ω)
    (hΩ' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') : IsUnboundedSpectralSet Ω' :=
  let ⟨μ, hμ⟩ := h; ⟨μ, hμ.congr_ae hΩ' hae⟩
/-- The whole space `Set.univ` forms a spectral pair with Lebesgue `volume` via Plancherel's
theorem. -/
theorem hasSpectralPairMeasure_univ :
    HasSpectralPairMeasure (Set.univ : Set E) (volume : Measure E) := by
  refine ⟨MeasurableSet.univ, inferInstance, fun f hf₁ hf₂ ↦ ?_, fun g ↦ ?_⟩
  · rw [integrableOn_univ] at hf₁; rw [Measure.restrict_univ] at hf₂; rw [Set.indicator_univ]
    have hmem : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
    refine ⟨hmem, ?_⟩
    rw [Measure.restrict_univ, ← memLp_toLp_norm_sq_eq_integral hmem,
      ← memLp_toLp_norm_sq_eq_integral hf₂, Lp.norm_toLp, Lp.norm_toLp,
      hf₁.eLpNorm_fourier_two_eq hf₂]
  · rw [Metric.mem_closure_iff]; intro ε hε
    let u : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ E ℂ).symm g
    obtain ⟨f, hf₁, hf₂, hdist⟩ := exists_integrable_memLp_approx
      (fun n ↦ (isCompact_closedBall (0 : E) n).measure_lt_top) u hε
    refine ⟨𝓕 (hf₂.toLp f), ⟨f, by rwa [integrableOn_univ], by rwa [Measure.restrict_univ], ?_⟩,
      ?_⟩
    · rw [Set.indicator_univ]; exact hf₁.coeFn_fourier_toLp hf₂
    · have hgu : g = 𝓕 u := ((Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply g).symm
      rw [hgu]
      change dist ((Lp.fourierTransformₗᵢ E ℂ) u) ((Lp.fourierTransformₗᵢ E ℂ) (hf₂.toLp f)) < ε
      rwa [(Lp.fourierTransformₗᵢ E ℂ).dist_map]
/-- The whole space `Set.univ` is an unbounded spectral set. -/
theorem isUnboundedSpectralSet_univ : IsUnboundedSpectralSet (Set.univ : Set E) :=
  ⟨volume, hasSpectralPairMeasure_univ⟩
/-- The empty set forms a spectral pair with the zero measure. -/
theorem hasSpectralPairMeasure_empty : HasSpectralPairMeasure (∅ : Set E) (0 : Measure E) := by
  refine ⟨MeasurableSet.empty, inferInstance, fun f _ _ ↦ ?_, fun g ↦ ?_⟩
  · have h0 : 𝓕 ((∅ : Set E).indicator f) = 0 := by ext ξ; simp [Real.fourier_eq]
    rw [h0]; simp
  · rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨g, ⟨0, integrableOn_zero, MemLp.zero, ?_⟩, by simpa using hε⟩
    simp [Filter.EventuallyEq]
/-- The empty set is an unbounded spectral set (with pair measure `0`). -/
theorem isUnboundedSpectralSet_empty : IsUnboundedSpectralSet (∅ : Set E) :=
  ⟨0, hasSpectralPairMeasure_empty⟩
private lemma inner_genPosExpChar_toLp_eq_fourier {Ω : Set E} (hΩ : MeasurableSet Ω)
    {t : E} (ht : MemLp (genPosExpChar t) 2 (volume.restrict Ω))
    {f : E → ℂ} (hf₂ : MemLp f 2 (volume.restrict Ω)) :
    ⟪ht.toLp (genPosExpChar t), hf₂.toLp f⟫_ℂ = 𝓕 (Ω.indicator f) t := by
  rw [L2.inner_def, Real.fourier_eq', ← integral_indicator hΩ]; refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hΩ).mp ht.coeFn_toLp,
    (ae_restrict_iff' hΩ).mp hf₂.coeFn_toLp] with x hx₁ hx₂
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hx₁ hx, hx₂ hx, RCLike.inner_apply,
      genPosExpChar_def, smul_eq_mul, ← Complex.exp_conj, mul_comm (f x)]
    congr 1; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, real_inner_comm t x]
    push_cast; ring
  · simp [Set.indicator_of_notMem hx]
/-- If `Ω` has finite-measure spectrum `Λ`, then `(volume Ω)⁻¹ • diracComb Λ` is a spectral pair
measure for `Ω`. -/
theorem HasSetSpectrum.hasSpectralPairMeasure_diracComb {Ω Λ : Set E} (h : HasSetSpectrum Ω Λ) :
    HasSpectralPairMeasure Ω ((volume Ω)⁻¹ • diracComb Λ) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using h.volume_lt_top⟩
  have hΛ_cnt : Λ.Countable := h.hasMeasureSpectrum.countable
  have hloc_comb : IsLocallyFiniteMeasure (diracComb Λ) :=
    h.hasMeasureSpectrum.isLocallyFiniteMeasure_diracComb
  have hinv_lt : (volume Ω)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr h.volume_pos
  let μ : Measure E := (volume Ω)⁻¹ • diracComb Λ
  have hloc : IsLocallyFiniteMeasure μ := ⟨fun x ↦ by
    obtain ⟨s, hs, hlt⟩ := hloc_comb.finiteAtNhds x
    exact ⟨s, hs, by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hinv_lt hlt⟩⟩
  let m : ℝ := volume.real Ω
  have hm_pos : 0 < m := ENNReal.toReal_pos h.volume_pos.ne' h.volume_lt_top.ne
  have hm_eq : (volume.restrict Ω).real Set.univ = m := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  have hexp_mem : ∀ lam : E, MemLp (genPosExpChar lam) 2 (volume.restrict Ω) := fun lam ↦
    MemLp.of_bound (measurable_genPosExpChar lam).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨b, hb⟩ := h.hasMeasureSpectrum.2.2
  have hb_eq : ∀ l : Λ, b l = ((m.sqrt : ℂ)⁻¹) • (hexp_mem l.val).toLp (genPosExpChar l.val) :=
    fun l ↦ Lp.ext <| (hb l).trans <| by
      rw [hm_eq]
      filter_upwards [Lp.coeFn_smul ((m.sqrt : ℂ)⁻¹) ((hexp_mem l.val).toLp _),
        (hexp_mem l.val).coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, Pi.smul_apply, smul_eq_mul, hx₂]
  have hinner_eq : ∀ (f : E → ℂ) (hf₂ : MemLp f 2 (volume.restrict Ω)) (l : Λ),
      ⟪b l, hf₂.toLp f⟫_ℂ = (m.sqrt : ℂ)⁻¹ * 𝓕 (Ω.indicator f) l.val := fun f hf₂ l ↦ by
    rw [hb_eq l, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      inner_genPosExpChar_toLp_eq_fourier h.measurableSet (hexp_mem l.val) hf₂]
  have hplanch : ∀ (f : E → ℂ) (hf₂ : MemLp f 2 (volume.restrict Ω)),
      MemLp (𝓕 (Ω.indicator f)) 2 μ ∧
        ∫ t, ‖𝓕 (Ω.indicator f) t‖ ^ 2 ∂μ = ∫ x in Ω, ‖f x‖ ^ 2 ∂volume := by
    intro f hf₂
    have hre := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner (hf₂.toLp f) (hf₂.toLp f))
    have hterm : ∀ l : Λ, (⟪hf₂.toLp f, b l⟫_ℂ * ⟪b l, hf₂.toLp f⟫_ℂ).re =
        m⁻¹ * ‖𝓕 (Ω.indicator f) l.val‖ ^ 2 := fun l ↦ by
      rw [← inner_conj_symm (hf₂.toLp f) (b l), mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hinner_eq f hf₂ l, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hm_pos.le]
    have hself : (⟪hf₂.toLp f, hf₂.toLp f⟫_ℂ).re = ‖hf₂.toLp f‖ ^ 2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hf₂.toLp f)).symm
    simp only [Complex.reCLM_apply, hterm, hself] at hre
    have hsum_f : HasSum (fun l : Λ ↦ ‖𝓕 (Ω.indicator f) l.val‖ ^ 2) (m * ‖hf₂.toLp f‖ ^ 2) := by
      simpa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] using hre.mul_left m
    have hmem_comb : MemLp (𝓕 (Ω.indicator f)) 2 (diracComb Λ) :=
      (memLp_two_diracComb_iff hΛ_cnt).mpr hsum_f.summable
    refine ⟨hmem_comb.smul_measure hinv_lt.ne, ?_⟩
    rw [integral_smul_measure, integral_norm_sq_diracComb hΛ_cnt, smul_eq_mul, ENNReal.toReal_inv,
      ← Measure.real_def, hsum_f.tsum_eq, inv_mul_cancel_left₀ hm_pos.ne',
      memLp_toLp_norm_sq_eq_integral hf₂]
  refine ⟨h.measurableSet, hloc, fun f _ hf₂ ↦ hplanch f hf₂, ?_⟩
  let Fmap : Lp ℂ 2 (volume.restrict Ω) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun u ↦ (hplanch u (Lp.memLp u)).1.toLp (𝓕 (Ω.indicator u))
      map_add' := fun u₁ u₂ ↦ by
        rw [← MemLp.toLp_add]; apply MemLp.toLp_congr; refine EventuallyEq.of_eq ?_
        have hi := indicator_ae_eq_of_restrict_ae_eq h.measurableSet (Lp.coeFn_add u₁ u₂)
        have hadd : 𝓕 (Ω.indicator (u₁ + u₂ : Lp ℂ 2 (volume.restrict Ω))) =
            𝓕 (Ω.indicator (u₁ : E → ℂ) + Ω.indicator (u₂ : E → ℂ)) := by
          ext ξ; refine Real.fourier_congr_ae (hi.trans (ae_of_all _ fun x ↦ ?_)) ξ
          by_cases hx : x ∈ Ω <;> simp [hx]
        rw [hadd]
        exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂
          ((integrable_indicator_iff h.measurableSet).mpr ((Lp.memLp u₁).integrable one_le_two))
          ((integrable_indicator_iff h.measurableSet).mpr ((Lp.memLp u₂).integrable one_le_two))
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; apply MemLp.toLp_congr
        refine EventuallyEq.of_eq ?_
        have hi := indicator_ae_eq_of_restrict_ae_eq h.measurableSet (Lp.coeFn_smul c u)
        have hsm : 𝓕 (Ω.indicator (c • u : Lp ℂ 2 (volume.restrict Ω))) =
            𝓕 (c • Ω.indicator (u : E → ℂ)) := by
          ext ξ; refine Real.fourier_congr_ae (hi.trans (ae_of_all _ fun x ↦ ?_)) ξ
          by_cases hx : x ∈ Ω <;> simp [hx]
        rw [hsm]; exact VectorFourier.fourierIntegral_const_smul _ _ _ _ c }
  let M : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range Fmap
  have hM_sub : (M : Set (Lp ℂ 2 μ)) ⊆ {g | ∃ f : E → ℂ, IntegrableOn f Ω volume ∧
      MemLp f 2 (volume.restrict Ω) ∧ (g : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator f)} := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, (Lp.memLp u).integrable one_le_two, Lp.memLp u,
      (hplanch u (Lp.memLp u)).1.coeFn_toLp⟩
  suffices htop : M.topologicalClosure = ⊤ by
    refine Dense.mono hM_sub fun g ↦ ?_
    rw [← Submodule.topologicalClosure_coe, htop]; trivial
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg; classical
  have hg_zero : ∀ l₀ : Λ, (g : E → ℂ) l₀.val = 0 := fun l₀ ↦ by
    have h0 : ⟪Fmap (b l₀), g⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hg _ ⟨b l₀, rfl⟩
    have hval : ∀ l : Λ, 𝓕 (Ω.indicator (b l₀)) l.val =
        if l = l₀ then (m.sqrt : ℂ) else 0 := fun l ↦ by
      have hlin := hinner_eq (b l₀) (Lp.memLp (b l₀)) l
      have htoLp : (Lp.memLp (b l₀)).toLp (b l₀) = b l₀ := by simp
      rw [htoLp, orthonormal_iff_ite.mp b.orthonormal l l₀] at hlin
      have hc_ne : ((m.sqrt : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne')
      by_cases hll : l = l₀
      · subst hll; simp only [↓reduceIte] at hlin ⊢
        exact mul_left_cancel₀ hc_ne (hlin.symm.trans (inv_mul_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne')).symm)
      · simp only [hll, ↓reduceIte] at hlin ⊢
        exact (mul_eq_zero.mp hlin.symm).resolve_left hc_ne
    rw [L2.inner_def] at h0
    have hae : (fun t ↦ ⟪(Fmap (b l₀) : E → ℂ) t, (g : E → ℂ) t⟫_ℂ) =ᵐ[μ]
        fun t ↦ star (𝓕 (Ω.indicator (b l₀)) t) * (g : E → ℂ) t := by
      filter_upwards [(hplanch (b l₀) (Lp.memLp (b l₀))).1.coeFn_toLp] with t ht
      change ⟪((hplanch (b l₀) (Lp.memLp (b l₀))).1.toLp _ : E → ℂ) t, (g : E → ℂ) t⟫_ℂ = _
      rw [ht, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rw [integral_congr_ae hae, integral_smul_measure,
      integral_diracComb hΛ_cnt (fun t ↦ star (𝓕 (Ω.indicator (b l₀)) t) * (g : E → ℂ) t),
      Complex.real_smul, ENNReal.toReal_inv, ← Measure.real_def] at h0
    have htsum : (∑' l : Λ, star (𝓕 (Ω.indicator (b l₀)) l.val) * (g : E → ℂ) l.val) =
        (m.sqrt : ℂ) * (g : E → ℂ) l₀.val := by
      have hcongr : (fun l : Λ ↦ star (𝓕 (Ω.indicator (b l₀)) l.val) * (g : E → ℂ) l.val) =
          fun l : Λ ↦ if l = l₀ then (m.sqrt : ℂ) * (g : E → ℂ) l₀.val else 0 := funext fun l ↦ by
        rw [hval l]; by_cases hll : l = l₀
        · subst hll; simp [Complex.conj_ofReal]
        · simp [hll]
      rw [hcongr, tsum_ite_eq]
    rw [htsum, Complex.ofReal_inv, ← mul_assoc] at h0
    have hcoef_ne : ((m : ℂ)⁻¹) * (m.sqrt : ℂ) ≠ 0 := mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hm_pos.ne'))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne')
    exact (mul_eq_zero.mp h0).resolve_left hcoef_ne
  have hnorm0 : ‖g‖ ^ 2 = 0 := by
    rw [lp_norm_sq_eq_integral, integral_smul_measure, integral_norm_sq_diracComb hΛ_cnt,
      smul_eq_mul]
    simp [hg_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
private lemma eq_smul_diracComb_of_hasSpectralPairMeasure {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    ∃ Λ : Set E, Λ.Countable ∧ μ = (volume Ω)⁻¹ • diracComb Λ := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hloc : IsLocallyFiniteMeasure μ := h.isLocallyFiniteMeasure
  let U := spectralPairFourierEquiv h
  let m : ℝ := volume.real Ω
  have hm_pos : 0 < m := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hexp_mem : ∀ lam : E, MemLp (genPosExpChar lam) 2 (volume.restrict Ω) := fun lam ↦
    MemLp.of_bound (measurable_genPosExpChar lam).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simp)
  have hexp_norm : ∀ lam : E, ‖(hexp_mem lam).toLp (genPosExpChar lam)‖ = m.sqrt := fun lam ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), memLp_toLp_norm_sq_eq_integral]
    simp [m, Measure.real_def]
  have hlower : ∀ S : Set E, MeasurableSet S → 0 < μ S → μ S < ⊤ → m⁻¹ ≤ μ.real S := by
    intro S hSm hSpos hSfin
    let gS : Lp ℂ 2 μ := indicatorConstLp 2 hSm hSfin.ne (1 : ℂ)
    let fS : Lp ℂ 2 (volume.restrict Ω) := U.symm gS
    have hUfS : (gS : E → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator (fS : E → ℂ)) := by
      have h₁ : U ((Lp.memLp fS).toLp (fS : E → ℂ)) = gS := by
        rw [Lp.toLp_coeFn fS (Lp.memLp fS), U.apply_symm_apply]
      rw [← h₁]
      exact coeFn_spectralPairFourierEquiv_of_integrableOn h ((Lp.memLp fS).integrable one_le_two)
        (Lp.memLp fS)
    have hS_ae : ∀ᵐ t ∂μ, t ∈ S → 𝓕 (Ω.indicator (fS : E → ℂ)) t = 1 := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hSm) (hμs := hSfin.ne) (c := (1 : ℂ)),
        hUfS] with t ht₁ ht₂ htS
      rw [← ht₂, ht₁, Set.indicator_of_mem htS]
    have hne : (S ∩ {t | t ∈ S → 𝓕 (Ω.indicator (fS : E → ℂ)) t = 1}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hcompl : S ⊆ {t | ¬ (t ∈ S → 𝓕 (Ω.indicator (fS : E → ℂ)) t = 1)} := fun t htS htP ↦
        Set.eq_empty_iff_forall_notMem.mp hemp t ⟨htS, htP⟩
      exact hSpos.ne' (measure_mono_null hcompl (ae_iff.mp hS_ae))
    obtain ⟨t₀, ht₀S, ht₀_eq⟩ := hne
    have hcs : (1 : ℝ) ≤ m.sqrt * (μ.real S).sqrt := by
      have h1 : ‖𝓕 (Ω.indicator (fS : E → ℂ)) t₀‖ = 1 := by
        rw [ht₀_eq ht₀S, norm_one]
      have hfS_eq : (Lp.memLp fS).toLp (fS : E → ℂ) = fS := Lp.toLp_coeFn fS (Lp.memLp fS)
      rw [← h1, ← inner_genPosExpChar_toLp_eq_fourier h.measurableSet (hexp_mem t₀) (Lp.memLp fS),
        hfS_eq]
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [hexp_norm t₀, show ‖fS‖ = (μ.real S).sqrt by
        rw [U.symm.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        simp [Real.sqrt_eq_rpow]]
    have hmul := mul_self_le_mul_self zero_le_one hcs
    rw [mul_one, mul_mul_mul_comm, Real.mul_self_sqrt hm_pos.le,
      Real.mul_self_sqrt MeasureTheory.measureReal_nonneg, mul_comm] at hmul
    exact (inv_le_iff_one_le_mul₀ hm_pos).mpr hmul
  have hupper : ∀ l : E, μ.real {l} ≤ m⁻¹ := fun l ↦ by
    have hf₁ : IntegrableOn (genPosExpChar l) Ω volume := (hexp_mem l).integrable one_le_two
    have hpl := h.integral_norm_fourier_sq hf₁ (hexp_mem l)
    have hval : 𝓕 (Ω.indicator (genPosExpChar l)) l = (m : ℂ) := by
      rw [fourier_indicator_genPosExpChar h.measurableSet l l, sub_self, genFourierMeasure_zero,
        Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
    have hle_int : μ.real {l} * m ^ 2 ≤ ∫ t, ‖𝓕 (Ω.indicator (genPosExpChar l)) t‖ ^ 2 ∂μ := by
      calc μ.real {l} * m ^ 2
          = ∫ t in ({l} : Set E), ‖𝓕 (Ω.indicator (genPosExpChar l)) t‖ ^ 2 ∂μ := by
            rw [integral_singleton, hval, Complex.norm_real, Real.norm_of_nonneg hm_pos.le,
              smul_eq_mul]
        _ ≤ ∫ t, ‖𝓕 (Ω.indicator (genPosExpChar l)) t‖ ^ 2 ∂μ :=
            setIntegral_le_integral
              ((h.memLp_fourier hf₁ (hexp_mem l)).integrable_norm_pow two_ne_zero)
              (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hrhs : ∫ x in Ω, ‖genPosExpChar l x‖ ^ 2 ∂volume = m := by simp [m, Measure.real_def]
    have hineq : μ.real {l} * m ^ 2 ≤ m := hle_int.trans_eq (hpl.trans hrhs)
    have h1 : μ.real {l} * m ≤ 1 := by nlinarith
    calc μ.real {l} = (μ.real {l} * m) * m⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]
      _ ≤ 1 * m⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
      _ = m⁻¹ := one_mul _
  let Λ : Set E := {l : E | 0 < μ {l}}
  have hatom : ∀ l ∈ Λ, μ {l} = (volume Ω)⁻¹ := fun l hl ↦ by
    obtain ⟨V, hV, hVlt⟩ := hloc.finiteAtNhds l
    have hl_lt : μ {l} < ⊤ :=
      (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV))).trans_lt hVlt
    have hreal_eq : μ.real {l} = m⁻¹ :=
      le_antisymm (hupper l) (hlower {l} (measurableSet_singleton l) hl hl_lt)
    dsimp only [m] at hreal_eq
    rw [← ENNReal.ofReal_toReal hl_lt.ne, ← Measure.real_def, hreal_eq, Measure.real_def,
      ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hpos.ne')]
  have hΛ_cnt : Λ.Countable := Measure.countable_meas_pos_of_disjoint_iUnion₀
    (μ := μ) (As := fun x : E ↦ ({x} : Set E))
    (fun x ↦ (measurableSet_singleton x).nullMeasurableSet)
    (fun x y hxy ↦ measure_mono_null (fun z hz ↦ absurd
      ((Set.mem_singleton_iff.mp hz.1).symm.trans (Set.mem_singleton_iff.mp hz.2)) hxy)
      measure_empty)
  have hΛ_meas : MeasurableSet Λ := hΛ_cnt.measurableSet
  have hdiff_null : μ (Set.univ \ Λ) = 0 := by
    have huniv : Set.univ \ Λ = ⋃ n : ℕ, (Metric.closedBall (0 : E) n \ Λ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun hx ↦ ⟨⌈‖x‖⌉₊, Nat.le_ceil ‖x‖, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [huniv, measure_iUnion_null_iff]; intro n
    let D := Metric.closedBall (0 : E) n \ Λ
    have hDm : MeasurableSet D := measurableSet_closedBall.diff hΛ_meas
    have hDlt : μ D < ⊤ :=
      (measure_mono Set.sdiff_subset).trans_lt (isCompact_closedBall (0 : E) n).measure_lt_top
    by_contra hDpos
    have hrad : ∀ x : E, ∃ r > (0 : ℝ), μ (D ∩ Metric.ball x r) < ENNReal.ofReal m⁻¹ := fun x ↦ by
      have hx_null : μ (D ∩ {x}) = 0 := by
        by_cases hxΛ : x ∈ Λ
        · have hemp : D ∩ {x} = ∅ := by
            ext y; simp only [D, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨_, hyΛ⟩ rfl; exact hyΛ hxΛ
          simp [hemp]
        · exact measure_mono_null Set.inter_subset_right (nonpos_iff_eq_zero.mp (not_lt.mp hxΛ))
      let A : ℕ → Set E := fun k ↦ D ∩ Metric.closedBall x ((k + 1 : ℝ)⁻¹)
      have hAnti : Antitone A := fun j k hjk ↦ Set.inter_subset_inter_right D
        (Metric.closedBall_subset_closedBall
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)))
      have hiInter : (⋂ k : ℕ, A k) = D ∩ {x} := by
        ext y; simp only [A, Set.mem_iInter, Set.mem_inter_iff, Metric.mem_closedBall,
          Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ⟨(hy 0).1, dist_eq_zero.mp (le_antisymm
          (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)⟩, fun ⟨hyD, hyx⟩ k ↦ ?_⟩
        · obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹; rw [zero_add]
          exact (hy k).2.trans ((inv_lt_comm₀ hε (by positivity)).mp
            (hk.trans (by linarith : (k : ℝ) < k + 1))).le
        · rw [hyx]; exact ⟨hyx ▸ hyD, by rw [dist_self]; positivity⟩
      have htend := MeasureTheory.tendsto_measure_iInter_atTop
        (fun _ ↦ (hDm.inter measurableSet_closedBall).nullMeasurableSet) hAnti
        ⟨0, ((measure_mono Set.inter_subset_left).trans_lt hDlt).ne⟩
      rw [hiInter, hx_null] at htend
      obtain ⟨k, hk⟩ := (htend.eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm_pos)))).exists
      exact ⟨(k + 1 : ℝ)⁻¹, by positivity,
        (measure_mono (Set.inter_subset_inter_right D Metric.ball_subset_closedBall)).trans_lt hk⟩
    choose r hr_pos hr_lt using hrad
    obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : E) n).elim_finite_subcover
      (fun x : E ↦ Metric.ball x (r x)) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
    have hD_sub : D ⊆ ⋃ x ∈ t, (D ∩ Metric.ball x (r x)) := fun y hy ↦ by
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hy.1)
      exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyx⟩
    have hex_pos : ∃ x ∈ t, 0 < μ (D ∩ Metric.ball x (r x)) := by
      by_contra hno; push Not at hno
      exact hDpos (measure_mono_null hD_sub ((measure_biUnion_null_iff t.countable_toSet).mpr
        fun x hxt ↦ nonpos_iff_eq_zero.mp (hno x hxt)))
    obtain ⟨x₀, _, hx₀_pos⟩ := hex_pos
    let S := D ∩ Metric.ball x₀ (r x₀)
    have hSlt : μ S < ENNReal.ofReal m⁻¹ := hr_lt x₀
    have hSle := hlower S (hDm.inter measurableSet_ball) hx₀_pos
      (hSlt.trans_le ENNReal.ofReal_lt_top.le)
    have hofReal := (ENNReal.ofReal_le_ofReal hSle).trans_eq
      (by rw [Measure.real_def, ENNReal.ofReal_toReal (hSlt.trans ENNReal.ofReal_lt_top).ne])
    exact hSlt.not_ge hofReal
  refine ⟨Λ, hΛ_cnt, ?_⟩
  have : Countable Λ := hΛ_cnt.to_subtype
  ext A hAm
  have hA_diff : μ (A \ Λ) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) hdiff_null
  rw [← measure_inter_add_sdiff A hΛ_meas, hA_diff, add_zero, smul_apply, diracComb_eq_sum_dirac,
    Measure.sum_apply _ hAm, smul_eq_mul, ← ENNReal.tsum_mul_left]
  have hiU : A ∩ Λ = ⋃ l : Λ, (A ∩ {l.val}) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨hxA, hxΛ⟩ ↦ ⟨x, hxΛ, hxA, rfl⟩, fun ⟨_, hxΛ, hxA, hxl⟩ ↦ ⟨hxA, hxl ▸ hxΛ⟩⟩
  have hdisj : Pairwise (Disjoint on fun l : Λ ↦ A ∩ {l.val}) := fun l₁ l₂ hne ↦
    Set.disjoint_left.mpr fun _ ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦
      hne (Subtype.ext ((Set.mem_singleton_iff.mp hx₁).symm.trans (Set.mem_singleton_iff.mp hx₂)))
  rw [hiU, measure_iUnion hdisj (fun l ↦ hAm.inter (measurableSet_singleton l.val))]
  refine tsum_congr fun l ↦ ?_
  rw [Measure.dirac_apply' l.val hAm]
  by_cases hlA : l.val ∈ A
  · rw [Set.inter_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr hlA), hatom l.val l.property,
      Set.indicator_of_mem hlA, Pi.one_apply, mul_one]
  · have hemp : A ∩ {l.val} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxl⟩ ↦
      hlA (Set.mem_singleton_iff.mp hxl ▸ hxA)
    rw [hemp, measure_empty, Set.indicator_of_notMem hlA, mul_zero]
/-- **Finite-Measure Bridge (Pedersen).** If `Ω ⊆ E` has positive finite Lebesgue measure and
admits any spectral pair measure `μ`, then `Ω` admits a discrete exponential spectrum `Λ`. -/
theorem HasSpectralPairMeasure.exists_hasSetSpectrum_of_volume_lt_top {Ω : Set E} {μ : Measure E}
    (h : HasSpectralPairMeasure Ω μ) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    ∃ Λ : Set E, HasSetSpectrum Ω Λ := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  obtain ⟨Λ, hΛ_cnt, hμ_eq⟩ := eq_smul_diracComb_of_hasSpectralPairMeasure h hpos hfin
  let m : ℝ := volume.real Ω
  have hm_pos : 0 < m := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hne_m : (volume.restrict Ω : Measure E) ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hpos.ne'
  refine ⟨Λ, h.measurableSet, hpos, hfin,
    (hasMeasureSpectrum_iff_tsum_norm_genFourierMeasure_sq hne_m Λ).mpr fun t ↦ ?_⟩
  have hexp : MemLp (genPosExpChar (-t)) 2 (volume.restrict Ω) :=
    MemLp.of_bound (measurable_genPosExpChar (-t)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simp)
  have hpl := h.integral_norm_fourier_sq (hexp.integrable one_le_two) hexp
  have hfour_eq : ∀ ξ : E, 𝓕 (Ω.indicator (genPosExpChar (-t))) ξ =
      genFourierMeasure (volume.restrict Ω) (t + ξ) := fun ξ ↦ by
    rw [fourier_indicator_genPosExpChar h.measurableSet (-t) ξ, sub_neg_eq_add, add_comm]
  simp_rw [hfour_eq] at hpl
  rw [hμ_eq, integral_smul_measure,
    integral_norm_sq_diracComb hΛ_cnt (fun ξ ↦ genFourierMeasure (volume.restrict Ω) (t + ξ)),
    smul_eq_mul, ENNReal.toReal_inv, ← Measure.real_def,
    show ∫ x in Ω, ‖genPosExpChar (-t) x‖ ^ 2 ∂volume = m by simp [m, Measure.real_def]] at hpl
  have hm_univ : (volume.restrict Ω).real Set.univ = m := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
  rw [hm_univ]
  have hmul := congrArg (m * ·) hpl
  rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, ← sq] at hmul
/-- On `EuclideanSpace ℝ (Fin d)` for any set `Ω` of positive finite Lebesgue measure,
`IsSpectralSet Ω` holds if and only if `IsUnboundedSpectralSet Ω` holds. -/
theorem isSpectralSet_iff_isUnboundedSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsSpectralSet Ω ↔ IsUnboundedSpectralSet Ω := by
  rw [← exists_hasLebesgueSpectrum_iff_isSpectralSet]
  simp_rw [← hasSetSpectrum_euclideanSpace_iff]
  exact ⟨fun ⟨Λ, hΛ⟩ ↦ hΛ.hasSpectralPairMeasure_diracComb.isUnboundedSpectralSet,
    fun ⟨μ, hμ⟩ ↦ hμ.exists_hasSetSpectrum_of_volume_lt_top hpos hfin⟩
end SpectralPairMeasure

end MeasureTheory


