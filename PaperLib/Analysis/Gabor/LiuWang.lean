module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.Gabor.Multidim.Basic

/-!
# Tiling Pairs, Lebesgue Spectral Pairs, and the Liu–Wang Conjecture

Foundations (under standard Lean axioms) for translational tiling pairs `IsTilingPair` and Lebesgue
spectral pairs
`IsLebesgueSpectralPair` on `EuclideanSpace ℝ (Fin d)` (and their 1D specialization via
`Gabor.realEquivEuclideanFinOne`), bridging directly to `MeasureTheory.IsTranslationalTile`,
`MeasureTheory.IsSpectralSet`, and `MeasureTheory.IsSpectralPair`, together with the canonical
Liu–Wang conditions (`Gabor.SatisfiesLiuWangConditions`), the canonical Liu–Wang conjecture
(`Gabor.LiuWangConjectureAt`, `Gabor.LiuWangConjecture`), unconditional sufficiency of the
Liu–Wang conditions (`Gabor.isGaborOrthonormalBasis_of_satisfiesLiuWangConditions`), the
zero-dimensional base case, conditional consequences, and concrete positive/negative witnesses.

## Main declarations

- `MeasureTheory.IsTilingPair`, `MeasureTheory.isTilingPair_def`, `MeasureTheory.isTilingPair_iff`,
  `MeasureTheory.IsTilingPair.measurableSet`, `MeasureTheory.IsTilingPair.volume_pos`,
  `MeasureTheory.IsTilingPair.volume_lt_top`, `MeasureTheory.IsTilingPair.countable`,
  `MeasureTheory.IsTilingPair.isTranslationalTile`,
  `MeasureTheory.isTranslationalTile_iff_exists_isTilingPair`,
  `MeasureTheory.isTilingPair_iff_ae_unique`,
  `MeasureTheory.IsTilingPair.congr_ae`, `MeasureTheory.isTilingPair_congr_ae`,
  `MeasureTheory.IsTilingPair.vadd`, `MeasureTheory.isTilingPair_vadd_iff`,
  `MeasureTheory.IsTilingPair.vadd_right`, `MeasureTheory.isTilingPair_vadd_right_iff`,
  `MeasureTheory.isTilingPair_of_isAddFundamentalDomain`, `MeasureTheory.isTilingPair_unitCubeIco`,
  `MeasureTheory.isTilingPair_centeredCube`, `MeasureTheory.isTilingPair_unitCube`,
  `MeasureTheory.not_isTilingPair_empty`, `MeasureTheory.not_isTilingPair_right_empty`,
  `MeasureTheory.not_isTilingPair_of_exists_not_isTranslationalTile`,
  `MeasureTheory.not_isTilingPair_unitCubeIco_two_smul`.
- `MeasureTheory.IsLebesgueSpectralPair`, `MeasureTheory.isLebesgueSpectralPair_def`,
  `MeasureTheory.isLebesgueSpectralPair_iff`,
  `MeasureTheory.IsLebesgueSpectralPair.measurableSet`,
  `MeasureTheory.IsLebesgueSpectralPair.volume_pos`,
  `MeasureTheory.IsLebesgueSpectralPair.volume_lt_top`,
  `MeasureTheory.IsLebesgueSpectralPair.isSpectralPair`,
  `MeasureTheory.IsLebesgueSpectralPair.countable`,
  `MeasureTheory.IsLebesgueSpectralPair.isSpectralSet`,
  `MeasureTheory.isSpectralSet_iff_exists_isLebesgueSpectralPair`,
  `MeasureTheory.IsLebesgueSpectralPair.congr_ae`,
  `MeasureTheory.isLebesgueSpectralPair_congr_ae`,
  `MeasureTheory.IsLebesgueSpectralPair.vadd`, `MeasureTheory.isLebesgueSpectralPair_vadd_iff`,
  `MeasureTheory.IsLebesgueSpectralPair.image_add_right`,
  `MeasureTheory.IsLebesgueSpectralPair.image_add_left`,
  `MeasureTheory.isLebesgueSpectralPair_vadd_right_iff`,
  `MeasureTheory.IsLebesgueSpectralPair.neg_spectrum`,
  `MeasureTheory.isLebesgueSpectralPair_neg_spectrum_iff`,
  `MeasureTheory.isLebesgueSpectralPair_unitCubeIco`,
  `MeasureTheory.isLebesgueSpectralPair_centeredCube`,
  `MeasureTheory.isLebesgueSpectralPair_unitCube`,
  `MeasureTheory.not_isLebesgueSpectralPair_empty`,
  `MeasureTheory.not_isLebesgueSpectralPair_right_empty`,
  `MeasureTheory.not_isLebesgueSpectralPair_of_exists_not_isSpectralSet`,
  `MeasureTheory.not_isLebesgueSpectralPair_unitCubeIco_two_smul`.
- `MeasureTheory.isTilingPair_finOne_iff`, `MeasureTheory.isLebesgueSpectralPair_finOne_iff`.
- `Gabor.SatisfiesLiuWangConditions`, `Gabor.satisfiesLiuWangConditions_def`,
  `Gabor.satisfiesLiuWangConditions_iff`, `Gabor.LiuWangConjectureAt`, `Gabor.LiuWangConjecture`,
  `Gabor.isGaborOrthonormalBasis_of_satisfiesLiuWangConditions`,
  `Gabor.isGaborOrthonormalBasis_iff_satisfiesLiuWangConditions_of_liuWangConjectureAt`,
  `Gabor.liuWangConjectureAt_zero`, `Gabor.satisfiesLiuWangConditions_indicator_unitCubeIco`,
  `Gabor.not_satisfiesLiuWangConditions_zero`,
  `Gabor.not_satisfiesLiuWangConditions_indicator_unitCubeIco_two_smul`.

## References

* Alberto Debernardi Pinos, Nir Lev, *Gabor orthonormal bases, tiling and periodicity*,
  arXiv:2109.02240 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Translational tiling pairs -/

section TilingPair

variable {d : ℕ}

/-- A pair `(Ω, T)` of subsets of `EuclideanSpace ℝ (Fin d)` is a **tiling pair** if `Ω` is
Borel measurable with `0 < volume Ω < ⊤`, `T` is countable, the translates `{t +ᵥ Ω : t ∈ T}`
are pairwise disjoint up to Lebesgue null sets, and their union covers `ℝ^d` almost everywhere. -/
@[expose] def IsTilingPair (Ω T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
    volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0

lemma isTilingPair_def (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTilingPair Ω T = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0) := rfl

@[grind =] lemma isTilingPair_iff {Ω T : Set (EuclideanSpace ℝ (Fin d))} :
    IsTilingPair Ω T ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := Iff.rfl

section TilingPairProjections
variable {Ω T : Set (EuclideanSpace ℝ (Fin d))}
lemma IsTilingPair.measurableSet (h : IsTilingPair Ω T) : MeasurableSet Ω := h.1

lemma IsTilingPair.volume_pos (h : IsTilingPair Ω T) : 0 < volume Ω := h.2.1

lemma IsTilingPair.volume_lt_top (h : IsTilingPair Ω T) : volume Ω < ⊤ := h.2.2.1

lemma IsTilingPair.countable (h : IsTilingPair Ω T) : T.Countable := h.2.2.2.1

lemma IsTilingPair.measure_inter_eq_zero (h : IsTilingPair Ω T)
    {t₁ t₂ : EuclideanSpace ℝ (Fin d)} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 := h.2.2.2.2.1 t₁ ht₁ t₂ ht₂ hne

lemma IsTilingPair.measure_diff_iUnion_eq_zero (h : IsTilingPair Ω T) :
    volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := h.2.2.2.2.2
end TilingPairProjections

/-- If `(Ω, T)` is a tiling pair, then `Ω` is a translational tile. -/
theorem IsTilingPair.isTranslationalTile {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTilingPair Ω T) : IsTranslationalTile Ω := by
  obtain ⟨hmeas, hpos, hfin, hT, hdisj, hcov⟩ := isTilingPair_iff.mp h
  exact isTranslationalTile_iff.mpr ⟨hmeas, hpos, hfin, T, hT, hdisj, hcov⟩

/-- A set `Ω` is a translational tile if and only if there exists `T` forming a tiling pair
`(Ω, T)`. -/
theorem isTranslationalTile_iff_exists_isTilingPair {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔ ∃ T, IsTilingPair Ω T := by
  rw [isTranslationalTile_iff]
  simp only [isTilingPair_iff]
  constructor
  · rintro ⟨hm, hp, hf, T, hT, hdisj, hcov⟩
    exact ⟨T, hm, hp, hf, hT, hdisj, hcov⟩
  · rintro ⟨T, hm, hp, hf, hT, hdisj, hcov⟩
    exact ⟨hm, hp, hf, T, hT, hdisj, hcov⟩

/-- `(Ω, T)` is a tiling pair if and only if `Ω` is measurable of positive finite volume and the
translates `{t +ᵥ Ω : t ∈ T}` cover almost every point of `ℝ^d` uniquely; countability of `T`
follows automatically from `σ`-finiteness of Lebesgue measure. -/
theorem isTilingPair_iff_ae_unique {Ω T : Set (EuclideanSpace ℝ (Fin d))} :
    IsTilingPair Ω T ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        ∀ᵐ x ∂volume, ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω := by
  rw [isTilingPair_iff]
  refine and_congr_right fun hmeas ↦ and_congr_right fun hpos ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hT, hdisj, hcov⟩; rw [ae_iff]
    let Over := ⋃ t₁ ∈ T, ⋃ t₂ ∈ T, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff hT).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff hT).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
    · right; obtain ⟨t₁, ht₁, hxt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot; apply hx; refine ⟨t₁, ⟨ht₁, hxt₁⟩, fun t₂ ⟨ht₂, hxt₂⟩ ↦ ?_⟩
      by_contra hne; exact hnot (Set.mem_iUnion₂.mpr ⟨t₂, ht₂, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne, hxt₂, hxt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  · intro hae
    have hbad : volume {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω} = 0 := mem_ae_iff.mp hae
    have hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 :=
      fun t₁ ht₁ t₂ ht₂ hne ↦ measure_mono_null (t := {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω})
        (fun x ⟨hx₁, hx₂⟩ hu ↦ hne (hu.unique ⟨ht₁, hx₁⟩ ⟨ht₂, hx₂⟩)) hbad
    have hcov : volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 :=
      measure_mono_null (t := {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω})
        (fun x ⟨_, hnot⟩ ⟨t, ⟨ht, hxt⟩, _⟩ ↦ hnot (Set.mem_iUnion₂.mpr ⟨t, ht, hxt⟩)) hbad
    have hpa : Pairwise (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin d))) on
        fun t : T ↦ t.val +ᵥ Ω) :=
      fun t₁ t₂ hne ↦ hdisj t₁.val t₁.property t₂.val t₂.property fun hv ↦ hne (Subtype.ext hv)
    have : Countable T := Set.countable_univ_iff.mp <| by
      rw [show (Set.univ : Set T) = {t : T | 0 < volume (t.val +ᵥ Ω)} by
        ext t; simp [measure_vadd, hpos]]
      exact Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun t : T ↦ (hmeas.const_vadd t.val).nullMeasurableSet) hpa
    exact ⟨Set.to_countable T, hdisj, hcov⟩

private lemma vadd_ae_eq_vadd {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hae : Ω =ᵐ[volume] Ω') (t : EuclideanSpace ℝ (Fin d)) :
    (t +ᵥ Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] (t +ᵥ Ω') := by
  have hs : ∀ s₁ s₂ : Set (EuclideanSpace ℝ (Fin d)), (t +ᵥ s₁) \ (t +ᵥ s₂) = t +ᵥ (s₁ \ s₂) :=
    fun _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae

/-- Tiling-pair membership is invariant under modifying the tile on a Lebesgue null set. -/
theorem IsTilingPair.congr_ae {Ω Ω' T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTilingPair Ω T) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTilingPair Ω' T := by
  obtain ⟨_, hpos, hfin, hT, hdisj, hcov⟩ := isTilingPair_iff.mp h
  have hvol : volume Ω' = volume Ω := (measure_congr hae).symm
  refine isTilingPair_iff.mpr ⟨hmeas, hvol ▸ hpos, hvol ▸ hfin, hT,
    fun t₁ ht₁ t₂ ht₂ hne ↦ by
      rw [measure_congr ((vadd_ae_eq_vadd hae t₁).symm.inter (vadd_ae_eq_vadd hae t₂).symm),
        hdisj t₁ ht₁ t₂ ht₂ hne], ?_⟩
  refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) (measure_union_null hcov
    ((measure_biUnion_null_iff hT).mpr fun t _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd hae t)).1))
  by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
  · right; obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hxt, fun hxt' ↦ hnot (Set.mem_iUnion₂.mpr ⟨t, ht, hxt'⟩)⟩
  · exact Or.inl ⟨hx, hmem⟩

/-- Two Borel sets coinciding almost everywhere form tiling pairs with the exact same translation
sets `T`. -/
theorem isTilingPair_congr_ae {Ω Ω' T : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTilingPair Ω T ↔ IsTilingPair Ω' T :=
  ⟨fun h ↦ h.congr_ae hmeas' hae, fun h ↦ h.congr_ae hmeas hae.symm⟩

/-- Translating the tile `Ω` by a fixed vector `a` preserves every tiling pair `(Ω, T)`. -/
theorem IsTilingPair.vadd {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTilingPair Ω T) (a : EuclideanSpace ℝ (Fin d)) : IsTilingPair (a +ᵥ Ω) T := by
  obtain ⟨hmeas, hpos, hfin, hT, hdisj, hcov⟩ := isTilingPair_iff.mp h
  refine isTilingPair_iff.mpr
    ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd], hT, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [show (t₁ +ᵥ (a +ᵥ Ω)) ∩ (t₂ +ᵥ (a +ᵥ Ω)) = a +ᵥ ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor <;> rintro ⟨h₁, h₂⟩ <;>
        exact ⟨by convert h₁ using 1; abel, by convert h₂ using 1; abel⟩,
      measure_vadd, hdisj t₁ ht₁ t₂ ht₂ hne]
  · rw [show Set.univ \ ⋃ t ∈ T, t +ᵥ (a +ᵥ Ω) = a +ᵥ (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) by
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor <;> intro hnot ⟨t, ht, hmem⟩ <;> apply hnot <;>
        exact ⟨t, ht, by convert hmem using 1; abel⟩,
      measure_vadd, hcov]

/-- `(a +ᵥ Ω, T)` is a tiling pair if and only if `(Ω, T)` is a tiling pair. -/
@[simp] theorem isTilingPair_vadd_iff {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) : IsTilingPair (a +ᵥ Ω) T ↔ IsTilingPair Ω T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

private lemma vadd_set_eq_image_add {E : Type*} [AddCommGroup E] (b : E) (S : Set E) :
    b +ᵥ S = (b + ·) '' S := by
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image]
  exact ⟨fun h ↦ ⟨-b + x, h, by abel⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩

/-- Translating the translation set `T` by `b` preserves tiling pairs. -/
theorem IsTilingPair.vadd_right {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTilingPair Ω T) (b : EuclideanSpace ℝ (Fin d)) : IsTilingPair Ω (b +ᵥ T) := by
  obtain ⟨hmeas, hpos, hfin, hT, hdisj, hcov⟩ := isTilingPair_iff.mp h
  rw [vadd_set_eq_image_add]
  refine isTilingPair_iff.mpr ⟨hmeas, hpos, hfin, hT.image (b + ·), ?_, ?_⟩
  · rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne
    have hne' : u₁ ≠ u₂ := fun heq ↦ hne (congrArg (b + ·) heq)
    rw [show (b + u₁) +ᵥ Ω = b +ᵥ (u₁ +ᵥ Ω) from (vadd_vadd b u₁ Ω).symm,
      show (b + u₂) +ᵥ Ω = b +ᵥ (u₂ +ᵥ Ω) from (vadd_vadd b u₂ Ω).symm,
      ← Set.vadd_set_inter, measure_vadd]
    exact hdisj u₁ hu₁ u₂ hu₂ hne'
  · rw [show (Set.univ \ ⋃ t ∈ (b + ·) '' T, t +ᵥ Ω) = b +ᵥ (Set.univ \ ⋃ u ∈ T, u +ᵥ Ω) by
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop,
        Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor
      · intro hnot ⟨u, hu, hmem⟩; apply hnot
        exact ⟨b + u, ⟨u, hu, rfl⟩, by convert hmem using 1; abel⟩
      · rintro hnot ⟨t, ⟨u, hu, rfl⟩, hmem⟩; apply hnot
        exact ⟨u, hu, by convert hmem using 1; abel⟩,
      measure_vadd, hcov]

/-- `(Ω, b +ᵥ T)` is a tiling pair if and only if `(Ω, T)` is a tiling pair. -/
@[simp] theorem isTilingPair_vadd_right_iff {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (b : EuclideanSpace ℝ (Fin d)) : IsTilingPair Ω (b +ᵥ T) ↔ IsTilingPair Ω T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_right (-b), fun h ↦ h.vadd_right b⟩

/-- Any Borel fundamental domain of positive finite Lebesgue measure for a countable additive
subgroup `G` of `EuclideanSpace ℝ (Fin d)` forms a tiling pair `(Ω, G)`. -/
theorem isTilingPair_of_isAddFundamentalDomain
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))} [Countable G]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hfund : IsAddFundamentalDomain G Ω volume) :
    IsTilingPair Ω (G : Set (EuclideanSpace ℝ (Fin d))) := by
  refine isTilingPair_iff.mpr
    ⟨hmeas, hpos, hfin, Set.to_countable _,
      fun t₁ ht₁ t₂ ht₂ hne ↦ hfund.aedisjoint (show (⟨t₁, ht₁⟩ : G) ≠ ⟨t₂, ht₂⟩ from
        fun heq ↦ hne (congrArg Subtype.val heq)), ?_⟩
  refine measure_mono_null ?_ (mem_ae_iff.mp hfund.ae_covers)
  rintro x ⟨_, hnot⟩ ⟨g, hgx⟩; apply hnot; refine Set.mem_iUnion₂.mpr ⟨(-g : G), (-g).property, ?_⟩
  change (g : EuclideanSpace ℝ (Fin d)) + x ∈ Ω at hgx
  simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hgx

/-- Positive witness: `([0, 1)^d, ℤ^d)` is a tiling pair in `EuclideanSpace ℝ (Fin d)`. -/
theorem isTilingPair_unitCubeIco (d : ℕ) :
    IsTilingPair (unitCubeIco d) (Set.range (zLatticeVec (d := d))) := by
  rw [← zLattice_def d]
  exact isTilingPair_of_isAddFundamentalDomain (measurableSet_unitCubeIco d)
    (by simp) (by simp) (isAddFundamentalDomain_unitCubeIco d)

/-- Positive witness: `([-1/2, 1/2)^d, ℤ^d)` is a tiling pair in `EuclideanSpace ℝ (Fin d)`. -/
theorem isTilingPair_centeredCube (d : ℕ) :
    IsTilingPair (centeredCube d) (Set.range (zLatticeVec (d := d))) := by
  rw [← zLattice_def d]
  exact isTilingPair_of_isAddFundamentalDomain (measurableSet_centeredCube d)
    (by simp) (by simp) (isAddFundamentalDomain_centeredCube d)

/-- Positive witness: `([0, 1]^d, ℤ^d)` is a tiling pair in `EuclideanSpace ℝ (Fin d)`. -/
theorem isTilingPair_unitCube (d : ℕ) :
    IsTilingPair (unitCubeIcc d) (Set.range (zLatticeVec (d := d))) :=
  (isTilingPair_unitCubeIco d).congr_ae (measurableSet_unitCubeIcc d)
    (unitCubeIco_ae_eq_unitCubeIcc d)

/-- Negative witness: the empty set never forms a tiling pair. -/
@[simp] theorem not_isTilingPair_empty (T : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsTilingPair (∅ : Set (EuclideanSpace ℝ (Fin d))) T := fun h ↦ by
  have := h.volume_pos; simp at this

/-- Negative witness: no set forms a tiling pair with the empty translation set. -/
@[simp] theorem not_isTilingPair_right_empty (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsTilingPair Ω (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have hcov := h.measure_diff_iUnion_eq_zero
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty]
    at hcov
  exact (by simp : (0 : ℝ≥0∞) < volume (unitCubeIcc d)).ne'
    (measure_mono_null (Set.subset_univ _) hcov)

/-- Negative witness (`d ≥ 1`): there exists a Borel set `Ω` (the gapped slab) with
`0 < volume Ω < ⊤` that fails to form a tiling pair `(Ω, T)` for *every* `T`. -/
theorem not_isTilingPair_of_exists_not_isTranslationalTile (d : ℕ) [NeZero d] :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        ∀ T : Set (EuclideanSpace ℝ (Fin d)), ¬ IsTilingPair Ω T :=
  let ⟨Ω, hm, hp, hf, hnt⟩ := exists_not_isTranslationalTile d
  ⟨Ω, hm, hp, hf, fun _ ht ↦ hnt ht.isTranslationalTile⟩

/-- Negative witness (`d ≥ 1`): `([0, 1)^d, 2 • ℤ^d)` is not a tiling pair. -/
theorem not_isTilingPair_unitCubeIco_two_smul (d : ℕ) [NeZero d] :
    ¬ IsTilingPair (unitCubeIco d) ((2 : ℝ) • Set.range (zLatticeVec (d := d))) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let B : Set (EuclideanSpace ℝ (Fin d)) := e₀ +ᵥ unitCubeIco d
  have hB_pos : 0 < volume B := by simp [B]
  refine hB_pos.ne' (measure_mono_null ?_ h.measure_diff_iUnion_eq_zero)
  intro x hx_cube
  refine ⟨Set.mem_univ x, fun hmem ↦ ?_⟩
  obtain ⟨t, ⟨u, ⟨k, rfl⟩, rfl⟩, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hmem
  have hx0 : x 0 ∈ Set.Ico (1 : ℝ) 2 := by
    obtain ⟨u', hu', hu'x⟩ := Set.mem_vadd_set.mp hx_cube
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) hu'x
    change e₀ 0 + u' 0 = x 0 at h0
    have he0 : e₀ 0 = 1 := by simp [e₀]
    have h0' := mem_unitCubeIco_iff.mp hu' 0
    exact ⟨by linarith [h0'.1], by linarith [h0'.2]⟩
  have hy0 := mem_unitCubeIco_iff.mp hy 0
  have hsum0 : ((2 : ℝ) • zLatticeVec k + y) 0 = x 0 := by
    simpa [vadd_eq_add] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) hyx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zLatticeVec_apply] at hsum0
  rw [← hsum0] at hx0
  have hk1 : (0 : ℝ) < (k 0 : ℝ) := by linarith [hx0.1, hy0.2]
  have hk2 : (k 0 : ℝ) < 1 := by linarith [hx0.2, hy0.1]
  have hk_int1 : 0 < k 0 := by exact_mod_cast hk1
  have hk_int2 : k 0 < 1 := by exact_mod_cast hk2
  omega

end TilingPair

/-! ### 2. Lebesgue spectral pairs -/

section LebesgueSpectralPair

variable {d : ℕ}

/-- A pair `(Ω, Λ)` of subsets of `EuclideanSpace ℝ (Fin d)` is a **Lebesgue spectral pair** if
`Ω` is Borel measurable with `0 < volume Ω < ⊤` and the normalized Lebesgue measure
`(volume Ω)⁻¹ • volume.restrict Ω` forms a spectral pair with `Λ`. -/
@[expose] def IsLebesgueSpectralPair (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ

lemma isLebesgueSpectralPair_def (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsLebesgueSpectralPair Ω Λ =
      (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ) := rfl

@[grind =] lemma isLebesgueSpectralPair_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsLebesgueSpectralPair Ω Λ ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ := Iff.rfl

section SpectralPairProjections
variable {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
lemma IsLebesgueSpectralPair.measurableSet (h : IsLebesgueSpectralPair Ω Λ) :
    MeasurableSet Ω := h.1

lemma IsLebesgueSpectralPair.volume_pos (h : IsLebesgueSpectralPair Ω Λ) :
    0 < volume Ω := h.2.1

lemma IsLebesgueSpectralPair.volume_lt_top (h : IsLebesgueSpectralPair Ω Λ) :
    volume Ω < ⊤ := h.2.2.1

lemma IsLebesgueSpectralPair.isSpectralPair (h : IsLebesgueSpectralPair Ω Λ) :
    IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ := h.2.2.2

lemma IsLebesgueSpectralPair.countable (h : IsLebesgueSpectralPair Ω Λ) :
    Λ.Countable := h.isSpectralPair.countable

lemma IsLebesgueSpectralPair.isProbabilityMeasure (h : IsLebesgueSpectralPair Ω Λ) :
    IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
  isProbabilityMeasure_normalized_restrict h.volume_pos h.volume_lt_top
end SpectralPairProjections

/-- If `(Ω, Λ)` is a Lebesgue spectral pair, then `Ω` is a spectral set. -/
theorem IsLebesgueSpectralPair.isSpectralSet {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) : IsSpectralSet Ω :=
  isSpectralSet_iff.mpr
    ⟨h.measurableSet, h.volume_pos, h.volume_lt_top,
      (isSpectralMeasure_iff _).mpr ⟨Λ, h.isSpectralPair⟩⟩

/-- A set `Ω` is a spectral set if and only if there exists `Λ` forming a Lebesgue spectral pair
`(Ω, Λ)`. -/
theorem isSpectralSet_iff_exists_isLebesgueSpectralPair {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectralSet Ω ↔ ∃ Λ, IsLebesgueSpectralPair Ω Λ := by
  simp only [isSpectralSet_iff, isSpectralMeasure_iff, isLebesgueSpectralPair_iff, exists_and_left]

/-- Lebesgue spectral-pair membership is invariant under modifying `Ω` on a Lebesgue null set. -/
theorem IsLebesgueSpectralPair.congr_ae {Ω Ω' Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsLebesgueSpectralPair Ω' Λ := by
  obtain ⟨_, hpos, hfin, hspec⟩ := isLebesgueSpectralPair_iff.mp h
  rw [isLebesgueSpectralPair_iff, measure_congr hae.symm, Measure.restrict_congr_set hae.symm]
  exact ⟨hmeas, hpos, hfin, hspec⟩

/-- Two Borel sets coinciding almost everywhere form Lebesgue spectral pairs with the exact same
spectra `Λ`. -/
theorem isLebesgueSpectralPair_congr_ae {Ω Ω' Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsLebesgueSpectralPair Ω Λ ↔ IsLebesgueSpectralPair Ω' Λ :=
  ⟨fun h ↦ h.congr_ae hmeas' hae, fun h ↦ h.congr_ae hmeas hae.symm⟩

/-- Translating `Ω` by `a` preserves every Lebesgue spectral pair `(Ω, Λ)`. -/
theorem IsLebesgueSpectralPair.vadd {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsLebesgueSpectralPair (a +ᵥ Ω) Λ := by
  obtain ⟨hmeas, hpos, hfin, hΛ⟩ := isLebesgueSpectralPair_iff.mp h
  refine isLebesgueSpectralPair_iff.mpr
    ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd], ?_⟩
  have hrest : (volume.restrict Ω).map (· + a) = volume.restrict (a +ᵥ Ω) := by
    rw [show a +ᵥ Ω = (· + a) '' Ω by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume a).restrict_image_emb
      (measurableEmbedding_addRight a) Ω).map_eq
  rw [show ((volume (a +ᵥ Ω))⁻¹ • volume.restrict (a +ᵥ Ω)) =
      ((volume Ω)⁻¹ • volume.restrict Ω).map (· + a) by
    rw [measure_vadd, Measure.map_smul _ (measurable_add_const a).aemeasurable, hrest]]
  exact hΛ.map_add_const a

/-- `(a +ᵥ Ω, Λ)` is a Lebesgue spectral pair if and only if `(Ω, Λ)` is. -/
@[simp] theorem isLebesgueSpectralPair_vadd_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) :
    IsLebesgueSpectralPair (a +ᵥ Ω) Λ ↔ IsLebesgueSpectralPair Ω Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Right translation of the spectrum `Λ` preserves Lebesgue spectral pairs. -/
theorem IsLebesgueSpectralPair.image_add_right {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsLebesgueSpectralPair Ω ((· + l₀) '' Λ) :=
  isLebesgueSpectralPair_iff.mpr
    ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, h.isSpectralPair.image_add_right l₀⟩

/-- Left translation of the spectrum `Λ` preserves Lebesgue spectral pairs. -/
theorem IsLebesgueSpectralPair.image_add_left {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsLebesgueSpectralPair Ω ((l₀ + ·) '' Λ) :=
  isLebesgueSpectralPair_iff.mpr
    ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, h.isSpectralPair.image_add_left l₀⟩

/-- `(Ω, l₀ +ᵥ Λ)` is a Lebesgue spectral pair if and only if `(Ω, Λ)` is. -/
@[simp] theorem isLebesgueSpectralPair_vadd_right_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsLebesgueSpectralPair Ω (l₀ +ᵥ Λ) ↔ IsLebesgueSpectralPair Ω Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.image_add_left (-l₀)
    rwa [vadd_set_eq_image_add, Set.image_image,
      show (fun x ↦ -l₀ + (l₀ + x)) = id from funext fun x ↦ neg_add_cancel_left l₀ x,
      Set.image_id] at h'
  · rw [vadd_set_eq_image_add]
    exact h.image_add_left l₀

/-- Negating the spectrum `Λ` preserves Lebesgue spectral pairs (bridging positive and negative
exponential sign conventions). -/
theorem IsLebesgueSpectralPair.neg_spectrum {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsLebesgueSpectralPair Ω Λ) : IsLebesgueSpectralPair Ω (-Λ) := by
  have := h.isProbabilityMeasure
  refine isLebesgueSpectralPair_iff.mpr ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, ?_⟩
  let μ := (volume Ω)⁻¹ • volume.restrict Ω
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  have hQ := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp h.isSpectralPair (-ξ)
  rw [spectralSum_def] at hQ ⊢
  let e : (-Λ : Set (EuclideanSpace ℝ (Fin d))) ≃ Λ :=
    { toFun := fun l ↦ ⟨-l.val, Set.mem_neg.mp l.property⟩
      invFun := fun l ↦ ⟨-l.val, Set.neg_mem_neg.mpr l.property⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  rw [← hQ, ← e.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  change ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 = ‖fourierMeasure μ (-ξ + (-l.val))‖ ^ 2
  rw [show -ξ + (-l.val) = -(ξ + l.val) by abel, fourierMeasure_neg, norm_star]

/-- `(Ω, -Λ)` is a Lebesgue spectral pair if and only if `(Ω, Λ)` is. -/
@[simp] theorem isLebesgueSpectralPair_neg_spectrum_iff {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsLebesgueSpectralPair Ω (-Λ) ↔ IsLebesgueSpectralPair Ω Λ :=
  ⟨fun h ↦ by simpa using h.neg_spectrum, fun h ↦ h.neg_spectrum⟩

/-- Positive witness: `([0, 1)^d, ℤ^d)` is a Lebesgue spectral pair in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isLebesgueSpectralPair_unitCubeIco (d : ℕ) :
    IsLebesgueSpectralPair (unitCubeIco d) (Set.range (zLatticeVec (d := d))) := by
  refine isLebesgueSpectralPair_iff.mpr
    ⟨measurableSet_unitCubeIco d, by simp, by simp, ?_⟩
  simpa using isSpectralPair_restrict_unitCubeIco d

/-- Positive witness: `([-1/2, 1/2)^d, ℤ^d)` is a Lebesgue spectral pair in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isLebesgueSpectralPair_centeredCube (d : ℕ) :
    IsLebesgueSpectralPair (centeredCube d) (Set.range (zLatticeVec (d := d))) := by
  refine isLebesgueSpectralPair_iff.mpr
    ⟨measurableSet_centeredCube d, by simp, by simp, ?_⟩
  simpa using isSpectralPair_restrict_centeredCube d

/-- Positive witness: `([0, 1]^d, ℤ^d)` is a Lebesgue spectral pair in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isLebesgueSpectralPair_unitCube (d : ℕ) :
    IsLebesgueSpectralPair (unitCubeIcc d) (Set.range (zLatticeVec (d := d))) :=
  (isLebesgueSpectralPair_unitCubeIco d).congr_ae (measurableSet_unitCubeIcc d)
    (unitCubeIco_ae_eq_unitCubeIcc d)

/-- Negative witness: the empty set never forms a Lebesgue spectral pair. -/
@[simp] theorem not_isLebesgueSpectralPair_empty (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsLebesgueSpectralPair (∅ : Set (EuclideanSpace ℝ (Fin d))) Λ := fun h ↦ by
  have := h.volume_pos; simp at this

/-- Negative witness: no set forms a Lebesgue spectral pair with the empty spectrum. -/
@[simp] theorem not_isLebesgueSpectralPair_right_empty (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsLebesgueSpectralPair Ω (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have := h.isProbabilityMeasure
  have hQ := ((isSpectralPair_iff_spectralSum_eq_one _ ∅).mp h.isSpectralPair) 0
  simp at hQ

/-- Negative witness (`d ≥ 1`): there exists a Borel set `Ω` (the gapped slab) with
`0 < volume Ω < ⊤` that fails to form a Lebesgue spectral pair `(Ω, Λ)` for *every* `Λ`. -/
theorem not_isLebesgueSpectralPair_of_exists_not_isSpectralSet (d : ℕ) [NeZero d] :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), ¬ IsLebesgueSpectralPair Ω Λ :=
  let ⟨Ω, hm, hp, hf, hns⟩ := exists_not_isSpectralSet d
  ⟨Ω, hm, hp, hf, fun _ hs ↦ hns hs.isSpectralSet⟩

private lemma intervalIntegral_exp_mul_int_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (m : ℝ) * t : ℝ) * Complex.I) = 0 := by
  let c : ℂ := -(2 * Real.pi * (m : ℝ) : ℝ) * Complex.I
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR))) Complex.I_ne_zero
  have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * (m : ℝ) * t : ℝ) * Complex.I := fun t ↦ by
    dsimp only [c]; push_cast; ring
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (-(2 * Real.pi * (m : ℝ) * x : ℝ) * Complex.I)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using h1.cexp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
    rw [harg 1]
    exact Complex.exp_eq_one_iff.mpr ⟨-m, by push_cast; ring⟩
  rw [hexp1]
  simp

/-- Negative witness (`d ≥ 1`): `([0, 1)^d, 2 • ℤ^d)` is not a Lebesgue spectral pair. -/
theorem not_isLebesgueSpectralPair_unitCubeIco_two_smul (d : ℕ) [NeZero d] :
    ¬ IsLebesgueSpectralPair (unitCubeIco d) ((2 : ℝ) • Set.range (zLatticeVec (d := d))) := by
  intro h
  have := h.isProbabilityMeasure
  let ξ₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hQ := ((isSpectralPair_iff_spectralSum_eq_one _ _).mp h.isSpectralPair) ξ₀
  have hzero : ∀ l : ((2 : ℝ) • Set.range (zLatticeVec (d := d)) : Set (EuclideanSpace ℝ (Fin d))),
      fourierMeasure ((volume (unitCubeIco d))⁻¹ • volume.restrict (unitCubeIco d))
        (ξ₀ + l.val) = 0 := by
    rintro ⟨_, _, ⟨k, rfl⟩, rfl⟩
    rw [volume_unitCubeIco, inv_one, one_smul, unitCubeIco_def,
      fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
        (fun _ ↦ zero_le_one)]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d)) ?_
    have hk0 : (ξ₀ + (2 : ℝ) • zLatticeVec k) 0 = ((1 + 2 * k 0 : ℤ) : ℝ) := by
      simp [ξ₀, PiLp.add_apply, PiLp.smul_apply]
    rw [hk0]
    exact intervalIntegral_exp_mul_int_eq_zero (by omega)
  rw [spectralSum_def] at hQ
  simp_rw [hzero, norm_zero, sq, mul_zero, tsum_zero] at hQ
  norm_num at hQ

end LebesgueSpectralPair

/-! ### 3. One-dimensional specialization (`ℝ` ↔ `Fin 1`) -/

section OneDimensional

private lemma realEquivEuclideanFinOne_image_vadd (t : ℝ) (Ω : Set ℝ) :
    Gabor.realEquivEuclideanFinOne '' (t +ᵥ Ω) =
      Gabor.realEquivEuclideanFinOne t +ᵥ (Gabor.realEquivEuclideanFinOne '' Ω) := by
  ext x
  simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-t + y, hy, ?_⟩
    ext i; fin_cases i; simp
  · rintro ⟨z, hz, hzx⟩
    refine ⟨t + z, by simpa using hz, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzx
    simp only [PiLp.add_apply, PiLp.neg_apply, Gabor.realEquivEuclideanFinOne_apply] at h0
    ext i
    rw [Subsingleton.elim i 0, Gabor.realEquivEuclideanFinOne_apply]
    linarith

private lemma measurableEmbedding_realEquivEuclideanFinOne :
    MeasurableEmbedding Gabor.realEquivEuclideanFinOne :=
  Gabor.realEquivEuclideanFinOne.toHomeomorph.measurableEmbedding

private lemma volume_realEquivEuclideanFinOne_image (S : Set ℝ) :
    volume (Gabor.realEquivEuclideanFinOne '' S) = volume S := by
  rw [show Gabor.realEquivEuclideanFinOne '' S = Gabor.realEquivEuclideanFinOne.symm ⁻¹' S by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy,
      fun hx ↦ ⟨Gabor.realEquivEuclideanFinOne.symm x, hx,
        Gabor.realEquivEuclideanFinOne.apply_symm_apply x⟩⟩]
  exact Gabor.measurePreserving_realEquivEuclideanFinOne_symm.measure_preimage_emb
    Gabor.realEquivEuclideanFinOne.symm.toHomeomorph.measurableEmbedding S

/-- One-dimensional specialization of `IsTilingPair`: `(Gabor.realEquivEuclideanFinOne '' Ω,
Gabor.realEquivEuclideanFinOne '' T)` is a tiling pair in `EuclideanSpace ℝ (Fin 1)` if and only
if `(Ω, T)` is a tiling pair on `ℝ`. -/
theorem isTilingPair_finOne_iff {Ω T : Set ℝ} :
    IsTilingPair (Gabor.realEquivEuclideanFinOne '' Ω)
        (Gabor.realEquivEuclideanFinOne '' T) ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := by
  have hmeas_iff : MeasurableSet (Gabor.realEquivEuclideanFinOne '' Ω) ↔ MeasurableSet Ω :=
    ⟨fun h ↦ by
      simpa [Set.preimage_image_eq _ Gabor.realEquivEuclideanFinOne.injective] using
        h.preimage Gabor.realEquivEuclideanFinOne.continuous.measurable,
      fun h ↦ measurableEmbedding_realEquivEuclideanFinOne.measurableSet_image.mpr h⟩
  have hcnt_iff : (Gabor.realEquivEuclideanFinOne '' T).Countable ↔ T.Countable :=
    ⟨fun h ↦ (Equiv.Set.image _ T Gabor.realEquivEuclideanFinOne.injective).countable_iff.mpr h,
      fun h ↦ h.image _⟩
  have hdisj_iff :
      (∀ t₁ ∈ Gabor.realEquivEuclideanFinOne '' T,
        ∀ t₂ ∈ Gabor.realEquivEuclideanFinOne '' T,
          t₁ ≠ t₂ → volume ((t₁ +ᵥ (Gabor.realEquivEuclideanFinOne '' Ω)) ∩
            (t₂ +ᵥ (Gabor.realEquivEuclideanFinOne '' Ω))) = 0) ↔
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) := by
    constructor
    · intro h t₁ ht₁ t₂ ht₂ hne
      have h' := h _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
        (fun heq ↦ hne (Gabor.realEquivEuclideanFinOne.injective heq))
      rwa [← realEquivEuclideanFinOne_image_vadd, ← realEquivEuclideanFinOne_image_vadd,
        ← Set.image_inter Gabor.realEquivEuclideanFinOne.injective,
        volume_realEquivEuclideanFinOne_image] at h'
    · rintro h _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
      rw [← realEquivEuclideanFinOne_image_vadd, ← realEquivEuclideanFinOne_image_vadd,
        ← Set.image_inter Gabor.realEquivEuclideanFinOne.injective,
        volume_realEquivEuclideanFinOne_image]
      exact h t₁ ht₁ t₂ ht₂ fun heq ↦ hne (congrArg _ heq)
  have hcov_eq :
      volume (Set.univ \ ⋃ t ∈ Gabor.realEquivEuclideanFinOne '' T,
          t +ᵥ (Gabor.realEquivEuclideanFinOne '' Ω)) =
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
    have himg : (Set.univ \ ⋃ t ∈ Gabor.realEquivEuclideanFinOne '' T,
          t +ᵥ (Gabor.realEquivEuclideanFinOne '' Ω)) =
        Gabor.realEquivEuclideanFinOne '' (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
      rw [Set.image_sdiff Gabor.realEquivEuclideanFinOne.injective,
        Set.image_univ_of_surjective Gabor.realEquivEuclideanFinOne.surjective]
      congr 1
      ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
        rw [← realEquivEuclideanFinOne_image_vadd] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, ⟨t, ht, hy⟩, rfl⟩
      · rintro ⟨y, ⟨t, ht, hy⟩, rfl⟩
        refine ⟨Gabor.realEquivEuclideanFinOne t, ⟨t, ht, rfl⟩, ?_⟩
        rw [← realEquivEuclideanFinOne_image_vadd]
        exact ⟨y, hy, rfl⟩
    rw [himg, volume_realEquivEuclideanFinOne_image]
  rw [isTilingPair_iff, hmeas_iff, volume_realEquivEuclideanFinOne_image, hcnt_iff, hdisj_iff,
    hcov_eq]

/-- One-dimensional specialization of `IsLebesgueSpectralPair`:
`(Gabor.realEquivEuclideanFinOne '' Ω, Gabor.realEquivEuclideanFinOne '' Λ)` is a Lebesgue
spectral pair in `EuclideanSpace ℝ (Fin 1)` if and only if `Ω` is Borel measurable of positive
finite measure, `Λ` is countable, and the 1D Parseval sum over `Λ` equals `1` everywhere on `ℝ`.
-/
theorem isLebesgueSpectralPair_finOne_iff {Ω Λ : Set ℝ} :
    IsLebesgueSpectralPair (Gabor.realEquivEuclideanFinOne '' Ω)
        (Gabor.realEquivEuclideanFinOne '' Λ) ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ Λ.Countable ∧
        ∀ ξ : ℝ,
          (∑' l : Λ, ‖((volume Ω)⁻¹.toReal : ℂ) *
            ∫ x in Ω, Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ + l.val : ℝ) * x : ℂ))‖ ^ 2) =
            1 := by
  have hmeas_iff : MeasurableSet (Gabor.realEquivEuclideanFinOne '' Ω) ↔ MeasurableSet Ω :=
    ⟨fun h ↦ by
      simpa [Set.preimage_image_eq _ Gabor.realEquivEuclideanFinOne.injective] using
        h.preimage Gabor.realEquivEuclideanFinOne.continuous.measurable,
      fun h ↦ measurableEmbedding_realEquivEuclideanFinOne.measurableSet_image.mpr h⟩
  rw [isLebesgueSpectralPair_iff, hmeas_iff, volume_realEquivEuclideanFinOne_image]
  refine and_congr_right fun hmeas ↦ and_congr_right fun hpos ↦ and_congr_right fun hfin ↦ ?_
  have : IsProbabilityMeasure
      ((volume Ω)⁻¹ • volume.restrict (Gabor.realEquivEuclideanFinOne '' Ω)) := by
    rw [← volume_realEquivEuclideanFinOne_image Ω]
    exact isProbabilityMeasure_normalized_restrict
      (by rwa [volume_realEquivEuclideanFinOne_image])
      (by rwa [volume_realEquivEuclideanFinOne_image])
  rw [isSpectralPair_iff_spectralSum_eq_one]
  have hfour : ∀ u : ℝ,
      fourierMeasure
          ((volume Ω)⁻¹ • volume.restrict (Gabor.realEquivEuclideanFinOne '' Ω))
          (Gabor.realEquivEuclideanFinOne u) =
        ((volume Ω)⁻¹.toReal : ℂ) *
          ∫ x in Ω, Complex.exp (-(2 * Real.pi * Complex.I) * ((u * x : ℝ) : ℂ)) := fun u ↦ by
    rw [fourierMeasure_smul, fourierMeasure_def,
      Gabor.measurePreserving_realEquivEuclideanFinOne.setIntegral_image_emb
        measurableEmbedding_realEquivEuclideanFinOne _ Ω]
    congr 1
    refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
    have hinner :
        ⟪Gabor.realEquivEuclideanFinOne u, Gabor.realEquivEuclideanFinOne x⟫_ℝ = u * x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [mul_comm]
    simp [expChar_def, hinner]
  let e : Λ ≃ (Gabor.realEquivEuclideanFinOne '' Λ) :=
    Equiv.Set.image Gabor.realEquivEuclideanFinOne Λ Gabor.realEquivEuclideanFinOne.injective
  have hsum_eq : ∀ ξ : ℝ,
      spectralSum
          ((volume Ω)⁻¹ • volume.restrict (Gabor.realEquivEuclideanFinOne '' Ω))
          (Gabor.realEquivEuclideanFinOne '' Λ) (Gabor.realEquivEuclideanFinOne ξ) =
        ∑' l : Λ, ‖((volume Ω)⁻¹.toReal : ℂ) *
          ∫ x in Ω, Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ + l.val : ℝ) * x : ℂ))‖ ^ 2 :=
    fun ξ ↦ by
      rw [spectralSum_def, ← e.tsum_eq]
      refine tsum_congr fun l ↦ ?_
      change ‖fourierMeasure _ (Gabor.realEquivEuclideanFinOne ξ +
          Gabor.realEquivEuclideanFinOne l.val)‖ ^ 2 = _
      rw [← map_add, hfour (ξ + l.val)]
      push_cast; rfl
  constructor
  · intro hQ
    have hcnt : Λ.Countable := by
      have hc := ((isSpectralPair_iff_spectralSum_eq_one _ _).mpr hQ).countable
      exact (Equiv.Set.image _ Λ Gabor.realEquivEuclideanFinOne.injective).countable_iff.mpr hc
    refine ⟨hcnt, fun ξ ↦ ?_⟩
    rw [← hsum_eq ξ]
    exact hQ (Gabor.realEquivEuclideanFinOne ξ)
  · rintro ⟨_, hQ⟩ ξ'
    have hξ' : ξ' = Gabor.realEquivEuclideanFinOne (Gabor.realEquivEuclideanFinOne.symm ξ') :=
      (Gabor.realEquivEuclideanFinOne.apply_symm_apply ξ').symm
    rw [hξ', hsum_eq]
    exact hQ (Gabor.realEquivEuclideanFinOne.symm ξ')

end OneDimensional

end MeasureTheory

/-! ### 4. The Liu–Wang Conjecture, Unconditional Sufficiency, and Witnesses -/

namespace Gabor

open MeasureTheory

section LiuWangConjecture

variable {d : ℕ}

/-- A triple `(g, T, S)` in dimension `d` satisfies the **Liu–Wang conditions** if there exists a
Borel measurable set `Ω ⊆ ℝ^d` of positive finite Lebesgue measure such that
`|g(x)| = vol(Ω)⁻¹/² · 1_Ω(x)` a.e., `(Ω, T)` is a tiling pair, and `(Ω, S)` is a
Lebesgue spectral pair. -/
@[expose] def SatisfiesLiuWangConditions (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (T S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      (∀ᵐ x ∂volume,
        ‖g x‖ = (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      IsTilingPair Ω T ∧ IsLebesgueSpectralPair Ω S

lemma satisfiesLiuWangConditions_def (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (T S : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesLiuWangConditions g T S =
      (∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
          (∀ᵐ x ∂volume, ‖g x‖ =
            (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x) ∧
          IsTilingPair Ω T ∧ IsLebesgueSpectralPair Ω S) := rfl

@[grind =] lemma satisfiesLiuWangConditions_iff {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {T S : Set (EuclideanSpace ℝ (Fin d))} :
    SatisfiesLiuWangConditions g T S ↔
      ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
          (∀ᵐ x ∂volume, ‖g x‖ =
            (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x) ∧
          IsTilingPair Ω T ∧ IsLebesgueSpectralPair Ω S := Iff.rfl

/-- Almost-everywhere equal windows satisfy the exact same Liu–Wang conditions. -/
theorem satisfiesLiuWangConditions_congr_ae {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hae : g₁ =ᵐ[volume] g₂) (T S : Set (EuclideanSpace ℝ (Fin d))) :
    SatisfiesLiuWangConditions g₁ T S ↔ SatisfiesLiuWangConditions g₂ T S := by
  refine exists_congr fun Ω ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hae, h] with x hgx hx; rw [← hgx, hx]
  · filter_upwards [hae, h] with x hgx hx; rw [hgx, hx]

/-- **Liu–Wang Conjecture in dimension `d`** ((under standard Lean axioms) `Prop`): every compactly
supported window
`g : ℝ^d → ℂ` generating a Gabor orthonormal basis `(g, T, S)` of `L²(ℝ^d)` satisfies
`SatisfiesLiuWangConditions g T S` (`|g| = vol(Ω)⁻¹/² 1_Ω` a.e., `(Ω, T)` tiling, `(Ω, S)`
spectral). -/
@[expose] def LiuWangConjectureAt (d : ℕ) : Prop :=
  ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ) (T S : Set (EuclideanSpace ℝ (Fin d))),
    HasCompactSupport g → IsGaborOrthonormalBasis g T S → SatisfiesLiuWangConditions g T S

lemma liuWangConjectureAt_def (d : ℕ) :
    LiuWangConjectureAt d =
      (∀ (g : EuclideanSpace ℝ (Fin d) → ℂ) (T S : Set (EuclideanSpace ℝ (Fin d))),
        HasCompactSupport g → IsGaborOrthonormalBasis g T S →
          SatisfiesLiuWangConditions g T S) :=
  rfl

@[grind =] lemma liuWangConjectureAt_iff {d : ℕ} :
    LiuWangConjectureAt d ↔
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ) (T S : Set (EuclideanSpace ℝ (Fin d))),
        HasCompactSupport g → IsGaborOrthonormalBasis g T S →
          SatisfiesLiuWangConditions g T S :=
  Iff.rfl

/-- **Liu–Wang Conjecture** ((under standard Lean axioms) `Prop`, `[LW03]`): `LiuWangConjectureAt d`
holds for every
positive dimension `d ≥ 1`. -/
@[expose] def LiuWangConjecture : Prop := ∀ d : ℕ, 1 ≤ d → LiuWangConjectureAt d

lemma liuWangConjecture_def :
    LiuWangConjecture = (∀ d : ℕ, 1 ≤ d → LiuWangConjectureAt d) := rfl

@[grind =] lemma liuWangConjecture_iff :
    LiuWangConjecture ↔ ∀ d : ℕ, 1 ≤ d → LiuWangConjectureAt d := Iff.rfl

/-- Under `SatisfiesLiuWangConditions g T S`, any `AEStronglyMeasurable` window `g` lies in
`L²(ℝ^d, ℂ)`. -/
theorem memLp_two_of_satisfiesLiuWangConditions {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (hg_meas : AEStronglyMeasurable g volume)
    (h : SatisfiesLiuWangConditions g T S) : MemLp g 2 volume := by
  obtain ⟨Ω, hmeas, hpos, hfin, hnorm, -, -⟩ := satisfiesLiuWangConditions_iff.mp h
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let c : ℝ := (Real.sqrt (volume Ω).toReal)⁻¹
  have hc_sq : c ^ 2 = (volume Ω).toReal⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hvol_pos.le]
  have hint_ind : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      c ^ 2 * Ω.indicator (fun _ ↦ (1 : ℝ)) x) volume :=
    ((integrableOn_const hfin.ne).integrable_indicator hmeas).const_mul (c ^ 2)
  have hnorm_mem : MemLp (fun x ↦ ‖g x‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq hg_meas.norm).mpr ?_
    refine hint_ind.congr' (hg_meas.norm.pow 2) ?_
    filter_upwards [hnorm] with x hx
    rw [hx, mul_pow]
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hc_sq]
  exact hnorm_mem.mono' hg_meas (.of_forall fun x ↦ by simp)

private lemma ae_norm_sq_and_zero_out_of_liuWang
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hnorm : ∀ᵐ x ∂volume,
      ‖g x‖ = (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ 1) x) :
    ((fun x ↦ (‖g x‖ ^ 2 : ℂ)) =ᵐ[volume]
      fun x ↦ ((volume Ω).toReal⁻¹ : ℂ) * Ω.indicator (fun _ ↦ (1 : ℂ)) x) ∧
    (∀ t : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂volume, x ∉ t +ᵥ Ω → g (x - t) = 0) := by
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc_sq : ((Real.sqrt (volume Ω).toReal)⁻¹) ^ 2 = (volume Ω).toReal⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hvol_pos.le]
  refine ⟨?_, fun t ↦ ?_⟩
  · filter_upwards [hnorm] with x hx
    have hsq : ‖g x‖ ^ 2 = (volume Ω).toReal⁻¹ * Ω.indicator (fun _ ↦ (1 : ℝ)) x := by
      rw [hx, mul_pow, hc_sq]
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ]
    rw [← Complex.ofReal_inj] at hsq
    push_cast at hsq
    by_cases hxΩ : x ∈ Ω <;> simpa [hxΩ] using hsq
  · have hsub := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      t).quasiMeasurePreserving.ae hnorm
    filter_upwards [hsub] with x hx hxnot
    have hnot : x - t ∉ Ω := fun hm ↦ hxnot (by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hm)
    simp only [Set.indicator_of_notMem hnot, mul_zero, norm_eq_zero] at hx
    exact hx

private lemma orthonormal_gaborSetSystemLp_of_liuWang
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_lp : MemLp g 2 volume)
    {Ω T S : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hnorm : ∀ᵐ x ∂volume,
      ‖g x‖ = (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ 1) x)
    (htile : IsTilingPair Ω T) (hspec_neg : IsLebesgueSpectralPair Ω (-S)) :
    Orthonormal ℂ (gaborSetSystemLp (hg_lp.toLp g) T S) := by
  classical
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    hspec_neg.isProbabilityMeasure
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω)⁻¹ • volume.restrict Ω
  obtain ⟨hnorm_sq, hzero_out⟩ := ae_norm_sq_and_zero_out_of_liuWang hpos hfin hnorm
  rw [orthonormal_iff_ite]
  rintro ⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨s₂, hs₂⟩⟩
  rw [gaborSetSystemLp_apply, gaborSetSystemLp_apply, L2.inner_def]
  have hae_in : (fun x ↦ ⟪(euclidTimeFreqShiftLp t₁ s₁ (hg_lp.toLp g) :
      EuclideanSpace ℝ (Fin d) → ℂ) x,
      (euclidTimeFreqShiftLp t₂ s₂ (hg_lp.toLp g) :
      EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ star (euclidTimeFreqShiftFun t₁ s₁ g x) *
        euclidTimeFreqShiftFun t₂ s₂ g x := by
    filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp t₁ s₁ hg_lp,
      coeFn_euclidTimeFreqShiftLp_toLp t₂ s₂ hg_lp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
  rw [integral_congr_ae hae_in]
  by_cases ht : t₁ = t₂
  · subst ht
    have hae_prod : (fun x ↦ star (euclidTimeFreqShiftFun t₁ s₁ g x) *
        euclidTimeFreqShiftFun t₁ s₂ g x) =ᵐ[volume]
        fun x ↦ (t₁ +ᵥ Ω).indicator (fun y ↦
          ((volume Ω).toReal⁻¹ : ℂ) *
            (star (expChar (-s₁) y) * expChar (-s₂) y)) x := by
      have hsub := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        t₁).quasiMeasurePreserving.ae hnorm_sq
      filter_upwards [hsub] with x hx
      simp only [euclidTimeFreqShiftFun_apply, star_mul']
      have hsq : star (g (x - t₁)) * g (x - t₁) = ((‖g (x - t₁)‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hmul : star (Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪s₁, x⟫_ℝ)) *
          star (g (x - t₁)) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪s₂, x⟫_ℝ) * g (x - t₁)) =
          (star (g (x - t₁)) * g (x - t₁)) *
            (star (expChar (-s₁) x) * expChar (-s₂) x) := by
        rw [← expBasisFun_eq_exp, ← expBasisFun_eq_exp, expBasisFun_def, expBasisFun_def]
        ring
      have hx' : ((‖g (x - t₁)‖ ^ 2 : ℝ) : ℂ) =
          ((volume Ω).toReal⁻¹ : ℂ) * Ω.indicator (fun _ ↦ (1 : ℂ)) (x - t₁) := by
        simpa using hx
      rw [hmul, hsq, hx']
      by_cases hxm : x - t₁ ∈ Ω
      · have hxv : x ∈ t₁ +ᵥ Ω := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxm
        simp [hxm, hxv]
      · have hxv : x ∉ t₁ +ᵥ Ω := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxm
        simp [hxm, hxv]
    rw [integral_congr_ae hae_prod, integral_indicator (hmeas.const_vadd t₁)]
    have hset_int : ∫ x in t₁ +ᵥ Ω, ((volume Ω).toReal⁻¹ : ℂ) *
          (star (expChar (-s₁) x) * expChar (-s₂) x) ∂volume =
        ∫ u in Ω, ((volume Ω).toReal⁻¹ : ℂ) *
          (star (expChar (-s₁) (t₁ + u)) * expChar (-s₂) (t₁ + u)) ∂volume := by
      rw [← integral_indicator (hmeas.const_vadd t₁), ← integral_indicator hmeas,
        ← integral_add_left_eq_self _ t₁]
      congr 1; ext u
      rw [Set.indicator_apply, Set.indicator_apply, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, neg_add_cancel_left]
    rw [hset_int]
    have hphase : (∫ u in Ω, ((volume Ω).toReal⁻¹ : ℂ) *
          (star (expChar (-s₁) (t₁ + u)) * expChar (-s₂) (t₁ + u)) ∂volume) =
        (star (expChar (-s₁) t₁) * expChar (-s₂) t₁) *
          ⟪expCharLp μ (-s₁), expCharLp μ (-s₂)⟫_ℂ := by
      have hinner : ⟪expCharLp μ (-s₁), expCharLp μ (-s₂)⟫_ℂ =
          ∫ u in Ω, ((volume Ω).toReal⁻¹ : ℂ) *
            (star (expChar (-s₁) u) * expChar (-s₂) u) ∂volume := by
        rw [L2.inner_def]
        have hae_ch : (fun u ↦ ⟪(expCharLp μ (-s₁) : EuclideanSpace ℝ (Fin d) → ℂ) u,
            (expCharLp μ (-s₂) : EuclideanSpace ℝ (Fin d) → ℂ) u⟫_ℂ) =ᵐ[μ]
            fun u ↦ star (expChar (-s₁) u) * expChar (-s₂) u := by
          filter_upwards [expCharLp_ae_eq μ (-s₁), expCharLp_ae_eq μ (-s₂)] with u h1 h2
          rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
        rw [integral_congr_ae hae_ch]
        dsimp only [μ]
        rw [integral_smul_measure, ENNReal.toReal_inv, ← integral_smul]
        congr 1; ext u; simp [Algebra.smul_def]
      rw [hinner, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [expChar_add_right, expChar_add_right, star_mul]
      ring
    rw [hphase]
    have horth := (orthonormal_iff_ite.mp hspec_neg.isSpectralPair.2.2.1)
      ⟨-s₁, Set.neg_mem_neg.mpr hs₁⟩ ⟨-s₂, Set.neg_mem_neg.mpr hs₂⟩
    rw [horth]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceIte, mul_one]
      rw [star_expChar, neg_neg, ← expChar_add_left, add_neg_cancel, expChar_zero_left]
    · have hne_neg : (⟨-s₁, Set.neg_mem_neg.mpr hs₁⟩ : ↥(-S)) ≠
          ⟨-s₂, Set.neg_mem_neg.mpr hs₂⟩ :=
        fun heq ↦ hs (neg_inj.mp (congrArg Subtype.val heq))
      have hne_pair : (⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ : ↥T × ↥S) ≠
          ⟨⟨t₁, ht₂⟩, ⟨s₂, hs₂⟩⟩ :=
        fun heq ↦ hs (congrArg (fun p : ↥T × ↥S ↦ p.2.val) heq)
      simp [hne_neg, hne_pair]
  · have hne_pair : (⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ : ↥T × ↥S) ≠
        ⟨⟨t₂, ht₂⟩, ⟨s₂, hs₂⟩⟩ :=
      fun heq ↦ ht (congrArg (fun p : ↥T × ↥S ↦ p.1.val) heq)
    simp only [hne_pair, ↓reduceIte]
    have hinter0 : volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 :=
      htile.measure_inter_eq_zero ht₁ ht₂ ht
    have hnot_both : ∀ᵐ x ∂volume, x ∉ (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω) :=
      ae_iff.mpr (by simpa using hinter0)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero_out t₁, hzero_out t₂, hnot_both] with x hz1 hz2 hnb
    simp only [euclidTimeFreqShiftFun_apply]
    by_cases h1 : x ∈ t₁ +ᵥ Ω
    · have h2 : x ∉ t₂ +ᵥ Ω := fun h2 ↦ hnb ⟨h1, h2⟩
      simp [hz2 h2]
    · simp [hz1 h1]

private lemma inner_expCharLp_weighted_shift_eq_zero
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_lp : MemLp g 2 volume)
    {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    [IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω)]
    (hzero_out : ∀ t, ∀ᵐ x ∂volume, x ∉ t +ᵥ Ω → g (x - t) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (t : EuclideanSpace ℝ (Fin d))
    (hinner0 : ∀ s ∈ S, ⟪euclidTimeFreqShiftLp t s (hg_lp.toLp g), f⟫_ℂ = 0)
    (hhfun_mem_μ : MemLp (fun u ↦ (star (g u) /
      (((Real.sqrt (volume Ω).toReal)⁻¹ : ℝ) : ℂ)) * f (t + u)) 2
      ((volume Ω)⁻¹ • volume.restrict Ω)) :
    ∀ s' : ↥(-S), ⟪expCharLp ((volume Ω)⁻¹ • volume.restrict Ω) s'.val,
      hhfun_mem_μ.toLp _⟫_ℂ = 0 := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω)⁻¹ • volume.restrict Ω
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let c : ℝ := (Real.sqrt (volume Ω).toReal)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvol_pos)
  let hfun : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ (star (g u) / (c : ℂ)) * f (t + u)
  rintro ⟨ms, hms⟩
  let s : EuclideanSpace ℝ (Fin d) := -ms
  have hs : s ∈ S := Set.mem_neg.mp hms
  have hneg_s : -s = ms := neg_neg ms
  have h0 := hinner0 s hs
  rw [L2.inner_def] at h0
  have hae_in : (fun x ↦ ⟪(euclidTimeFreqShiftLp t s (hg_lp.toLp g) :
      EuclideanSpace ℝ (Fin d) → ℂ) x, (f : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ star (expBasisFun s x) * (star (g (x - t)) * f x) := by
    filter_upwards [coeFn_euclidTimeFreqShiftLp_toLp t s hg_lp] with x hx
    rw [hx, RCLike.inner_apply, euclidTimeFreqShiftFun_apply, ← expBasisFun_eq_exp]
    change (f x) * star (expBasisFun s x * g (x - t)) = _
    rw [star_mul']; ring
  have hae_ind : (fun x ↦ star (expBasisFun s x) * (star (g (x - t)) * f x)) =ᵐ[volume]
      fun x ↦ (t +ᵥ Ω).indicator
        (fun y ↦ star (expBasisFun s y) * (star (g (y - t)) * f y)) x := by
    filter_upwards [hzero_out t] with x hzx
    by_cases hxm : x ∈ t +ᵥ Ω <;> simp [hxm, hzx]
  rw [integral_congr_ae hae_in, integral_congr_ae hae_ind,
    integral_indicator (hmeas.const_vadd t)] at h0
  have hchg : (∫ x in t +ᵥ Ω, star (expBasisFun s x) * (star (g (x - t)) * f x) ∂volume) =
      ∫ u in Ω, star (expBasisFun s (t + u)) * (star (g u) * f (t + u)) ∂volume := by
    rw [← integral_indicator (hmeas.const_vadd t), ← integral_indicator hmeas,
      ← integral_add_left_eq_self _ t]
    congr 1; ext u
    rw [Set.indicator_apply, Set.indicator_apply, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_cancel_left, add_sub_cancel_left]
  rw [hchg] at h0
  have hfac : (∫ u in Ω, star (expBasisFun s (t + u)) * (star (g u) * f (t + u)) ∂volume) =
      (star (expBasisFun s t) * (c : ℂ) * ((volume Ω).toReal : ℂ)) *
        ⟪expCharLp μ ms, hhfun_mem_μ.toLp _⟫_ℂ := by
    have hinner_μ : ⟪expCharLp μ ms, hhfun_mem_μ.toLp _⟫_ℂ =
        ((volume Ω).toReal⁻¹ : ℂ) * ∫ u in Ω, star (expChar ms u) * hfun u ∂volume := by
      rw [L2.inner_def]
      have hae_μ : (fun u ↦ ⟪(expCharLp μ ms : EuclideanSpace ℝ (Fin d) → ℂ) u,
          (hhfun_mem_μ.toLp hfun : EuclideanSpace ℝ (Fin d) → ℂ) u⟫_ℂ) =ᵐ[μ]
          fun u ↦ star (expChar ms u) * hfun u := by
        filter_upwards [expCharLp_ae_eq μ ms, hhfun_mem_μ.coeFn_toLp] with u h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
      rw [integral_congr_ae hae_μ]
      dsimp only [μ]; rw [integral_smul_measure, ENNReal.toReal_inv]; simp [Algebra.smul_def]
    rw [hinner_μ, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hvol_ne : ((volume Ω).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol_pos.ne'
    have hexp : star (expBasisFun s (t + u)) = star (expBasisFun s t) * star (expChar ms u) := by
      rw [expBasisFun_add_right, star_mul, expBasisFun_def, hneg_s, mul_comm]
    dsimp only [hfun]; rw [hexp]; field_simp [hc_ne, hvol_ne]
  rw [hfac, mul_eq_zero] at h0
  exact h0.resolve_left (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (expBasisFun_ne_zero s t))
    (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (Complex.ofReal_ne_zero.mpr hvol_pos.ne'))

private lemma ae_zero_on_vadd_of_orthogonal_gaborSetSystemLp
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_lp : MemLp g 2 volume) {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hnorm : ∀ᵐ x ∂volume,
      ‖g x‖ = (Real.sqrt (volume Ω).toReal)⁻¹ * Ω.indicator (fun _ ↦ 1) x)
    (hspec_neg : IsLebesgueSpectralPair Ω (-S))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (t : EuclideanSpace ℝ (Fin d))
    (hinner0 : ∀ s ∈ S, ⟪euclidTimeFreqShiftLp t s (hg_lp.toLp g), f⟫_ℂ = 0) :
    ∀ᵐ x ∂volume, x ∈ t +ᵥ Ω → f x = 0 := by
  classical
  have : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    hspec_neg.isProbabilityMeasure
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω)⁻¹ • volume.restrict Ω
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let c : ℝ := (Real.sqrt (volume Ω).toReal)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvol_pos)
  let hfun : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun u ↦ (star (g u) / (c : ℂ)) * f (t + u)
  have hf_shift_memLp : MemLp (fun u ↦ f (t + u)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume t)
  have hcoef_memLp_top :
      MemLp (fun u ↦ Ω.indicator (fun y ↦ star (g y) / (c : ℂ)) u) ⊤ volume := by
    have hmeas_c : AEStronglyMeasurable
        (fun u ↦ Ω.indicator (fun y ↦ star (g y) / (c : ℂ)) u) volume :=
      AEStronglyMeasurable.indicator (hg_meas.star.mul_const ((c : ℂ)⁻¹)) hmeas
    refine memLp_top_of_bound hmeas_c 1 ?_
    filter_upwards [hnorm] with u hu
    by_cases huΩ : u ∈ Ω
    · rw [Set.indicator_of_mem huΩ, norm_div, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hu,
        Set.indicator_of_mem huΩ, mul_one]
      exact le_of_eq (div_self hc_pos.ne')
    · simp [huΩ]
  have hhfun_mem_vol : MemLp (fun u ↦ Ω.indicator hfun u) 2 volume := by
    have heq : (fun u ↦ Ω.indicator hfun u) =
        fun u ↦ Ω.indicator (fun y ↦ star (g y) / (c : ℂ)) u * f (t + u) := by
      ext u; by_cases hu : u ∈ Ω <;> simp [hfun, hu]
    rw [heq]; exact hcoef_memLp_top.mul hf_shift_memLp
  have hhfun_mem_μ : MemLp hfun 2 μ :=
    ((memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mp hhfun_mem_vol).smul_measure
      (by simp [hpos.ne'])
  let hLp : Lp ℂ 2 μ := hhfun_mem_μ.toLp hfun
  have horth_spec : ∀ s' : ↥(-S), ⟪expCharLp μ s'.val, hLp⟫_ℂ = 0 :=
    inner_expCharLp_weighted_shift_eq_zero hg_lp hmeas hpos hfin
      (ae_norm_sq_and_zero_out_of_liuWang hpos hfin hnorm).2 t hinner0 hhfun_mem_μ
  have hhLp_orth : hLp ∈ (Submodule.span ℂ
      (Set.range fun s' : ↥(-S) ↦ expCharLp μ s'.val)).orthogonal := by
    rw [Submodule.mem_orthogonal]; intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun a _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hv
    rintro _ ⟨s', rfl⟩; exact horth_spec s'
  have hhLp_zero : hLp = 0 := by
    have hdense : (Submodule.span ℂ
        (Set.range fun s' : ↥(-S) ↦ expCharLp μ s'.val)).topologicalClosure = ⊤ := by
      simpa only [μ] using hspec_neg.isSpectralPair.2.2.2
    have hbot : (Submodule.span ℂ
        (Set.range fun s' : ↥(-S) ↦ expCharLp μ s'.val)).orthogonal = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp hdense
    rw [hbot, Submodule.mem_bot] at hhLp_orth
    exact hhLp_orth
  have hae_zero_μ : (hfun : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] 0 :=
    hhfun_mem_μ.coeFn_toLp.symm.trans (by
      change (hLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] 0
      rw [hhLp_zero]; exact Lp.coeFn_zero _ _ _)
  have hae_zero_res : (hfun : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] 0 := by
    change (volume.restrict Ω) {u | hfun u ≠ 0} = 0
    have hμ0 : μ {u | hfun u ≠ 0} = 0 := ae_iff.mp hae_zero_μ
    dsimp only [μ] at hμ0
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hμ0
    exact hμ0.resolve_left (by simp [hfin.ne])
  have hae_f_res : ∀ᵐ u ∂volume.restrict Ω, f (t + u) = 0 := by
    filter_upwards [hae_zero_res, ae_restrict_of_ae hnorm, ae_restrict_mem hmeas]
      with u hu_zero hu_norm huΩ
    dsimp only [hfun, Pi.zero_apply] at hu_zero
    rw [Set.indicator_of_mem huΩ, mul_one] at hu_norm
    have hgu_ne : star (g u) / (c : ℂ) ≠ 0 := by
      rw [div_ne_zero_iff]
      refine ⟨star_ne_zero.mpr (norm_ne_zero_iff.mp ?_),
        Complex.ofReal_ne_zero.mpr hc_pos.ne'⟩
      rw [hu_norm]; exact hc_pos.ne'
    exact (mul_eq_zero.mp hu_zero).resolve_left hgu_ne
  rw [ae_restrict_iff' hmeas] at hae_f_res
  have hmp := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    t).quasiMeasurePreserving.ae hae_f_res
  filter_upwards [hmp] with x hx hx_mem
  have hxm : x - t ∈ Ω := by
    simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx_mem
  simpa [add_sub_cancel] using hx hxm

/-- **Sufficiency of the Liu–Wang conditions (`[LW03, Lemma 3.1]`)**: if `g` is measurable and
`(g, T, S)` satisfies `SatisfiesLiuWangConditions`, then `G(g, T, S)` is an orthonormal basis of
`L²(ℝ^d, ℂ)`. Compact support of `g` is not needed. -/
theorem isGaborOrthonormalBasis_of_satisfiesLiuWangConditions
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {T S : Set (EuclideanSpace ℝ (Fin d))}
    (hg_meas : AEStronglyMeasurable g volume) (h : SatisfiesLiuWangConditions g T S) :
    IsGaborOrthonormalBasis g T S := by
  classical
  have hg_lp : MemLp g 2 volume := memLp_two_of_satisfiesLiuWangConditions hg_meas h
  obtain ⟨Ω, hmeas, hpos, hfin, hnorm, htile, hspec⟩ := satisfiesLiuWangConditions_iff.mp h
  have hspec_neg : IsLebesgueSpectralPair Ω (-S) := hspec.neg_spectrum
  rw [isGaborOrthonormalBasis_iff]
  refine ⟨hg_lp, isGaborOrthonormalBasisLp_iff.mpr
    ⟨orthonormal_gaborSetSystemLp_of_liuWang hg_lp hmeas hpos hfin hnorm htile hspec_neg, ?_⟩⟩
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  have hinner0 : ∀ (t : EuclideanSpace ℝ (Fin d)) (_ : t ∈ T)
      (s : EuclideanSpace ℝ (Fin d)) (_ : s ∈ S),
      ⟪euclidTimeFreqShiftLp t s (hg_lp.toLp g), f⟫_ℂ = 0 := fun t ht s hs ↦ by
    have hmem : euclidTimeFreqShiftLp t s (hg_lp.toLp g) ∈ (Submodule.span ℂ
        (Set.range (gaborSetSystemLp (hg_lp.toLp g) T S))).topologicalClosure :=
      Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨(⟨t, ht⟩, ⟨s, hs⟩), gaborSetSystemLp_apply _ _ _ _⟩)
    exact Submodule.inner_right_of_mem_orthogonal hmem hf
  have htile0 : ∀ t ∈ T, ∀ᵐ x ∂volume, x ∈ t +ᵥ Ω → f x = 0 := fun t ht ↦
    ae_zero_on_vadd_of_orthogonal_gaborSetSystemLp hg_meas hg_lp hmeas hpos hfin hnorm hspec_neg t
      (hinner0 t ht)
  have hcov_ae : ∀ᵐ x ∂volume, ∃ t ∈ T, x ∈ t +ᵥ Ω := by
    have hnull := htile.measure_diff_iUnion_eq_zero
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    change ¬ (∃ t ∈ T, x ∈ t +ᵥ Ω) at hx
    exact ⟨Set.mem_univ x, by simpa only [Set.mem_iUnion, exists_prop] using hx⟩
  have hall_t : ∀ᵐ x ∂volume, ∀ t ∈ T, x ∈ t +ᵥ Ω → f x = 0 :=
    (ae_ball_iff htile.countable).mpr htile0
  have hae_f0 : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hcov_ae, hall_t] with x ⟨t, ht, hxt⟩ hx
    exact hx t ht hxt
  rw [Submodule.mem_bot]
  exact Lp.ext (hae_f0.trans (Lp.coeFn_zero _ _ _).symm)

/-- Conditional equivalence between Gabor orthonormal bases (for compactly supported measurable
windows) and the Liu–Wang conditions under `LiuWangConjectureAt d`. -/
theorem isGaborOrthonormalBasis_iff_satisfiesLiuWangConditions_of_liuWangConjectureAt
    (hconj : LiuWangConjectureAt d) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_supp : HasCompactSupport g)
    {T S : Set (EuclideanSpace ℝ (Fin d))} :
    IsGaborOrthonormalBasis g T S ↔ SatisfiesLiuWangConditions g T S :=
  ⟨fun hb ↦ hconj g T S hg_supp hb,
    fun hlw ↦ isGaborOrthonormalBasis_of_satisfiesLiuWangConditions hg_meas hlw⟩

/-- Conditional consequence of `LiuWangConjecture`: in dimension `d ≥ 1`, any compactly supported
window `g` generating a Gabor orthonormal basis `(g, T, S)` yields a set `Ω` that is both a
translational tile (with tile set `T`) and a spectral set (with spectrum `S`). -/
theorem isTranslationalTile_and_isSpectralSet_of_liuWangConjecture
    (hconj : LiuWangConjecture) (hd : 1 ≤ d) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {T S : Set (EuclideanSpace ℝ (Fin d))} (hg_supp : HasCompactSupport g)
    (hb : IsGaborOrthonormalBasis g T S) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)), IsTranslationalTile Ω ∧ IsSpectralSet Ω ∧
      IsTilingPair Ω T ∧ IsLebesgueSpectralPair Ω S := by
  obtain ⟨Ω, _, _, _, _, htile, hspec⟩ := hconj d hd g T S hg_supp hb
  exact ⟨Ω, htile.isTranslationalTile, hspec.isSpectralSet, htile, hspec⟩

/-- **Zero-dimensional base case (`d = 0`)**: `LiuWangConjectureAt 0` holds unconditionally in Lean
with standard axioms
 (in dimension `0`, every `g` has constant modulus `1` on the single point, and `Ω = Set.univ`
forms both a tiling pair and a Lebesgue spectral pair with `T = S = Set.univ`). -/
theorem liuWangConjectureAt_zero : LiuWangConjectureAt 0 := by
  intro g T S _ hb
  obtain ⟨hg_lp, hbp⟩ := isGaborOrthonormalBasis_iff.mp hb
  have hT_ne : T.Nonempty := hbp.nonempty_left
  have hS_ne : S.Nonempty := hbp.nonempty_right
  have hT_univ : T = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x hT_ne.some ▸ hT_ne.some_mem
  have hS_univ : S = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x hS_ne.some ▸ hS_ne.some_mem
  have hvol_univ : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) = 1 := by
    rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = unitCubeIco 0 by
      ext x; simp [unitCubeIco_def]]
    exact volume_unitCubeIco 0
  have hnorm_g : ∀ x : EuclideanSpace ℝ (Fin 0), ‖g x‖ = 1 := by
    intro x
    have hnorm_lp : ‖hg_lp.toLp g‖ = 1 := hbp.norm_eq_one
    have hsq : (‖g x‖ ^ 2 : ℝ) = 1 := by
      have hi : ⟪hg_lp.toLp g, hg_lp.toLp g⟫_ℂ =
          ∫ y : EuclideanSpace ℝ (Fin 0),
            ⟪(hg_lp.toLp g : EuclideanSpace ℝ (Fin 0) → ℂ) y,
             (hg_lp.toLp g : EuclideanSpace ℝ (Fin 0) → ℂ) y⟫_ℂ ∂volume :=
        L2.inner_def (hg_lp.toLp g) (hg_lp.toLp g)
      have hae : (fun y : EuclideanSpace ℝ (Fin 0) ↦
          ⟪(hg_lp.toLp g : EuclideanSpace ℝ (Fin 0) → ℂ) y,
           (hg_lp.toLp g : EuclideanSpace ℝ (Fin 0) → ℂ) y⟫_ℂ) =ᵐ[volume]
          fun _ ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hg_lp.coeFn_toLp] with y hy
        rw [hy, Subsingleton.elim y x, RCLike.inner_apply, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [integral_congr_ae hae, integral_const, inner_self_eq_norm_sq_to_K, hnorm_lp] at hi
      have hi' : (1 : ℂ) = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Measure.real, hvol_univ] using hi
      exact (Complex.ofReal_inj.mp hi').symm
    nlinarith [norm_nonneg (g x)]
  have hrange_univ : Set.range (zLatticeVec (d := 0)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ ⟨0, Subsingleton.elim _ _⟩
  have hcube_univ : unitCubeIco 0 = Set.univ := by ext y; simp [unitCubeIco_def]
  have htile : IsTilingPair (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) T := by
    have h0 := isTilingPair_unitCubeIco 0
    rw [hcube_univ, hrange_univ] at h0
    rwa [hT_univ]
  have hspec : IsLebesgueSpectralPair (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) S := by
    have h0 := isLebesgueSpectralPair_unitCubeIco 0
    rw [hcube_univ, hrange_univ] at h0
    rwa [hS_univ]
  refine ⟨Set.univ, MeasurableSet.univ, by simp [hvol_univ], by simp [hvol_univ],
    .of_forall fun x ↦ ?_, htile, hspec⟩
  simp [hvol_univ, hnorm_g x]

/-- **Positive witness**: `(1_{[0,1)^d}, ℤ^d, ℤ^d)` satisfies `SatisfiesLiuWangConditions`. -/
theorem satisfiesLiuWangConditions_indicator_unitCubeIco (d : ℕ) :
    SatisfiesLiuWangConditions (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))
      (Set.range (zLatticeVec (d := d))) (Set.range (zLatticeVec (d := d))) := by
  refine ⟨unitCubeIco d, measurableSet_unitCubeIco d, by simp, by simp,
    .of_forall fun x ↦ ?_, isTilingPair_unitCubeIco d, isLebesgueSpectralPair_unitCubeIco d⟩
  rw [volume_unitCubeIco]
  by_cases hx : x ∈ unitCubeIco d <;> simp [hx]

/-- **Negative witness**: the zero window never satisfies `SatisfiesLiuWangConditions`. -/
@[simp] theorem not_satisfiesLiuWangConditions_zero (T S : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ SatisfiesLiuWangConditions (0 : EuclideanSpace ℝ (Fin d) → ℂ) T S := by
  rintro ⟨Ω, hmeas, hpos, hfin, hnorm, -, -⟩
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc_pos : 0 < (Real.sqrt (volume Ω).toReal)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hvol_pos)
  have hzero_on : ∀ᵐ x ∂volume.restrict Ω, False := by
    filter_upwards [ae_restrict_of_ae hnorm, ae_restrict_mem hmeas] with x hx hxΩ
    simp only [Pi.zero_apply, norm_zero, Set.indicator_of_mem hxΩ, mul_one] at hx
    exact hc_pos.ne hx
  have hΩ0 : volume Ω = 0 := by
    rw [← Measure.restrict_apply_univ]
    exact measure_mono_null (fun x _ ↦ show ¬ False from id) (ae_iff.mp hzero_on)
  exact hpos.ne' hΩ0

/-- **Negative witness (`d ≥ 1`)**: `(1_{[0,1)^d}, 2 • ℤ^d, ℤ^d)` fails
`SatisfiesLiuWangConditions`. -/
theorem not_satisfiesLiuWangConditions_indicator_unitCubeIco_two_smul (d : ℕ) [NeZero d] :
    ¬ SatisfiesLiuWangConditions (Set.indicator (unitCubeIco d) (fun _ ↦ (1 : ℂ)))
      ((2 : ℝ) • Set.range (zLatticeVec (d := d))) (Set.range (zLatticeVec (d := d))) := by
  rintro ⟨Ω, hmeas, hpos, hfin, hnorm, htile, -⟩
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc_pos : 0 < (Real.sqrt (volume Ω).toReal)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hvol_pos)
  have hae : unitCubeIco d =ᵐ[volume] Ω := by
    have hneq0 :
        volume {x : EuclideanSpace ℝ (Fin d) | ¬ (x ∈ unitCubeIco d ↔ x ∈ Ω)} = 0 := by
      rw [← ae_iff]
      filter_upwards [hnorm] with x hx
      by_cases hx1 : x ∈ unitCubeIco d <;> by_cases hx2 : x ∈ Ω
      · exact ⟨fun _ ↦ hx2, fun _ ↦ hx1⟩
      · simp only [Set.indicator_of_mem hx1, norm_one, Set.indicator_of_notMem hx2,
          mul_zero] at hx
        exact absurd hx one_ne_zero
      · simp only [Set.indicator_of_notMem hx1, norm_zero, Set.indicator_of_mem hx2,
          mul_one] at hx
        exact absurd hx.symm hc_pos.ne'
      · exact ⟨fun h ↦ (hx1 h).elim, fun h ↦ (hx2 h).elim⟩
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) hneq0,
      measure_mono_null (fun x hx ↦ ?_) hneq0⟩
    · exact fun hiff ↦ hx.2 (hiff.mp hx.1)
    · exact fun hiff ↦ hx.2 (hiff.mpr hx.1)
  exact not_isTilingPair_unitCubeIco_two_smul d
    (htile.congr_ae (measurableSet_unitCubeIco d) hae.symm)

end LiuWangConjecture

end Gabor

