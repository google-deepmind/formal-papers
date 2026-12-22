module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Translational Tiling, Spectral Sets, and Fuglede's Conjecture

Foundations for Fuglede's spectral-set conjecture on `EuclideanSpace ℝ (Fin d)`:

1. **Translational tiling (`IsTranslationalTile`)**: Borel sets $\Omega \subseteq \mathbb{R}^d$
   with $0 < \mathrm{vol}(\Omega) < \infty$ tiling $\mathbb{R}^d$ a.e. by a countable set $T$,
   equivalence with the a.e.-unique-cover form (`Measure.countable_meas_pos_of_disjoint_iUnion₀`),
   null-set and translation invariance, `IsAddFundamentalDomain` bridge, and unit-cube tiles.
2. **Spectral sets (`IsSpectralSet`)**: Borel sets with $0 < \mathrm{vol}(\Omega) < \infty$ whose
   normalized Lebesgue measure is spectral, with normalization, null-set/translation invariance,
   box Fourier factorization (`fourierMeasure_restrict_pi_Ico`), and Parseval-based spectrality of
   unit boxes $\prod_i [a_i, a_i + 1)$, `unitCubeIco`, `centeredCube`, `unitCubeIcc`.
3. **Negative witnesses (`[NeZero d]`)**: the gapped slab $([0, 1) \cup [2, 4)) \times [0, 1)^{d-1}$
   of volume $3$ is neither a translational tile nor a spectral set.
4. **Fuglede's conjecture (`FugledeConjecture`)**: canonical (under standard Lean axioms) `Prop`
   (never an axiom or
   `megatheorem`), unconditional equivalences, base case $d = 0$, and conditional transfer lemmas.

## Main declarations

* `IsTranslationalTile`, `isTranslationalTile_def`, `isTranslationalTile_iff`,
  `not_isTranslationalTile_empty`, `isTranslationalTile_iff_exists_ae_unique`,
  `IsTranslationalTile.congr_ae`, `isTranslationalTile_congr_ae`, `IsTranslationalTile.vadd`,
  `isTranslationalTile_vadd_iff`, `isTranslationalTile_of_isAddFundamentalDomain`,
  `isTranslationalTile_unitCubeIco`, `isTranslationalTile_vadd_unitCubeIco`,
  `isTranslationalTile_centeredCube`, `isTranslationalTile_unitCube`
* `isProbabilityMeasure_normalized_restrict`, `IsSpectralSet`, `isSpectralSet_def`,
  `isSpectralSet_iff`, `not_isSpectralSet_empty`, `IsSpectralSet.congr_ae`,
  `isSpectralSet_congr_ae`, `IsSpectralSet.vadd`, `isSpectralSet_vadd_iff`,
  `fourierMeasure_restrict_pi_Ico`, `isSpectralPair_restrict_pi_unit_Ico`,
  `isSpectralPair_restrict_unitCubeIco`, `isSpectralSet_unitCubeIco`,
  `isSpectralPair_restrict_centeredCube`, `isSpectralSet_centeredCube`,
  `isSpectralPair_restrict_unitCube`, `isSpectralSet_unitCube`
* `exists_not_isSpectralSet_and_not_isTranslationalTile`, `exists_not_isTranslationalTile`,
  `exists_not_isSpectralSet`
* `FugledeConjecture`, `fugledeConjecture_def`, `fugledeConjecture_iff`,
  `fugledeConjecture_iff_isSpectralSet`, `fugledeConjecture_iff_isSpectralMeasure`,
  `fugledeConjecture_zero`, `isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture`,
  `isSpectralMeasure_iff_isTranslationalTile_of_fugledeConjecture`

## References

* Tao Zhang, *Fuglede's conjecture holds in $\mathbb{Z}_{p}\times\mathbb{Z}_{p^{n}}$*,
  arXiv:2109.08400 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### 1. Translational tiling -/

section TranslationalTiling
variable {d : ℕ}
/-- A Borel set $\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ is a
**translational tile** if there exists a countable set $T \subseteq \mathbb{R}^d$ whose translates
$\{t + \Omega : t \in T\}$ are pairwise a.e. disjoint and cover $\mathbb{R}^d$ almost everywhere. -/
@[expose] def IsTranslationalTile (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
      volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0

lemma isTranslationalTile_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTile Ω = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0) := rfl

@[grind =] lemma isTranslationalTile_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := Iff.rfl
section TileProjections
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
lemma IsTranslationalTile.measurableSet (h : IsTranslationalTile Ω) : MeasurableSet Ω := h.1

lemma IsTranslationalTile.volume_pos (h : IsTranslationalTile Ω) : 0 < volume Ω := h.2.1

lemma IsTranslationalTile.volume_lt_top (h : IsTranslationalTile Ω) : volume Ω < ⊤ := h.2.2.1
end TileProjections
/-- The empty set is not a translational tile. -/
@[simp] theorem not_isTranslationalTile_empty :
    ¬ IsTranslationalTile (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have := h.volume_pos; simp at this

/-- A measurable set $\Omega$ of positive finite volume is a translational tile if and only if
some translation set $T$ covers almost every $x \in \mathbb{R}^d$ uniquely; countability of $T$ is
automatic from $\sigma$-finiteness of Lebesgue measure. -/
theorem isTranslationalTile_iff_exists_ae_unique {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∃ T : Set (EuclideanSpace ℝ (Fin d)), ∀ᵐ x ∂volume, ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω := by
  rw [isTranslationalTile_iff]
  refine and_congr_right fun hmeas ↦ and_congr_right fun hpos ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨T, hT, hdisj, hcov⟩; refine ⟨T, ?_⟩; rw [ae_iff]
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
  · rintro ⟨T, hae⟩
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
    exact ⟨T, Set.to_countable T, hdisj, hcov⟩

private lemma vadd_ae_eq_vadd {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hae : Ω =ᵐ[volume] Ω') (t : EuclideanSpace ℝ (Fin d)) :
    (t +ᵥ Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] (t +ᵥ Ω') := by
  have hs : ∀ s₁ s₂ : Set (EuclideanSpace ℝ (Fin d)), (t +ᵥ s₁) \ (t +ᵥ s₂) = t +ᵥ (s₁ \ s₂) :=
    fun _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae

/-- Translational tiling is invariant under modifying the tile on a Lebesgue null set. -/
theorem IsTranslationalTile.congr_ae {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTile Ω) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTranslationalTile Ω' := by
  obtain ⟨_, hpos, hfin, T, hT, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
  have hvol : volume Ω' = volume Ω := (measure_congr hae).symm
  refine isTranslationalTile_iff.mpr ⟨hmeas, hvol ▸ hpos, hvol ▸ hfin, T, hT,
    fun t₁ ht₁ t₂ ht₂ hne ↦ by
      rw [measure_congr ((vadd_ae_eq_vadd hae t₁).symm.inter (vadd_ae_eq_vadd hae t₂).symm),
        hdisj t₁ ht₁ t₂ ht₂ hne], ?_⟩
  refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) (measure_union_null hcov
    ((measure_biUnion_null_iff hT).mpr fun t _ ↦ (ae_eq_set.mp (vadd_ae_eq_vadd hae t)).1))
  by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
  · right; obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hxt, fun hxt' ↦ hnot (Set.mem_iUnion₂.mpr ⟨t, ht, hxt'⟩)⟩
  · exact Or.inl ⟨hx, hmem⟩

/-- Two Borel sets coinciding almost everywhere tile simultaneously. -/
theorem isTranslationalTile_congr_ae {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTranslationalTile Ω ↔ IsTranslationalTile Ω' :=
  ⟨fun h ↦ h.congr_ae hmeas' hae, fun h ↦ h.congr_ae hmeas hae.symm⟩

/-- Translational tiling is preserved under translating the tile by any vector `a`. -/
theorem IsTranslationalTile.vadd {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTile Ω) (a : EuclideanSpace ℝ (Fin d)) :
    IsTranslationalTile (a +ᵥ Ω) := by
  obtain ⟨hmeas, hpos, hfin, T, hT, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
  refine isTranslationalTile_iff.mpr
    ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd], T, hT, ?_, ?_⟩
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

/-- A set `Ω` is a translational tile if and only if any translate `a +ᵥ Ω` is. -/
@[simp] theorem isTranslationalTile_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) : IsTranslationalTile (a +ᵥ Ω) ↔ IsTranslationalTile Ω :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Any Borel fundamental domain of positive finite Lebesgue measure for a countable additive
subgroup of `EuclideanSpace ℝ (Fin d)` is a translational tile. -/
theorem isTranslationalTile_of_isAddFundamentalDomain
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))} [Countable G]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hfund : IsAddFundamentalDomain G Ω volume) : IsTranslationalTile Ω := by
  refine isTranslationalTile_iff.mpr
    ⟨hmeas, hpos, hfin, (G : Set (EuclideanSpace ℝ (Fin d))), Set.to_countable _,
      fun t₁ ht₁ t₂ ht₂ hne ↦ hfund.aedisjoint (show (⟨t₁, ht₁⟩ : G) ≠ ⟨t₂, ht₂⟩ from
        fun heq ↦ hne (congrArg Subtype.val heq)), ?_⟩
  refine measure_mono_null ?_ (mem_ae_iff.mp hfund.ae_covers)
  rintro x ⟨_, hnot⟩ ⟨g, hgx⟩; apply hnot; refine Set.mem_iUnion₂.mpr ⟨(-g : G), (-g).property, ?_⟩
  change (g : EuclideanSpace ℝ (Fin d)) + x ∈ Ω at hgx
  simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hgx

/-- The half-open unit cube $[0, 1)^d$ tiles $\mathbb{R}^d$ by $\mathbb{Z}^d$-translations. -/
theorem isTranslationalTile_unitCubeIco (d : ℕ) : IsTranslationalTile (unitCubeIco d) :=
  isTranslationalTile_of_isAddFundamentalDomain (measurableSet_unitCubeIco d)
    (by simp) (by simp) (isAddFundamentalDomain_unitCubeIco d)

/-- Every translate $a + [0, 1)^d$ of the half-open unit cube tiles $\mathbb{R}^d$. -/
theorem isTranslationalTile_vadd_unitCubeIco (a : EuclideanSpace ℝ (Fin d)) :
    IsTranslationalTile (a +ᵥ unitCubeIco d) := (isTranslationalTile_unitCubeIco d).vadd a

/-- The centered half-open unit cube $[-\frac{1}{2}, \frac{1}{2})^d$ tiles $\mathbb{R}^d$. -/
theorem isTranslationalTile_centeredCube (d : ℕ) : IsTranslationalTile (centeredCube d) :=
  isTranslationalTile_of_isAddFundamentalDomain (measurableSet_centeredCube d)
    (by simp) (by simp) (isAddFundamentalDomain_centeredCube d)

/-- The closed unit cube $[0, 1]^d$ tiles $\mathbb{R}^d$ up to Lebesgue measure zero. -/
theorem isTranslationalTile_unitCube (d : ℕ) : IsTranslationalTile (unitCubeIcc d) :=
  (isTranslationalTile_unitCubeIco d).congr_ae (measurableSet_unitCubeIcc d)
    (unitCubeIco_ae_eq_unitCubeIcc d)
end TranslationalTiling

/-! ### 2. Spectral sets and coordinate-box Fourier analysis -/

section SpectralSets
/-- Normalizing the restriction of a measure `μ` to a set `Ω` of positive finite measure produces
a probability measure `(μ Ω)⁻¹ • μ.restrict Ω`. -/
theorem isProbabilityMeasure_normalized_restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hpos : 0 < μ Ω) (hfin : μ Ω < ⊤) :
    IsProbabilityMeasure ((μ Ω)⁻¹ • μ.restrict Ω) :=
  ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩
variable {d : ℕ}
/-- A Borel set $\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ is a
**spectral set** if the normalized Lebesgue measure $|\Omega|^{-1} \mathrm{vol}|_\Omega$ is a
spectral probability measure. -/
@[expose] def IsSpectralSet (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω)

lemma isSpectralSet_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralSet Ω = (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω)) := rfl

@[grind =] lemma isSpectralSet_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectralSet Ω ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω) := Iff.rfl
section SpectralProjections
variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
lemma IsSpectralSet.measurableSet (h : IsSpectralSet Ω) : MeasurableSet Ω := h.1

lemma IsSpectralSet.volume_pos (h : IsSpectralSet Ω) : 0 < volume Ω := h.2.1

lemma IsSpectralSet.volume_lt_top (h : IsSpectralSet Ω) : volume Ω < ⊤ := h.2.2.1

lemma IsSpectralSet.isSpectralMeasure (h : IsSpectralSet Ω) :
    IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω) := h.2.2.2
end SpectralProjections
/-- The empty set is not a spectral set. -/
@[simp] theorem not_isSpectralSet_empty :
    ¬ IsSpectralSet (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by
  have := h.volume_pos; simp at this

/-- Spectrality of a Borel set is invariant under null-set modification. -/
theorem IsSpectralSet.congr_ae {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectralSet Ω) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsSpectralSet Ω' := by
  obtain ⟨_, hpos, hfin, hspec⟩ := isSpectralSet_iff.mp h
  rw [isSpectralSet_iff, measure_congr hae.symm, Measure.restrict_congr_set hae.symm]
  exact ⟨hmeas, hpos, hfin, hspec⟩

/-- Two Borel sets coinciding almost everywhere are spectral simultaneously. -/
theorem isSpectralSet_congr_ae {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsSpectralSet Ω ↔ IsSpectralSet Ω' :=
  ⟨fun h ↦ h.congr_ae hmeas' hae, fun h ↦ h.congr_ae hmeas hae.symm⟩

/-- Translating a spectral set preserves spectrality (with the same spectrum). -/
theorem IsSpectralSet.vadd {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSpectralSet Ω) (a : EuclideanSpace ℝ (Fin d)) : IsSpectralSet (a +ᵥ Ω) := by
  obtain ⟨hmeas, hpos, hfin, Λ, hΛ⟩ := isSpectralSet_iff.mp h
  refine isSpectralSet_iff.mpr
    ⟨hmeas.const_vadd a, by rwa [measure_vadd], by rwa [measure_vadd], Λ, ?_⟩
  have hrest : (volume.restrict Ω).map (· + a) = volume.restrict (a +ᵥ Ω) := by
    rw [show a +ᵥ Ω = (· + a) '' Ω by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume a).restrict_image_emb
      (measurableEmbedding_addRight a) Ω).map_eq
  rw [show ((volume (a +ᵥ Ω))⁻¹ • volume.restrict (a +ᵥ Ω)) =
      ((volume Ω)⁻¹ • volume.restrict Ω).map (· + a) by
    rw [measure_vadd, Measure.map_smul _ (measurable_add_const a).aemeasurable, hrest]]
  exact hΛ.map_add_const a

/-- A set `Ω` is a spectral set if and only if any translate `a +ᵥ Ω` is. -/
@[simp] theorem isSpectralSet_vadd_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) : IsSpectralSet (a +ᵥ Ω) ↔ IsSpectralSet Ω :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

private lemma volume_pi_Ico_euclidean (a b : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ico (a i) (b i)) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

private def boxInt (a b u : ℝ) : ℂ :=
  ∫ t in a..b, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)

/-- Product factorization of the Fourier transform of Lebesgue measure restricted to a coordinate
half-open box $\prod_i [a_i, b_i)$. -/
theorem fourierMeasure_restrict_pi_Ico (a b : Fin d → ℝ) (hab : ∀ i, a i ≤ b i)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure
        (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (a i) (b i)}) ξ =
      ∏ i : Fin d, ∫ t in a i..b i, Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ico (a i) (b i)}
  rw [fourierMeasure_def,
    ← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.measurableEmbedding _ S,
    show WithLp.toLp 2 ⁻¹' S = Set.univ.pi fun i : Fin d ↦ Set.Ico (a i) (b i) by
      ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, S],
    MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hprod : ∀ x : Fin d → ℝ, expChar ξ (WithLp.toLp 2 x) =
      ∏ i : Fin d, Complex.exp (-(2 * Real.pi * ξ i * x i : ℝ) * Complex.I) := fun x ↦ by
    rw [expChar_def, ← Complex.exp_sum, PiLp.inner_apply]; congr 1; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod
    (f := fun i t ↦ Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_of_le (hab i), setIntegral_congr_set Ico_ae_eq_Ioc]

private lemma tsum_norm_boxInt_unit_sq (a ξ : ℝ) :
    ∑' n : ℤ, ‖boxInt a (a + 1) (ξ + n)‖ ^ 2 = 1 := by
  have hab : a < a + 1 := lt_add_one a
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * ξ * t : ℝ) * Complex.I)
  have hfn : ∀ t : ℝ, ‖f t‖ = 1 := fun t ↦ by
    dsimp only [f]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have htsum := AddCircle.tsum_sq_fourierCoeffOn hab (MemLp.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun t ↦ (hfn t).le))
  rw [show (a + 1 - a)⁻¹ • ∫ t in a..a + 1, ‖f t‖ ^ 2 = 1 by simp [hfn]] at htsum
  conv_rhs => rw [← htsum]
  refine tsum_congr fun n ↦ congrArg (‖·‖ ^ 2) ?_
  rw [boxInt, AddCircle.fourierCoeffOn_eq_integral, show a + 1 - a = 1 by ring, div_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [AddCircle.fourier_coe_apply, smul_eq_mul]; dsimp only [f]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ennreal_tsum_pi_prod {n : ℕ} (f : Fin n → ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ i : Fin n, f i (k i)) = ∏ i : Fin n, ∑' m : ℤ, f i m := by
  induction n with
  | zero => rw [tsum_fintype]; simp
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    rw [← e.tsum_eq]
    simp_rw [show ∀ p : ℤ × (Fin n → ℤ), (∏ i : Fin (n + 1), f i (e p i)) =
      f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) from fun p ↦ by rw [Fin.prod_univ_succ]; simp [e]]
    rw [tsum_prod', Fin.prod_univ_succ, ← ih (fun i ↦ f i.succ)]
    simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right]

/-- Lebesgue measure restricted to any unit-side coordinate box $\prod_i [a_i, a_i + 1)$ forms a
spectral pair with the integer lattice $\mathbb{Z}^d$. -/
theorem isSpectralPair_restrict_pi_unit_Ico (a : Fin d → ℝ) :
    IsSpectralPair
      (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (a i) (a i + 1)})
      (Set.range (zLatticeVec (d := d))) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ico (a i) (a i + 1)}
  have : IsProbabilityMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; dsimp only [S]; rw [volume_pi_Ico_euclidean]; simp⟩
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ; rw [spectralSum_def]
  let e := Equiv.ofInjective _ (zLatticeVec_injective d)
  rw [← e.tsum_eq]
  let g : Fin d → ℤ → ℝ := fun i n ↦ ‖boxInt (a i) (a i + 1) (ξ i + n)‖ ^ 2
  rw [tsum_congr fun k : Fin d → ℤ ↦ show ‖fourierMeasure (volume.restrict S) (ξ + (e k).val)‖ ^ 2 =
      ∏ i : Fin d, g i (k i) by
    change ‖fourierMeasure (volume.restrict S) (ξ + zLatticeVec k)‖ ^ 2 = _
    rw [fourierMeasure_restrict_pi_Ico a (fun i ↦ a i + 1) (fun i ↦ by linarith),
      Complex.norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [PiLp.add_apply, zLatticeVec_apply]; rfl]
  have hg_nn : ∀ i n, 0 ≤ g i n := fun _ _ ↦ sq_nonneg _
  have hg_sum : ∀ i : Fin d, Summable (g i) := fun i ↦ by
    by_contra hns; linarith [tsum_eq_zero_of_not_summable hns, tsum_norm_boxInt_unit_sq (a i) (ξ i)]
  have henn : (∑' k : Fin d → ℤ, ENNReal.ofReal (∏ i : Fin d, g i (k i))) = 1 := by
    simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hg_nn i _]
    rw [ennreal_tsum_pi_prod (fun i n ↦ ENNReal.ofReal (g i n))]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn i) (hg_sum i),
        tsum_norm_boxInt_unit_sq (a i) (ξ i), ENNReal.ofReal_one]
  have hprod_nn : ∀ k : Fin d → ℤ, 0 ≤ ∏ i : Fin d, g i (k i) :=
    fun k ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i (k i)
  have hprod_sum : Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, g i (k i)) :=
    summable_of_sum_le (c := 1) hprod_nn fun u ↦ ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hprod_nn k), ← henn]; exact sum_le_tsum u
  have htr := congrArg ENNReal.toReal (henn ▸ ENNReal.ofReal_tsum_of_nonneg hprod_nn hprod_sum)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hprod_nn), ENNReal.toReal_one] at htr

/-- Lebesgue measure restricted to $[0, 1)^d$ forms a spectral pair with $\mathbb{Z}^d$. -/
theorem isSpectralPair_restrict_unitCubeIco (d : ℕ) :
    IsSpectralPair (volume.restrict (unitCubeIco d)) (Set.range (zLatticeVec (d := d))) := by
  simpa only [zero_add, ← unitCubeIco_def] using
    isSpectralPair_restrict_pi_unit_Ico (fun _ : Fin d ↦ (0 : ℝ))

/-- The half-open unit cube $[0, 1)^d$ is a spectral set in $\mathbb{R}^d$. -/
theorem isSpectralSet_unitCubeIco (d : ℕ) : IsSpectralSet (unitCubeIco d) := by
  rw [isSpectralSet_iff, volume_unitCubeIco, inv_one, one_smul]
  exact ⟨measurableSet_unitCubeIco d, zero_lt_one, ENNReal.one_lt_top,
    ⟨_, isSpectralPair_restrict_unitCubeIco d⟩⟩

/-- Lebesgue measure restricted to $[-\frac{1}{2}, \frac{1}{2})^d$ forms a spectral pair with
$\mathbb{Z}^d$. -/
theorem isSpectralPair_restrict_centeredCube (d : ℕ) :
    IsSpectralPair (volume.restrict (centeredCube d)) (Set.range (zLatticeVec (d := d))) := by
  rw [show centeredCube d =
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)} by
      ext x; simp only [mem_centeredCube_iff, Set.mem_ofPred_eq, Set.mem_Ico]; norm_num]
  exact isSpectralPair_restrict_pi_unit_Ico (fun _ ↦ -(1 / 2))

/-- The centered half-open unit cube $[-\frac{1}{2}, \frac{1}{2})^d$ is a spectral set. -/
theorem isSpectralSet_centeredCube (d : ℕ) : IsSpectralSet (centeredCube d) := by
  rw [isSpectralSet_iff, volume_centeredCube, inv_one, one_smul]
  exact ⟨measurableSet_centeredCube d, zero_lt_one, ENNReal.one_lt_top,
    ⟨_, isSpectralPair_restrict_centeredCube d⟩⟩

/-- Lebesgue measure restricted to $[0, 1]^d$ forms a spectral pair with $\mathbb{Z}^d$. -/
theorem isSpectralPair_restrict_unitCube (d : ℕ) :
    IsSpectralPair (volume.restrict (unitCubeIcc d)) (Set.range (zLatticeVec (d := d))) := by
  rw [← volume_restrict_unitCubeIco_eq]; exact isSpectralPair_restrict_unitCubeIco d

/-- The closed unit cube $[0, 1]^d$ is a spectral set in $\mathbb{R}^d$. -/
theorem isSpectralSet_unitCube (d : ℕ) : IsSpectralSet (unitCubeIcc d) :=
  (isSpectralSet_unitCubeIco d).congr_ae (measurableSet_unitCubeIcc d)
    (unitCubeIco_ae_eq_unitCubeIcc d)
end SpectralSets

/-! ### 3. Negative non-vacuity witnesses (`d ≥ 1`) -/

section NegativeWitnesses
private def gappedSlab (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (x 0 ∈ Set.Ico (0 : ℝ) 1 ∨ x 0 ∈ Set.Ico (2 : ℝ) 4) ∧
    ∀ i : Fin d, i ≠ 0 → x i ∈ Set.Ico (0 : ℝ) 1}

private def gappedSlabRight (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (if i = 0 then (2 : ℝ) else 0) (if i = 0 then 4 else 1)}

private lemma gappedSlab_eq_union (d : ℕ) [NeZero d] :
    gappedSlab d = unitCubeIco d ∪ gappedSlabRight d := by
  ext x; simp only [gappedSlab, unitCubeIco_def, gappedSlabRight, Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h0, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h0 with h0 | h0
    · exact Or.inl fun i ↦ by by_cases h : i = 0 <;> [exact h ▸ h0; exact hi i h]
    · exact Or.inr fun i ↦ by split_ifs with h <;> [exact h ▸ h0; exact hi i h]
  · rcases h with h | h
    · exact ⟨Or.inl (h 0), fun i _ ↦ h i⟩
    · exact ⟨Or.inr (by simpa using h 0), fun i hi ↦ by simpa [hi] using h i⟩

private lemma disjoint_unitCubeIco_gappedSlabRight (d : ℕ) [NeZero d] :
    Disjoint (unitCubeIco d) (gappedSlabRight d) :=
  Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have h1' := mem_unitCubeIco_iff.mp h1 0; have h2' := h2 0
    simp only [ite_true, Set.mem_Ico] at h1' h2'; linarith

private lemma measurableSet_gappedSlabRight (d : ℕ) [NeZero d] :
    MeasurableSet (gappedSlabRight d) := by
  rw [show gappedSlabRight d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun i : Fin d ↦
      Set.Ico (if i = 0 then (2 : ℝ) else 0) (if i = 0 then 4 else 1)) by
    ext x; simp only [gappedSlabRight, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

private lemma measurableSet_gappedSlab (d : ℕ) [NeZero d] : MeasurableSet (gappedSlab d) :=
  gappedSlab_eq_union d ▸ (measurableSet_unitCubeIco d).union (measurableSet_gappedSlabRight d)

private lemma volume_gappedSlabRight (d : ℕ) [NeZero d] : volume (gappedSlabRight d) = 2 := by
  dsimp only [gappedSlabRight]
  rw [volume_pi_Ico_euclidean, Fintype.prod_eq_mul_prod_compl (0 : Fin d),
    Finset.prod_eq_one (fun i hi ↦ by have hne : i ≠ 0 := (by simpa using hi); simp [hne]),
    mul_one]; norm_num

private lemma volume_gappedSlab (d : ℕ) [NeZero d] : volume (gappedSlab d) = 3 := by
  rw [gappedSlab_eq_union, measure_union (disjoint_unitCubeIco_gappedSlabRight d)
    (measurableSet_gappedSlabRight d), volume_unitCubeIco, volume_gappedSlabRight]; norm_num

private lemma volume_pi_Ico_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (a i) (b i)} := by
  rw [volume_pi_Ico_euclidean, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i).le]
  exact ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i))

private lemma not_isTranslationalTile_gappedSlab (d : ℕ) [NeZero d] :
    ¬ IsTranslationalTile (gappedSlab d) := by
  intro h; obtain ⟨_, _, _, T, _, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
  have hTne : T.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hcov
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty]
      at hcov
    exact (by simp : (0 : ℝ≥0∞) < volume (unitCubeIco d)).ne'
      (measure_mono_null (Set.subset_univ _) hcov)
  obtain ⟨t₀, ht₀⟩ := hTne
  let Gap : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d,
    x i ∈ Set.Ico (if i = 0 then (5 / 4 : ℝ) else 1 / 4) (if i = 0 then (7 / 4 : ℝ) else 3 / 4)}
  have hGap_pos : 0 < volume (t₀ +ᵥ Gap) := by
    rw [measure_vadd]; exact volume_pi_Ico_pos fun i ↦ by split_ifs <;> norm_num
  have hne_inter : ((t₀ +ᵥ Gap) ∩ ⋃ t ∈ T, t +ᵥ gappedSlab d).Nonempty := by
    by_contra hemp; exact hGap_pos.ne' (measure_mono_null
      (t := Set.univ \ ⋃ t ∈ T, t +ᵥ gappedSlab d)
      (fun x hx ↦ ⟨Set.mem_univ x, fun hm ↦ hemp ⟨x, hx, hm⟩⟩) hcov)
  obtain ⟨_, ⟨x, hxGap, rfl⟩, hwCov⟩ := hne_inter
  obtain ⟨t₁, ht₁, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hwCov
  let t : EuclideanSpace ℝ (Fin d) := t₁ - t₀
  have ht_ne : t₁ ≠ t₀ := by
    rintro rfl; have heq : y = x := add_left_cancel (show t₁ + y = t₁ + x from hyx)
    subst heq; have hx0 := hxGap 0; simp only [ite_true, Set.mem_Ico] at hx0
    rcases hy.1 with h0 | h0 <;> { rw [Set.mem_Ico] at h0; linarith }
  have hyx_coord : ∀ i : Fin d, t i + y i = x i := fun i ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hyx
    change t₁ i + y i = t₀ i + x i at hi; change (t₁ i - t₀ i) + y i = x i; linarith
  let a : Fin d → ℝ := fun i ↦
    if i = 0 then if 0 < t 0 then 15 / 4 else if -3 / 2 ≤ t 0 then 2 else 1 / 2
    else if 0 ≤ t i then 3 / 4 else 0
  let Box : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ∈ Set.Ico (a i) (a i + 1 / 4)}
  have hBox_pos : 0 < volume (t₀ +ᵥ Box) := by
    rw [measure_vadd]; exact volume_pi_Ico_pos fun _ ↦ by linarith
  refine hBox_pos.ne' (measure_mono_null ?_ (hdisj t₀ ht₀ t₁ ht₁ ht_ne.symm))
  rintro _ ⟨z, hz, rfl⟩
  have hx0 : x 0 ∈ Set.Ico (5 / 4 : ℝ) (7 / 4) := by simpa using hxGap 0
  rw [Set.mem_Ico] at hx0; have hy0_eq := hyx_coord 0
  refine ⟨⟨z, ⟨?_, fun i hi ↦ ?_⟩, rfl⟩,
    ⟨z - t, ⟨?_, fun i hi ↦ ?_⟩, by change t₁ + (z - (t₁ - t₀)) = t₀ + z; abel⟩⟩
  · have hz0 := hz 0; dsimp [a] at hz0; simp only [Set.mem_Ico] at hz0
    by_cases h1 : 0 < t 0
    · simp only [h1, ite_true] at hz0; exact Or.inr ⟨by linarith, by linarith⟩
    · simp only [h1, ite_false] at hz0
      by_cases h2 : -3 / 2 ≤ t 0 <;> simp only [h2, ite_true, ite_false] at hz0
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  · have hzi := hz i; dsimp [a] at hzi; simp only [hi, ite_false, Set.mem_Ico] at hzi
    by_cases hti : 0 ≤ t i <;> simp only [hti, ite_true, ite_false] at hzi <;>
      exact ⟨by linarith, by linarith⟩
  · rw [PiLp.sub_apply]; have hz0 := hz 0; dsimp [a] at hz0; simp only [Set.mem_Ico] at hz0
    rcases hy.1 with hy0 | hy0 <;> rw [Set.mem_Ico] at hy0
    · have h1 : 0 < t 0 := by linarith
      simp only [h1, ite_true] at hz0; exact Or.inr ⟨by linarith, by linarith⟩
    · have h1 : ¬ 0 < t 0 := by linarith
      simp only [h1, ite_false] at hz0
      by_cases h2 : -3 / 2 ≤ t 0 <;> simp only [h2, ite_true, ite_false] at hz0 <;>
        exact Or.inr ⟨by linarith, by linarith⟩
  · rw [PiLp.sub_apply]; have hzi := hz i; dsimp [a] at hzi
    simp only [hi, ite_false, Set.mem_Ico] at hzi
    have hxi : x i ∈ Set.Ico (1 / 4 : ℝ) (3 / 4) := by simpa [hi] using hxGap i
    have hyi := hy.2 i hi; rw [Set.mem_Ico] at hxi hyi; have hyi_eq := hyx_coord i
    by_cases hti : 0 ≤ t i <;> simp only [hti, ite_true, ite_false] at hzi <;>
      exact ⟨by linarith, by linarith⟩

private lemma boxInt_eq_div (a b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    boxInt a b u = (Complex.exp (-(2 * Real.pi * u * b : ℝ) * Complex.I) -
      Complex.exp (-(2 * Real.pi * u * a : ℝ) * Complex.I)) /
      (-(2 * Real.pi * u : ℝ) * Complex.I) := by
  let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu))) Complex.I_ne_zero
  have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * u * t : ℝ) * Complex.I := fun t ↦ by
    dsimp only [c]; push_cast; ring
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (-(2 * Real.pi * u * x : ℝ) * Complex.I)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using h1.cexp.div_const c
  rw [boxInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b), sub_div, harg b, harg a]

private lemma boxInt_eq_zero_of_mul_int {a b u : ℝ} (hu : u ≠ 0)
    (ha : ∃ ka : ℤ, u * a = ka) (hb : ∃ kb : ℤ, u * b = kb) : boxInt a b u = 0 := by
  obtain ⟨ka, hka⟩ := ha; obtain ⟨kb, hkb⟩ := hb
  have hexp1 : ∀ (r : ℝ) (k : ℤ), u * r = k →
      Complex.exp (-(2 * Real.pi * u * r : ℝ) * Complex.I) = 1 := fun r k hk ↦
    Complex.exp_eq_one_iff.mpr ⟨-k, by
      rw [show 2 * Real.pi * u * r = 2 * Real.pi * (u * r) by ring, hk]; push_cast; ring⟩
  rw [boxInt_eq_div a b hu, hexp1 b kb hkb, hexp1 a ka hka, sub_self, zero_div]

private lemma fourierMeasure_normalized_gappedSlab {d : ℕ} [NeZero d]
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure ((volume (gappedSlab d))⁻¹ • volume.restrict (gappedSlab d)) ξ =
      (3 : ℂ)⁻¹ * (boxInt 0 1 (ξ 0) + boxInt 2 4 (ξ 0)) *
        ∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)), boxInt 0 1 (ξ i) := by
  have : IsFiniteMeasure (volume.restrict (unitCubeIco d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (gappedSlabRight d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_gappedSlabRight]; norm_num⟩
  rw [volume_gappedSlab, fourierMeasure_smul, gappedSlab_eq_union,
    Measure.restrict_union (disjoint_unitCubeIco_gappedSlabRight d)
      (measurableSet_gappedSlabRight d), fourierMeasure_add,
    show (((3 : ℝ≥0∞)⁻¹).toReal : ℂ) = (3 : ℂ)⁻¹ by rw [ENNReal.toReal_inv]; norm_num,
    unitCubeIco_def, fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) ξ]
  change (3 : ℂ)⁻¹ * (_ + fourierMeasure (volume.restrict {x | ∀ i : Fin d,
    x i ∈ Set.Ico (if i = 0 then (2 : ℝ) else 0) (if i = 0 then 4 else 1)}) ξ) = _
  rw [fourierMeasure_restrict_pi_Ico (fun i : Fin d ↦ if i = 0 then (2 : ℝ) else 0)
    (fun i : Fin d ↦ if i = 0 then (4 : ℝ) else 1) (fun i ↦ by split_ifs <;> norm_num) ξ,
    Fintype.prod_eq_mul_prod_compl (0 : Fin d), Fintype.prod_eq_mul_prod_compl (0 : Fin d)]
  have htail : (∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)),
      boxInt (if i = 0 then 2 else 0) (if i = 0 then 4 else 1) (ξ i)) =
      ∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)), boxInt 0 1 (ξ i) :=
    Finset.prod_congr rfl fun i hi ↦ by have hne : i ≠ 0 := (by simpa using hi); simp [hne]
  change (3 : ℂ)⁻¹ * (boxInt 0 1 (ξ 0) * (∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)),
      boxInt 0 1 (ξ i)) + boxInt (if (0 : Fin d) = 0 then 2 else 0)
      (if (0 : Fin d) = 0 then 4 else 1) (ξ 0) * ∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)),
        boxInt (if i = 0 then 2 else 0) (if i = 0 then 4 else 1) (ξ i)) = _
  rw [htail]; simp only [ite_true]; ring

private lemma add_boxInt_ne_zero {u : ℝ} (hu : ∀ k : ℤ, u ≠ k) :
    boxInt 0 1 u + boxInt 2 4 u ≠ 0 := by
  have hu0 : u ≠ 0 := by simpa using hu 0
  let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu0))) Complex.I_ne_zero
  rw [boxInt_eq_div 0 1 hu0, boxInt_eq_div 2 4 hu0, ← add_div, div_ne_zero_iff]
  refine ⟨?_, hc⟩
  let z : ℂ := Complex.exp c
  have hpow : ∀ n : ℕ, Complex.exp (-(2 * Real.pi * u * (n : ℝ) : ℝ) * Complex.I) = z ^ n :=
    fun n ↦ by rw [show (-(2 * Real.pi * u * (n : ℝ) : ℝ) * Complex.I) = (n : ℂ) * c by
      dsimp only [c]; push_cast; ring, Complex.exp_natCast_mul]
  rw [show (Complex.exp (-(2 * Real.pi * u * 1 : ℝ) * Complex.I) -
      Complex.exp (-(2 * Real.pi * u * 0 : ℝ) * Complex.I)) +
      (Complex.exp (-(2 * Real.pi * u * 4 : ℝ) * Complex.I) -
      Complex.exp (-(2 * Real.pi * u * 2 : ℝ) * Complex.I)) = (z - 1) * (1 + z ^ 2 + z ^ 3) by
    have e1 : Complex.exp (-(2 * Real.pi * u * 1 : ℝ) * Complex.I) = z := by simpa using hpow 1
    have e2 : Complex.exp (-(2 * Real.pi * u * 2 : ℝ) * Complex.I) = z ^ 2 := by simpa using hpow 2
    have e4 : Complex.exp (-(2 * Real.pi * u * 4 : ℝ) * Complex.I) = z ^ 4 := by simpa using hpow 4
    simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    rw [e1, e2, e4]; ring]
  refine mul_ne_zero (sub_ne_zero.mpr fun hz1 ↦ ?_) fun hpoly ↦ ?_
  · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1; dsimp only [c] at hn; push_cast at hn
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hre : -u = (n : ℝ) := by simpa using congrArg Complex.re (mul_right_cancel₀ hpi
      (by linear_combination hn :
        (-(u : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I) = (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)))
    exact hu (-n) (by rw [Int.cast_neg]; linarith)
  · have hnz : ‖z‖ = 1 := by
      dsimp only [z, c]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have hn1z : ‖1 + z‖ = 1 := by
      have := congrArg (‖·‖) (show z ^ 2 * (1 + z) = -1 by linear_combination hpoly)
      rwa [norm_mul, norm_pow, hnz, one_pow, one_mul, norm_neg, norm_one] at this
    have hsq : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw ↦ by
      have := congrArg (· ^ 2) hw
      rwa [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have hz_sq := hsq z hnz
    have h1z_sq : (1 + z.re) ^ 2 + z.im ^ 2 = 1 := by simpa using hsq _ hn1z
    have hre : z.re = -1 / 2 := by linarith
    have hquad : z ^ 2 + z + 1 = 0 := Complex.ext
      (by simp [sq, Complex.mul_re]; nlinarith) (by simp [sq, Complex.mul_im, hre]; ring)
    have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
    have hnorm2 : ‖z ^ 2‖ = 2 := by rw [show z ^ 2 = -2 by linear_combination hpoly - hz3]; norm_num
    rw [norm_pow, hnz, one_pow] at hnorm2; norm_num at hnorm2

private lemma not_isSpectralSet_gappedSlab (d : ℕ) [NeZero d] :
    ¬ IsSpectralSet (gappedSlab d) := by
  rintro ⟨_, _, _, Λ₀, hΛ₀⟩
  let μ := (volume (gappedSlab d))⁻¹ • volume.restrict (gappedSlab d)
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIco d)
  have : IsProbabilityMeasure μ := hΛ₀.isProbabilityMeasure
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
  have hν_f : ∀ ξ : EuclideanSpace ℝ (Fin d), fourierMeasure ν ξ =
      boxInt 0 1 (ξ 0) * ∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)), boxInt 0 1 (ξ i) := fun ξ ↦ by
    dsimp only [ν]; rw [unitCubeIco_def, fourierMeasure_restrict_pi_Ico _ _ (fun _ ↦ zero_le_one),
      Fintype.prod_eq_mul_prod_compl (0 : Fin d)]; rfl
  rcases Λ₀.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · have h0 := ((isSpectralPair_iff_spectralSum_eq_one μ ∅).mp hΛ₀) 0; simp at h0
  let Λ : Set (EuclideanSpace ℝ (Fin d)) := (· + -l₀) '' Λ₀
  have hΛ : IsSpectralPair μ Λ := hΛ₀.image_add_right (-l₀)
  have h0Λ : (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ := ⟨l₀, hl₀, add_neg_cancel l₀⟩
  let ξ₀ : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let Λ' : Set (EuclideanSpace ℝ (Fin d)) := {l ∈ Λ | fourierMeasure μ (ξ₀ + l) ≠ 0}
  have hΛ'_int : ∀ l ∈ Λ', ∃ k : ℤ, l 0 = k := fun l ⟨hlΛ, hne0⟩ ↦ by
    by_cases hl0 : l = 0
    · exact ⟨0, by simp [hl0]⟩
    · by_contra hno; push Not at hno
      have horth : fourierMeasure μ l = 0 := by
        simpa [sub_zero] using
          (orthonormal_expCharLp_iff μ Λ).mp hΛ.orthonormal 0 h0Λ l hlΛ (Ne.symm hl0)
      dsimp only [μ] at horth hne0; rw [fourierMeasure_normalized_gappedSlab] at horth hne0
      have htail0 : (∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)), boxInt 0 1 (l i)) = 0 :=
        (mul_eq_zero.mp horth).resolve_left (mul_ne_zero (by norm_num) (add_boxInt_ne_zero hno))
      have htail1 : (∏ i ∈ ({(0 : Fin d)}ᶜ : Finset (Fin d)), boxInt 0 1 ((ξ₀ + l) i)) = 0 := by
        rw [← htail0]; exact Finset.prod_congr rfl fun i hi ↦ by
          have hi0 : i ≠ 0 := (by simpa using hi); simp [ξ₀, PiLp.add_apply, PiLp.smul_apply, hi0]
      rw [htail1, mul_zero] at hne0; exact hne0 rfl
  have hμ_eq_third_ν : ∀ l ∈ Λ',
      fourierMeasure μ (ξ₀ + l) = (3 : ℂ)⁻¹ * fourierMeasure ν (ξ₀ + l) := fun l hl' ↦ by
    obtain ⟨k, hk⟩ := hΛ'_int l hl'
    have h2k : (2⁻¹ + (k : ℝ) : ℝ) ≠ 0 := fun h0 ↦ by
      have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 0)
      omega
    have hint24 : boxInt 2 4 ((ξ₀ + l) 0) = 0 := by
      rw [show (ξ₀ + l) 0 = 2⁻¹ + (k : ℝ) by simp [ξ₀, PiLp.add_apply, PiLp.smul_apply, hk]]
      exact boxInt_eq_zero_of_mul_int h2k
        ⟨1 + 2 * k, by push_cast; ring⟩ ⟨2 + 4 * k, by push_cast; ring⟩
    dsimp only [μ]; rw [fourierMeasure_normalized_gappedSlab, hν_f, hint24, add_zero, mul_assoc]
  have horth_ν : Orthonormal ℂ (fun l : Λ' ↦ expCharLp ν l.val) := by
    rw [orthonormal_expCharLp_iff]; intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨k₁, hk₁⟩ := hΛ'_int l₁ hl₁; obtain ⟨k₂, hk₂⟩ := hΛ'_int l₂ hl₂
    by_cases hk : k₁ = k₂
    · have h0_diff : (l₂ - l₁) 0 = 0 := by rw [PiLp.sub_apply, hk₁, hk₂, hk, sub_self]
      have horth_μ := (orthonormal_expCharLp_iff μ Λ).mp hΛ.orthonormal l₁ hl₁.1 l₂ hl₂.1 hne
      dsimp only [μ] at horth_μ; rw [fourierMeasure_normalized_gappedSlab, h0_diff] at horth_μ
      have h01 : boxInt 0 1 0 = 1 := by simp [boxInt]
      have h24 : boxInt 2 4 0 = 2 := by simp [boxInt]; norm_num
      rw [h01, h24, show (3 : ℂ)⁻¹ * (1 + 2) = 1 by norm_num, one_mul] at horth_μ
      rw [hν_f, h0_diff, h01, one_mul, horth_μ]
    · let m : ℤ := k₂ - k₁
      have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hk))
      rw [hν_f, show (l₂ - l₁) 0 = (m : ℝ) by
        rw [PiLp.sub_apply, hk₁, hk₂]; dsimp [m]; push_cast; ring,
        boxInt_eq_zero_of_mul_int hm ⟨0, by simp⟩ ⟨m, by ring⟩, zero_mul]
  have hsum_one : spectralSum μ Λ ξ₀ = 1 := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hΛ ξ₀
  have hsub : Λ' ⊆ Λ := fun _ hl ↦ hl.1
  have hsum_eq : spectralSum μ Λ ξ₀ = spectralSum μ Λ' ξ₀ := by
    rw [spectralSum_def, spectralSum_def]
    exact (Function.Injective.tsum_eq (Set.inclusion_injective hsub)
      (f := fun l : Λ ↦ ‖fourierMeasure μ (ξ₀ + l.val)‖ ^ 2) fun l hsupp ↦
        ⟨⟨l.val, l.property, fun h0 ↦ hsupp
            (by dsimp only; rw [h0, norm_zero]; norm_num)⟩, rfl⟩).symm
  have hscale : spectralSum μ Λ' ξ₀ = (1 / 9 : ℝ) * spectralSum ν Λ' ξ₀ := by
    rw [spectralSum_def, spectralSum_def, ← tsum_mul_left]
    exact tsum_congr fun l ↦ by
      rw [hμ_eq_third_ν l.val l.property, norm_mul, show ‖(3 : ℂ)⁻¹‖ = (3 : ℝ)⁻¹ by norm_num]; ring
  linarith [spectralSum_le_one_of_orthonormal horth_ν ξ₀]

/-- Combined negative witness: in every positive dimension $d \ge 1$, there exists a Borel set
$\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ that is neither a
spectral set nor a translational tile. -/
theorem exists_not_isSpectralSet_and_not_isTranslationalTile (d : ℕ) [NeZero d] :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ¬ IsSpectralSet Ω ∧ ¬ IsTranslationalTile Ω :=
  ⟨gappedSlab d, measurableSet_gappedSlab d,
    by rw [volume_gappedSlab]; norm_num, by rw [volume_gappedSlab]; norm_num,
    not_isSpectralSet_gappedSlab d, not_isTranslationalTile_gappedSlab d⟩

/-- In every positive dimension $d \ge 1$, there exists a Borel set $\Omega \subseteq \mathbb{R}^d$
with $0 < \mathrm{vol}(\Omega) < \infty$ that does not tile $\mathbb{R}^d$ by translations. -/
theorem exists_not_isTranslationalTile (d : ℕ) [NeZero d] :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ ¬ IsTranslationalTile Ω :=
  let ⟨Ω, hm, hp, hf, _, hnt⟩ := exists_not_isSpectralSet_and_not_isTranslationalTile d
  ⟨Ω, hm, hp, hf, hnt⟩

/-- In every positive dimension $d \ge 1$, there exists a Borel set $\Omega \subseteq \mathbb{R}^d$
with $0 < \mathrm{vol}(\Omega) < \infty$ that is not a spectral set. -/
theorem exists_not_isSpectralSet (d : ℕ) [NeZero d] :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ ¬ IsSpectralSet Ω :=
  let ⟨Ω, hm, hp, hf, hns, _⟩ := exists_not_isSpectralSet_and_not_isTranslationalTile d
  ⟨Ω, hm, hp, hf, hns⟩
end NegativeWitnesses

/-! ### 4. Fuglede's conjecture (canonical (under standard Lean axioms) `Prop`) -/

section FugledeConjecture
/-- **Fuglede's spectral-set conjecture** in dimension $d$: a Borel measurable set
$\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ is a spectral set if and
only if it tiles $\mathbb{R}^d$ by translations.
Known to fail for $d \ge 3$ (Tao 2004 and subsequent sharpenings) and open for $d \in \{1, 2\}$;
formalized strictly as a (under standard Lean axioms) `Prop` predicate, never an axiom or
`megatheorem`. -/
@[expose] def FugledeConjecture (d : ℕ) : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
      (IsSpectralSet Ω ↔ IsTranslationalTile Ω)

lemma fugledeConjecture_def (d : ℕ) :
    FugledeConjecture d = (∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
        (IsSpectralSet Ω ↔ IsTranslationalTile Ω)) := rfl

@[grind =] lemma fugledeConjecture_iff {d : ℕ} :
    FugledeConjecture d ↔ ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
        (IsSpectralSet Ω ↔ IsTranslationalTile Ω) := Iff.rfl

/-- Unconditional quantifier reformulation of `FugledeConjecture`: since both `IsSpectralSet` and
`IsTranslationalTile` carry the measurability and positive-finite-volume guards, the hypotheses
on $\Omega$ can be dropped without changing the statement. -/
theorem fugledeConjecture_iff_isSpectralSet (d : ℕ) :
    FugledeConjecture d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)), IsSpectralSet Ω ↔ IsTranslationalTile Ω := by
  rw [fugledeConjecture_iff]
  refine ⟨fun h Ω ↦ ?_, fun h Ω _ _ _ ↦ h Ω⟩
  by_cases hg : MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤
  · exact h Ω hg.1 hg.2.1 hg.2.2
  · exact ⟨fun hs ↦ absurd ⟨hs.measurableSet, hs.volume_pos, hs.volume_lt_top⟩ hg,
      fun ht ↦ absurd ⟨ht.measurableSet, ht.volume_pos, ht.volume_lt_top⟩ hg⟩

/-- Equivalent formulation of `FugledeConjecture` stating `IsSpectralMeasure` on the normalized
Lebesgue measure directly. -/
theorem fugledeConjecture_iff_isSpectralMeasure (d : ℕ) :
    FugledeConjecture d ↔
      ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
          (IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω) ↔ IsTranslationalTile Ω) := by
  rw [fugledeConjecture_iff]
  refine forall_congr' fun Ω ↦ imp_congr_right fun hm ↦ imp_congr_right fun hp ↦
    imp_congr_right fun hf ↦ ?_
  rw [isSpectralSet_iff]
  exact ⟨fun h ↦ ⟨fun hs ↦ h.mp ⟨hm, hp, hf, hs⟩, fun ht ↦ (h.mpr ht).2.2.2⟩,
    fun h ↦ ⟨fun ⟨_, _, _, hs⟩ ↦ h.mp hs, fun ht ↦ ⟨hm, hp, hf, h.mpr ht⟩⟩⟩

/-- Degenerate base case: Fuglede's conjecture holds unconditionally in dimension $d = 0$, where
the only subset of positive volume is the full singleton space `unitCubeIcc 0`. -/
@[simp] theorem fugledeConjecture_zero : FugledeConjecture 0 := by
  intro Ω _ hpos _
  have huniv : Ω = unitCubeIcc 0 := by
    obtain ⟨x, hx⟩ := (Set.ne_empty_iff_nonempty (s := Ω)).mp fun h ↦ by
      rw [h, measure_empty] at hpos; exact lt_irrefl _ hpos
    ext y; simp only [mem_unitCubeIcc_iff, IsEmpty.forall_iff, iff_true]
    exact Subsingleton.elim x y ▸ hx
  rw [huniv]; exact ⟨fun _ ↦ isTranslationalTile_unitCube 0, fun _ ↦ isSpectralSet_unitCube 0⟩

/-- Under standard Lean axioms, conditional transfer: under `FugledeConjecture d`, every set is
spectral if and only
if it is a translational tile. -/
theorem isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture {d : ℕ}
    (h : FugledeConjecture d) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralSet Ω ↔ IsTranslationalTile Ω := (fugledeConjecture_iff_isSpectralSet d).mp h Ω

/-- Under standard Lean axioms, conditional transfer for the normalized Lebesgue measure under
`FugledeConjecture d`. -/
theorem isSpectralMeasure_iff_isTranslationalTile_of_fugledeConjecture {d : ℕ}
    (h : FugledeConjecture d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsSpectralMeasure ((volume Ω)⁻¹ • volume.restrict Ω) ↔ IsTranslationalTile Ω :=
  (fugledeConjecture_iff_isSpectralMeasure d).mp h Ω hmeas hpos hfin
end FugledeConjecture

end MeasureTheory
