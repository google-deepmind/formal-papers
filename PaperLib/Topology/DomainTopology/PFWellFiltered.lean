module

public import PaperLib.Topology.DomainTopology.OmegaWellFiltered
public import PaperLib.Topology.DomainTopology.RelCompact
public import PaperLib.Topology.DomainTopology.UpperVietoris
public import PaperLib.Topology.DomainTopology.WellFilterification
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Pointed-Filtered Well-Filtered Spaces, PF-Sober Spaces, and Rudin Spaces

This module develops pointed-filtered well-filtered spaces
(`TopologicalSpace.IsPFWellFilteredSpace`), pointed-filtered sober spaces
(`TopologicalSpace.IsPFSoberSpace`), helper API for the Smyth powerdomain
(`TopologicalSpace.SmythPowerSpace` from
`PaperLib.Topology.DomainTopology.WellFilterification`),
Heckmann--Keimel's topological Rudin lemma for irreducible subsets of the Smyth powerdomain
(`TopologicalSpace.exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth`),
compact-saturated interpolation in locally compact spaces
(`TopologicalSpace.exists_smythPowerSpace_between_of_isCompact_subset_isOpen`), Dedekind--MacNeille
cut characterizations of PF-well-filtered and PF-sober spaces, the coincidence of
PF-well-filteredness and PF-sobriety on locally compact spaces and on Rudin spaces
(`TopologicalSpace.IsRudinSpace` from `PaperLib.Topology.DomainTopology.OmegaWellFiltered`),
and separating witnesses on `Topology.WithUpperSet ℕ` and its binary product.

## Main declarations

- `TopologicalSpace.smythPowerSpace_mem_iff`,
  `TopologicalSpace.SmythPowerSpace.nonempty`,
  `TopologicalSpace.SmythPowerSpace.isCompactSaturated`,
  `TopologicalSpace.SmythPowerSpace.isCompact`,
  `TopologicalSpace.SmythPowerSpace.stableUnderGeneralization`,
  `TopologicalSpace.sInter_smythPowerSpace`,
  `TopologicalSpace.isIrreducible_image_smythPowerSpace_of_isFilteredFamily`: helper API for the
  Smyth powerdomain $Q(X)$ (`TopologicalSpace.SmythPowerSpace X`).
- `TopologicalSpace.IsPFWellFilteredSpace`, `TopologicalSpace.isPFWellFilteredSpace_iff`,
  `TopologicalSpace.IsWellFilteredSpace.isPFWellFilteredSpace`,
  `TopologicalSpace.IsPFWellFilteredSpace.of_homeomorph`,
  `TopologicalSpace.isPFWellFilteredSpace_congr`: pointed-filtered well-filtered spaces.
- `TopologicalSpace.exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth`: Heckmann and
  Keimel's topological Rudin lemma for irreducible subsets of
  `TopologicalSpace.SmythPowerSpace X`.
- `TopologicalSpace.IsPFSoberSpace`, `TopologicalSpace.isPFSoberSpace_iff`,
  `TopologicalSpace.IsPFSoberSpace.isPFWellFilteredSpace`,
  `TopologicalSpace.IsPFSoberSpace.of_quasiSober`,
  `TopologicalSpace.IsPFSoberSpace.of_homeomorph`,
  `TopologicalSpace.isPFSoberSpace_congr`: pointed-filtered sober spaces and implications from
  classical sobriety and to PF-well-filteredness.
- `TopologicalSpace.exists_smythPowerSpace_between_of_isCompact_subset_isOpen`,
  `TopologicalSpace.isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace`:
  compact-saturated interpolation and equivalence of PF-well-filteredness and PF-sobriety in
  locally compact spaces.
- `TopologicalSpace.isPFWellFilteredSpace_iff_forall_rudin_cut`,
  `TopologicalSpace.isPFSoberSpace_iff_forall_isIrreducible_cut`: Dedekind--MacNeille cut
  characterizations of PF-well-filtered and PF-sober spaces.
- `TopologicalSpace.IsRudinSpace.of_locallyCompactSpace`,
  `TopologicalSpace.isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace`: inclusion of locally
  compact spaces in Rudin spaces and equivalence of PF-well-filteredness and PF-sobriety for Rudin
  spaces.
- `TopologicalSpace.isPFSoberSpace_withUpperSet_nat`,
  `TopologicalSpace.isPFWellFilteredSpace_withUpperSet_nat`,
  `TopologicalSpace.not_isPFWellFilteredSpace_prod_withUpperSet_nat`: positive witness on
  `Topology.WithUpperSet ℕ` and failure of finite products for PF-well-filtered spaces.

## References

* Ruoxi Chen, Qingguo Li, Longchun Wang, *$PF$-well-filtered spaces*, arXiv:2610.21578 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Helper API for the Smyth powerdomain $Q(X)$ -/

section SmythPowerSpace

variable {X : Type*} [TopologicalSpace X]

/-- A subset $K \subseteq X$ arises as the carrier of a point in
`TopologicalSpace.SmythPowerSpace X` if and only if $K$ is nonempty and compact saturated. -/
theorem smythPowerSpace_mem_iff {K : Set X} :
    (∃ L : SmythPowerSpace X, L.carrier = K) ↔ K.Nonempty ∧ IsCompactSaturated K :=
  ⟨fun ⟨L, hL⟩ ↦ hL ▸ L.mem_family, fun hK ↦ ⟨⟨K, hK⟩, rfl⟩⟩

/-- Every element of `TopologicalSpace.SmythPowerSpace X` has a nonempty carrier. -/
theorem SmythPowerSpace.nonempty (K : SmythPowerSpace X) : K.carrier.Nonempty :=
  K.mem_family.1

/-- Every element of `TopologicalSpace.SmythPowerSpace X` has a compact saturated carrier. -/
theorem SmythPowerSpace.isCompactSaturated (K : SmythPowerSpace X) :
    IsCompactSaturated K.carrier :=
  K.mem_family.2

/-- Every element of `TopologicalSpace.SmythPowerSpace X` has a compact carrier. -/
theorem SmythPowerSpace.isCompact (K : SmythPowerSpace X) : IsCompact K.carrier :=
  K.mem_family.2.1

/-- Every element of `TopologicalSpace.SmythPowerSpace X` has a saturated carrier. -/
theorem SmythPowerSpace.stableUnderGeneralization (K : SmythPowerSpace X) :
    StableUnderGeneralization K.carrier :=
  K.mem_family.2.2

/-- The intersection of the image of `𝒜 : Set (SmythPowerSpace X)` under
`UpperVietorisSpace.carrier` coincides with the indexed intersection `⋂ K ∈ 𝒜, K.carrier`. -/
theorem sInter_smythPowerSpace (𝒜 : Set (SmythPowerSpace X)) :
    ⋂₀ ((fun K : SmythPowerSpace X ↦ K.carrier) '' 𝒜) = ⋂ K ∈ 𝒜, K.carrier := by
  ext x
  simp

/-- A filtered family $\mathcal{F}$ of nonempty compact saturated subsets of $X$ defines an
irreducible subset $\{K \in Q(X) \mid K \in \mathcal{F}\}$ of
`TopologicalSpace.SmythPowerSpace X`. -/
theorem isIrreducible_image_smythPowerSpace_of_isFilteredFamily {ℱ : Set (Set X)}
    (hℱ : IsFilteredFamily ℱ) (hK : ∀ K ∈ ℱ, K.Nonempty ∧ IsCompactSaturated K) :
    IsIrreducible {K : SmythPowerSpace X | K.carrier ∈ ℱ} := by
  obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
  refine ⟨⟨⟨K₀, hK K₀ hK₀⟩, hK₀⟩, fun 𝒲₁ 𝒲₂ h𝒲₁ h𝒲₂ ⟨K₁, hK₁ℱ, hK₁𝒲₁⟩ ⟨K₂, hK₂ℱ, hK₂𝒲₂⟩ ↦ ?_⟩
  obtain ⟨U₁, hU₁, hK₁U₁, hU₁𝒲₁⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒲₁.mem_nhds hK₁𝒲₁)
  obtain ⟨U₂, hU₂, hK₂U₂, hU₂𝒲₂⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒲₂.mem_nhds hK₂𝒲₂)
  obtain ⟨K₃, hK₃ℱ, h₃₁, h₃₂⟩ := hℱ.directedOn K₁.carrier hK₁ℱ K₂.carrier hK₂ℱ
  refine ⟨⟨K₃, hK K₃ hK₃ℱ⟩, hK₃ℱ, ?_, ?_⟩
  · exact hU₁𝒲₁ (h₃₁.trans hK₁U₁)
  · exact hU₂𝒲₂ (h₃₂.trans hK₂U₂)

end SmythPowerSpace

/-! ### Homeomorphism transfer helpers -/

section HomeomorphHelpers

private lemma isCompactSaturated_preimage_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {K : Set Y}
    (hK : IsCompactSaturated K) : IsCompactSaturated (e ⁻¹' K) :=
  ⟨e.isClosedEmbedding.isCompact_preimage hK.isCompact,
    fun _ _ hab hb ↦ hK.stableUnderGeneralization (hab.map e.continuous) hb⟩

private lemma isCompactSaturated_image_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {K : Set X}
    (hK : IsCompactSaturated K) : IsCompactSaturated (e '' K) := by
  rw [e.image_eq_preimage_symm]
  exact isCompactSaturated_preimage_of_homeomorph e.symm hK

private lemma preimage_nonempty_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {K : Set Y}
    (hK : K.Nonempty) : (e ⁻¹' K).Nonempty := by
  obtain ⟨y, hy⟩ := hK
  exact ⟨e.symm y, by simpa using hy⟩

private lemma preimage_nhdsKer_singleton_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (y : Y) :
    e ⁻¹' nhdsKer ({y} : Set Y) = nhdsKer ({e.symm y} : Set X) := by
  ext a
  simp only [mem_preimage, mem_nhdsKer_singleton]
  refine ⟨fun hya ↦ ?_, fun hya ↦ ?_⟩
  · simpa using hya.map e.symm.continuous
  · simpa using hya.map e.continuous

private def smythPowerHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : SmythPowerSpace X ≃ₜ SmythPowerSpace Y where
  toFun K := ⟨e '' K.carrier, K.nonempty.image e,
    isCompactSaturated_image_of_homeomorph e K.isCompactSaturated⟩
  invFun L := ⟨e ⁻¹' L.carrier, preimage_nonempty_of_homeomorph e L.nonempty,
    isCompactSaturated_preimage_of_homeomorph e L.isCompactSaturated⟩
  left_inv K := UpperVietorisSpace.ext (e.preimage_image K.carrier)
  right_inv L := UpperVietorisSpace.ext (e.image_preimage L.carrier)
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hU, rfl⟩
    have hpre :
        (fun K : SmythPowerSpace X ↦ (⟨e '' K.carrier, K.nonempty.image e,
            isCompactSaturated_image_of_homeomorph e K.isCompactSaturated⟩ :
            SmythPowerSpace Y)) ⁻¹'
          UpperVietorisSpace.upperBox U = UpperVietorisSpace.upperBox (e ⁻¹' U) := by
      ext K
      simp [image_subset_iff]
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox (hU.preimage e.continuous)
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hU, rfl⟩
    have hpre :
        (fun L : SmythPowerSpace Y ↦
            (⟨e ⁻¹' L.carrier, preimage_nonempty_of_homeomorph e L.nonempty,
              isCompactSaturated_preimage_of_homeomorph e L.isCompactSaturated⟩ :
              SmythPowerSpace X)) ⁻¹'
          UpperVietorisSpace.upperBox U = UpperVietorisSpace.upperBox (e '' U) := by
      ext L
      simp only [mem_preimage, UpperVietorisSpace.mem_upperBox_iff]
      exact ⟨fun h ↦ e.image_preimage L.carrier ▸ image_mono h,
        fun h ↦ e.preimage_image U ▸ preimage_mono h⟩
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox (e.isOpenMap U hU)

end HomeomorphHelpers

/-! ### Pointed-filtered well-filtered spaces -/

section PFWellFiltered

/-- A topological space $X$ is *pointed-filtered well-filtered* (*PF-well-filtered*) if whenever a
filtered family $\mathcal{F}$ of nonempty compact saturated subsets satisfies
$\bigcap \mathcal{F} = \uparrow x$ (`nhdsKer {x}`) and $\uparrow x \subseteq U$ for an open set
$U$, some member $K \in \mathcal{F}$ satisfies $K \subseteq U$. -/
class IsPFWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Pointed-filtered well-filteredness for filtered families of nonempty compact saturated sets
  whose intersection is a principal saturation `nhdsKer {x}`. -/
  forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer :
    ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → (∀ K ∈ ℱ, K.Nonempty ∧ IsCompactSaturated K) →
      ∀ ⦃x : X⦄, ⋂₀ ℱ = nhdsKer ({x} : Set X) →
      ∀ ⦃U : Set X⦄, IsOpen U → nhdsKer ({x} : Set X) ⊆ U → ∃ K ∈ ℱ, K ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsPFWellFilteredSpace`. -/
@[simp, grind =]
theorem isPFWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsPFWellFilteredSpace X ↔
      ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → (∀ K ∈ ℱ, K.Nonempty ∧ IsCompactSaturated K) →
        ∀ ⦃x : X⦄, ⋂₀ ℱ = nhdsKer ({x} : Set X) →
        ∀ ⦃U : Set X⦄, IsOpen U → nhdsKer ({x} : Set X) ⊆ U → ∃ K ∈ ℱ, K ⊆ U :=
  ⟨fun h ↦ h.forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer, fun h ↦ ⟨h⟩⟩

/-- Every well-filtered space is pointed-filtered well-filtered. -/
theorem IsWellFilteredSpace.isPFWellFilteredSpace {X : Type*} [TopologicalSpace X]
    (hX : IsWellFilteredSpace X) : IsPFWellFilteredSpace X :=
  ⟨fun _ hℱ hK _ hinter _ hU hxU ↦
    @IsWellFilteredSpace.exists_subset_of_sInter_subset X _ hX _ hℱ
      (fun K hKm ↦ (hK K hKm).2) _ hU (hinter ▸ hxU)⟩

/-- Homeomorphic spaces preserve `TopologicalSpace.IsPFWellFilteredSpace`. -/
theorem IsPFWellFilteredSpace.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsPFWellFilteredSpace X) (e : X ≃ₜ Y) :
    IsPFWellFilteredSpace Y := by
  refine ⟨fun ℱ hℱ hK y hinter V hV hyV ↦ ?_⟩
  let ℱ' : Set (Set X) := (fun K : Set Y ↦ e ⁻¹' K) '' ℱ
  have hℱ' : IsFilteredFamily ℱ' := hℱ.image_of_monotone fun _ _ h ↦ preimage_mono h
  have hK' : ∀ L ∈ ℱ', L.Nonempty ∧ IsCompactSaturated L := by
    rintro _ ⟨K, hKm, rfl⟩
    exact ⟨preimage_nonempty_of_homeomorph e (hK K hKm).1,
      isCompactSaturated_preimage_of_homeomorph e (hK K hKm).2⟩
  have hinter' : ⋂₀ ℱ' = nhdsKer ({e.symm y} : Set X) := by
    rw [sInter_image, ← preimage_iInter₂, ← sInter_eq_biInter, hinter,
      preimage_nhdsKer_singleton_of_homeomorph]
  have hyV' : nhdsKer ({e.symm y} : Set X) ⊆ e ⁻¹' V := by
    rw [← preimage_nhdsKer_singleton_of_homeomorph]
    exact preimage_mono hyV
  obtain ⟨_, ⟨K, hKm, rfl⟩, hKV⟩ :=
    hX.forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer
      hℱ' hK' hinter' (hV.preimage e.continuous) hyV'
  exact ⟨K, hKm, e.image_preimage K ▸ image_subset_iff.mpr hKV⟩

/-- `TopologicalSpace.IsPFWellFilteredSpace` is invariant under homeomorphism. -/
theorem isPFWellFilteredSpace_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsPFWellFilteredSpace X ↔ IsPFWellFilteredSpace Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

end PFWellFiltered

/-! ### Topological Rudin lemma for irreducible subsets of `SmythPowerSpace X` -/

section SmythRudin

/-- **Topological Rudin Lemma (Heckmann & Keimel 2013)**: in any topological space $X$, if
$\mathcal{A} \subseteq Q(X)$ is an irreducible subset of `TopologicalSpace.SmythPowerSpace X`
and $F \subseteq X$ is a closed subset meeting the carrier of every member of $\mathcal{A}$, then
$F$ contains a minimal closed hitting set $C \in m(\{K \mid K \in \mathcal{A}\})$ that is closed
and irreducible. -/
theorem exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth {X : Type*}
    [TopologicalSpace X] {𝒜 : Set (SmythPowerSpace X)} (h𝒜 : IsIrreducible 𝒜) {F : Set X}
    (hFcl : IsClosed F) (hFhit : ∀ K ∈ 𝒜, (F ∩ K.carrier).Nonempty) :
    ∃ C ∈ minimalHitCloseds ((fun K : SmythPowerSpace X ↦ K.carrier) '' 𝒜),
      C ⊆ F ∧ IsClosed C ∧ IsIrreducible C := by
  let ℱ : Set (Set X) := (fun K : SmythPowerSpace X ↦ K.carrier) '' 𝒜
  have hFhit' : F ∈ hitCloseds ℱ := by
    refine ⟨hFcl, ?_⟩
    rintro _ ⟨K, hKmem, rfl⟩
    exact hFhit K hKmem
  have hKcomp : ∀ L ∈ ℱ, IsCompact L := by
    rintro _ ⟨K, _, rfl⟩
    exact K.isCompact
  obtain ⟨C, hCmin, hCF⟩ := exists_minimalHitCloseds_subset hKcomp hFhit'
  have hCcl : IsClosed C := isClosed_of_mem_minimalHitCloseds hCmin
  obtain ⟨K₀, hK₀⟩ := h𝒜.nonempty
  have hCne : C.Nonempty := (hCmin.prop.2 K₀.carrier ⟨K₀, hK₀, rfl⟩).mono inter_subset_left
  refine ⟨C, hCmin, hCF, hCcl, hCne,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hCsub ↦ ?_⟩
  by_contra! hneither
  rcases hneither with ⟨hnot₁, hnot₂⟩
  have hn₁ : C ∩ F₁ ∉ hitCloseds ℱ := fun h₁ ↦ hnot₁ (by
    have heq : C ∩ F₁ = C := hCmin.eq_of_subset h₁ inter_subset_left
    exact heq ▸ inter_subset_right)
  have hn₂ : C ∩ F₂ ∉ hitCloseds ℱ := fun h₂ ↦ hnot₂ (by
    have heq : C ∩ F₂ = C := hCmin.eq_of_subset h₂ inter_subset_left
    exact heq ▸ inter_subset_right)
  have hex₁ : ∃ K₁ ∈ 𝒜, ¬ ((C ∩ F₁) ∩ K₁.carrier).Nonempty := by
    by_contra! hall
    refine hn₁ ⟨hCcl.inter hF₁, ?_⟩
    rintro _ ⟨K, hKmem, rfl⟩
    exact hall K hKmem
  have hex₂ : ∃ K₂ ∈ 𝒜, ¬ ((C ∩ F₂) ∩ K₂.carrier).Nonempty := by
    by_contra! hall
    refine hn₂ ⟨hCcl.inter hF₂, ?_⟩
    rintro _ ⟨K, hKmem, rfl⟩
    exact hall K hKmem
  obtain ⟨K₁, hK₁𝒜, hdisj₁⟩ := hex₁
  obtain ⟨K₂, hK₂𝒜, hdisj₂⟩ := hex₂
  have hK₁box : K₁ ∈ UpperVietorisSpace.upperBox (C ∩ F₁)ᶜ := fun x hxK₁ hxCF₁ ↦
    hdisj₁ ⟨x, hxCF₁, hxK₁⟩
  have hK₂box : K₂ ∈ UpperVietorisSpace.upperBox (C ∩ F₂)ᶜ := fun x hxK₂ hxCF₂ ↦
    hdisj₂ ⟨x, hxCF₂, hxK₂⟩
  obtain ⟨K₃, hK₃𝒜, hK₃₁, hK₃₂⟩ := h𝒜.isPreirreducible
    (UpperVietorisSpace.upperBox (C ∩ F₁)ᶜ) (UpperVietorisSpace.upperBox (C ∩ F₂)ᶜ)
    (UpperVietorisSpace.isOpen_upperBox (hCcl.inter hF₁).isOpen_compl)
    (UpperVietorisSpace.isOpen_upperBox (hCcl.inter hF₂).isOpen_compl)
    ⟨K₁, hK₁𝒜, hK₁box⟩ ⟨K₂, hK₂𝒜, hK₂box⟩
  obtain ⟨x, hxC, hxK₃⟩ := hCmin.prop.2 K₃.carrier ⟨K₃, hK₃𝒜, rfl⟩
  rcases hCsub hxC with hxF₁ | hxF₂
  · exact hK₃₁ hxK₃ ⟨hxC, hxF₁⟩
  · exact hK₃₂ hxK₃ ⟨hxC, hxF₂⟩

end SmythRudin

/-! ### Pointed-filtered sober spaces -/

section PFSober

/-- A topological space $X$ is *pointed-filtered sober* (*PF-sober*) if whenever an irreducible
subset $\mathcal{A} \subseteq Q(X)$ of `TopologicalSpace.SmythPowerSpace X` satisfies
$\bigcap \mathcal{A} = \uparrow x$ (`nhdsKer {x}`) and $\uparrow x \subseteq U$ for an open set
$U$, some member $K \in \mathcal{A}$ satisfies $K \subseteq U$. -/
class IsPFSoberSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Pointed-filtered sobriety for irreducible subsets of `SmythPowerSpace X` whose intersection
  is a principal saturation `nhdsKer {x}`. -/
  forall_exists_subset_of_isIrreducible_sInter_eq_nhdsKer :
    ∀ ⦃𝒜 : Set (SmythPowerSpace X)⦄, IsIrreducible 𝒜 →
      ∀ ⦃x : X⦄, (⋂ K ∈ 𝒜, K.carrier) = nhdsKer ({x} : Set X) →
      ∀ ⦃U : Set X⦄, IsOpen U → nhdsKer ({x} : Set X) ⊆ U → ∃ K ∈ 𝒜, K.carrier ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsPFSoberSpace`. -/
@[simp, grind =]
theorem isPFSoberSpace_iff (X : Type*) [TopologicalSpace X] :
    IsPFSoberSpace X ↔
      ∀ ⦃𝒜 : Set (SmythPowerSpace X)⦄, IsIrreducible 𝒜 →
        ∀ ⦃x : X⦄, (⋂ K ∈ 𝒜, K.carrier) = nhdsKer ({x} : Set X) →
        ∀ ⦃U : Set X⦄, IsOpen U → nhdsKer ({x} : Set X) ⊆ U → ∃ K ∈ 𝒜, K.carrier ⊆ U :=
  ⟨fun h ↦ h.forall_exists_subset_of_isIrreducible_sInter_eq_nhdsKer, fun h ↦ ⟨h⟩⟩

/-- Every pointed-filtered sober space is pointed-filtered well-filtered. -/
theorem IsPFSoberSpace.isPFWellFilteredSpace {X : Type*} [TopologicalSpace X]
    (hX : IsPFSoberSpace X) : IsPFWellFilteredSpace X := by
  refine ⟨fun ℱ hℱ hK x hinter U hU hxU ↦ ?_⟩
  let 𝒜 : Set (SmythPowerSpace X) := {K : SmythPowerSpace X | K.carrier ∈ ℱ}
  have hinter' : (⋂ K ∈ 𝒜, K.carrier) = nhdsKer ({x} : Set X) := by
    rw [← hinter]
    ext y
    simp only [mem_iInter, mem_ofPred_eq, mem_sInter, 𝒜]
    exact ⟨fun h K hKm ↦ h ⟨K, hK K hKm⟩ hKm, fun h K hKm ↦ h K.carrier hKm⟩
  obtain ⟨K, hKm, hKU⟩ :=
    hX.forall_exists_subset_of_isIrreducible_sInter_eq_nhdsKer
      (isIrreducible_image_smythPowerSpace_of_isFilteredFamily hℱ hK) hinter' hU hxU
  exact ⟨K.carrier, hKm, hKU⟩

/-- Every quasi-sober space is pointed-filtered sober. -/
theorem IsPFSoberSpace.of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X] :
    IsPFSoberSpace X := by
  refine ⟨fun 𝒜 h𝒜 x hinter U hU hxU ↦ ?_⟩
  by_contra! hnot
  have hFhit : ∀ K ∈ 𝒜, (Uᶜ ∩ K.carrier).Nonempty := fun K hK ↦ by
    rw [Set.inter_comm]
    exact inter_compl_nonempty_iff.mpr (hnot K hK)
  obtain ⟨C, hCmin, hCUc, hCcl, hCirr⟩ :=
    exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth h𝒜 hU.isClosed_compl hFhit
  obtain ⟨z, hz⟩ := QuasiSober.sober hCirr hCcl
  have hz_inter : z ∈ ⋂ K ∈ 𝒜, K.carrier := by
    refine mem_iInter₂.mpr fun K hK ↦ ?_
    obtain ⟨y, hyC, hyK⟩ := hCmin.prop.2 K.carrier ⟨K, hK, rfl⟩
    have hzy : z ⤳ y := specializes_iff_mem_closure.mpr (hz.def.symm ▸ hyC)
    exact K.stableUnderGeneralization hzy hyK
  have hzU : z ∈ U := hxU (hinter ▸ hz_inter)
  have hzC : z ∈ C := hz.def ▸ subset_closure (mem_singleton z)
  exact hCUc hzC hzU

/-- Homeomorphic spaces preserve `TopologicalSpace.IsPFSoberSpace`. -/
theorem IsPFSoberSpace.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsPFSoberSpace X) (e : X ≃ₜ Y) : IsPFSoberSpace Y := by
  refine ⟨fun 𝒜 h𝒜 y hinter V hV hyV ↦ ?_⟩
  let φ : SmythPowerSpace Y ≃ₜ SmythPowerSpace X := smythPowerHomeomorph e.symm
  have hφ_carrier : ∀ K : SmythPowerSpace Y, (φ K).carrier = e ⁻¹' K.carrier :=
    fun K ↦ e.image_symm_eq_preimage K.carrier
  have h𝒜' : IsIrreducible (φ '' 𝒜) := h𝒜.image φ φ.continuous.continuousOn
  have hinter' : (⋂ L ∈ φ '' 𝒜, L.carrier) = nhdsKer ({e.symm y} : Set X) := by
    rw [← preimage_nhdsKer_singleton_of_homeomorph, ← hinter]
    ext a
    simp only [mem_iInter, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mem_preimage, hφ_carrier]
  have hyV' : nhdsKer ({e.symm y} : Set X) ⊆ e ⁻¹' V := by
    rw [← preimage_nhdsKer_singleton_of_homeomorph]
    exact preimage_mono hyV
  obtain ⟨_, ⟨K, hK, rfl⟩, hKV⟩ :=
    hX.forall_exists_subset_of_isIrreducible_sInter_eq_nhdsKer
      h𝒜' hinter' (hV.preimage e.continuous) hyV'
  have hKV' : e ⁻¹' K.carrier ⊆ e ⁻¹' V := (hφ_carrier K) ▸ hKV
  exact ⟨K, hK, e.image_preimage K.carrier ▸ image_subset_iff.mpr hKV'⟩

/-- `TopologicalSpace.IsPFSoberSpace` is invariant under homeomorphism. -/
theorem isPFSoberSpace_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsPFSoberSpace X ↔ IsPFSoberSpace Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

end PFSober

/-! ### Locally compact spaces: interpolation and equivalence -/

section LocallyCompact

/-- In a locally compact space $X$, every nonempty compact subset $C$ contained in an open set $U$
can be strictly interpolated by a member $L \in Q(X)$ (`TopologicalSpace.SmythPowerSpace X`)
satisfying $C \subseteq \mathrm{int}(L)$ and $L \subseteq U$. -/
theorem exists_smythPowerSpace_between_of_isCompact_subset_isOpen {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] {C U : Set X} (hCne : C.Nonempty)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ L : SmythPowerSpace X, C ⊆ interior L.carrier ∧ L.carrier ⊆ U := by
  obtain ⟨K, hK, hCK, hKU⟩ := exists_compact_between hC hU hCU
  refine ⟨⟨nhdsKer K, ⟨hCne.mono ((hCK.trans interior_subset).trans subset_nhdsKer),
    hK.isCompactSaturated_nhdsKer⟩⟩, ?_, ?_⟩
  · exact hCK.trans (interior_mono subset_nhdsKer)
  · exact (PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_subset_iff
      hU.stableUnderGeneralization).mpr hKU

/-- In any locally compact space $X$, pointed-filtered well-filteredness is equivalent to
pointed-filtered sobriety. -/
theorem isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] :
    IsPFWellFilteredSpace X ↔ IsPFSoberSpace X := by
  refine ⟨fun hPFWF ↦ ⟨fun 𝒜 h𝒜 x hinter U hU hxU ↦ ?_⟩,
    fun hPFS ↦ hPFS.isPFWellFilteredSpace⟩
  let ℱ : Set (Set X) :=
    {L : Set X | (L.Nonempty ∧ IsCompactSaturated L) ∧ ∃ K ∈ 𝒜, K.carrier ⊆ interior L}
  have hℱne : ℱ.Nonempty := by
    obtain ⟨K₀, hK₀⟩ := h𝒜.nonempty
    obtain ⟨L₀, hK₀L₀, _⟩ := exists_smythPowerSpace_between_of_isCompact_subset_isOpen
      K₀.nonempty K₀.isCompact isOpen_univ (subset_univ _)
    exact ⟨L₀.carrier, L₀.mem_family, K₀, hK₀, hK₀L₀⟩
  have hℱdir : DirectedOn (· ⊇ ·) ℱ := by
    rintro L₁ ⟨_, K₁, hK₁𝒜, hK₁L₁⟩ L₂ ⟨_, K₂, hK₂𝒜, hK₂L₂⟩
    obtain ⟨K₃, hK₃𝒜, hK₃₁, hK₃₂⟩ := h𝒜.isPreirreducible
      (UpperVietorisSpace.upperBox (interior L₁)) (UpperVietorisSpace.upperBox (interior L₂))
      (UpperVietorisSpace.isOpen_upperBox isOpen_interior)
      (UpperVietorisSpace.isOpen_upperBox isOpen_interior)
      ⟨K₁, hK₁𝒜, hK₁L₁⟩ ⟨K₂, hK₂𝒜, hK₂L₂⟩
    obtain ⟨L₃, hK₃L₃, hL₃sub⟩ := exists_smythPowerSpace_between_of_isCompact_subset_isOpen
      K₃.nonempty K₃.isCompact (isOpen_interior.inter isOpen_interior) (subset_inter hK₃₁ hK₃₂)
    exact ⟨L₃.carrier, ⟨L₃.mem_family, K₃, hK₃𝒜, hK₃L₃⟩,
      hL₃sub.trans (inter_subset_left.trans interior_subset),
      hL₃sub.trans (inter_subset_right.trans interior_subset)⟩
  have hinter' : ⋂₀ ℱ = nhdsKer ({x} : Set X) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (fun y hy L ⟨_, K, hK𝒜, hKL⟩ ↦ ?_)
    · rw [← hinter]
      refine mem_iInter₂.mpr fun K hK𝒜 ↦ ?_
      by_contra hyK
      have hyker : y ∉ nhdsKer K.carrier := by
        rwa [PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_eq
          K.stableUnderGeneralization]
      rw [mem_nhdsKer, not_forall] at hyker
      obtain ⟨V, hV⟩ := hyker
      rw [not_imp, not_imp] at hV
      obtain ⟨L, hKL, hLV⟩ :=
        exists_smythPowerSpace_between_of_isCompact_subset_isOpen
          K.nonempty K.isCompact hV.1 hV.2.1
      exact hV.2.2 (hLV (hy L.carrier ⟨L.mem_family, K, hK𝒜, hKL⟩))
    · have hyK : y ∈ K.carrier := (mem_iInter₂.mp (hinter ▸ hy)) K hK𝒜
      exact interior_subset (hKL hyK)
  obtain ⟨L, ⟨_, K, hK𝒜, hKL⟩, hLU⟩ :=
    hPFWF.forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer
      ⟨hℱne, hℱdir⟩ (fun _ hL ↦ hL.1) hinter' hU hxU
  exact ⟨K, hK𝒜, (hKL.trans interior_subset).trans hLU⟩

end LocallyCompact

/-! ### Dedekind--MacNeille cut characterizations -/

section DedekindMacNeille

private lemma isIrreducible_hitting_smythPower {X : Type*} [TopologicalSpace X] {C : Set X}
    (hCirr : IsIrreducible C) :
    IsIrreducible {K : SmythPowerSpace X | (C ∩ K.carrier).Nonempty} := by
  obtain ⟨c₀, hc₀⟩ := hCirr.nonempty
  refine ⟨⟨⟨nhdsKer {c₀}, ⟨⟨c₀, subset_nhdsKer (mem_singleton c₀)⟩,
    isCompactSaturated_nhdsKer_singleton c₀⟩⟩,
    ⟨c₀, hc₀, subset_nhdsKer (mem_singleton c₀)⟩⟩, ?_⟩
  rintro 𝒲₁ 𝒲₂ h𝒲₁ h𝒲₂ ⟨K₁, hCK₁, hK₁𝒲₁⟩ ⟨K₂, hCK₂, hK₂𝒲₂⟩
  obtain ⟨U₁, hU₁, hK₁U₁, hU₁𝒲₁⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒲₁.mem_nhds hK₁𝒲₁)
  obtain ⟨U₂, hU₂, hK₂U₂, hU₂𝒲₂⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒲₂.mem_nhds hK₂𝒲₂)
  obtain ⟨c, hcC, hcU₁, hcU₂⟩ := hCirr.isPreirreducible U₁ U₂ hU₁ hU₂
    (hCK₁.mono (inter_subset_inter_right C hK₁U₁))
    (hCK₂.mono (inter_subset_inter_right C hK₂U₂))
  let K₃ : SmythPowerSpace X := ⟨nhdsKer {c}, ⟨⟨c, subset_nhdsKer (mem_singleton c)⟩,
    isCompactSaturated_nhdsKer_singleton c⟩⟩
  exact ⟨K₃, ⟨c, hcC, subset_nhdsKer (mem_singleton c)⟩,
    hU₁𝒲₁ (hU₁.nhdsKer_subset.mpr (singleton_subset_iff.mpr hcU₁)),
    hU₂𝒲₂ (hU₂.nhdsKer_subset.mpr (singleton_subset_iff.mpr hcU₂))⟩

private lemma continuous_union_nhdsKer_singleton_smythPower {X : Type*} [TopologicalSpace X]
    (x : X) :
    Continuous (fun K : SmythPowerSpace X ↦
      (⟨K.carrier ∪ nhdsKer ({x} : Set X),
        ⟨x, Or.inr (subset_nhdsKer (mem_singleton x))⟩,
        K.isCompactSaturated.union (isCompactSaturated_nhdsKer_singleton x)⟩ :
        SmythPowerSpace X)) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl⟩
  by_cases hxU : nhdsKer ({x} : Set X) ⊆ U
  · have hpre :
        (fun K : SmythPowerSpace X ↦
          (⟨K.carrier ∪ nhdsKer ({x} : Set X),
            ⟨x, Or.inr (subset_nhdsKer (mem_singleton x))⟩,
            K.isCompactSaturated.union (isCompactSaturated_nhdsKer_singleton x)⟩ :
            SmythPowerSpace X)) ⁻¹'
          UpperVietorisSpace.upperBox U = UpperVietorisSpace.upperBox U := by
      ext K
      simp [union_subset_iff, hxU]
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox hU
  · have hpre :
        (fun K : SmythPowerSpace X ↦
          (⟨K.carrier ∪ nhdsKer ({x} : Set X),
            ⟨x, Or.inr (subset_nhdsKer (mem_singleton x))⟩,
            K.isCompactSaturated.union (isCompactSaturated_nhdsKer_singleton x)⟩ :
            SmythPowerSpace X)) ⁻¹'
          UpperVietorisSpace.upperBox U = ∅ := by
      ext K
      simp [union_subset_iff, hxU]
    rw [hpre]
    exact isOpen_empty

private lemma toEquiv_mem_upperBounds_iff_subset_closure {X : Type*} [TopologicalSpace X]
    {C : Set X} {u : X} :
    Specialization.toEquiv u ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) ↔
      C ⊆ closure ({u} : Set X) := by
  refine ⟨fun hu c hcC ↦ ?_, fun hsub z hz ↦ ?_⟩
  · have hle : Specialization.toEquiv c ≤ Specialization.toEquiv u := hu hcC
    exact specializes_iff_mem_closure.mp (Specialization.toEquiv_le_toEquiv.mp hle)
  · have hsp : u ⤳ Specialization.ofEquiv z := specializes_iff_mem_closure.mpr (hsub hz)
    exact Specialization.ofEquiv_specializes_ofEquiv.mp hsp

/-- **Dedekind--MacNeille cut characterization of PF-well-filtered spaces**: a topological
space $X$ is pointed-filtered well-filtered if and only if every closed KF-set $C \subseteq X$ is a
Dedekind--MacNeille cut in the specialization preorder `Specialization X`. -/
theorem isPFWellFilteredSpace_iff_forall_rudin_cut {X : Type*} [TopologicalSpace X] :
    IsPFWellFilteredSpace X ↔
      ∀ ⦃C : Set X⦄, IsClosed C → IsKFSet C →
        lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' C)) =
          Specialization.ofEquiv ⁻¹' C := by
  constructor
  · intro hPFWF C hCcl ⟨_, ℱ, hℱ, hKcs, hCmin⟩
    rw [hCcl.closure_eq] at hCmin
    refine Subset.antisymm (fun z hz ↦ ?_)
      (subset_lowerBounds_upperBounds (Specialization.ofEquiv ⁻¹' C))
    by_contra hxC
    let x : X := Specialization.ofEquiv z
    let ℱ' : Set (Set X) :=
      (fun K : Set X ↦ nhdsKer (C ∩ K) ∪ nhdsKer ({x} : Set X)) '' ℱ
    have hℱ' : IsFilteredFamily ℱ' := hℱ.image_of_monotone fun K₁ K₂ h ↦
      union_subset_union_left _ (nhdsKer_mono (inter_subset_inter_right C h))
    have hK' : ∀ L ∈ ℱ', L.Nonempty ∧ IsCompactSaturated L := by
      rintro _ ⟨K, hKm, rfl⟩
      exact ⟨⟨x, Or.inr (subset_nhdsKer (mem_singleton x))⟩,
        ((hKcs K hKm).isCompact.inter_left hCcl).isCompactSaturated_nhdsKer.union
          (isCompactSaturated_nhdsKer_singleton x)⟩
    have hinter' : ⋂₀ ℱ' = nhdsKer ({x} : Set X) := by
      refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · by_cases hux : u ∈ nhdsKer ({x} : Set X)
        · exact hux
        · have hCsub_u : C ⊆ closure ({u} : Set X) := by
            have hhit : C ∩ closure ({u} : Set X) ∈ hitCloseds ℱ := by
              refine ⟨hCcl.inter isClosed_closure, fun K hKm ↦ ?_⟩
              have huker : u ∈ nhdsKer (C ∩ K) := by
                rcases hu (nhdsKer (C ∩ K) ∪ nhdsKer ({x} : Set X)) ⟨K, hKm, rfl⟩ with h1 | h2
                · exact h1
                · exact False.elim (hux h2)
              obtain ⟨c, ⟨hcC, hcK⟩, huc⟩ := mem_nhdsKer_iff_specializes.mp huker
              exact ⟨c, ⟨hcC, specializes_iff_mem_closure.mp huc⟩, hcK⟩
            have heq : C ∩ closure ({u} : Set X) = C := hCmin.eq_of_subset hhit inter_subset_left
            exact heq ▸ inter_subset_right
          have hu_ub : Specialization.toEquiv u ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) :=
            toEquiv_mem_upperBounds_iff_subset_closure.mpr hCsub_u
          have hux_sp : u ⤳ x := Specialization.ofEquiv_specializes_ofEquiv.mp (hz hu_ub)
          exact False.elim (hux (mem_nhdsKer_singleton.mpr hux_sp))
      · rintro _ ⟨K, _, rfl⟩
        exact Or.inr hu
    obtain ⟨_, ⟨K, hKm, rfl⟩, hsubCc⟩ :=
      hPFWF.forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer
        hℱ' hK' hinter' hCcl.isOpen_compl
        (hCcl.isOpen_compl.nhdsKer_subset.mpr (singleton_subset_iff.mpr hxC))
    obtain ⟨c, hcC, hcK⟩ := hCmin.prop.2 K hKm
    exact hsubCc (Or.inl (subset_nhdsKer ⟨hcC, hcK⟩)) hcC
  · intro hcut
    refine ⟨fun ℱ hℱ hK x hinter U hU hxU ↦ ?_⟩
    by_contra! hnot
    have hUchit : Uᶜ ∈ hitCloseds ℱ := by
      refine ⟨hU.isClosed_compl, fun K hKm ↦ ?_⟩
      rw [Set.inter_comm]
      exact inter_compl_nonempty_iff.mpr (hnot K hKm)
    obtain ⟨C, hCmin, hCUc⟩ :=
      exists_minimalHitCloseds_subset (fun K hKm ↦ (hK K hKm).2.isCompact) hUchit
    have hCcl : IsClosed C := isClosed_of_mem_minimalHitCloseds hCmin
    obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
    have hCne : C.Nonempty := (hCmin.prop.2 K₀ hK₀).mono inter_subset_left
    have hCKF : IsKFSet C :=
      ⟨hCne, ℱ, hℱ, fun K hKm ↦ (hK K hKm).2, hCcl.closure_eq.symm ▸ hCmin⟩
    have hx_lb :
        Specialization.toEquiv x ∈ lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' C)) := by
      intro u hu
      let y : X := Specialization.ofEquiv u
      have hCy : C ⊆ closure ({y} : Set X) :=
        toEquiv_mem_upperBounds_iff_subset_closure.mp (by simpa [y] using hu)
      have hy_inter : y ∈ ⋂₀ ℱ := by
        intro K hKm
        obtain ⟨c, hcC, hcK⟩ := hCmin.prop.2 K hKm
        have hyc : y ⤳ c := specializes_iff_mem_closure.mpr (hCy hcC)
        exact (hK K hKm).2.stableUnderGeneralization hyc hcK
      have hyx : y ⤳ x := mem_nhdsKer_singleton.mp (hinter ▸ hy_inter)
      exact Specialization.ofEquiv_specializes_ofEquiv.mp hyx
    have hxC : x ∈ C := by
      have hxpre : Specialization.toEquiv x ∈ Specialization.ofEquiv ⁻¹' C :=
        (hcut hCcl hCKF) ▸ hx_lb
      simpa using hxpre
    exact hCUc hxC (hxU (subset_nhdsKer (mem_singleton x)))

/-- **Dedekind--MacNeille cut characterization of PF-sober spaces**: a topological space $X$ is
pointed-filtered sober if and only if every closed irreducible subset $C \subseteq X$ is a
Dedekind--MacNeille cut in the specialization preorder `Specialization X`. -/
theorem isPFSoberSpace_iff_forall_isIrreducible_cut {X : Type*} [TopologicalSpace X] :
    IsPFSoberSpace X ↔
      ∀ ⦃C : Set X⦄, IsClosed C → IsIrreducible C →
        lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' C)) =
          Specialization.ofEquiv ⁻¹' C := by
  constructor
  · intro hPFS C hCcl hCirr
    refine Subset.antisymm (fun z hz ↦ ?_)
      (subset_lowerBounds_upperBounds (Specialization.ofEquiv ⁻¹' C))
    by_contra hxC
    let x : X := Specialization.ofEquiv z
    let 𝒜 : Set (SmythPowerSpace X) := {K : SmythPowerSpace X | (C ∩ K.carrier).Nonempty}
    let φ : SmythPowerSpace X → SmythPowerSpace X := fun K ↦
      ⟨K.carrier ∪ nhdsKer ({x} : Set X),
        ⟨x, Or.inr (subset_nhdsKer (mem_singleton x))⟩,
        K.isCompactSaturated.union (isCompactSaturated_nhdsKer_singleton x)⟩
    have h𝒜' : IsIrreducible (φ '' 𝒜) :=
      (isIrreducible_hitting_smythPower hCirr).image φ
        (continuous_union_nhdsKer_singleton_smythPower x).continuousOn
    have hinter' : (⋂ L ∈ φ '' 𝒜, L.carrier) = nhdsKer ({x} : Set X) := by
      refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · by_cases hux : u ∈ nhdsKer ({x} : Set X)
        · exact hux
        · have hCsub_u : C ⊆ closure ({u} : Set X) := by
            intro c hcC
            let Kc : SmythPowerSpace X := ⟨nhdsKer {c},
              ⟨⟨c, subset_nhdsKer (mem_singleton c)⟩, isCompactSaturated_nhdsKer_singleton c⟩⟩
            have hKc𝒜 : Kc ∈ 𝒜 := ⟨c, hcC, subset_nhdsKer (mem_singleton c)⟩
            have huker : u ∈ nhdsKer ({c} : Set X) := by
              have hmem := (mem_iInter₂.mp hu) (φ Kc) ⟨Kc, hKc𝒜, rfl⟩
              rcases hmem with h1 | h2
              · exact h1
              · exact False.elim (hux h2)
            exact specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp huker)
          have hu_ub : Specialization.toEquiv u ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) :=
            toEquiv_mem_upperBounds_iff_subset_closure.mpr hCsub_u
          have hux_sp : u ⤳ x := Specialization.ofEquiv_specializes_ofEquiv.mp (hz hu_ub)
          exact False.elim (hux (mem_nhdsKer_singleton.mpr hux_sp))
      · refine mem_iInter₂.mpr ?_
        rintro _ ⟨K, _, rfl⟩
        exact Or.inr hu
    obtain ⟨_, ⟨K, hK𝒜, rfl⟩, hsubCc⟩ :=
      hPFS.forall_exists_subset_of_isIrreducible_sInter_eq_nhdsKer
        h𝒜' hinter' hCcl.isOpen_compl
        (hCcl.isOpen_compl.nhdsKer_subset.mpr (singleton_subset_iff.mpr hxC))
    obtain ⟨c, hcC, hcK⟩ := hK𝒜
    exact hsubCc (Or.inl hcK) hcC
  · intro hcut
    refine ⟨fun 𝒜 h𝒜 x hinter U hU hxU ↦ ?_⟩
    by_contra! hnot
    have hFhit : ∀ K ∈ 𝒜, (Uᶜ ∩ K.carrier).Nonempty := fun K hK ↦ by
      rw [Set.inter_comm]
      exact inter_compl_nonempty_iff.mpr (hnot K hK)
    obtain ⟨C, hCmin, hCUc, hCcl, hCirr⟩ :=
      exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth h𝒜 hU.isClosed_compl hFhit
    have hx_lb :
        Specialization.toEquiv x ∈ lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' C)) := by
      intro u hu
      let y : X := Specialization.ofEquiv u
      have hCy : C ⊆ closure ({y} : Set X) :=
        toEquiv_mem_upperBounds_iff_subset_closure.mp (by simpa [y] using hu)
      have hy_inter : y ∈ ⋂ K ∈ 𝒜, K.carrier := by
        refine mem_iInter₂.mpr fun K hK ↦ ?_
        obtain ⟨c, hcC, hcK⟩ := hCmin.prop.2 K.carrier ⟨K, hK, rfl⟩
        have hyc : y ⤳ c := specializes_iff_mem_closure.mpr (hCy hcC)
        exact K.stableUnderGeneralization hyc hcK
      have hyx : y ⤳ x := mem_nhdsKer_singleton.mp (hinter ▸ hy_inter)
      exact Specialization.ofEquiv_specializes_ofEquiv.mp hyx
    have hxC : x ∈ C := by
      have hxpre : Specialization.toEquiv x ∈ Specialization.ofEquiv ⁻¹' C :=
        (hcut hCcl hCirr) ▸ hx_lb
      simpa using hxpre
    exact hCUc hxC (hxU (subset_nhdsKer (mem_singleton x)))

end DedekindMacNeille

/-! ### Rudin spaces -/

section RudinSpace

/-- Every locally compact space is a Rudin space. -/
theorem IsRudinSpace.of_locallyCompactSpace {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] : IsRudinSpace X := by
  intro C hCirr hCcl
  let ℱ : Set (Set X) := {K : Set X | IsCompactSaturated K ∧ (C ∩ interior K).Nonempty}
  have hℱne : ℱ.Nonempty := by
    obtain ⟨c, hcC⟩ := hCirr.nonempty
    obtain ⟨L, hcL, _⟩ := exists_smythPowerSpace_between_of_isCompact_subset_isOpen
      (singleton_nonempty c) isCompact_singleton isOpen_univ (subset_univ _)
    exact ⟨L.carrier, L.isCompactSaturated, c, hcC, hcL (mem_singleton c)⟩
  have hℱdir : DirectedOn (· ⊇ ·) ℱ := by
    rintro K₁ ⟨_, hCK₁⟩ K₂ ⟨_, hCK₂⟩
    obtain ⟨c, hcC, hcK₁, hcK₂⟩ :=
      hCirr.isPreirreducible (interior K₁) (interior K₂) isOpen_interior isOpen_interior hCK₁ hCK₂
    obtain ⟨L, hcL, hLsub⟩ := exists_smythPowerSpace_between_of_isCompact_subset_isOpen
      (singleton_nonempty c) isCompact_singleton (isOpen_interior.inter isOpen_interior)
      (singleton_subset_iff.mpr ⟨hcK₁, hcK₂⟩)
    exact ⟨L.carrier, ⟨L.isCompactSaturated, c, hcC, hcL (mem_singleton c)⟩,
      hLsub.trans (inter_subset_left.trans interior_subset),
      hLsub.trans (inter_subset_right.trans interior_subset)⟩
  refine ⟨hCirr.nonempty, ℱ, ⟨hℱne, hℱdir⟩, fun _ hK ↦ hK.1, ?_⟩
  rw [hCcl.closure_eq]
  refine ⟨⟨hCcl, fun _ hK ↦ hK.2.mono (inter_subset_inter_right C interior_subset)⟩, ?_⟩
  intro D hD _ c hcC
  rw [← hD.1.closure_eq, mem_closure_iff]
  intro U hU hcU
  obtain ⟨L, hcL, hLU⟩ := exists_smythPowerSpace_between_of_isCompact_subset_isOpen
    (singleton_nonempty c) isCompact_singleton hU (singleton_subset_iff.mpr hcU)
  obtain ⟨d, hdD, hdL⟩ := hD.2 L.carrier ⟨L.isCompactSaturated, c, hcC, hcL (mem_singleton c)⟩
  exact ⟨d, hLU hdL, hdD⟩

/-- In any Rudin space $X$, pointed-filtered well-filteredness is equivalent to pointed-filtered
sobriety. -/
theorem isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace {X : Type*} [TopologicalSpace X]
    (hR : IsRudinSpace X) :
    IsPFWellFilteredSpace X ↔ IsPFSoberSpace X := by
  rw [isPFWellFilteredSpace_iff_forall_rudin_cut, isPFSoberSpace_iff_forall_isIrreducible_cut]
  exact ⟨fun h C hCcl hCirr ↦ h hCcl (hR hCirr hCcl),
    fun h C hCcl hCKF ↦ h hCcl hCKF.isIrreducible⟩

end RudinSpace

/-! ### Witnesses on `Topology.WithUpperSet ℕ` and its binary product -/

section Witnesses

/-- Positive witness: `Topology.WithUpperSet ℕ` (the natural numbers with the Alexandrov upper-set
topology) is pointed-filtered sober, even though it is neither sober nor well-filtered. -/
theorem isPFSoberSpace_withUpperSet_nat : IsPFSoberSpace (Topology.WithUpperSet ℕ) := by
  rw [isPFSoberSpace_iff_forall_isIrreducible_cut]
  intro C hCcl hCirr
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_lowerBounds_upperBounds (Specialization.ofEquiv ⁻¹' C))
  have hClow : IsLowerSet C := Topology.IsUpperSet.isClosed_iff_isLower.mp hCcl
  by_cases hCuniv : C = Set.univ
  · simp [hCuniv]
  · have hex_not : ∃ m : Topology.WithUpperSet ℕ, m ∉ C := by
      by_contra! hall
      exact hCuniv (eq_univ_of_forall hall)
    obtain ⟨m, hmC⟩ := hex_not
    have hlt_m :
        ∀ c ∈ C, Topology.WithUpperSet.ofUpperSet c < Topology.WithUpperSet.ofUpperSet m := by
      intro c hcC
      by_contra! hle
      exact hmC (hClow hle hcC)
    let S : Set ℕ := Topology.WithUpperSet.ofUpperSet '' C
    have hSne : S.Nonempty := hCirr.nonempty.image _
    have hSbdd : BddAbove S := ⟨Topology.WithUpperSet.ofUpperSet m, by
      rintro _ ⟨c, hcC, rfl⟩
      exact le_of_lt (hlt_m c hcC)⟩
    have hsSup_mem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
    obtain ⟨c₀, hc₀C, hc₀eq⟩ := hsSup_mem
    have hCsub_Iic : C ⊆ Iic c₀ := by
      intro c hcC
      have hle : Topology.WithUpperSet.ofUpperSet c ≤ sSup S :=
        le_csSup hSbdd ⟨c, hcC, rfl⟩
      change Topology.WithUpperSet.ofUpperSet c ≤ Topology.WithUpperSet.ofUpperSet c₀
      rw [hc₀eq]
      exact hle
    have hc₀_ub : Specialization.toEquiv c₀ ∈ upperBounds (Specialization.ofEquiv ⁻¹' C) := by
      intro d hd
      have hle : Specialization.ofEquiv d ≤ c₀ := hCsub_Iic hd
      exact Specialization.ofEquiv_specializes_ofEquiv.mp
        (Topology.IsUpperSet.specializes_iff_le.mpr hle)
    have hzc₀ : Specialization.ofEquiv z ≤ c₀ :=
      Topology.IsUpperSet.specializes_iff_le.mp
        (Specialization.ofEquiv_specializes_ofEquiv.mp (hz hc₀_ub))
    exact hClow hzc₀ hc₀C

/-- Positive witness: `Topology.WithUpperSet ℕ` is pointed-filtered well-filtered. -/
theorem isPFWellFilteredSpace_withUpperSet_nat :
    IsPFWellFilteredSpace (Topology.WithUpperSet ℕ) :=
  isPFSoberSpace_withUpperSet_nat.isPFWellFilteredSpace

/-- Negative witness: the binary product `Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ` is not
pointed-filtered well-filtered (showing that `TopologicalSpace.IsPFWellFilteredSpace` is not
preserved by finite products), witnessed by the filtered family
$K_n = \uparrow(n+2, 1) \cup \uparrow(1, 2)$ ($n \in \mathbb{N}$). -/
theorem not_isPFWellFilteredSpace_prod_withUpperSet_nat :
    ¬ IsPFWellFilteredSpace (Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ) := by
  intro hPFWF
  let p₀ : Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ :=
    (Topology.WithUpperSet.toUpperSet 1, Topology.WithUpperSet.toUpperSet 2)
  let a : ℕ → Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ := fun n ↦
    (Topology.WithUpperSet.toUpperSet (n + 2), Topology.WithUpperSet.toUpperSet 1)
  let K : ℕ → Set (Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ) := fun n ↦
    nhdsKer ({a n} : Set _) ∪ nhdsKer ({p₀} : Set _)
  let ℱ : Set (Set (Topology.WithUpperSet ℕ × Topology.WithUpperSet ℕ)) := Set.range K
  have hK_anti : Antitone K := by
    intro m n hmn
    refine union_subset_union_left _ (specializes_iff_nhdsKer_subset.mp ?_)
    have h1 : (a n).1 ⤳ (a m).1 :=
      Topology.IsUpperSet.specializes_iff_le.mpr
        (Topology.WithUpperSet.toUpperSet_le_iff.mpr (Nat.add_le_add_right hmn 2))
    exact h1.prod specializes_rfl
  have hℱ : IsFilteredFamily ℱ := by
    refine ⟨⟨K 0, 0, rfl⟩, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨K (max m n), ⟨max m n, rfl⟩, hK_anti (le_max_left m n), hK_anti (le_max_right m n)⟩
  have hKcs : ∀ S ∈ ℱ, S.Nonempty ∧ IsCompactSaturated S := by
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨p₀, Or.inr (subset_nhdsKer (mem_singleton p₀))⟩,
      (isCompactSaturated_nhdsKer_singleton (a n)).union
        (isCompactSaturated_nhdsKer_singleton p₀)⟩
  have hinter : ⋂₀ ℱ = nhdsKer ({p₀} : Set _) := by
    refine Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ by rintro _ ⟨n, rfl⟩; exact Or.inr hq)
    by_cases hqp₀ : q ∈ nhdsKer ({p₀} : Set _)
    · exact hqp₀
    · have hle_all : ∀ n : ℕ, n + 2 ≤ Topology.WithUpperSet.ofUpperSet q.1 := by
        intro n
        have hqKn : q ∈ K n := hq (K n) (mem_range_self n)
        rcases hqKn with hqa | hqp
        · rw [mem_nhdsKer_singleton] at hqa
          have hfst : q.1 ⤳ (a n).1 := hqa.map continuous_fst
          exact Topology.WithUpperSet.toUpperSet_le_iff.mp
            (Topology.IsUpperSet.specializes_iff_le.mp hfst)
        · exact False.elim (hqp₀ hqp)
      have hbad := hle_all (Topology.WithUpperSet.ofUpperSet q.1)
      omega
  have hUeq : nhdsKer ({p₀} : Set _) = Ici p₀.1 ×ˢ Ici p₀.2 := by
    ext q
    simp only [mem_nhdsKer_singleton, mem_prod, mem_Ici]
    exact ⟨fun h ↦ ⟨Topology.IsUpperSet.specializes_iff_le.mp (h.map continuous_fst),
        Topology.IsUpperSet.specializes_iff_le.mp (h.map continuous_snd)⟩,
      fun h ↦ (Topology.IsUpperSet.specializes_iff_le.mpr h.1).prod
        (Topology.IsUpperSet.specializes_iff_le.mpr h.2)⟩
  have hUopen : IsOpen (nhdsKer ({p₀} : Set _)) := by
    rw [hUeq]
    exact (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici p₀.1)).prod
      (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici p₀.2))
  obtain ⟨_, ⟨n, rfl⟩, hKnU⟩ :=
    hPFWF.forall_exists_subset_of_isFilteredFamily_sInter_eq_nhdsKer
      hℱ hKcs hinter hUopen Subset.rfl
  have hanU : a n ∈ nhdsKer ({p₀} : Set _) :=
    hKnU (Or.inl (subset_nhdsKer (mem_singleton (a n))))
  rw [hUeq, mem_prod, mem_Ici] at hanU
  have hle : (2 : ℕ) ≤ 1 := hanU.2
  omega

end Witnesses

end TopologicalSpace
