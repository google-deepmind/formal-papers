module

public import PaperLib.Topology.Bornology.Maps
public import PaperLib.Topology.Coarse.Basic

/-!
# Coarse Maps, Coarse Closeness, Metric--Bornology Characterizations, and Roe's Equivalence Theorem

This module develops the morphism theory of coarse spaces in the sense of Roe:
- **Unbundled and bundled morphisms**: bornologous (`CoarseSpace.IsBornologous`), coarsely proper
  (`CoarseSpace.IsCoarselyProper`), and coarse (`CoarseSpace.IsCoarseMap`) maps, together with
  bundled `CoarseMap X Y` morphisms (`FunLike`, `id`, `comp`, `toLocallyBoundedMap`).
- **Coarse closeness, embeddings, and equivalences**: coarse closeness / bornotopy
  (`CoarseSpace.IsCoarselyClose`, `CoarseSpace.coarselyCloseSetoid`), whiskering and invariance of
  all five morphism classes under `CoarseSpace.IsCoarselyClose`, coarse embeddings
  (`CoarseSpace.IsCoarseEmbedding`), coarse equivalences (`CoarseSpace.IsCoarseEquiv`), coarse
  equivalence of spaces (`CoarseSpace.IsCoarselyEquivalent`), and bounded-universe invariance
  (`CoarseSpace.IsCoarseEquiv.isBounded_univ_iff`,
  `CoarseSpace.IsCoarselyEquivalent.isBounded_univ_iff`).
- **Roe's characterization and metric/bornology characterizations**: unconditional
  characterization of coarse equivalences as coarse embeddings with coarsely dense range
  (`CoarseSpace.isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense`), subspace equivalence
  criterion (`CoarseSpace.isCoarseEquiv_subtypeVal_iff_isCoarselyDense`), intrinsic metric
  characterizations of `CoarseSpace.ofPseudoMetricSpace`, bornological coarse bridges, and
  `[Nontrivial]` separation witnesses on `ℤ`, `ℝ`, `Set.Icc (0 : ℝ) 1`, and `(ℝ, ⊥)`.

## Main declarations

- `CoarseSpace.IsBornologous`, `CoarseSpace.IsCoarselyProper`, `CoarseSpace.IsCoarseMap`,
  `CoarseMap`, `CoarseSpace.IsBornologous.toLocallyBoundedMap`, `CoarseMap.toLocallyBoundedMap`.
- `CoarseSpace.IsCoarselyClose`, `CoarseSpace.coarselyCloseSetoid`,
  `CoarseSpace.IsCoarseEmbedding`, `CoarseSpace.IsCoarseEquiv`,
  `CoarseSpace.IsCoarselyEquivalent`, `CoarseSpace.IsCoarseEquiv.isBounded_univ_iff`,
  `CoarseSpace.IsCoarselyEquivalent.isBounded_univ_iff`.
- `CoarseSpace.isBornologous_ofPseudoMetricSpace_iff`,
  `CoarseSpace.isCoarselyProper_ofPseudoMetricSpace_iff`,
  `CoarseSpace.isCoarselyProper_ofPseudoMetricSpace_iff_closedBall`,
  `CoarseSpace.isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint`,
  `CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff`,
  `CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff`,
  `CoarseSpace.isCoarselyDense_ofPseudoMetricSpace_iff`,
  `CoarseSpace.isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding`.
- `CoarseSpace.isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense`,
  `CoarseSpace.isCoarseEquiv_subtypeVal_iff_isCoarselyDense`.
-/

@[expose] public section

open Filter Function Set
open scoped SetRel NNReal

namespace CoarseSpace

section CoarselyCloseDefs

variable {S T Y : Type*} [CoarseSpace Y]

/-- Two maps `f, g : S → Y` from a type `S` into a coarse space `Y` are **coarsely close** (or
*bornotopic*, written $f \approx g$) if `{(f s, g s) | s : S}` is controlled in `Y`. -/
def IsCoarselyClose (f g : S → Y) : Prop := IsControlled (Set.range fun s : S ↦ (f s, g s))

theorem isCoarselyClose_def (f g : S → Y) :
    IsCoarselyClose f g ↔ IsControlled (Set.range fun s : S ↦ (f s, g s)) := .rfl

/- `isCoarselyClose_iff` stays untagged so `IsCoarselyClose f g` is the `simp`-normal head. -/
theorem isCoarselyClose_iff {f g : S → Y} :
    IsCoarselyClose f g ↔ IsControlled (Set.range fun s : S ↦ (f s, g s)) := .rfl

/-- Controlledness of the joint graph `{(f s, g s) | s : S}` of two coarsely close maps. -/
theorem IsCoarselyClose.isControlled_range {f g : S → Y} (hfg : IsCoarselyClose f g) :
    IsControlled (Set.range fun s : S ↦ (f s, g s)) := hfg

/-- Coarse closeness is reflexive on `S → Y`. -/
@[refl] theorem IsCoarselyClose.refl (f : S → Y) : IsCoarselyClose f f :=
  isControlled_id.mono <| by rintro _ ⟨s, rfl⟩; rfl

/-- Coarse closeness is symmetric on `S → Y`. -/
@[symm] theorem IsCoarselyClose.symm {f g : S → Y} (hfg : IsCoarselyClose f g) :
    IsCoarselyClose g f := hfg.inv.mono <| by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩

/-- Coarse closeness is transitive on `S → Y`. -/
@[trans] theorem IsCoarselyClose.trans {f g h : S → Y} (hfg : IsCoarselyClose f g)
    (hgh : IsCoarselyClose g h) : IsCoarselyClose f h :=
  (hfg.comp hgh).mono <| by rintro _ ⟨s, rfl⟩; exact ⟨g s, ⟨s, rfl⟩, ⟨s, rfl⟩⟩

variable (S Y) in
/-- The `Setoid` of coarse closeness (bornotopy) on functions `S → Y` into a coarse space `Y`. -/
def coarselyCloseSetoid : Setoid (S → Y) :=
  ⟨IsCoarselyClose, IsCoarselyClose.refl, IsCoarselyClose.symm, IsCoarselyClose.trans⟩

@[simp, grind =] theorem coarselyCloseSetoid_rel {f g : S → Y} :
    (coarselyCloseSetoid S Y) f g ↔ IsCoarselyClose f g := .rfl

/-- Right whiskering: coarse closeness is preserved by precomposition with any map `k : T → S`. -/
theorem IsCoarselyClose.comp_right {f g : S → Y} (hfg : IsCoarselyClose f g) (k : T → S) :
    IsCoarselyClose (f ∘ k) (g ∘ k) := hfg.mono <| by rintro _ ⟨t, rfl⟩; exact ⟨k t, rfl⟩

end CoarselyCloseDefs

section Definitions

variable {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]

/-- A map `f : X → Y` between coarse spaces is **bornologous** (or *coarsely uniform*) if
`(f × f)(E)` is controlled in `Y` for every controlled relation `E` on `X`. -/
def IsBornologous (f : X → Y) : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → IsControlled (Prod.map f f '' E)

theorem isBornologous_def (f : X → Y) :
    IsBornologous f ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsControlled (Prod.map f f '' E) := .rfl

/- `isBornologous_iff` stays untagged so `IsBornologous f` is the `simp`-normal head. -/
theorem isBornologous_iff {f : X → Y} :
    IsBornologous f ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsControlled (Prod.map f f '' E) := .rfl

/-- Direct image `(f × f)(E)` of a controlled set along a bornologous map is controlled. -/
theorem IsBornologous.image_isControlled {f : X → Y} (hf : IsBornologous f) {E : SetRel X X}
    (hE : IsControlled E) : IsControlled (Prod.map f f '' E) := hf hE

/-- Initial-structure characterization of `CoarseSpace.IsBornologous`. -/
theorem isBornologous_iff_le_comap {f : X → Y} :
    IsBornologous f ↔ ‹CoarseSpace X› ≤ comap f ‹CoarseSpace Y› := by
  rw [isBornologous_def, le_comap_iff]

/-- Final-structure characterization of `CoarseSpace.IsBornologous`. -/
theorem isBornologous_iff_map_le {f : X → Y} :
    IsBornologous f ↔ map f ‹CoarseSpace X› ≤ ‹CoarseSpace Y› := by
  rw [isBornologous_iff_le_comap, map_le_iff]

/-- A map `f : X → Y` between coarse spaces is **coarsely proper** if preimages of finitely
coarsely bounded sets in `Y` are finitely coarsely bounded in `X`. -/
def IsCoarselyProper (f : X → Y) : Prop := ∀ ⦃B : Set Y⦄, IsBounded B → IsBounded (f ⁻¹' B)

theorem isCoarselyProper_def (f : X → Y) :
    IsCoarselyProper f ↔ ∀ ⦃B : Set Y⦄, IsBounded B → IsBounded (f ⁻¹' B) := .rfl

/- `isCoarselyProper_iff` stays untagged so `IsCoarselyProper f` is the `simp`-normal head. -/
theorem isCoarselyProper_iff {f : X → Y} :
    IsCoarselyProper f ↔ ∀ ⦃B : Set Y⦄, IsBounded B → IsBounded (f ⁻¹' B) := .rfl

/-- Preimages of finitely coarsely bounded sets under a coarsely proper map are bounded. -/
theorem IsCoarselyProper.isBounded_preimage {f : X → Y} (hf : IsCoarselyProper f) {B : Set Y}
    (hB : IsBounded B) : IsBounded (f ⁻¹' B) := hf hB

/-- `IsCoarselyProper f` coincides with `Bornology.IsCoboundedMap f` for `toBornology`. -/
theorem isCoarselyProper_iff_isCoboundedMap {f : X → Y} :
    IsCoarselyProper f ↔ @Bornology.IsCoboundedMap X Y (toBornology X) (toBornology Y) f := by
  rw [isCoarselyProper_def,
    @Bornology.isCoboundedMap_iff_isBounded_preimage X Y (toBornology X) (toBornology Y)]
  simp_rw [isBounded_toBornology_iff]

/-- Filter characterization of `CoarseSpace.IsCoarselyProper` via `CoarseSpace.cobounded`. -/
theorem isCoarselyProper_iff_tendsto_cobounded {f : X → Y} :
    IsCoarselyProper f ↔ Tendsto f (cobounded X) (cobounded Y) := by
  rw [isCoarselyProper_iff_isCoboundedMap,
    @Bornology.isCoboundedMap_iff_tendsto X Y (toBornology X) (toBornology Y),
    ← cobounded_def, ← cobounded_def]

/-- Every coarsely proper map tends to `cobounded Y` along `cobounded X`. -/
theorem IsCoarselyProper.tendsto_cobounded {f : X → Y} (hf : IsCoarselyProper f) :
    Tendsto f (cobounded X) (cobounded Y) := isCoarselyProper_iff_tendsto_cobounded.mp hf

/-- A **coarse map** `f : X → Y` is a map that is both bornologous and coarsely proper. -/
def IsCoarseMap (f : X → Y) : Prop := IsBornologous f ∧ IsCoarselyProper f

theorem isCoarseMap_def (f : X → Y) : IsCoarseMap f ↔ IsBornologous f ∧ IsCoarselyProper f := .rfl

@[simp, grind =] theorem isCoarseMap_iff {f : X → Y} :
    IsCoarseMap f ↔ IsBornologous f ∧ IsCoarselyProper f := .rfl

/-- Every coarse map is bornologous. -/
theorem IsCoarseMap.isBornologous {f : X → Y} (hf : IsCoarseMap f) : IsBornologous f := hf.1

/-- Every coarse map is coarsely proper. -/
theorem IsCoarseMap.isCoarselyProper {f : X → Y} (hf : IsCoarseMap f) : IsCoarselyProper f := hf.2

/-- A map `f : X → Y` between coarse spaces is a **coarse embedding** if `f` is bornologous and
reflects controlled relations (`(f × f)⁻¹(F)` is controlled in `X` for every controlled `F` on
`Y`). -/
def IsCoarseEmbedding (f : X → Y) : Prop :=
  IsBornologous f ∧ ∀ ⦃F : SetRel Y Y⦄, IsControlled F → IsControlled (Prod.map f f ⁻¹' F)

theorem isCoarseEmbedding_def (f : X → Y) :
    IsCoarseEmbedding f ↔
      IsBornologous f ∧ ∀ ⦃F : SetRel Y Y⦄, IsControlled F → IsControlled (Prod.map f f ⁻¹' F) :=
  .rfl

theorem isCoarseEmbedding_iff {f : X → Y} :
    IsCoarseEmbedding f ↔
      IsBornologous f ∧ ∀ ⦃F : SetRel Y Y⦄, IsControlled F → IsControlled (Prod.map f f ⁻¹' F) :=
  .rfl

/-- Every coarse embedding is bornologous. -/
theorem IsCoarseEmbedding.isBornologous {f : X → Y} (hf : IsCoarseEmbedding f) :
    IsBornologous f := hf.1

/-- Preimages `(f × f)⁻¹(F)` of controlled sets along a coarse embedding are controlled. -/
theorem IsCoarseEmbedding.preimage_isControlled {f : X → Y} (hf : IsCoarseEmbedding f)
    {F : SetRel Y Y} (hF : IsControlled F) : IsControlled (Prod.map f f ⁻¹' F) := hf.2 hF

/-- A coarse embedding preserves and reflects controlledness of direct images `(f × f)(E)`. -/
theorem IsCoarseEmbedding.isControlled_image_iff {f : X → Y} (hf : IsCoarseEmbedding f)
    {E : SetRel X X} : IsControlled (Prod.map f f '' E) ↔ IsControlled E :=
  ⟨fun h ↦ (hf.preimage_isControlled h).mono (subset_preimage_image _ _),
    fun h ↦ hf.isBornologous h⟩

/-- Pullback characterization: `IsCoarseEmbedding f ↔ ‹CoarseSpace X› = comap f ‹CoarseSpace Y›`. -/
theorem isCoarseEmbedding_iff_eq_comap {f : X → Y} :
    IsCoarseEmbedding f ↔ ‹CoarseSpace X› = comap f ‹CoarseSpace Y› := by
  refine ⟨fun hf ↦ ext fun E ↦ ?_, fun heq ↦ ⟨isBornologous_iff_le_comap.mpr heq.le, fun F hF ↦ ?_⟩⟩
  · rw [isControlled_comap_iff, hf.isControlled_image_iff]
  · exact heq ▸ isControlled_comap_preimage hF

/-- A map `f : X → Y` between coarse spaces is a **coarse equivalence** if `f` is bornologous and
admits a bornologous coarse inverse `g : Y → X` with `g ∘ f ≈ id` and `f ∘ g ≈ id`. -/
def IsCoarseEquiv (f : X → Y) : Prop :=
  IsBornologous f ∧
    ∃ g : Y → X, IsBornologous g ∧ IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id

theorem isCoarseEquiv_def (f : X → Y) :
    IsCoarseEquiv f ↔
      IsBornologous f ∧
        ∃ g : Y → X, IsBornologous g ∧ IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id :=
  .rfl

theorem isCoarseEquiv_iff {f : X → Y} :
    IsCoarseEquiv f ↔
      IsBornologous f ∧
        ∃ g : Y → X, IsBornologous g ∧ IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id :=
  .rfl

/-- Every coarse equivalence is bornologous. -/
theorem IsCoarseEquiv.isBornologous {f : X → Y} (hf : IsCoarseEquiv f) : IsBornologous f := hf.1

/-- Every coarse inverse of a coarse equivalence is itself a coarse equivalence. -/
theorem IsCoarseEquiv.exists_isCoarseEquiv {f : X → Y} (hf : IsCoarseEquiv f) :
    ∃ g : Y → X, IsCoarseEquiv g ∧ IsCoarselyClose (g ∘ f) id ∧ IsCoarselyClose (f ∘ g) id :=
  let ⟨hfb, g, hgb, hgf, hfg⟩ := hf; ⟨g, ⟨hgb, f, hfb, hfg, hgf⟩, hgf, hfg⟩

variable (X Y) in
/-- Two coarse spaces `X` and `Y` are **coarsely equivalent** if there exists a coarse equivalence
`f : X → Y`. -/
def IsCoarselyEquivalent : Prop := ∃ f : X → Y, IsCoarseEquiv f

theorem isCoarselyEquivalent_iff : IsCoarselyEquivalent X Y ↔ ∃ f : X → Y, IsCoarseEquiv f := .rfl

/-- Any coarse equivalence `f : X → Y` witnesses `CoarseSpace.IsCoarselyEquivalent X Y`. -/
theorem IsCoarseEquiv.isCoarselyEquivalent {f : X → Y} (hf : IsCoarseEquiv f) :
    IsCoarselyEquivalent X Y := ⟨f, hf⟩

end Definitions

section WhiskeringLeft

variable {S Y Z : Type*} [CoarseSpace Y] [CoarseSpace Z]

/-- Left whiskering: coarse closeness is preserved by postcomposition with any bornologous map. -/
theorem IsCoarselyClose.comp_left {f g : S → Y} {h : Y → Z} (hfg : IsCoarselyClose f g)
    (hh : IsBornologous h) : IsCoarselyClose (h ∘ f) (h ∘ g) :=
  (hh hfg).mono <| by rintro _ ⟨s, rfl⟩; exact ⟨(f s, g s), ⟨s, rfl⟩, rfl⟩

end WhiskeringLeft

section ClosenessAndFunctoriality

variable {X Y Z : Type*} [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]

/-- Every bornologous map sends coarsely small sets to coarsely small sets. -/
theorem IsBornologous.isSmall_image {f : X → Y} (hf : IsBornologous f) {B : Set X}
    (hB : IsSmall B) : IsSmall (f '' B) := by
  rw [isSmall_def] at hB ⊢
  refine (hf hB).mono ?_
  rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩; exact ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩

/-- Every bornologous map sends finitely coarsely bounded sets to finitely coarsely bounded sets. -/
theorem IsBornologous.isBounded_image {f : X → Y} (hf : IsBornologous f) {B : Set X}
    (hB : IsBounded B) : IsBounded (f '' B) := by
  rcases (isBounded_def B).mp hB with ⟨F₀, hF₀, E, hE, hsub⟩
  refine (isBounded_def (f '' B)).mpr ⟨f '' F₀, hF₀.image f, Prod.map f f '' E, hf hE, ?_⟩
  rintro _ ⟨x, hxB, rfl⟩; rcases hsub hxB with ⟨u, huF₀, hux⟩
  exact ⟨f u, mem_image_of_mem f huF₀, (u, x), hux, rfl⟩

/-- Every bornologous map pulls `cobounded Y` back inside `cobounded X`. -/
theorem IsBornologous.comap_cobounded_le {f : X → Y} (hf : IsBornologous f) :
    (cobounded Y).comap f ≤ cobounded X := by
  rw [cobounded_def, cobounded_def,
    @Bornology.comap_cobounded_le_iff X Y (toBornology X) (toBornology Y)]
  exact fun _ hB ↦
    isBounded_toBornology_iff.mpr (hf.isBounded_image (isBounded_toBornology_iff.mp hB))

/-- Bundle a bornologous map `f : X → Y` as a `LocallyBoundedMap` for `toBornology`. -/
def IsBornologous.toLocallyBoundedMap {f : X → Y} (hf : IsBornologous f) :
    @LocallyBoundedMap X Y (toBornology X) (toBornology Y) :=
  @LocallyBoundedMap.mk X Y (toBornology X) (toBornology Y) f hf.comap_cobounded_le

theorem IsBornologous.toLocallyBoundedMap_def {f : X → Y} (hf : IsBornologous f) :
    hf.toLocallyBoundedMap =
      @LocallyBoundedMap.mk X Y (toBornology X) (toBornology Y) f hf.comap_cobounded_le := rfl

@[simp, grind =] theorem IsBornologous.coe_toLocallyBoundedMap {f : X → Y} (hf : IsBornologous f) :
    ⇑hf.toLocallyBoundedMap = f := rfl

theorem IsBornologous.toLocallyBoundedMap_apply {f : X → Y} (hf : IsBornologous f) (x : X) :
    hf.toLocallyBoundedMap x = f x := rfl

/-- Left-cancellation for `CoarseSpace.IsCoarselyProper` along a bornologous map `g : Y → Z`. -/
theorem IsCoarselyProper.of_comp {f : X → Y} {g : Y → Z} (hg : IsBornologous g)
    (hgf : IsCoarselyProper (g ∘ f)) : IsCoarselyProper f :=
  fun _ hB ↦ (hgf (hg.isBounded_image hB)).mono (preimage_mono (subset_preimage_image g _))

/-- Every coarse embedding is coarsely proper. -/
theorem IsCoarseEmbedding.isCoarselyProper {f : X → Y} (hf : IsCoarseEmbedding f) :
    IsCoarselyProper f := by
  classical
  intro B hB
  rcases (isBounded_def B).mp hB with ⟨F₀, hF₀, V, hV, hsub⟩
  let F₁ : Set Y := {u ∈ F₀ | (f ⁻¹' V.image {u}).Nonempty}
  have hF₁ : F₁.Finite := hF₀.subset (sep_subset _ _)
  let pick : F₁ → X := fun u ↦ Classical.choose u.property.2
  have hpick : ∀ u : F₁, (u.val, f (pick u)) ∈ V := fun u ↦ by
    rcases Classical.choose_spec u.property.2 with ⟨w, hw, hwf⟩; rwa [mem_singleton_iff.mp hw] at
        hwf
  refine (isBounded_def (f ⁻¹' B)).mpr ⟨Set.range pick, @Set.finite_range X F₁ pick hF₁.to_subtype,
    Prod.map f f ⁻¹' (V.inv ○ V), hf.preimage_isControlled (hV.inv.comp hV), fun x hx ↦ ?_⟩
  rcases hsub hx with ⟨u, huF₀, hufx⟩
  let u' : F₁ := ⟨u, huF₀, ⟨x, u, mem_singleton u, hufx⟩⟩
  exact ⟨pick u', mem_range_self u', u, hpick u', hufx⟩

/-- Every coarse embedding is a coarse map (both bornologous and coarsely proper). -/
theorem IsCoarseEmbedding.isCoarseMap {f : X → Y} (hf : IsCoarseEmbedding f) : IsCoarseMap f :=
  ⟨hf.isBornologous, hf.isCoarselyProper⟩

/-- Left-cancellation for `CoarseSpace.IsCoarseEmbedding` along bornologous maps. -/
theorem IsCoarseEmbedding.of_comp {f : X → Y} {g : Y → Z} (hf : IsBornologous f)
    (hg : IsBornologous g) (hgf : IsCoarseEmbedding (g ∘ f)) : IsCoarseEmbedding f :=
  ⟨hf, fun _ hF ↦ (hgf.preimage_isControlled (hg hF)).mono fun _ hxx' ↦ ⟨_, hxx', rfl⟩⟩

/-- Transfer of `CoarseSpace.IsBornologous` across `CoarseSpace.IsCoarselyClose`. -/
theorem IsBornologous.of_isCoarselyClose {f g : X → Y} (hf : IsBornologous f)
    (hfg : IsCoarselyClose f g) : IsBornologous g := fun _ hE ↦
  ((hfg.inv.comp (hf hE)).comp hfg).mono <| by
    rintro _ ⟨⟨x, x'⟩, hxx', rfl⟩
    exact ⟨f x', ⟨f x, ⟨x, rfl⟩, ⟨(x, x'), hxx', rfl⟩⟩, ⟨x', rfl⟩⟩

/-- Coarse closeness preserves `CoarseSpace.IsBornologous`. -/
theorem IsCoarselyClose.isBornologous_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsBornologous f ↔ IsBornologous g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- Transfer of `CoarseSpace.IsCoarselyProper` across `CoarseSpace.IsCoarselyClose`. -/
theorem IsCoarselyProper.of_isCoarselyClose {f g : X → Y} (hf : IsCoarselyProper f)
    (hfg : IsCoarselyClose f g) : IsCoarselyProper g :=
  fun _ hB ↦ (hf (hB.image_isControlled hfg.inv)).mono fun x hx ↦ ⟨g x, hx, x, rfl⟩

/-- Coarse closeness preserves `CoarseSpace.IsCoarselyProper`. -/
theorem IsCoarselyClose.isCoarselyProper_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsCoarselyProper f ↔ IsCoarselyProper g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- Transfer of `CoarseSpace.IsCoarseMap` across `CoarseSpace.IsCoarselyClose`. -/
theorem IsCoarseMap.of_isCoarselyClose {f g : X → Y} (hf : IsCoarseMap f)
    (hfg : IsCoarselyClose f g) : IsCoarseMap g :=
  ⟨hf.isBornologous.of_isCoarselyClose hfg, hf.isCoarselyProper.of_isCoarselyClose hfg⟩

/-- Coarse closeness preserves `CoarseSpace.IsCoarseMap`. -/
theorem IsCoarselyClose.isCoarseMap_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsCoarseMap f ↔ IsCoarseMap g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- Transfer of `CoarseSpace.IsCoarseEmbedding` across `CoarseSpace.IsCoarselyClose`. -/
theorem IsCoarseEmbedding.of_isCoarselyClose {f g : X → Y} (hf : IsCoarseEmbedding f)
    (hfg : IsCoarselyClose f g) : IsCoarseEmbedding g :=
  ⟨hf.isBornologous.of_isCoarselyClose hfg, fun _ hF ↦
    (hf.preimage_isControlled ((hfg.comp hF).comp hfg.inv)).mono <| by
      rintro ⟨x, x'⟩ hxx'; exact ⟨g x', ⟨g x, ⟨x, rfl⟩, hxx'⟩, ⟨x', rfl⟩⟩⟩

/-- Coarse closeness preserves `CoarseSpace.IsCoarseEmbedding`. -/
theorem IsCoarselyClose.isCoarseEmbedding_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsCoarseEmbedding f ↔ IsCoarseEmbedding g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- Transfer of `CoarseSpace.IsCoarseEquiv` across `CoarseSpace.IsCoarselyClose`. -/
theorem IsCoarseEquiv.of_isCoarselyClose {f g : X → Y} (hf : IsCoarseEquiv f)
    (hfg : IsCoarselyClose f g) : IsCoarseEquiv g :=
  let ⟨hfb, k, hkb, hkf, hfk⟩ := hf
  ⟨hfb.of_isCoarselyClose hfg, k, hkb, (hfg.symm.comp_left hkb).trans hkf,
    (hfg.symm.comp_right k).trans hfk⟩

/-- Coarse closeness preserves `CoarseSpace.IsCoarseEquiv`. -/
theorem IsCoarselyClose.isCoarseEquiv_iff {f g : X → Y} (hfg : IsCoarselyClose f g) :
    IsCoarseEquiv f ↔ IsCoarseEquiv g :=
  ⟨fun hf ↦ hf.of_isCoarselyClose hfg, fun hg ↦ hg.of_isCoarselyClose hfg.symm⟩

/-- The identity map on any coarse space is bornologous. -/
protected theorem IsBornologous.id : IsBornologous (id : X → X) :=
  isBornologous_iff_le_comap.mpr (by rw [comap_id])

/-- Composition of bornologous maps is bornologous. -/
protected theorem IsBornologous.comp {g : Y → Z} {f : X → Y} (hg : IsBornologous g)
    (hf : IsBornologous f) : IsBornologous (g ∘ f) :=
  isBornologous_iff_le_comap.mpr <| by
    rw [← comap_comp]
    exact (isBornologous_iff_le_comap.mp hf).trans (comap_mono (isBornologous_iff_le_comap.mp hg))

/-- The identity map on any coarse space is coarsely proper. -/
protected theorem IsCoarselyProper.id : IsCoarselyProper (id : X → X) := fun _ hB ↦ hB

/-- Composition of coarsely proper maps is coarsely proper. -/
protected theorem IsCoarselyProper.comp {g : Y → Z} {f : X → Y} (hg : IsCoarselyProper g)
    (hf : IsCoarselyProper f) : IsCoarselyProper (g ∘ f) := fun _ hB ↦ hf (hg hB)

/-- The identity map on any coarse space is a coarse map. -/
protected theorem IsCoarseMap.id : IsCoarseMap (id : X → X) := ⟨.id, .id⟩

/-- Composition of coarse maps is a coarse map. -/
protected theorem IsCoarseMap.comp {g : Y → Z} {f : X → Y} (hg : IsCoarseMap g)
    (hf : IsCoarseMap f) : IsCoarseMap (g ∘ f) :=
  ⟨hg.isBornologous.comp hf.isBornologous, hg.isCoarselyProper.comp hf.isCoarselyProper⟩

/-- The identity map on any coarse space is a coarse embedding. -/
protected theorem IsCoarseEmbedding.id : IsCoarseEmbedding (id : X → X) :=
  isCoarseEmbedding_iff_eq_comap.mpr (comap_id _).symm

/-- Composition of coarse embeddings is a coarse embedding. -/
protected theorem IsCoarseEmbedding.comp {g : Y → Z} {f : X → Y} (hg : IsCoarseEmbedding g)
    (hf : IsCoarseEmbedding f) : IsCoarseEmbedding (g ∘ f) :=
  isCoarseEmbedding_iff_eq_comap.mpr <| by
    rw [← comap_comp, ← isCoarseEmbedding_iff_eq_comap.mp hg,
      ← isCoarseEmbedding_iff_eq_comap.mp hf]

/-- The identity map on any coarse space is a coarse equivalence. -/
protected theorem IsCoarseEquiv.id : IsCoarseEquiv (id : X → X) :=
  ⟨.id, id, .id, .refl id, .refl id⟩

/-- Composition of coarse equivalences is a coarse equivalence. -/
protected theorem IsCoarseEquiv.comp {g : Y → Z} {f : X → Y} (hg : IsCoarseEquiv g)
    (hf : IsCoarseEquiv f) : IsCoarseEquiv (g ∘ f) :=
  let ⟨hfb, f', hf'b, hff', hf'f⟩ := hf; let ⟨hgb, g', hg'b, hgg', hg'g⟩ := hg
  ⟨hgb.comp hfb, f' ∘ g', hf'b.comp hg'b,
    ((hgg'.comp_right f).comp_left hf'b).trans hff',
    ((hf'f.comp_right g').comp_left hgb).trans hg'g⟩

variable (X) in
/-- Coarse equivalence of coarse spaces is reflexive. -/
@[refl] theorem IsCoarselyEquivalent.refl : IsCoarselyEquivalent X X := ⟨id, .id⟩

/-- Coarse equivalence of coarse spaces is symmetric. -/
@[symm] theorem IsCoarselyEquivalent.symm (h : IsCoarselyEquivalent X Y) :
    IsCoarselyEquivalent Y X :=
  let ⟨_, hf⟩ := h; let ⟨g, hg, _, _⟩ := hf.exists_isCoarseEquiv; ⟨g, hg⟩

/-- Coarse equivalence of coarse spaces is transitive. -/
@[trans] theorem IsCoarselyEquivalent.trans (hXY : IsCoarselyEquivalent X Y)
    (hYZ : IsCoarselyEquivalent Y Z) : IsCoarselyEquivalent X Z :=
  let ⟨f, hf⟩ := hXY; let ⟨g, hg⟩ := hYZ; ⟨g ∘ f, hg.comp hf⟩

end ClosenessAndFunctoriality

section CanonicalMorphisms

/-- Every constant map between coarse spaces is bornologous. -/
theorem isBornologous_const {X Y : Type*} [CoarseSpace X] [CoarseSpace Y] (y₀ : Y) :
    IsBornologous (fun _ : X ↦ y₀) :=
  fun _ _ ↦ isControlled_id.mono (by rintro _ ⟨_, _, rfl⟩; rfl)

/-- Every map out of the discrete coarse structure `⊥` is bornologous. -/
theorem isBornologous_bot_dom {X Y : Type*} [CoarseSpace Y] (f : X → Y) :
    @IsBornologous X Y ⊥ ‹CoarseSpace Y› f :=
  (@isBornologous_iff_map_le X Y ⊥ ‹CoarseSpace Y› f).mpr (by rw [map_bot]; exact bot_le)

/-- Canonical subspace inclusion `Subtype.val : Subtype p → X` is a coarse embedding. -/
theorem isCoarseEmbedding_subtypeVal {X : Type*} [CoarseSpace X] {p : X → Prop} :
    IsCoarseEmbedding (Subtype.val : Subtype p → X) := isCoarseEmbedding_iff_eq_comap.mpr rfl

/-- Canonical subspace inclusion `Subtype.val : Subtype p → X` is bornologous. -/
theorem isBornologous_subtypeVal {X : Type*} [CoarseSpace X] {p : X → Prop} :
    IsBornologous (Subtype.val : Subtype p → X) := isCoarseEmbedding_subtypeVal.isBornologous

/-- Canonical subspace inclusion `Subtype.val : Subtype p → X` is a coarse map. -/
theorem isCoarseMap_subtypeVal {X : Type*} [CoarseSpace X] {p : X → Prop} :
    IsCoarseMap (Subtype.val : Subtype p → X) := isCoarseEmbedding_subtypeVal.isCoarseMap

/-- First projection `Prod.fst : X × Y → X` is bornologous. -/
theorem isBornologous_fst {X Y : Type*} [CoarseSpace X] [CoarseSpace Y] :
    IsBornologous (Prod.fst : X × Y → X) := fun _ hE ↦ (isControlled_prod_iff.mp hE).1

/-- Second projection `Prod.snd : X × Y → Y` is bornologous. -/
theorem isBornologous_snd {X Y : Type*} [CoarseSpace X] [CoarseSpace Y] :
    IsBornologous (Prod.snd : X × Y → Y) := fun _ hE ↦ (isControlled_prod_iff.mp hE).2

/-- Pairing `w ↦ (f w, g w)` of two bornologous maps is bornologous. -/
theorem IsBornologous.prodMk {W X Y : Type*} [CoarseSpace W] [CoarseSpace X] [CoarseSpace Y]
    {f : W → X} {g : W → Y} (hf : IsBornologous f) (hg : IsBornologous g) :
    IsBornologous (fun w ↦ (f w, g w)) := fun _ hE ↦
  isControlled_prod_iff.mpr ⟨(hf hE).mono (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩),
    (hg hE).mono (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩)⟩

/-- Product map `Prod.map f g` of two bornologous maps is bornologous. -/
theorem IsBornologous.prodMap {X₁ X₂ Y₁ Y₂ : Type*} [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsBornologous f)
    (hg : IsBornologous g) : IsBornologous (Prod.map f g) :=
  (hf.comp isBornologous_fst).prodMk (hg.comp isBornologous_snd)

/-- Product map `Prod.map f g` of two coarse embeddings is a coarse embedding. -/
theorem IsCoarseEmbedding.prodMap {X₁ X₂ Y₁ Y₂ : Type*} [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsCoarseEmbedding f)
    (hg : IsCoarseEmbedding g) : IsCoarseEmbedding (Prod.map f g) := by
  refine ⟨hf.isBornologous.prodMap hg.isBornologous, fun F hF ↦ ?_⟩
  rcases isControlled_prod_iff.mp hF with ⟨hF₁, hF₂⟩
  refine isControlled_prod_iff.mpr
    ⟨(hf.preimage_isControlled hF₁).mono ?_, (hg.preimage_isControlled hF₂).mono ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact ⟨Prod.map (Prod.map f g) (Prod.map f g) q, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩; exact ⟨Prod.map (Prod.map f g) (Prod.map f g) q, hq, rfl⟩

/-- Product map `Prod.map f g` of two coarse equivalences is a coarse equivalence. -/
theorem IsCoarseEquiv.prodMap {X₁ X₂ Y₁ Y₂ : Type*} [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] {f : X₁ → Y₁} {g : X₂ → Y₂} (hf : IsCoarseEquiv f)
    (hg : IsCoarseEquiv g) : IsCoarseEquiv (Prod.map f g) := by
  rcases hf with ⟨hfb, f', hf'b, hff', hf'f⟩; rcases hg with ⟨hgb, g', hg'b, hgg', hg'g⟩
  refine ⟨hfb.prodMap hgb, Prod.map f' g', hf'b.prodMap hg'b,
    isControlled_prod_iff.mpr ⟨hff'.mono ?_, hgg'.mono ?_⟩,
    isControlled_prod_iff.mpr ⟨hf'f.mono ?_, hg'g.mono ?_⟩⟩
  · rintro _ ⟨_, ⟨⟨x₁, _⟩, rfl⟩, rfl⟩; exact ⟨x₁, rfl⟩
  · rintro _ ⟨_, ⟨⟨_, x₂⟩, rfl⟩, rfl⟩; exact ⟨x₂, rfl⟩
  · rintro _ ⟨_, ⟨⟨y₁, _⟩, rfl⟩, rfl⟩; exact ⟨y₁, rfl⟩
  · rintro _ ⟨_, ⟨⟨_, y₂⟩, rfl⟩, rfl⟩; exact ⟨y₂, rfl⟩

/-- Product of two coarsely equivalent pairs of coarse spaces is coarsely equivalent. -/
theorem IsCoarselyEquivalent.prod {X₁ X₂ Y₁ Y₂ : Type*} [CoarseSpace X₁] [CoarseSpace X₂]
    [CoarseSpace Y₁] [CoarseSpace Y₂] (h₁ : IsCoarselyEquivalent X₁ Y₁)
    (h₂ : IsCoarselyEquivalent X₂ Y₂) : IsCoarselyEquivalent (X₁ × X₂) (Y₁ × Y₂) :=
  let ⟨f, hf⟩ := h₁; let ⟨g, hg⟩ := h₂; ⟨Prod.map f g, hf.prodMap hg⟩

/-- Evaluation `Function.eval i` on an indexed product of coarse spaces is bornologous. -/
theorem isBornologous_eval {ι : Type*} {X : ι → Type*} [∀ i, CoarseSpace (X i)] (i : ι) :
    IsBornologous (Function.eval i : (∀ j, X j) → X i) := fun _ hE ↦ isControlled_pi_iff.mp hE i

/-- Coordinatewise map `w ↦ fun i ↦ f i w` into an indexed product is bornologous when each
coordinate `f i` is bornologous. -/
theorem isBornologous_pi {W ι : Type*} {X : ι → Type*} [CoarseSpace W] [∀ i, CoarseSpace (X i)]
    {f : ∀ i, W → X i} (hf : ∀ i, IsBornologous (f i)) : IsBornologous (fun w i ↦ f i w) :=
  fun _ hE ↦ isControlled_pi_iff.mpr fun i ↦
    (hf i hE).mono (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩)

end CanonicalMorphisms

end CoarseSpace

/-- Bundled coarse map between coarse spaces `X` and `Y`: a function `toFun : X → Y` that is both
bornologous (`CoarseSpace.IsBornologous`) and coarsely proper (`CoarseSpace.IsCoarselyProper`). -/
structure CoarseMap (X Y : Type*) [CoarseSpace X] [CoarseSpace Y] where
  /-- The underlying function of a bundled coarse map. -/
  toFun : X → Y
  /-- The underlying function pushes controlled sets forward to controlled sets. -/
  isBornologous' : CoarseSpace.IsBornologous toFun
  /-- The underlying function pulls finitely coarsely bounded sets back to finitely coarsely
  bounded sets. -/
  isCoarselyProper' : CoarseSpace.IsCoarselyProper toFun

namespace CoarseMap

variable {W X Y Z : Type*} [CoarseSpace W] [CoarseSpace X] [CoarseSpace Y] [CoarseSpace Z]

/-- `FunLike` instance coercing a bundled `CoarseMap X Y` to `X → Y`. -/
@[macro_inline]
instance instFunLike : FunLike (CoarseMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : CoarseMap X Y) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem coe_mk (f : X → Y) (hb : CoarseSpace.IsBornologous f)
    (hp : CoarseSpace.IsCoarselyProper f) : ⇑(mk f hb hp) = f := rfl

theorem mk_apply (f : X → Y) (hb : CoarseSpace.IsBornologous f)
    (hp : CoarseSpace.IsCoarselyProper f) (x : X) : (mk f hb hp) x = f x := rfl

/-- Two bundled coarse maps are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : CoarseMap X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Construct a bundled `CoarseMap` from `CoarseSpace.IsCoarseMap`. -/
def ofIsCoarseMap (f : X → Y) (hf : CoarseSpace.IsCoarseMap f) : CoarseMap X Y := ⟨f, hf.1, hf.2⟩

theorem ofIsCoarseMap_def (f : X → Y) (hf : CoarseSpace.IsCoarseMap f) :
    ofIsCoarseMap f hf = ⟨f, hf.1, hf.2⟩ := rfl

@[simp, grind =] theorem coe_ofIsCoarseMap (f : X → Y) (hf : CoarseSpace.IsCoarseMap f) :
    ⇑(ofIsCoarseMap f hf) = f := rfl

theorem ofIsCoarseMap_apply (f : X → Y) (hf : CoarseSpace.IsCoarseMap f) (x : X) :
    ofIsCoarseMap f hf x = f x := rfl

/-- Every bundled `CoarseMap` is bornologous. -/
theorem isBornologous (f : CoarseMap X Y) : CoarseSpace.IsBornologous f := f.isBornologous'

/-- Every bundled `CoarseMap` is coarsely proper. -/
theorem isCoarselyProper (f : CoarseMap X Y) : CoarseSpace.IsCoarselyProper f := f.isCoarselyProper'

/-- Every bundled `CoarseMap` satisfies `CoarseSpace.IsCoarseMap`. -/
theorem isCoarseMap (f : CoarseMap X Y) : CoarseSpace.IsCoarseMap f :=
  ⟨f.isBornologous', f.isCoarselyProper'⟩

/-- Every bundled `CoarseMap` tends to `cobounded Y` along `cobounded X`. -/
theorem tendsto_cobounded (f : CoarseMap X Y) :
    Tendsto f (CoarseSpace.cobounded X) (CoarseSpace.cobounded Y) :=
  f.isCoarselyProper.tendsto_cobounded

variable (X) in
/-- Identity `CoarseMap` on `X`. -/
protected def id : CoarseMap X X := ⟨_root_.id, .id, .id⟩

theorem id_def : CoarseMap.id X = ⟨_root_.id, .id, .id⟩ := rfl

/-- `CoarseMap X X` is inhabited by `CoarseMap.id X`. -/
instance instInhabited : Inhabited (CoarseMap X X) := ⟨CoarseMap.id X⟩

@[simp, norm_cast] theorem coe_id : ⇑(CoarseMap.id X) = _root_.id := rfl

@[simp, grind =] theorem id_apply (x : X) : CoarseMap.id X x = x := rfl

/-- Composition of bundled `CoarseMap`s. -/
def comp (g : CoarseMap Y Z) (f : CoarseMap X Y) : CoarseMap X Z :=
  ⟨g ∘ f, g.isBornologous.comp f.isBornologous, g.isCoarselyProper.comp f.isCoarselyProper⟩

theorem comp_def (g : CoarseMap Y Z) (f : CoarseMap X Y) :
    g.comp f =
      ⟨g ∘ f, g.isBornologous.comp f.isBornologous, g.isCoarselyProper.comp f.isCoarselyProper⟩ :=
  rfl

@[simp, grind =] theorem coe_comp (g : CoarseMap Y Z) (f : CoarseMap X Y) : ⇑(g.comp f) = g ∘ f :=
  rfl

@[simp, grind =] theorem comp_apply (g : CoarseMap Y Z) (f : CoarseMap X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_assoc (h : CoarseMap Y Z) (g : CoarseMap X Y) (f : CoarseMap W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : CoarseMap X Y) : f.comp (CoarseMap.id X) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : CoarseMap X Y) : (CoarseMap.id Y).comp f = f := ext fun _ ↦ rfl

/-- Underlying `LocallyBoundedMap` of a bundled `CoarseMap` for `CoarseSpace.toBornology`. -/
def toLocallyBoundedMap (f : CoarseMap X Y) :
    @LocallyBoundedMap X Y (CoarseSpace.toBornology X) (CoarseSpace.toBornology Y) :=
  f.isBornologous.toLocallyBoundedMap

theorem toLocallyBoundedMap_def (f : CoarseMap X Y) :
    f.toLocallyBoundedMap = f.isBornologous.toLocallyBoundedMap := rfl

@[simp, grind =] theorem coe_toLocallyBoundedMap (f : CoarseMap X Y) :
    ⇑f.toLocallyBoundedMap = ⇑f := rfl

theorem toLocallyBoundedMap_apply (f : CoarseMap X Y) (x : X) : f.toLocallyBoundedMap x = f x := rfl

end CoarseMap

namespace CoarseSpace

section RoeCharacterization

variable {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]

/-- Every coarse equivalence is a coarse embedding. -/
theorem IsCoarseEquiv.isCoarseEmbedding {f : X → Y} (hf : IsCoarseEquiv f) :
    IsCoarseEmbedding f := by
  rcases hf with ⟨hfb, g, hgb, hgf, _⟩
  refine ⟨hfb, fun F hF ↦ ((hgf.inv.comp (hgb hF)).comp hgf).mono ?_⟩
  rintro ⟨x, x'⟩ hxx'
  exact ⟨g (f x'), ⟨g (f x), ⟨x, rfl⟩, ⟨(f x, f x'), hxx', rfl⟩⟩, ⟨x', rfl⟩⟩

/-- Every coarse equivalence has coarsely dense range in `Y`. -/
theorem IsCoarseEquiv.isCoarselyDense_range {f : X → Y} (hf : IsCoarseEquiv f) :
    IsCoarselyDense (Set.range f) := by
  rcases hf with ⟨_, g, _, _, hfg⟩
  exact ⟨Set.range fun y ↦ (f (g y), y), hfg,
    eq_univ_of_forall fun y ↦ ⟨f (g y), mem_range_self (g y), y, rfl⟩⟩

/-- Every coarse equivalence is coarsely proper. -/
theorem IsCoarseEquiv.isCoarselyProper {f : X → Y} (hf : IsCoarseEquiv f) : IsCoarselyProper f :=
  hf.isCoarseEmbedding.isCoarselyProper

/-- Every coarse equivalence is a coarse map. -/
theorem IsCoarseEquiv.isCoarseMap {f : X → Y} (hf : IsCoarseEquiv f) : IsCoarseMap f :=
  hf.isCoarseEmbedding.isCoarseMap

/-- Coarse equivalences preserve finiteness/boundedness of the ambient universe `Set.univ`. -/
theorem IsCoarseEquiv.isBounded_univ_iff {f : X → Y} (hf : IsCoarseEquiv f) :
    IsBounded (Set.univ : Set X) ↔ IsBounded (Set.univ : Set Y) := by
  rcases hf.exists_isCoarseEquiv with ⟨g, hg, _, _⟩
  exact ⟨fun hX ↦ hg.isCoarselyProper hX, fun hY ↦ hf.isCoarselyProper hY⟩

/-- Coarsely equivalent spaces have simultaneously bounded or unbounded universes `Set.univ`. -/
theorem IsCoarselyEquivalent.isBounded_univ_iff (h : IsCoarselyEquivalent X Y) :
    IsBounded (Set.univ : Set X) ↔ IsBounded (Set.univ : Set Y) :=
  let ⟨_, hf⟩ := h; hf.isBounded_univ_iff

/-- **Roe's Characterization of Coarse Equivalences**: a map `f : X → Y` between coarse spaces is
a coarse equivalence if and only if `f` is a coarse embedding and `Set.range f` is coarsely dense
in `Y` (unconditionally across empty and nonempty spaces alike). -/
theorem isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense {f : X → Y} :
    IsCoarseEquiv f ↔ IsCoarseEmbedding f ∧ IsCoarselyDense (Set.range f) := by
  refine ⟨fun hf ↦ ⟨hf.isCoarseEmbedding, hf.isCoarselyDense_range⟩, fun ⟨hf, hdense⟩ ↦ ?_⟩
  classical
  rcases (isCoarselyDense_def (Set.range f)).mp hdense with ⟨V, hV, hcov⟩
  have hex : ∀ y : Y, ∃ x : X, (f x, y) ∈ V := fun y ↦ by
    rcases (hcov.symm ▸ mem_univ y : y ∈ V.image (Set.range f)) with ⟨_, ⟨x, rfl⟩, hxV⟩
    exact ⟨x, hxV⟩
  let g : Y → X := fun y ↦ Classical.choose (hex y)
  have hg : ∀ y : Y, (f (g y), y) ∈ V := fun y ↦ Classical.choose_spec (hex y)
  have hg_born : IsBornologous g := fun _ hF ↦
    (hf.preimage_isControlled ((hV.comp hF).comp hV.inv)).mono <| by
      rintro _ ⟨⟨y, y'⟩, hyy', rfl⟩; exact ⟨y', ⟨y, hg y, hyy'⟩, hg y'⟩
  have hgf : IsCoarselyClose (g ∘ f) id :=
    (hf.preimage_isControlled hV).mono <| by rintro _ ⟨x, rfl⟩; exact hg (f x)
  have hfg : IsCoarselyClose (f ∘ g) id := hV.mono <| by rintro _ ⟨y, rfl⟩; exact hg y
  exact ⟨hf.isBornologous, g, hg_born, hgf, hfg⟩

/-- Subspace inclusion `Subtype.val : C → Y` is a coarse equivalence iff `C` is coarsely dense. -/
theorem isCoarseEquiv_subtypeVal_iff_isCoarselyDense {C : Set Y} :
    IsCoarseEquiv (Subtype.val : C → Y) ↔ IsCoarselyDense C := by
  rw [isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense, Subtype.range_coe_subtype,
    Set.ofPred_mem_eq, and_iff_right isCoarseEmbedding_subtypeVal]

end RoeCharacterization

section MetricAndBornologyBridges

private def metricStepSeq (d : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => max (metricStepSeq d f n + d) (f (n + 1))

private lemma metricStepSeq_mono {d : ℝ} (hd : 0 ≤ d) (f : ℕ → ℝ) : Monotone (metricStepSeq d f) :=
  monotone_nat_of_le_succ fun n ↦ by
    simp only [metricStepSeq]; linarith [le_max_left (metricStepSeq d f n + d) (f (n + 1))]

private lemma le_metricStepSeq (d : ℝ) (f : ℕ → ℝ) : ∀ n : ℕ, f n ≤ metricStepSeq d f n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma natCast_le_metricStepSeq_one {t₀ : ℕ → ℝ} (ht₀ : 0 ≤ t₀ 0) :
    ∀ n : ℕ, (n : ℝ) ≤ metricStepSeq 1 t₀ n
  | 0 => by simpa only [Nat.cast_zero, metricStepSeq] using ht₀
  | n + 1 => by
    have ih := natCast_le_metricStepSeq_one ht₀ n
    simp only [Nat.cast_add, Nat.cast_one, metricStepSeq]
    linarith [le_max_left (metricStepSeq 1 t₀ n + 1) (t₀ (n + 1))]

/-- Metric characterization of `CoarseSpace.IsBornologous` under `ofPseudoMetricSpace`: bounded
distances in `X` map to bounded distances in `Y`. -/
theorem isBornologous_ofPseudoMetricSpace_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    @IsBornologous X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∀ R ≥ 0, ∃ S ≥ 0, ∀ x x' : X, dist x x' ≤ R → dist (f x) (f x') ≤ S := by
  rw [@isBornologous_def X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y)]
  refine ⟨fun hf R hR ↦ ?_, fun hf E hE ↦ ?_⟩
  · have hER : @IsControlled X (ofPseudoMetricSpace X) {p : X × X | dist p.1 p.2 ≤ R} :=
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR, fun _ hp ↦ hp⟩
    rcases isControlled_ofPseudoMetricSpace_iff.mp (hf hER) with ⟨S, hS₀, hS⟩
    exact ⟨S, hS₀, fun x x' hxx' ↦ hS (f x, f x') ⟨(x, x'), hxx', rfl⟩⟩
  · rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
    rcases hf R hR₀ with ⟨S, hS₀, hS⟩
    refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨S, hS₀, ?_⟩
    rintro _ ⟨⟨x, x'⟩, hp, rfl⟩; exact hS x x' (hR (x, x') hp)

/-- Metric characterization of `CoarseSpace.IsCoarselyProper` under `ofPseudoMetricSpace`: preimages
of metric-bounded sets are metric-bounded. -/
theorem isCoarselyProper_ofPseudoMetricSpace_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    @IsCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (f ⁻¹' s) := by
  rw [@isCoarselyProper_def X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y)]
  simp_rw [isBounded_ofPseudoMetricSpace_iff]

/-- Basepoint closed-ball characterization of `CoarseSpace.IsCoarselyProper` under
`ofPseudoMetricSpace`. -/
theorem isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (y₀ : Y) :
    @IsCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∀ R ≥ 0, Bornology.IsBounded (f ⁻¹' Metric.closedBall y₀ R) := by
  rw [isCoarselyProper_ofPseudoMetricSpace_iff]
  refine ⟨fun hf R _ ↦ hf _ Metric.isBounded_closedBall, fun h s hs ↦ ?_⟩
  obtain ⟨R, hsub⟩ := hs.subset_closedBall y₀
  exact (h (max 0 R) (le_max_left 0 R)).subset
    (preimage_mono (hsub.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))))

/-- Closed-ball characterization of `CoarseSpace.IsCoarselyProper` under `ofPseudoMetricSpace`. -/
theorem isCoarselyProper_ofPseudoMetricSpace_iff_closedBall {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    @IsCoarselyProper X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∀ (y : Y), ∀ R ≥ 0, Bornology.IsBounded (f ⁻¹' Metric.closedBall y R) := by
  refine ⟨fun hf y ↦ (isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint y).mp hf,
    fun h ↦ isCoarselyProper_ofPseudoMetricSpace_iff.mpr fun s hs ↦ ?_⟩
  rcases (f ⁻¹' s).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · rw [hemp]; exact Bornology.isBounded_empty
  · exact (isCoarselyProper_ofPseudoMetricSpace_iff.mp
      ((isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint (f x₀)).mpr (h (f x₀)))) s hs

/-- Metric characterization of `CoarseSpace.IsCoarselyClose` under `ofPseudoMetricSpace`. -/
theorem isCoarselyClose_ofPseudoMetricSpace_iff {S Y : Type*} [PseudoMetricSpace Y] {f g : S → Y} :
    @IsCoarselyClose S Y (ofPseudoMetricSpace Y) f g ↔ ∃ C ≥ 0, ∀ s : S, dist (f s) (g s) ≤ C := by
  rw [@isCoarselyClose_def S Y (ofPseudoMetricSpace Y), isControlled_ofPseudoMetricSpace_iff]
  simp_rw [forall_mem_range]

/-- Metric control-function characterization of `CoarseSpace.IsCoarseEmbedding` under
`ofPseudoMetricSpace`. -/
theorem isCoarseEmbedding_ofPseudoMetricSpace_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      ∃ ρ₁ ρ₂ : ℝ → ℝ, Monotone ρ₁ ∧ Monotone ρ₂ ∧ Filter.Tendsto ρ₁ Filter.atTop Filter.atTop ∧
        ∀ x x' : X, ρ₁ (dist x x') ≤ dist (f x) (f x') ∧ dist (f x) (f x') ≤ ρ₂ (dist x x') := by
  refine ⟨fun hf ↦ ?_, fun ⟨ρ₁, ρ₂, _, hρ₂, hρ₁_top, hbd⟩ ↦ ?_⟩
  · classical
    choose s₀ _ hs₀ using fun n : ℕ ↦
      isBornologous_ofPseudoMetricSpace_iff.mp hf.1 n (Nat.cast_nonneg n)
    have hrefl : ∀ n : ℕ, ∃ t ≥ 0, ∀ x x' : X, dist (f x) (f x') ≤ n → dist x x' ≤ t := fun n ↦ by
      rcases isControlled_ofPseudoMetricSpace_iff.mp (hf.2 ((isControlled_ofPseudoMetricSpace_iff
        (E := {q : Y × Y | dist q.1 q.2 ≤ n})).mpr ⟨n, Nat.cast_nonneg n, fun _ hq ↦ hq⟩)) with
        ⟨t, ht₀, ht⟩; exact ⟨t, ht₀, fun x x' hfx ↦ ht (x, x') hfx⟩
    choose t₀ ht₀_nonneg ht₀ using hrefl
    let T : ℕ → ℝ := metricStepSeq 1 t₀
    have hT_ex : ∀ t : ℝ, ∃ k : ℕ, t ≤ T k :=
      fun t ↦ ⟨⌈t⌉₊, (Nat.le_ceil t).trans (natCast_le_metricStepSeq_one (ht₀_nonneg 0) ⌈t⌉₊)⟩
    let N : ℝ → ℕ := fun t ↦ Nat.find (hT_ex t); let ρ₁ : ℝ → ℝ := fun t ↦ (N t : ℝ) - 1
    have hρ₁_mono : Monotone ρ₁ := fun t₁ t₂ ht ↦ by
      have hN := Nat.find_min' (hT_ex t₁) (ht.trans (Nat.find_spec (hT_ex t₂)))
      linarith [show (N t₁ : ℝ) ≤ (N t₂ : ℝ) from Nat.cast_le.mpr hN]
    have hρ₁_top : Tendsto ρ₁ atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨T ⌈M⌉₊ + 1, fun t ht ↦ ?_⟩
      have hTt : t ≤ T (N t) := Nat.find_spec (hT_ex t)
      have hlt : ⌈M⌉₊ < N t := by by_contra! hle; linarith [metricStepSeq_mono zero_le_one t₀ hle]
      have hle' : (⌈M⌉₊ : ℝ) + 1 ≤ (N t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [Nat.le_ceil M]
    refine ⟨ρ₁, fun t ↦ metricStepSeq 0 s₀ ⌈t⌉₊, hρ₁_mono,
      (metricStepSeq_mono le_rfl s₀).comp Nat.ceil_mono, hρ₁_top, fun x x' ↦ ⟨?_, ?_⟩⟩
    · cases hN : N (dist x x') with
      | zero =>
        simp only [ρ₁, hN, Nat.cast_zero, zero_sub]; linarith [dist_nonneg (x := f x) (y := f x')]
      | succ m =>
        have hgt : ¬ dist x x' ≤ T m :=
          Nat.find_min (hT_ex (dist x x')) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m) hN.symm)
        have hm_lt : (m : ℝ) < dist (f x) (f x') := by
          by_contra! hle; exact hgt ((ht₀ m x x' hle).trans (le_metricStepSeq 1 t₀ m))
        simp only [ρ₁, hN, Nat.cast_succ, add_sub_cancel_right]; exact hm_lt.le
    · exact (hs₀ ⌈dist x x'⌉₊ x x' (Nat.le_ceil (dist x x'))).trans
        (le_metricStepSeq 0 s₀ ⌈dist x x'⌉₊)
  · refine ⟨isBornologous_ofPseudoMetricSpace_iff.mpr fun R _ ↦
      ⟨max 0 (ρ₂ R), le_max_left 0 (ρ₂ R), fun x x' hxx' ↦
        ((hbd x x').2.trans (hρ₂ hxx')).trans (le_max_right 0 (ρ₂ R))⟩, fun F hF ↦ ?_⟩
    rcases isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨S, _, hS⟩
    rcases eventually_atTop.mp (Filter.tendsto_atTop.mp hρ₁_top (S + 1)) with ⟨T, hT⟩
    refine isControlled_ofPseudoMetricSpace_iff.mpr
      ⟨max 0 T, le_max_left 0 T, fun ⟨x, x'⟩ hxx' ↦ ?_⟩
    by_contra! hgt
    linarith [hT (dist x x') ((le_max_right 0 T).trans hgt.le), (hbd x x').1, hS (f x, f x') hxx']

/-- Metric characterization of `CoarseSpace.IsCoarselyDense` under `ofPseudoMetricSpace`. -/
theorem isCoarselyDense_ofPseudoMetricSpace_iff {Y : Type*} [PseudoMetricSpace Y] {C : Set Y} :
    @IsCoarselyDense Y (ofPseudoMetricSpace Y) C ↔ ∃ R ≥ 0, ∀ y : Y, ∃ c ∈ C, dist c y ≤ R := by
  rw [@isCoarselyDense_def Y (ofPseudoMetricSpace Y)]
  refine ⟨fun ⟨V, hV, hcov⟩ ↦ ?_, fun ⟨R, hR₀, hR⟩ ↦
    ⟨{p : Y × Y | dist p.1 p.2 ≤ R}, isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ h ↦ h⟩,
      eq_univ_of_forall fun y ↦ hR y⟩⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp hV with ⟨R, hR₀, hR⟩
  refine ⟨R, hR₀, fun y ↦ ?_⟩
  rcases (hcov.symm ▸ mem_univ y : y ∈ V.image C) with ⟨c, hcC, hcy⟩
  exact ⟨c, hcC, hR (c, y) hcy⟩

/-- Metric form of Roe's characterization: under `ofPseudoMetricSpace`, a map `f : X → Y` is a
coarse equivalence iff it is a coarse embedding with metric-coarsely-dense range. -/
theorem isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    @IsCoarseEquiv X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ↔
      @IsCoarseEmbedding X Y (ofPseudoMetricSpace X) (ofPseudoMetricSpace Y) f ∧
        ∃ R ≥ 0, ∀ y : Y, ∃ x : X, dist (f x) y ≤ R := by
  rw [@isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense X Y (ofPseudoMetricSpace X)
    (ofPseudoMetricSpace Y), isCoarselyDense_ofPseudoMetricSpace_iff]
  simp_rw [exists_range_iff]

/-- In the discrete coarse structure `⊥`, finitely coarsely bounded sets are the finite sets. -/
@[simp, grind norm] theorem isBounded_bot_iff {X : Type*} {B : Set X} :
    @IsBounded X ⊥ B ↔ B.Finite := by
  refine ⟨fun hB ↦ ?_, fun hB ↦ @IsBounded.of_finite X ⊥ B hB⟩
  rcases (@isBounded_def X ⊥ B).mp hB with ⟨F, hF, E, hE, hsub⟩
  refine hF.subset (hsub.trans ?_); rintro x ⟨u, huF, hux⟩; rwa [← isControlled_bot_iff.mp hE hux]

/-- The induced covering bornology of the discrete coarse structure `⊥` is `⊥`. -/
@[simp] theorem toBornology_bot_eq (X : Type*) : @toBornology X ⊥ = ⊥ :=
  Bornology.ext_iff_isBounded.mpr fun B ↦ by
    rw [@isBounded_toBornology_iff X ⊥, isBounded_bot_iff, Bornology.isBounded_bot_iff]

/-- Under `ofBornology`, `CoarseSpace.IsBornologous f` holds iff `f` is locally bounded. -/
theorem isBornologous_ofBornology_iff {X Y : Type*} [Bornology X] [Bornology Y] {f : X → Y} :
    @IsBornologous X Y (ofBornology X) (ofBornology Y) f ↔
      (Bornology.cobounded Y).comap f ≤ Bornology.cobounded X := by
  refine ⟨fun hf ↦ ?_, fun hf E hE ↦ ?_⟩
  · have hle := @IsBornologous.comap_cobounded_le X Y (ofBornology X) (ofBornology Y) f hf
    rwa [@cobounded_def X (ofBornology X), @cobounded_def Y (ofBornology Y),
      toBornology_ofBornology_eq, toBornology_ofBornology_eq] at hle
  · rcases isControlled_ofBornology_iff.mp hE with ⟨B, hB, hsub⟩
    refine isControlled_ofBornology_iff.mpr
      ⟨f '' B, Bornology.comap_cobounded_le_iff.mp hf hB, ?_⟩
    rintro _ ⟨⟨x, x'⟩, hp, rfl⟩; rcases hsub hp with hid | ⟨hx, hx'⟩
    · exact Or.inl (congrArg f (SetRel.mem_id.mp hid))
    · exact Or.inr ⟨mem_image_of_mem f hx, mem_image_of_mem f hx'⟩

/-- Under `ofBornology`, `CoarseSpace.IsCoarselyProper` coincides with
`Bornology.IsCoboundedMap`. -/
theorem isCoarselyProper_ofBornology_iff {X Y : Type*} [Bornology X] [Bornology Y] {f : X → Y} :
    @IsCoarselyProper X Y (ofBornology X) (ofBornology Y) f ↔ Bornology.IsCoboundedMap f := by
  rw [@isCoarselyProper_iff_isCoboundedMap X Y (ofBornology X) (ofBornology Y),
    toBornology_ofBornology_eq, toBornology_ofBornology_eq]

/-- Under `ofBornology`, `CoarseSpace.IsCoarseMap` coincides with `Bornology.IsInducing`. -/
theorem isCoarseMap_ofBornology_iff {X Y : Type*} [Bornology X] [Bornology Y] {f : X → Y} :
    @IsCoarseMap X Y (ofBornology X) (ofBornology Y) f ↔ Bornology.IsInducing f := by
  rw [@isCoarseMap_iff X Y (ofBornology X) (ofBornology Y), isBornologous_ofBornology_iff,
    isCoarselyProper_ofBornology_iff, Bornology.isInducing_iff_comap_le_and_isCoboundedMap]

end MetricAndBornologyBridges

section SeparationWitnesses

/-- Positive witness for `IsCoarselyClose`: `x ↦ (⌊x⌋ : ℝ)` is coarsely close to `id` on `ℝ`. -/
theorem isCoarselyClose_intCast_floor_id_real :
    @IsCoarselyClose ℝ ℝ (ofPseudoMetricSpace ℝ) (fun x : ℝ ↦ (⌊x⌋ : ℝ)) id :=
  isCoarselyClose_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun x ↦ by
    rw [id_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]⟩

/-- Negative witness for `IsCoarselyClose`: `id` and `x ↦ 2 * x` are not coarsely close on `ℝ`. -/
theorem not_isCoarselyClose_id_mul_two_real :
    ¬ @IsCoarselyClose ℝ ℝ (ofPseudoMetricSpace ℝ) id (fun x : ℝ ↦ 2 * x) := fun h ↦ by
  rcases isCoarselyClose_ofPseudoMetricSpace_iff.mp h with ⟨C, hC₀, hC⟩
  have hd := hC (C + 1)
  rw [id_eq, Real.dist_eq, show C + 1 - 2 * (C + 1) = -(C + 1) by ring, abs_neg,
    abs_of_pos (by positivity)] at hd; linarith

/-- Positive witness for `IsCoarseEquiv`: `(↑) : ℤ → ℝ` is a coarse equivalence (with `Int.floor`
as bornologous coarse inverse). -/
theorem isCoarseEquiv_intCast_real :
    @IsCoarseEquiv ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) Int.cast := by
  refine ⟨isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
      ⟨R, hR, fun m n hmn ↦ by simpa only [Int.dist_eq, Real.dist_eq] using hmn⟩,
    Int.floor, isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
      ⟨R + 1, by linarith, fun x y hxy ↦ ?_⟩,
    isCoarselyClose_ofPseudoMetricSpace_iff.mpr ⟨0, le_rfl, fun n ↦ by simp⟩,
    isCoarselyClose_intCast_floor_id_real⟩
  rw [Real.dist_eq, abs_sub_le_iff] at hxy; rw [Int.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x,
    Int.floor_le y, Int.lt_floor_add_one y]

/-- Positive witness for `IsCoarseMap`: `(↑) : ℤ → ℝ` is a coarse map. -/
theorem isCoarseMap_intCast_real :
    @IsCoarseMap ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) Int.cast :=
  @IsCoarseEquiv.isCoarseMap ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) _
    isCoarseEquiv_intCast_real

/-- Positive witness for `IsCoarselyEquivalent`: `ℤ` and `ℝ` are coarsely equivalent. -/
theorem isCoarselyEquivalent_int_real :
    @IsCoarselyEquivalent ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) :=
  ⟨Int.cast, isCoarseEquiv_intCast_real⟩

/-- Bundled `CoarseMap` witness for `(↑) : ℤ → ℝ` under `ofPseudoMetricSpace`. -/
def _root_.CoarseMap.intCastReal :
    @CoarseMap ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) :=
  @CoarseMap.ofIsCoarseMap ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) Int.cast
    isCoarseMap_intCast_real

theorem _root_.CoarseMap.intCastReal_def :
    CoarseMap.intCastReal =
      @CoarseMap.ofIsCoarseMap ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) Int.cast
        isCoarseMap_intCast_real := rfl

@[simp, grind =] theorem _root_.CoarseMap.coe_intCastReal :
    ⇑CoarseMap.intCastReal = (Int.cast : ℤ → ℝ) := rfl

/-- Constant zero map `x ↦ 0 : ℝ → ℝ` is bornologous under `ofPseudoMetricSpace ℝ`. -/
theorem isBornologous_const_zero_real :
    @IsBornologous ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) (fun _ ↦ (0 : ℝ)) :=
  @isBornologous_const ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) 0

/-- Constant zero map `x ↦ 0 : ℝ → ℝ` is not coarsely proper under `ofPseudoMetricSpace ℝ`. -/
theorem not_isCoarselyProper_const_zero_real :
    ¬ @IsCoarselyProper ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) (fun _ ↦ (0 : ℝ)) :=
  fun h ↦ Bornology.not_boundedSpace_real <| Bornology.isBounded_univ.mp <| by
    simpa only [preimage_const_of_mem (mem_singleton (0 : ℝ))] using
      (isCoarselyProper_ofPseudoMetricSpace_iff.mp h) {0} Bornology.isBounded_singleton

/-- Integer cubing `n ↦ n ^ 3 : ℤ → ℤ` is coarsely proper under `ofPseudoMetricSpace ℤ`. -/
theorem isCoarselyProper_pow_three_int :
    @IsCoarselyProper ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) (fun n : ℤ ↦ n ^ 3) := by
  refine (isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint (0 : ℤ)).mpr fun R hR ↦
    (Metric.isBounded_closedBall (x := (0 : ℤ)) (r := R + 1)).subset fun n hn ↦ ?_
  simp only [mem_preimage, Metric.mem_closedBall, Int.dist_eq, Int.cast_pow, Int.cast_zero,
    sub_zero, abs_pow] at hn ⊢
  by_cases hle : |(n : ℝ)| ≤ 1 <;> nlinarith [sq_nonneg |(n : ℝ)|]

/-- Integer cubing `n ↦ n ^ 3 : ℤ → ℤ` is not bornologous under `ofPseudoMetricSpace ℤ`. -/
theorem not_isBornologous_pow_three_int :
    ¬ @IsBornologous ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) (fun n : ℤ ↦ n ^ 3) := by
  intro hf
  obtain ⟨S, hS₀, hS⟩ := isBornologous_ofPseudoMetricSpace_iff.mp hf 1 zero_le_one
  let n : ℤ := ⌈S⌉ + 1
  have hn_gt : S < (n : ℝ) := by simp only [n, Int.cast_add, Int.cast_one]; linarith [Int.le_ceil S]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℤ) ≤ ⌈S⌉ := Int.ceil_nonneg hS₀; exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  have hd_out := hS (n + 1) n (by rw [Int.dist_eq]; push_cast; norm_num)
  rw [Int.dist_eq] at hd_out; push_cast at hd_out
  rw [show ((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3 = 3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 by ring,
    abs_of_nonneg (by positivity)] at hd_out; nlinarith

/-- Absolute value `abs : ℝ → ℝ` is a coarse map under `ofPseudoMetricSpace ℝ`. -/
theorem isCoarseMap_abs_real :
    @IsCoarseMap ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) abs := by
  refine (@isCoarseMap_iff ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ)).mpr ⟨?_, ?_⟩
  · exact isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
      ⟨R, hR, fun x y hxy ↦ (Real.dist_eq |x| |y| ▸ abs_abs_sub_abs_le_abs_sub x y).trans hxy⟩
  · refine (isCoarselyProper_ofPseudoMetricSpace_iff_closedBall_basepoint (0 : ℝ)).mpr fun R _ ↦
      (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx ↦ ?_
    simpa only [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_abs] using hx

/-- Absolute value `abs : ℝ → ℝ` is not a coarse embedding under `ofPseudoMetricSpace ℝ`. -/
theorem not_isCoarseEmbedding_abs_real :
    ¬ @IsCoarseEmbedding ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) abs := fun hf ↦ by
  rcases isControlled_ofPseudoMetricSpace_iff.mp (hf.2 (@isControlled_id ℝ (ofPseudoMetricSpace ℝ)))
    with ⟨R, _, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hle : dist (-(n : ℝ)) (n : ℝ) ≤ R := hR (-(n : ℝ), (n : ℝ)) (abs_neg (n : ℝ))
  rw [Real.dist_eq, show -(n : ℝ) - (n : ℝ) = -(2 * (n : ℝ)) by ring, abs_neg,
    abs_of_nonneg (by positivity)] at hle; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `Set.Icc (0 : ℝ) 1` is nontrivial (`0 ≠ 1`). -/
scoped instance instNontrivialIccZeroOneReal : Nontrivial (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Subspace inclusion `Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ` is a coarse embedding. -/
theorem isCoarseEmbedding_subtypeVal_Icc_real :
    @IsCoarseEmbedding (Set.Icc (0 : ℝ) 1) ℝ (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1))
      (ofPseudoMetricSpace ℝ) Subtype.val := by
  rw [← comap_subtype_ofPseudoMetricSpace_eq]
  exact @isCoarseEmbedding_subtypeVal ℝ (ofPseudoMetricSpace ℝ) _

/-- Subspace inclusion `Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ` is not a coarse equivalence. -/
theorem not_isCoarseEquiv_subtypeVal_Icc_real :
    ¬ @IsCoarseEquiv (Set.Icc (0 : ℝ) 1) ℝ (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1))
      (ofPseudoMetricSpace ℝ) Subtype.val := by
  rw [← comap_subtype_ofPseudoMetricSpace_eq]
  exact fun h ↦ not_isCoarselyDense_Icc_real
    ((@isCoarseEquiv_subtypeVal_iff_isCoarselyDense ℝ (ofPseudoMetricSpace ℝ) _).mp h)

/-- Negative witness for `IsCoarselyEquivalent`: `Set.Icc (0 : ℝ) 1` and `ℝ` are not coarsely
equivalent. -/
theorem not_isCoarselyEquivalent_Icc_zero_one_real :
    ¬ @IsCoarselyEquivalent (Set.Icc (0 : ℝ) 1) ℝ (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1))
      (ofPseudoMetricSpace ℝ) := fun h ↦ by
  have hIcc : @IsBounded (Set.Icc (0 : ℝ) 1) (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) Set.univ :=
    isBounded_ofPseudoMetricSpace_iff.mpr <| Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ by
      rw [Subtype.dist_eq]; simpa only [sub_zero] using Real.dist_le_of_mem_Icc a.property
          b.property⟩
  exact Bornology.not_boundedSpace_real <| Bornology.isBounded_univ.mp <|
    isBounded_ofPseudoMetricSpace_iff.mp <| (@IsCoarselyEquivalent.isBounded_univ_iff _ _
      (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) (ofPseudoMetricSpace ℝ) h).mp hIcc

/-- `id : (ℝ, ⊥) → (ℝ, ofPseudoMetricSpace ℝ)` is bornologous. -/
theorem isBornologous_id_bot_ofPseudoMetricSpace_real :
    @IsBornologous ℝ ℝ ⊥ (ofPseudoMetricSpace ℝ) id :=
  @isBornologous_bot_dom ℝ ℝ (ofPseudoMetricSpace ℝ) id

/-- `id : (ℝ, ⊥) → (ℝ, ofPseudoMetricSpace ℝ)` is not coarsely proper (`[0, 1]` is infinite). -/
theorem not_isCoarselyProper_id_bot_ofPseudoMetricSpace_real :
    ¬ @IsCoarselyProper ℝ ℝ ⊥ (ofPseudoMetricSpace ℝ) id := by
  rw [@isCoarselyProper_iff_isCoboundedMap ℝ ℝ ⊥ (ofPseudoMetricSpace ℝ), toBornology_bot_eq,
    toBornology_ofPseudoMetricSpace_eq]; exact Bornology.not_isCoboundedMap_id_bot_real

/-- `id : (ℝ, ofPseudoMetricSpace ℝ) → (ℝ, ⊥)` is coarsely proper. -/
theorem isCoarselyProper_id_ofPseudoMetricSpace_bot_real :
    @IsCoarselyProper ℝ ℝ (ofPseudoMetricSpace ℝ) ⊥ id :=
  (@isCoarselyProper_def ℝ ℝ (ofPseudoMetricSpace ℝ) ⊥ id).mpr fun B hB ↦
    @IsBounded.of_finite ℝ (ofPseudoMetricSpace ℝ) B (isBounded_bot_iff.mp hB)

/-- `id : (ℝ, ofPseudoMetricSpace ℝ) → (ℝ, ⊥)` is not bornologous (`⊥ < ofPseudoMetricSpace ℝ`). -/
theorem not_isBornologous_id_ofPseudoMetricSpace_bot_real :
    ¬ @IsBornologous ℝ ℝ (ofPseudoMetricSpace ℝ) ⊥ id := by
  rw [@isBornologous_iff_le_comap ℝ ℝ (ofPseudoMetricSpace ℝ) ⊥, comap_id]
  exact (bot_lt_minConnected_real.trans minConnected_lt_ofPseudoMetricSpace_real).not_ge

end SeparationWitnesses
end CoarseSpace
