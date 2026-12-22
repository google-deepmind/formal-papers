module

public import PaperLib.Topology.SoftTopology.Defs

/-!
# Soft Functions, Continuity, Open Maps, and Homeomorphisms

This module develops soft functions between pairs of base and parameter types `(Z, E)` and
`(Y, E')`, their soft images and preimages, bijective soft functions and inverses, soft
continuity, soft open maps, soft homeomorphisms, and the coinduced (pushforward) soft topology.

A soft function `f : SoftMap Z E Y E'` consists of a base map `pointMap : Z → Y` and a
parameter map `paramMap : E → E'`, inducing a crisp map
`f.toPointMap : SoftPoint Z E → SoftPoint Y E'`. Under the correspondence `SoftSet.toPointSet` and
`SoftTopology.toTopologicalSpace` from `PaperLib.Topology.SoftTopology.Defs`, soft images and
preimages correspond to crisp images and preimages under `f.toPointMap`, while soft continuity,
soft openness, soft homeomorphism (for bijective `f`), and coinduced soft topologies correspond
precisely to their crisp topological counterparts on `SoftPoint`.

## Main declarations

- `SoftMap`, `SoftMap.id`, `SoftMap.comp`, `SoftMap.toPointMap`: soft functions, identity,
  composition, and induced map on soft points.
- `SoftMap.image`, `SoftMap.image_def`, `SoftMap.image_apply`, `SoftMap.mem_image_iff`,
  `SoftMap.toPointSet_image`, `SoftMap.image_bot`, `SoftMap.image_sup`, `SoftMap.image_sSup`,
  `SoftMap.image_mono`, `SoftMap.image_id`, `SoftMap.image_comp`, `SoftMap.image_point`: soft
  image and its lattice/point-set API.
- `SoftMap.preimage`, `SoftMap.preimage_def`, `SoftMap.preimage_apply`,
  `SoftMap.mem_preimage_iff`, `SoftMap.toPointSet_preimage`, `SoftMap.preimage_bot`,
  `SoftMap.preimage_top`, `SoftMap.preimage_compl`, `SoftMap.preimage_inf`, `SoftMap.preimage_sup`,
  `SoftMap.preimage_sSup`, `SoftMap.preimage_sInf`, `SoftMap.preimage_mono`, `SoftMap.preimage_id`,
  `SoftMap.preimage_comp`, `SoftMap.image_le_iff`: soft preimage and adjunction with `image`.
- `SoftMap.Bijective`, `SoftMap.bijective_def`, `SoftMap.bijective_iff`,
  `SoftMap.Bijective.toPointMap`, `SoftMap.bijective_id`, `SoftMap.Bijective.comp`,
  `SoftMap.image_compl_of_bijective`, `SoftMap.image_preimage_of_bijective`,
  `SoftMap.preimage_image_of_bijective`, `SoftMap.symm`: bijective soft functions, preservation
  of complements, and inverse soft functions.
- `SoftMap.IsContinuous`, `SoftMap.isContinuous_def`, `SoftMap.isContinuous_iff`,
  `SoftMap.isContinuous_iff_continuous_toPointMap`, `SoftMap.isContinuous_id`,
  `SoftMap.isContinuous_id_iff_le`, `SoftMap.IsContinuous.comp`,
  `SoftMap.IsContinuous.continuous_sliceTopology`: soft continuity and slice continuity.
- `SoftMap.IsOpenMap`, `SoftMap.isOpenMap_def`, `SoftMap.isOpenMap_iff`,
  `SoftMap.isOpenMap_iff_isOpenMap_toPointMap`, `SoftMap.isOpenMap_id_iff_le`,
  `SoftMap.IsOpenMap.comp`: soft open maps.
- `SoftMap.IsHomeomorph`, `SoftMap.isHomeomorph_def`, `SoftMap.isHomeomorph_iff`,
  `SoftMap.isHomeomorph_iff_isHomeomorph_toPointMap`, `SoftMap.isHomeomorph_id_iff`,
  `SoftMap.IsHomeomorph.symm`, `SoftMap.IsHomeomorph.comp`: soft homeomorphisms.
- `SoftTopology.coinduced`, `SoftTopology.coinduced.isOpen_iff`,
  `SoftTopology.coinduced.isOpen_iff_exists_image`, `SoftTopology.le_coinduced_iff`,
  `SoftTopology.isHomeomorph_coinduced`, `SoftTopology.toTopologicalSpace_coinduced`: coinduced
  (pushforward) soft topology and its universal and homeomorphism properties.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

universe u₁ u₂ u₃ v₁ v₂ v₃

/-! ### Soft functions -/

/-- A **soft function** from `(Z, E)` to `(Y, E')`, consisting of a base map `pointMap : Z → Y`
and a parameter map `paramMap : E → E'`. -/
@[ext]
structure SoftMap (Z : Type u₁) (E : Type v₁) (Y : Type u₂) (E' : Type v₂) where
  /-- The underlying map on base points. -/
  pointMap : Z → Y
  /-- The underlying map on parameters. -/
  paramMap : E → E'

namespace SoftMap

section Basic

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- A `SoftMap Z E Y E'` is inhabited whenever `Y` and `E'` are inhabited. -/
instance instInhabited [Inhabited Y] [Inhabited E'] : Inhabited (SoftMap Z E Y E') :=
  ⟨⟨fun _ ↦ default, fun _ ↦ default⟩⟩

/-- The identity soft function on `(Z, E)`. -/
def id (Z : Type u₁) (E : Type v₁) : SoftMap Z E Z E where
  pointMap := _root_.id
  paramMap := _root_.id

/-- Composition of soft functions `(g.comp f)` acting by `g.pointMap ∘ f.pointMap` and
`g.paramMap ∘ f.paramMap`. -/
def comp (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') : SoftMap Z E W E'' where
  pointMap := g.pointMap ∘ f.pointMap
  paramMap := g.paramMap ∘ f.paramMap

/-- The induced map `SoftPoint Z E → SoftPoint Y E'` sending `⟨z, e⟩` to
`⟨f.pointMap z, f.paramMap e⟩`. -/
def toPointMap (f : SoftMap Z E Y E') (p : SoftPoint Z E) : SoftPoint Y E' :=
  ⟨f.pointMap p.point, f.paramMap p.param⟩

@[simp] theorem id_pointMap : (SoftMap.id Z E).pointMap = _root_.id := rfl

@[simp] theorem id_paramMap : (SoftMap.id Z E).paramMap = _root_.id := rfl

@[simp] theorem comp_pointMap (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') :
    (g.comp f).pointMap = g.pointMap ∘ f.pointMap := rfl

@[simp] theorem comp_paramMap (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') :
    (g.comp f).paramMap = g.paramMap ∘ f.paramMap := rfl

@[simp] theorem id_comp (f : SoftMap Z E Y E') : (SoftMap.id Y E').comp f = f := rfl

@[simp] theorem comp_id (f : SoftMap Z E Y E') : f.comp (SoftMap.id Z E) = f := rfl

/-- Associativity of soft function composition. -/
theorem comp_assoc {U : Type*} {E''' : Type*} (h : SoftMap W E'' U E''')
    (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem toPointMap_apply (f : SoftMap Z E Y E') (p : SoftPoint Z E) :
    f.toPointMap p = ⟨f.pointMap p.point, f.paramMap p.param⟩ := rfl

@[simp] theorem toPointMap_id : (SoftMap.id Z E).toPointMap = _root_.id := rfl

@[simp] theorem toPointMap_comp (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') :
    (g.comp f).toPointMap = g.toPointMap ∘ f.toPointMap := rfl

end Basic

/-! ### Soft image and preimage -/

section ImageAndPreimage

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- The **soft image** `f.image A` of a soft set `A : SoftSet Z E`, with parameter fiber at `e'`
given by `⋃ e ∈ f.paramMap ⁻¹' {e'}, f.pointMap '' A e`. -/
def image (f : SoftMap Z E Y E') (A : SoftSet Z E) : SoftSet Y E' :=
  ⟨fun e' ↦ ⋃ e ∈ f.paramMap ⁻¹' {e'}, f.pointMap '' A e⟩

/-- Definitional unfolding of `SoftMap.image`. -/
theorem image_def (f : SoftMap Z E Y E') (A : SoftSet Z E) :
    f.image A = ⟨fun e' ↦ ⋃ e ∈ f.paramMap ⁻¹' {e'}, f.pointMap '' A e⟩ := rfl

@[simp, grind =] theorem image_apply (f : SoftMap Z E Y E') (A : SoftSet Z E) (e' : E') :
    f.image A e' = ⋃ e ∈ f.paramMap ⁻¹' {e'}, f.pointMap '' A e := rfl

@[simp, grind =] theorem mem_image_iff (f : SoftMap Z E Y E') {A : SoftSet Z E}
    {q : SoftPoint Y E'} : q ∈ f.image A ↔ ∃ p ∈ A, f.toPointMap p = q := by
  rw [SoftSet.mem_softPoint_iff, image_apply, Set.mem_iUnion₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, z, hz, hzq⟩
    exact ⟨⟨z, e⟩, hz, SoftPoint.ext hzq he⟩
  · rintro ⟨⟨z, e⟩, hp, hq⟩
    have hq' := SoftPoint.ext_iff.mp hq
    exact ⟨e, hq'.2, z, hp, hq'.1⟩

@[simp] theorem toPointSet_image (f : SoftMap Z E Y E') (A : SoftSet Z E) :
    (f.image A).toPointSet = f.toPointMap '' A.toPointSet := by
  ext q; simp

@[simp] theorem image_bot (f : SoftMap Z E Y E') : f.image ⊥ = ⊥ :=
  SoftSet.toPointSet_injective (by simp)

/-- Soft image preserves binary joins. -/
theorem image_sup (f : SoftMap Z E Y E') (A B : SoftSet Z E) :
    f.image (A ⊔ B) = f.image A ⊔ f.image B :=
  SoftSet.toPointSet_injective (by simp [Set.image_union])

/-- Soft image preserves arbitrary suprema. -/
theorem image_sSup (f : SoftMap Z E Y E') (S : Set (SoftSet Z E)) :
    f.image (sSup S) = sSup (f.image '' S) := by
  apply SoftSet.toPointSet_injective
  simp [Set.image_iUnion]

/-- Soft image preserves indexed suprema. -/
theorem image_iSup (f : SoftMap Z E Y E') {ι : Sort*} (A : ι → SoftSet Z E) :
    f.image (⨆ i, A i) = ⨆ i, f.image (A i) := by
  rw [← sSup_range, image_sSup, ← Set.range_comp, sSup_range]; rfl

/-- Soft image is monotone with respect to soft set inclusion. -/
@[mono, gcongr] theorem image_mono (f : SoftMap Z E Y E') {A B : SoftSet Z E} (h : A ≤ B) :
    f.image A ≤ f.image B :=
  SoftSet.toPointSet_le_iff.mp (by
    simpa [toPointSet_image] using Set.image_mono (SoftSet.toPointSet_le_iff.mpr h))

@[simp] theorem image_id (A : SoftSet Z E) : (SoftMap.id Z E).image A = A :=
  SoftSet.toPointSet_injective (by simp)

/-- Functoriality of soft image under composition. -/
theorem image_comp (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') (A : SoftSet Z E) :
    (g.comp f).image A = g.image (f.image A) := by
  apply SoftSet.toPointSet_injective
  simp only [toPointSet_image, toPointMap_comp, Set.image_image]
  rfl

@[simp] theorem image_point (f : SoftMap Z E Y E') (z : Z) (e : E) :
    f.image (SoftSet.singlePoint z e) = SoftSet.singlePoint (f.pointMap z) (f.paramMap e) :=
  SoftSet.toPointSet_injective (by simp)

/-- When `f.paramMap` is injective, `(f.image A) (f.paramMap e) = f.pointMap '' A e`. -/
theorem image_apply_of_injective (f : SoftMap Z E Y E') (hf : Function.Injective f.paramMap)
    (A : SoftSet Z E) (e : E) : f.image A (f.paramMap e) = f.pointMap '' A e := by
  ext y; simp [hf.eq_iff]

/-- The **soft preimage** `f.preimage B` of a soft set `B : SoftSet Y E'`, with parameter fiber at
`e` given by `f.pointMap ⁻¹' B (f.paramMap e)`. -/
def preimage (f : SoftMap Z E Y E') (B : SoftSet Y E') : SoftSet Z E :=
  ⟨fun e ↦ f.pointMap ⁻¹' B (f.paramMap e)⟩

/-- Definitional unfolding of `SoftMap.preimage`. -/
theorem preimage_def (f : SoftMap Z E Y E') (B : SoftSet Y E') :
    f.preimage B = ⟨fun e ↦ f.pointMap ⁻¹' B (f.paramMap e)⟩ := rfl

@[simp, grind =] theorem preimage_apply (f : SoftMap Z E Y E') (B : SoftSet Y E') (e : E) :
    f.preimage B e = f.pointMap ⁻¹' B (f.paramMap e) := rfl

@[simp, grind =] theorem mem_preimage_iff (f : SoftMap Z E Y E') {B : SoftSet Y E'}
    {p : SoftPoint Z E} : p ∈ f.preimage B ↔ f.toPointMap p ∈ B := Iff.rfl

@[simp] theorem toPointSet_preimage (f : SoftMap Z E Y E') (B : SoftSet Y E') :
    (f.preimage B).toPointSet = f.toPointMap ⁻¹' B.toPointSet := by
  ext p; simp

@[simp] theorem preimage_bot (f : SoftMap Z E Y E') : f.preimage ⊥ = ⊥ :=
  SoftSet.toPointSet_injective (by simp)

@[simp] theorem preimage_top (f : SoftMap Z E Y E') : f.preimage ⊤ = ⊤ :=
  SoftSet.toPointSet_injective (by simp)

@[simp] theorem preimage_compl (f : SoftMap Z E Y E') (B : SoftSet Y E') :
    f.preimage Bᶜ = (f.preimage B)ᶜ :=
  SoftSet.toPointSet_injective (by simp)

@[simp] theorem preimage_inf (f : SoftMap Z E Y E') (B₁ B₂ : SoftSet Y E') :
    f.preimage (B₁ ⊓ B₂) = f.preimage B₁ ⊓ f.preimage B₂ :=
  SoftSet.toPointSet_injective (by simp)

@[simp] theorem preimage_sup (f : SoftMap Z E Y E') (B₁ B₂ : SoftSet Y E') :
    f.preimage (B₁ ⊔ B₂) = f.preimage B₁ ⊔ f.preimage B₂ :=
  SoftSet.toPointSet_injective (by simp)

@[simp] theorem preimage_sdiff (f : SoftMap Z E Y E') (B₁ B₂ : SoftSet Y E') :
    f.preimage (B₁ \ B₂) = f.preimage B₁ \ f.preimage B₂ :=
  SoftSet.ext_iff_apply.mpr fun _ ↦ rfl

/-- Soft preimage preserves arbitrary suprema. -/
theorem preimage_sSup (f : SoftMap Z E Y E') (S : Set (SoftSet Y E')) :
    f.preimage (sSup S) = sSup (f.preimage '' S) :=
  SoftSet.toPointSet_injective (by simp [Set.preimage_iUnion])

/-- Soft preimage preserves arbitrary infima. -/
theorem preimage_sInf (f : SoftMap Z E Y E') (S : Set (SoftSet Y E')) :
    f.preimage (sInf S) = sInf (f.preimage '' S) :=
  SoftSet.toPointSet_injective (by simp [Set.preimage_iInter])

/-- Soft preimage preserves indexed suprema. -/
theorem preimage_iSup (f : SoftMap Z E Y E') {ι : Sort*} (B : ι → SoftSet Y E') :
    f.preimage (⨆ i, B i) = ⨆ i, f.preimage (B i) :=
  SoftSet.ext_iff_apply.mpr fun _ ↦ by simp [Set.preimage_iUnion]

/-- Soft preimage preserves indexed infima. -/
theorem preimage_iInf (f : SoftMap Z E Y E') {ι : Sort*} (B : ι → SoftSet Y E') :
    f.preimage (⨅ i, B i) = ⨅ i, f.preimage (B i) :=
  SoftSet.ext_iff_apply.mpr fun _ ↦ by simp [Set.preimage_iInter]

/-- Soft preimage is monotone with respect to soft set inclusion. -/
@[mono, gcongr] theorem preimage_mono (f : SoftMap Z E Y E') {B₁ B₂ : SoftSet Y E'}
    (h : B₁ ≤ B₂) : f.preimage B₁ ≤ f.preimage B₂ :=
  SoftSet.toPointSet_le_iff.mp (by
    simpa [toPointSet_preimage] using Set.preimage_mono (SoftSet.toPointSet_le_iff.mpr h))

@[simp] theorem preimage_id (B : SoftSet Z E) : (SoftMap.id Z E).preimage B = B :=
  SoftSet.toPointSet_injective (by simp)

/-- Contravariant functoriality of soft preimage under composition. -/
theorem preimage_comp (g : SoftMap Y E' W E'') (f : SoftMap Z E Y E') (B : SoftSet W E'') :
    (g.comp f).preimage B = f.preimage (g.preimage B) := by
  apply SoftSet.toPointSet_injective
  simp only [toPointSet_preimage, toPointMap_comp, Set.preimage_preimage]
  rfl

/-- Adjunction between soft image and soft preimage: `f.image A ≤ B ↔ A ≤ f.preimage B`. -/
theorem image_le_iff (f : SoftMap Z E Y E') {A : SoftSet Z E} {B : SoftSet Y E'} :
    f.image A ≤ B ↔ A ≤ f.preimage B := by
  rw [← SoftSet.toPointSet_le_iff, toPointSet_image, Set.image_subset_iff,
    ← toPointSet_preimage, SoftSet.toPointSet_le_iff]

/-- Galois connection between `f.image` and `f.preimage`. -/
theorem gc_image_preimage (f : SoftMap Z E Y E') : GaloisConnection f.image f.preimage :=
  fun _ _ ↦ f.image_le_iff

/-- `f.image (f.preimage B) ≤ B` for every soft set `B`. -/
theorem image_preimage_le (f : SoftMap Z E Y E') (B : SoftSet Y E') :
    f.image (f.preimage B) ≤ B :=
  f.gc_image_preimage.l_u_le B

/-- `A ≤ f.preimage (f.image A)` for every soft set `A`. -/
theorem le_preimage_image (f : SoftMap Z E Y E') (A : SoftSet Z E) :
    A ≤ f.preimage (f.image A) :=
  f.gc_image_preimage.le_u_l A

/-- The soft preimage of a constant soft set is the constant soft set of the preimage. -/
theorem preimage_const (f : SoftMap Z E Y E') (S : Set Y) :
    f.preimage (SoftSet.const S) = SoftSet.const (f.pointMap ⁻¹' S) :=
  SoftSet.ext_iff_apply.mpr fun _ ↦ by simp

/-- When `f.paramMap` is surjective, the soft image of a constant soft set is the constant soft
set of the image. -/
theorem image_const_of_surjective {f : SoftMap Z E Y E'} (hf : Function.Surjective f.paramMap)
    (S : Set Z) : f.image (SoftSet.const S) = SoftSet.const (f.pointMap '' S) :=
  SoftSet.ext_iff_apply.mpr fun e' ↦ by
    obtain ⟨e, rfl⟩ := hf e'
    ext y
    simp

end ImageAndPreimage

/-! ### Bijective soft functions and inverses -/

section Bijective

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- A soft function `f` is **bijective** if both `f.pointMap` and `f.paramMap` are bijective. -/
def Bijective (f : SoftMap Z E Y E') : Prop :=
  Function.Bijective f.pointMap ∧ Function.Bijective f.paramMap

/-- Definitional unfolding of `SoftMap.Bijective`. -/
theorem bijective_def (f : SoftMap Z E Y E') :
    f.Bijective = (Function.Bijective f.pointMap ∧ Function.Bijective f.paramMap) := rfl

theorem bijective_iff {f : SoftMap Z E Y E'} :
    f.Bijective ↔ Function.Bijective f.pointMap ∧ Function.Bijective f.paramMap := Iff.rfl

/-- A bijective soft function induces a bijection on soft points. -/
theorem Bijective.toPointMap {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    Function.Bijective f.toPointMap := by
  refine ⟨fun p q h ↦ ?_, fun q ↦ ?_⟩
  · have h' := SoftPoint.ext_iff.mp h
    exact SoftPoint.ext (hf.1.1 h'.1) (hf.2.1 h'.2)
  · obtain ⟨z, hz⟩ := hf.1.2 q.point
    obtain ⟨e, he⟩ := hf.2.2 q.param
    exact ⟨⟨z, e⟩, SoftPoint.ext hz he⟩

/-- When `Z` and `E` are nonempty, `f.Bijective` is equivalent to bijectivity of `f.toPointMap`. -/
theorem bijective_iff_toPointMap [Nonempty Z] [Nonempty E] {f : SoftMap Z E Y E'} :
    f.Bijective ↔ Function.Bijective f.toPointMap := by
  refine ⟨Bijective.toPointMap, fun h ↦ ⟨⟨fun z₁ z₂ hz ↦ ?_, fun y ↦ ?_⟩,
      ⟨fun e₁ e₂ he ↦ ?_, fun e' ↦ ?_⟩⟩⟩
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    have hp : f.toPointMap ⟨z₁, e₀⟩ = f.toPointMap ⟨z₂, e₀⟩ := SoftPoint.ext hz rfl
    exact (SoftPoint.ext_iff.mp (h.1 hp)).1
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    obtain ⟨p, hp⟩ := h.2 ⟨y, f.paramMap e₀⟩
    exact ⟨p.point, (SoftPoint.ext_iff.mp hp).1⟩
  · obtain ⟨z₀⟩ := ‹Nonempty Z›
    have hp : f.toPointMap ⟨z₀, e₁⟩ = f.toPointMap ⟨z₀, e₂⟩ := SoftPoint.ext rfl he
    exact (SoftPoint.ext_iff.mp (h.1 hp)).2
  · obtain ⟨z₀⟩ := ‹Nonempty Z›
    obtain ⟨p, hp⟩ := h.2 ⟨f.pointMap z₀, e'⟩
    exact ⟨p.param, (SoftPoint.ext_iff.mp hp).2⟩

@[simp] theorem bijective_id : (SoftMap.id Z E).Bijective :=
  ⟨Function.bijective_id, Function.bijective_id⟩

/-- Composition of bijective soft functions is bijective. -/
theorem Bijective.comp {g : SoftMap Y E' W E''} {f : SoftMap Z E Y E'}
    (hg : g.Bijective) (hf : f.Bijective) : (g.comp f).Bijective :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- A bijective soft function preserves soft complements under `SoftMap.image`. -/
theorem image_compl_of_bijective {f : SoftMap Z E Y E'} (hf : f.Bijective) (A : SoftSet Z E) :
    f.image Aᶜ = (f.image A)ᶜ :=
  SoftSet.toPointSet_injective (by simp [Set.image_compl_eq hf.toPointMap])

/-- For a bijective soft function `f`, `f.image (f.preimage B) = B`. -/
theorem image_preimage_of_bijective {f : SoftMap Z E Y E'} (hf : f.Bijective) (B : SoftSet Y E') :
    f.image (f.preimage B) = B :=
  SoftSet.toPointSet_injective (by simp [hf.toPointMap.surjective.image_preimage])

/-- For a bijective soft function `f`, `f.preimage (f.image A) = A`. -/
theorem preimage_image_of_bijective {f : SoftMap Z E Y E'} (hf : f.Bijective) (A : SoftSet Z E) :
    f.preimage (f.image A) = A :=
  SoftSet.toPointSet_injective (by simp [hf.toPointMap.injective.preimage_image])

/-- The inverse soft function `f.symm hf : SoftMap Y E' Z E` of a bijective soft function `f`. -/
noncomputable def symm (f : SoftMap Z E Y E') (hf : f.Bijective) : SoftMap Y E' Z E where
  pointMap := (Equiv.ofBijective f.pointMap hf.1).symm
  paramMap := (Equiv.ofBijective f.paramMap hf.2).symm

/-- The inverse of a bijective soft function is bijective. -/
theorem Bijective.symm {f : SoftMap Z E Y E'} (hf : f.Bijective) : (f.symm hf).Bijective :=
  ⟨(Equiv.ofBijective f.pointMap hf.1).symm.bijective,
    (Equiv.ofBijective f.paramMap hf.2).symm.bijective⟩

@[simp] theorem pointMap_symm_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (y : Y) :
    f.pointMap ((f.symm hf).pointMap y) = y :=
  (Equiv.ofBijective f.pointMap hf.1).apply_symm_apply y

@[simp] theorem symm_pointMap_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (z : Z) :
    (f.symm hf).pointMap (f.pointMap z) = z :=
  (Equiv.ofBijective f.pointMap hf.1).symm_apply_apply z

@[simp] theorem paramMap_symm_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (e' : E') :
    f.paramMap ((f.symm hf).paramMap e') = e' :=
  (Equiv.ofBijective f.paramMap hf.2).apply_symm_apply e'

@[simp] theorem symm_paramMap_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (e : E) :
    (f.symm hf).paramMap (f.paramMap e) = e :=
  (Equiv.ofBijective f.paramMap hf.2).symm_apply_apply e

@[simp] theorem comp_symm {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    f.comp (f.symm hf) = SoftMap.id Y E' := by
  ext <;> simp

@[simp] theorem symm_comp {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    (f.symm hf).comp f = SoftMap.id Z E := by
  ext <;> simp

/-- `f.toPointMap ((f.symm hf).toPointMap q) = q` for a bijective soft function `f`. -/
theorem toPointMap_symm_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (q : SoftPoint Y E') :
    f.toPointMap ((f.symm hf).toPointMap q) = q :=
  SoftPoint.ext (pointMap_symm_apply hf q.point) (paramMap_symm_apply hf q.param)

/-- `(f.symm hf).toPointMap (f.toPointMap p) = p` for a bijective soft function `f`. -/
theorem symm_toPointMap_apply {f : SoftMap Z E Y E'} (hf : f.Bijective) (p : SoftPoint Z E) :
    (f.symm hf).toPointMap (f.toPointMap p) = p :=
  SoftPoint.ext (symm_pointMap_apply hf p.point) (symm_paramMap_apply hf p.param)

/-- For a bijective soft function `f`, the image under `f.symm hf` equals `f.preimage`. -/
theorem image_symm_eq_preimage {f : SoftMap Z E Y E'} (hf : f.Bijective) (B : SoftSet Y E') :
    (f.symm hf).image B = f.preimage B := by
  calc (f.symm hf).image B
      = (f.symm hf).image (f.image (f.preimage B)) := by rw [image_preimage_of_bijective hf]
    _ = ((f.symm hf).comp f).image (f.preimage B) := by rw [← image_comp]
    _ = f.preimage B := by rw [symm_comp, image_id]

/-- For a bijective soft function `f`, the preimage under `f.symm hf` equals `f.image`. -/
theorem preimage_symm_eq_image {f : SoftMap Z E Y E'} (hf : f.Bijective) (A : SoftSet Z E) :
    (f.symm hf).preimage A = f.image A := by
  calc (f.symm hf).preimage A
      = (f.symm hf).preimage (f.preimage (f.image A)) := by rw [preimage_image_of_bijective hf]
    _ = (f.comp (f.symm hf)).preimage (f.image A) := by rw [← preimage_comp]
    _ = f.image A := by rw [comp_symm, preimage_id]

end Bijective

/-! ### Soft continuity, soft open maps, and soft homeomorphisms -/

section ContinuityAndOpenMap

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- A soft function `f : SoftMap Z E Y E'` is **soft continuous** from `τ` to `σ` if the soft
preimage of every `σ`-open soft set is `τ`-open. -/
def IsContinuous (τ : SoftTopology Z E) (σ : SoftTopology Y E') (f : SoftMap Z E Y E') : Prop :=
  ∀ U, σ.IsOpen U → τ.IsOpen (f.preimage U)

/-- Definitional unfolding of `SoftMap.IsContinuous`. -/
theorem isContinuous_def (τ : SoftTopology Z E) (σ : SoftTopology Y E')
    (f : SoftMap Z E Y E') :
    f.IsContinuous τ σ = ∀ U, σ.IsOpen U → τ.IsOpen (f.preimage U) := rfl

theorem isContinuous_iff {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsContinuous τ σ ↔ ∀ U, σ.IsOpen U → τ.IsOpen (f.preimage U) := Iff.rfl

/-- The soft preimage of a `σ`-open soft set under a soft continuous map is `τ`-open. -/
theorem IsContinuous.isOpen_preimage {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) {U : SoftSet Y E'} (hU : σ.IsOpen U) :
    τ.IsOpen (f.preimage U) := hf U hU

/-- Soft continuity is equivalent to preserving soft closedness under soft preimage. -/
theorem isContinuous_iff_isClosed_preimage {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsContinuous τ σ ↔ ∀ F, σ.IsClosed F → τ.IsClosed (f.preimage F) := by
  refine ⟨fun hf F hF ↦ ?_, fun hf U hU ↦ ?_⟩
  · rw [← SoftTopology.isOpen_compl_iff, ← preimage_compl]
    exact hf Fᶜ ((σ.isOpen_compl_iff).mpr hF)
  · rw [← σ.isClosed_compl_iff] at hU
    have hc := hf Uᶜ hU
    rw [preimage_compl, τ.isClosed_compl_iff] at hc
    exact hc

/-- The soft preimage of a `σ`-closed soft set under a soft continuous map is `τ`-closed. -/
theorem IsContinuous.isClosed_preimage {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) {F : SoftSet Y E'} (hF : σ.IsClosed F) :
    τ.IsClosed (f.preimage F) :=
  isContinuous_iff_isClosed_preimage.mp hf F hF

/-- Soft continuity of `f` from `τ` to `σ` is equivalent to continuity of `f.toPointMap` between
the associated crisp topologies `τ.toTopologicalSpace` and `σ.toTopologicalSpace`. -/
theorem isContinuous_iff_continuous_toPointMap {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsContinuous τ σ ↔
      @Continuous _ _ τ.toTopologicalSpace σ.toTopologicalSpace f.toPointMap := by
  rw [@continuous_def _ _ τ.toTopologicalSpace σ.toTopologicalSpace]
  refine ⟨fun hf S hS ↦ ?_, fun hc U hU ↦ ?_⟩
  · have hopen := hf (SoftSet.ofPointSet S) ((SoftTopology.isOpen_toTopologicalSpace_iff σ).mp hS)
    rw [← SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff τ, toPointSet_preimage,
      SoftSet.toPointSet_ofPointSet] at hopen
    exact hopen
  · have hopen := hc U.toPointSet ((SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff σ).mpr hU)
    rw [← toPointSet_preimage, SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff τ] at hopen
    exact hopen

@[simp] theorem isContinuous_id (τ : SoftTopology Z E) : (SoftMap.id Z E).IsContinuous τ τ :=
  fun _ hU ↦ by simpa using hU

/-- The identity soft function is continuous from `τ₁` to `τ₂` iff `τ₂ ≤ τ₁`. -/
theorem isContinuous_id_iff_le {τ₁ τ₂ : SoftTopology Z E} :
    (SoftMap.id Z E).IsContinuous τ₁ τ₂ ↔ τ₂ ≤ τ₁ := by
  simp [isContinuous_iff, SoftTopology.le_iff]

/-- Composition of soft continuous functions is soft continuous. -/
theorem IsContinuous.comp {τ₁ : SoftTopology Z E} {τ₂ : SoftTopology Y E'}
    {τ₃ : SoftTopology W E''} {g : SoftMap Y E' W E''} {f : SoftMap Z E Y E'}
    (hg : g.IsContinuous τ₂ τ₃) (hf : f.IsContinuous τ₁ τ₂) :
    (g.comp f).IsContinuous τ₁ τ₃ := fun U hU ↦ by
  rw [preimage_comp]; exact hf _ (hg _ hU)

/-- A soft continuous function `f` induces a continuous map `f.pointMap` between the slice crisp
topologies `τ.sliceTopology e` and `σ.sliceTopology (f.paramMap e)`. -/
theorem IsContinuous.continuous_sliceTopology {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) (e : E) :
    @Continuous _ _ (τ.sliceTopology e) (σ.sliceTopology (f.paramMap e)) f.pointMap := by
  rw [@continuous_def _ _ (τ.sliceTopology e) (σ.sliceTopology (f.paramMap e))]
  intro S hS
  rcases (SoftTopology.isOpen_sliceTopology_iff σ (f.paramMap e)).mp hS with ⟨U, hU, rfl⟩
  exact (SoftTopology.isOpen_sliceTopology_iff τ e).mpr ⟨f.preimage U, hf U hU, rfl⟩

/-- Soft continuity is equivalent to `f.image (τ.closure A) ≤ σ.closure (f.image A)` for every
soft set `A`. -/
theorem isContinuous_iff_image_closure_le {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsContinuous τ σ ↔ ∀ A, f.image (τ.closure A) ≤ σ.closure (f.image A) := by
  refine ⟨fun hf A ↦ ?_, fun hcl ↦ isContinuous_iff_isClosed_preimage.mpr fun F hF ↦ ?_⟩
  · rw [image_le_iff]
    exact SoftTopology.closure_minimal ((f.le_preimage_image A).trans
      (f.preimage_mono (σ.le_closure (f.image A))))
      (hf.isClosed_preimage (σ.isClosed_closure (f.image A)))
  · have hle : τ.closure (f.preimage F) ≤ f.preimage F := by
      rw [← image_le_iff]
      refine (hcl (f.preimage F)).trans ?_
      exact SoftTopology.closure_minimal (f.image_preimage_le F) hF
    have heq : τ.closure (f.preimage F) = f.preimage F :=
      le_antisymm hle (τ.le_closure (f.preimage F))
    exact (τ.closure_eq_iff_isClosed).mp heq

/-- Every soft function out of the discrete soft topology `⊤` is soft continuous. -/
theorem isContinuous_discrete (σ : SoftTopology Y E') (f : SoftMap Z E Y E') :
    f.IsContinuous ⊤ σ := fun _ _ ↦ SoftTopology.top_isOpen _

/-- Every soft function into the indiscrete soft topology `⊥` is soft continuous. -/
theorem isContinuous_indiscrete (τ : SoftTopology Z E) (f : SoftMap Z E Y E') :
    f.IsContinuous τ ⊥ := by
  rintro U hU
  rcases SoftTopology.bot_isOpen_iff.mp hU with rfl | rfl <;>
    simp [τ.isOpen_bot, τ.isOpen_top]

/-- The soft image of a `τ`-dense soft set under a soft continuous map with surjective `toPointMap`
is `σ`-dense. -/
theorem IsContinuous.isDense_image {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsContinuous τ σ) (hsurj : Function.Surjective f.toPointMap)
    {D : SoftSet Z E} (hD : τ.IsDense D) : σ.IsDense (f.image D) := by
  rw [SoftTopology.isDense_iff_closure_eq_top] at hD ⊢
  have htop : f.image ⊤ = ⊤ := SoftSet.toPointSet_injective (by simp [hsurj.range_eq])
  refine top_le_iff.mp ?_
  calc (⊤ : SoftSet Y E') = f.image (τ.closure D) := by rw [hD, htop]
    _ ≤ σ.closure (f.image D) := isContinuous_iff_image_closure_le.mp hf D

/-- A soft function `f : SoftMap Z E Y E'` is **soft open** from `τ` to `σ` if the soft image
of every `τ`-open soft set is `σ`-open. -/
def IsOpenMap (τ : SoftTopology Z E) (σ : SoftTopology Y E') (f : SoftMap Z E Y E') : Prop :=
  ∀ U, τ.IsOpen U → σ.IsOpen (f.image U)

/-- Definitional unfolding of `SoftMap.IsOpenMap`. -/
theorem isOpenMap_def (τ : SoftTopology Z E) (σ : SoftTopology Y E') (f : SoftMap Z E Y E') :
    f.IsOpenMap τ σ = ∀ U, τ.IsOpen U → σ.IsOpen (f.image U) := rfl

theorem isOpenMap_iff {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'} :
    f.IsOpenMap τ σ ↔ ∀ U, τ.IsOpen U → σ.IsOpen (f.image U) := Iff.rfl

/-- The soft image of a `τ`-open soft set under a soft open map is `σ`-open. -/
theorem IsOpenMap.isOpen_image {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsOpenMap τ σ) {U : SoftSet Z E} (hU : τ.IsOpen U) :
    σ.IsOpen (f.image U) := hf U hU

/-- Soft openness of `f` from `τ` to `σ` is equivalent to `_root_.IsOpenMap f.toPointMap` between
`τ.toTopologicalSpace` and `σ.toTopologicalSpace`. -/
theorem isOpenMap_iff_isOpenMap_toPointMap {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsOpenMap τ σ ↔
      @_root_.IsOpenMap _ _ τ.toTopologicalSpace σ.toTopologicalSpace f.toPointMap := by
  refine ⟨fun hf S hS ↦ ?_, fun ho U hU ↦ ?_⟩
  · have hopen := hf (SoftSet.ofPointSet S) ((SoftTopology.isOpen_toTopologicalSpace_iff τ).mp hS)
    rw [← SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff σ, toPointSet_image,
      SoftSet.toPointSet_ofPointSet] at hopen
    exact hopen
  · have hopen := ho U.toPointSet ((SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU)
    rw [← toPointSet_image, SoftTopology.isOpen_toTopologicalSpace_toPointSet_iff σ] at hopen
    exact hopen

@[simp] theorem isOpenMap_id (τ : SoftTopology Z E) : (SoftMap.id Z E).IsOpenMap τ τ :=
  fun _ hU ↦ by simpa using hU

/-- The identity soft function is soft open from `τ₁` to `τ₂` iff `τ₁ ≤ τ₂`. -/
theorem isOpenMap_id_iff_le {τ₁ τ₂ : SoftTopology Z E} :
    (SoftMap.id Z E).IsOpenMap τ₁ τ₂ ↔ τ₁ ≤ τ₂ := by
  simp [isOpenMap_iff, SoftTopology.le_iff]

/-- Composition of soft open maps is a soft open map. -/
theorem IsOpenMap.comp {τ₁ : SoftTopology Z E} {τ₂ : SoftTopology Y E'}
    {τ₃ : SoftTopology W E''} {g : SoftMap Y E' W E''} {f : SoftMap Z E Y E'}
    (hg : g.IsOpenMap τ₂ τ₃) (hf : f.IsOpenMap τ₁ τ₂) :
    (g.comp f).IsOpenMap τ₁ τ₃ := fun U hU ↦ by
  rw [image_comp]; exact hg _ (hf _ hU)

/-- For a bijective soft function `f`, soft openness is equivalent to mapping `τ`-closed soft sets
to `σ`-closed soft sets. -/
theorem isOpenMap_iff_isClosedMap_of_bijective {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    f.IsOpenMap τ σ ↔ ∀ F, τ.IsClosed F → σ.IsClosed (f.image F) := by
  refine ⟨fun ho F hF ↦ ?_, fun hc U hU ↦ ?_⟩
  · rw [← σ.isOpen_compl_iff, ← image_compl_of_bijective hf]
    exact ho Fᶜ ((τ.isOpen_compl_iff).mpr hF)
  · rw [← τ.isClosed_compl_iff] at hU
    have hcl := hc Uᶜ hU
    rw [image_compl_of_bijective hf, σ.isClosed_compl_iff] at hcl
    exact hcl

end ContinuityAndOpenMap

/-! ### Soft homeomorphisms -/

section Homeomorph

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- A soft function `f : SoftMap Z E Y E'` is a **soft homeomorphism** between `τ` and `σ` if it
is soft continuous, soft open, and bijective. -/
def IsHomeomorph (τ : SoftTopology Z E) (σ : SoftTopology Y E') (f : SoftMap Z E Y E') : Prop :=
  f.IsContinuous τ σ ∧ f.IsOpenMap τ σ ∧ f.Bijective

/-- Definitional unfolding of `SoftMap.IsHomeomorph`. -/
theorem isHomeomorph_def (τ : SoftTopology Z E) (σ : SoftTopology Y E')
    (f : SoftMap Z E Y E') :
    f.IsHomeomorph τ σ = (f.IsContinuous τ σ ∧ f.IsOpenMap τ σ ∧ f.Bijective) := rfl

theorem isHomeomorph_iff {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} :
    f.IsHomeomorph τ σ ↔ f.IsContinuous τ σ ∧ f.IsOpenMap τ σ ∧ f.Bijective := Iff.rfl

/-- A soft homeomorphism is soft continuous. -/
theorem IsHomeomorph.isContinuous {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) : f.IsContinuous τ σ := hf.1

/-- A soft homeomorphism is a soft open map. -/
theorem IsHomeomorph.isOpenMap {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) : f.IsOpenMap τ σ := hf.2.1

/-- A soft homeomorphism is bijective. -/
theorem IsHomeomorph.bijective {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) : f.Bijective := hf.2.2

/-- A soft homeomorphism induces a crisp homeomorphism `f.toPointMap` on soft points. -/
theorem IsHomeomorph.toPointMap {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) :
    @_root_.IsHomeomorph _ _ τ.toTopologicalSpace σ.toTopologicalSpace f.toPointMap := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  exact ⟨isContinuous_iff_continuous_toPointMap.mp hf.isContinuous,
    isOpenMap_iff_isOpenMap_toPointMap.mp hf.isOpenMap, hf.bijective.toPointMap⟩

/-- For a bijective soft function `f`, soft homeomorphism from `τ` to `σ` is equivalent to crisp
homeomorphism of `f.toPointMap` from `τ.toTopologicalSpace` to `σ.toTopologicalSpace`. -/
theorem isHomeomorph_iff_isHomeomorph_toPointMap {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    f.IsHomeomorph τ σ ↔
      @_root_.IsHomeomorph _ _ τ.toTopologicalSpace σ.toTopologicalSpace f.toPointMap := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  rw [isHomeomorph_iff, isContinuous_iff_continuous_toPointMap, isOpenMap_iff_isOpenMap_toPointMap]
  exact ⟨fun ⟨hc, ho, _⟩ ↦ ⟨hc, ho, hf.toPointMap⟩, fun ⟨hc, ho, _⟩ ↦ ⟨hc, ho, hf⟩⟩

/-- When `Z` and `E` are nonempty, soft homeomorphism is unconditionally equivalent to crisp
homeomorphism of `f.toPointMap`. -/
theorem isHomeomorph_iff_isHomeomorph_toPointMap_of_nonempty [Nonempty Z] [Nonempty E]
    {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'} :
    f.IsHomeomorph τ σ ↔
      @_root_.IsHomeomorph _ _ τ.toTopologicalSpace σ.toTopologicalSpace f.toPointMap := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  rw [isHomeomorph_iff, isContinuous_iff_continuous_toPointMap, isOpenMap_iff_isOpenMap_toPointMap,
    bijective_iff_toPointMap]
  exact ⟨fun ⟨hc, ho, hb⟩ ↦ ⟨hc, ho, hb⟩, fun ⟨hc, ho, hb⟩ ↦ ⟨hc, ho, hb⟩⟩

/-- A bijective soft function `f` is a soft homeomorphism iff both `f` and `f.symm hf` are soft
continuous. -/
theorem isHomeomorph_iff_isContinuous_symm {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.Bijective) :
    f.IsHomeomorph τ σ ↔ f.IsContinuous τ σ ∧ (f.symm hf).IsContinuous σ τ := by
  refine ⟨fun h ↦ ⟨h.isContinuous, fun U hU ↦ ?_⟩, fun ⟨hc, hinv⟩ ↦ ⟨hc, fun U hU ↦ ?_, hf⟩⟩
  · rw [preimage_symm_eq_image]; exact h.isOpenMap U hU
  · rw [← preimage_symm_eq_image hf]; exact hinv U hU

/-- The identity soft function is a soft homeomorphism between `τ₁` and `τ₂` iff `τ₁ = τ₂`. -/
theorem isHomeomorph_id_iff {τ₁ τ₂ : SoftTopology Z E} :
    (SoftMap.id Z E).IsHomeomorph τ₁ τ₂ ↔ τ₁ = τ₂ := by
  rw [isHomeomorph_iff, isContinuous_id_iff_le, isOpenMap_id_iff_le]
  simp [le_antisymm_iff, and_comm]

@[simp] theorem isHomeomorph_id (τ : SoftTopology Z E) : (SoftMap.id Z E).IsHomeomorph τ τ :=
  isHomeomorph_id_iff.mpr rfl

/-- The inverse of a soft homeomorphism is a soft homeomorphism. -/
theorem IsHomeomorph.symm {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) :
    (f.symm hf.bijective).IsHomeomorph σ τ := by
  refine ⟨fun U hU ↦ ?_, fun V hV ↦ ?_, hf.bijective.symm⟩
  · rw [preimage_symm_eq_image]; exact hf.isOpenMap U hU
  · rw [image_symm_eq_preimage]; exact hf.isContinuous V hV

/-- Composition of soft homeomorphisms is a soft homeomorphism. -/
theorem IsHomeomorph.comp {τ₁ : SoftTopology Z E} {τ₂ : SoftTopology Y E'}
    {τ₃ : SoftTopology W E''} {g : SoftMap Y E' W E''} {f : SoftMap Z E Y E'}
    (hg : g.IsHomeomorph τ₂ τ₃) (hf : f.IsHomeomorph τ₁ τ₂) :
    (g.comp f).IsHomeomorph τ₁ τ₃ :=
  ⟨hg.isContinuous.comp hf.isContinuous, hg.isOpenMap.comp hf.isOpenMap,
    hg.bijective.comp hf.bijective⟩

/-- A soft homeomorphism preserves soft interiors. -/
theorem IsHomeomorph.image_interior {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) (A : SoftSet Z E) :
    f.image (τ.interior A) = σ.interior (f.image A) := by
  apply SoftSet.toPointSet_injective
  rw [toPointSet_image, SoftTopology.toPointSet_interior, SoftTopology.toPointSet_interior,
    toPointSet_image]
  exact @_root_.IsHomeomorph.image_interior _ _ τ.toTopologicalSpace σ.toTopologicalSpace _
    hf.toPointMap A.toPointSet

/-- A soft homeomorphism preserves soft closures. -/
theorem IsHomeomorph.image_closure {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) (A : SoftSet Z E) :
    f.image (τ.closure A) = σ.closure (f.image A) := by
  apply SoftSet.toPointSet_injective
  rw [toPointSet_image, SoftTopology.toPointSet_closure, SoftTopology.toPointSet_closure,
    toPointSet_image]
  exact @_root_.IsHomeomorph.image_closure _ _ τ.toTopologicalSpace σ.toTopologicalSpace _
    hf.toPointMap A.toPointSet

/-- A soft homeomorphism preserves soft density. -/
theorem IsHomeomorph.isDense_image_iff {τ : SoftTopology Z E} {σ : SoftTopology Y E'}
    {f : SoftMap Z E Y E'} (hf : f.IsHomeomorph τ σ) {D : SoftSet Z E} :
    σ.IsDense (f.image D) ↔ τ.IsDense D := by
  rw [SoftTopology.isDense_iff_closure_eq_top, SoftTopology.isDense_iff_closure_eq_top,
    ← hf.image_closure D]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre := congrArg f.preimage h
    rw [preimage_image_of_bijective hf.bijective, preimage_top] at hpre
    exact hpre
  · rw [h, ← compl_bot, image_compl_of_bijective hf.bijective, image_bot, compl_bot]

end Homeomorph

end SoftMap

/-! ### Pushforward soft topology -/

namespace SoftTopology

section Coinduced

variable {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
  {W : Type u₃} {E'' : Type v₃}

/-- The **coinduced** (pushforward) soft topology `coinduced f τ'` on `(Z, E)` induced by a soft
function `f : SoftMap Y E' Z E` from a soft topology `τ'` on `(Y, E')`, whose open soft sets are
those `U` with `τ'.IsOpen (f.preimage U)`. -/
def coinduced (f : SoftMap Y E' Z E) (τ' : SoftTopology Y E') : SoftTopology Z E where
  IsOpen U := τ'.IsOpen (f.preimage U)
  isOpen_bot := by rw [SoftMap.preimage_bot]; exact τ'.isOpen_bot
  isOpen_top := by rw [SoftMap.preimage_top]; exact τ'.isOpen_top
  isOpen_inter hU hV := by rw [SoftMap.preimage_inf]; exact τ'.isOpen_inter hU hV
  isOpen_sSup hS := by
    rw [SoftMap.preimage_sSup]
    exact τ'.isOpen_sSup (Set.forall_mem_image.mpr hS)

@[simp] theorem coinduced.isOpen_iff (f : SoftMap Y E' Z E) (τ' : SoftTopology Y E')
    {U : SoftSet Z E} : (coinduced f τ').IsOpen U ↔ τ'.IsOpen (f.preimage U) := Iff.rfl

@[simp] theorem coinduced.isClosed_iff (f : SoftMap Y E' Z E) (τ' : SoftTopology Y E')
    {F : SoftSet Z E} : (coinduced f τ').IsClosed F ↔ τ'.IsClosed (f.preimage F) := by
  rw [← isOpen_compl_iff, coinduced.isOpen_iff, SoftMap.preimage_compl, isOpen_compl_iff]

/-- When `f` is bijective, a soft set `U` is open in `coinduced f τ'` if and only if `U = f.image V`
for some `τ'`-open soft set `V`. -/
theorem coinduced.isOpen_iff_exists_image {f : SoftMap Y E' Z E} (hf : f.Bijective)
    (τ' : SoftTopology Y E') {U : SoftSet Z E} :
    (coinduced f τ').IsOpen U ↔ ∃ V, τ'.IsOpen V ∧ U = f.image V := by
  rw [coinduced.isOpen_iff]
  refine ⟨fun h ↦ ⟨f.preimage U, h, (SoftMap.image_preimage_of_bijective hf U).symm⟩, ?_⟩
  rintro ⟨V, hV, rfl⟩
  rwa [SoftMap.preimage_image_of_bijective hf]

/-- Universal property of `SoftTopology.coinduced`: `τ ≤ coinduced f τ'` iff `f` is soft
continuous from `τ'` to `τ`. -/
theorem le_coinduced_iff {f : SoftMap Y E' Z E} {τ' : SoftTopology Y E'}
    {τ : SoftTopology Z E} : τ ≤ coinduced f τ' ↔ f.IsContinuous τ' τ := Iff.rfl

/-- `f` is soft continuous from `τ'` into `coinduced f τ'`. -/
theorem isContinuous_coinduced (f : SoftMap Y E' Z E) (τ' : SoftTopology Y E') :
    f.IsContinuous τ' (coinduced f τ') := fun _ h ↦ h

/-- A bijective soft function `f` is a soft homeomorphism from `τ'` to `coinduced f τ'`. -/
theorem isHomeomorph_coinduced {f : SoftMap Y E' Z E} (hf : f.Bijective)
    (τ' : SoftTopology Y E') : f.IsHomeomorph τ' (coinduced f τ') :=
  ⟨isContinuous_coinduced f τ', fun V hV ↦
    (coinduced.isOpen_iff_exists_image hf τ').mpr ⟨V, hV, rfl⟩, hf⟩

/-- `toTopologicalSpace` commutes with `coinduced`. -/
theorem toTopologicalSpace_coinduced (f : SoftMap Y E' Z E) (τ' : SoftTopology Y E') :
    (coinduced f τ').toTopologicalSpace = τ'.toTopologicalSpace.coinduced f.toPointMap := by
  ext S
  rw [isOpen_toTopologicalSpace_iff, coinduced.isOpen_iff,
    _root_.isOpen_coinduced, ← isOpen_toTopologicalSpace_toPointSet_iff τ',
    SoftMap.toPointSet_preimage, SoftSet.toPointSet_ofPointSet]

@[simp] theorem coinduced_id (τ : SoftTopology Z E) : coinduced (SoftMap.id Z E) τ = τ :=
  ext_iff_isOpen.mpr fun U ↦ by simp

/-- Functoriality of `SoftTopology.coinduced` under composition. -/
theorem coinduced_comp (g : SoftMap Z E W E'') (f : SoftMap Y E' Z E)
    (τ' : SoftTopology Y E') : coinduced (g.comp f) τ' = coinduced g (coinduced f τ') :=
  ext_iff_isOpen.mpr fun U ↦ by simp [SoftMap.preimage_comp]

/-- Monotonicity of `SoftTopology.coinduced` in the source soft topology. -/
@[mono, gcongr] theorem coinduced_mono (f : SoftMap Y E' Z E) {τ₁ τ₂ : SoftTopology Y E'}
    (h : τ₁ ≤ τ₂) : coinduced f τ₁ ≤ coinduced f τ₂ :=
  fun _ hU ↦ h _ hU

@[simp] theorem coinduced_top (f : SoftMap Y E' Z E) :
    coinduced f (⊤ : SoftTopology Y E') = ⊤ :=
  ext_iff_isOpen.mpr fun _ ↦ by simp

/-- `SoftTopology.coinduced` preserves binary meets. -/
theorem coinduced_inf (f : SoftMap Y E' Z E) (τ₁ τ₂ : SoftTopology Y E') :
    coinduced f (τ₁ ⊓ τ₂) = coinduced f τ₁ ⊓ coinduced f τ₂ :=
  ext_iff_isOpen.mpr fun _ ↦ by simp

/-- `SoftTopology.coinduced` preserves arbitrary infima. -/
theorem coinduced_sInf (f : SoftMap Y E' Z E) (S : Set (SoftTopology Y E')) :
    coinduced f (sInf S) = sInf (coinduced f '' S) :=
  ext_iff_isOpen.mpr fun U ↦ by simp

end Coinduced

end SoftTopology
