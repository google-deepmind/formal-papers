module

public import PaperLib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Constructions.DoubleAlong.Basic

import PaperLib.Topology.Maps.Proper
import TauCeti.Topology.Constructions.DoubleAlong.Models
import TauCeti.Topology.Constructions.DoubleAlong.Separation

/-!
# Functoriality, Separation Hierarchy, and Connectedness of Topological Doubles

This module extends `TauCeti.Topology.Constructions.DoubleAlong.*` with pair functoriality,
gluing-locus coarsening quotients, sharp separation and connectedness equivalences, local
compactness and metrizability inheritance, and a cofinite-topology separation witness on
`TauCeti.DoubleAlong A`:

1. **Pair functoriality and coarsening**: continuous pair pushforwards `PaperLib.DoubleAlong.map`
   satisfying identity, composition, `fold`, and `swap` intertwining laws, compatibility with
   upstream pair homeomorphisms `TauCeti.DoubleAlong.congr`, and nested gluing-locus coarsening
   maps `PaperLib.DoubleAlong.coarsen` (surjective quotient maps with finite fibers, upgrading to
   closed proper maps when the coarser locus is closed).
2. **Separation, local compactness, and metrizability hierarchy**: unconditional `T₁` equivalence
   (`PaperLib.DoubleAlong.t1Space_iff`), sharp closed-locus `T₃` and `T₄` equivalences
   (`PaperLib.DoubleAlong.t3Space_iff`, `PaperLib.DoubleAlong.t4Space_iff`), and inheritance of
   `NormalSpace`, `WeaklyLocallyCompactSpace`, `LocallyCompactSpace`, and `MetrizableSpace` along
   closed gluing loci.
3. **Connectedness and path-connectedness equivalences**: without any closedness assumption on `A`,
   `TauCeti.DoubleAlong A` over a connected (respectively, path-connected) space `X` is connected
   (respectively, path-connected) if and only if `A.Nonempty`.
4. **Strictness between `T₁` and `T₂`**: on `WithTopology ℕ .cofinite` along the non-closed subset
   `{n | Even (WithTopology.ofTopology n)}`, `TauCeti.DoubleAlong A` is both `T₁` and connected,
   yet not Hausdorff.

## Main declarations

* `PaperLib.DoubleAlong.map`, `PaperLib.DoubleAlong.map_def`, `PaperLib.DoubleAlong.map_inl`,
  `PaperLib.DoubleAlong.map_inr`, `PaperLib.DoubleAlong.map_unique`, `PaperLib.DoubleAlong.map_id`,
  `PaperLib.DoubleAlong.map_comp`, `PaperLib.DoubleAlong.fold_map`,
  `PaperLib.DoubleAlong.swap_map`, `PaperLib.DoubleAlong.toContinuousMap_congr`,
  `PaperLib.DoubleAlong.congr_apply_eq_map`: pair functoriality, equivariance, and compatibility
  with `TauCeti.DoubleAlong.congr`.
* `PaperLib.DoubleAlong.coarsen`, `PaperLib.DoubleAlong.coarsen_def`,
  `PaperLib.DoubleAlong.coarsen_inl`, `PaperLib.DoubleAlong.coarsen_inr`,
  `PaperLib.DoubleAlong.coarsen_comp_quotientMap`, `PaperLib.DoubleAlong.surjective_coarsen`,
  `PaperLib.DoubleAlong.isQuotientMap_coarsen`, `PaperLib.DoubleAlong.finite_fiber_coarsen`,
  `PaperLib.DoubleAlong.isClosedMap_coarsen`, `PaperLib.DoubleAlong.isProperMap_coarsen`,
  `PaperLib.DoubleAlong.isClosedQuotientMap_coarsen`: gluing-locus coarsening quotients and
  properness.
* `PaperLib.DoubleAlong.t1Space`, `PaperLib.DoubleAlong.t1Space_iff`,
  `PaperLib.DoubleAlong.normalSpace`, `PaperLib.DoubleAlong.t3Space`,
  `PaperLib.DoubleAlong.t3Space_iff`, `PaperLib.DoubleAlong.t4Space`,
  `PaperLib.DoubleAlong.t4Space_iff`, `PaperLib.DoubleAlong.weaklyLocallyCompactSpace`,
  `PaperLib.DoubleAlong.locallyCompactSpace`, `PaperLib.DoubleAlong.metrizableSpace`,
  `PaperLib.DoubleAlong.metrizableSpace_of_separableSpace`: separation, local compactness, and
  metrizability hierarchy.
* `PaperLib.DoubleAlong.connectedSpace_iff`, `PaperLib.DoubleAlong.pathConnectedSpace_iff`: sharp
  connectedness and path-connectedness characterizations.
* `PaperLib.DoubleAlong.t1Space_connectedSpace_not_t2Space_cofinite_even`,
  `PaperLib.DoubleAlong.exists_t1Space_connectedSpace_not_t2Space_nontrivial`: cofinite-topology
  `ℕ` witness separating `T₁` and connectedness from Hausdorffness.
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace PaperLib.DoubleAlong

open TauCeti (DoubleAlong)
open TauCeti.DoubleAlong

/-! ### Pair functoriality and gluing-locus coarsening -/

section Functoriality

/-- Pair functoriality of `DoubleAlong`: a continuous map `f : C(X, Y)` mapping `A` into `B`
descends to a continuous map `C(DoubleAlong A, DoubleAlong B)`. -/
@[expose] noncomputable def map {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) :
    C(DoubleAlong A, DoubleAlong B) :=
  desc A ((inl B).comp f) ((inr B).comp f) fun a ↦ (inl_eq_inr_iff B).mpr ⟨rfl, hf a.property⟩

/-- Explicit construction of `PaperLib.DoubleAlong.map` via `TauCeti.DoubleAlong.desc`. -/
theorem map_def {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) :
    map A B f hf =
      desc A ((inl B).comp f) ((inr B).comp f) fun a ↦
          (inl_eq_inr_iff B).mpr ⟨rfl, hf a.property⟩ := by
  rfl

/-- Evaluating `PaperLib.DoubleAlong.map` on the left sheet `inl A x` gives `inl B (f x)`. -/
@[simp, grind =]
theorem map_inl {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) (x : X) :
    map A B f hf (inl A x) = inl B (f x) :=
  desc_inl A ((inl B).comp f) ((inr B).comp f) _ x

/-- Evaluating `PaperLib.DoubleAlong.map` on the right sheet `inr A x` gives `inr B (f x)`. -/
@[simp, grind =]
theorem map_inr {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) (x : X) :
    map A B f hf (inr A x) = inr B (f x) :=
  desc_inr A ((inl B).comp f) ((inr B).comp f) _ x

/-- Universal uniqueness of `PaperLib.DoubleAlong.map`: `map A B f hf` is the unique continuous map
`h : C(DoubleAlong A, DoubleAlong B)` satisfying `h.comp (inl A) = (inl B).comp f` and
`h.comp (inr A) = (inr B).comp f`. -/
theorem map_unique {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f : C(X, Y)} (hf : MapsTo f A B)
    {h : C(DoubleAlong A, DoubleAlong B)}
    (hl : h.comp (inl A) = (inl B).comp f) (hr : h.comp (inr A) = (inr B).comp f) :
    h = map A B f hf :=
  hom_ext A (fun x ↦ (DFunLike.congr_fun hl x).trans (map_inl A B f hf x).symm)
    (fun x ↦ (DFunLike.congr_fun hr x).trans (map_inr A B f hf x).symm)

/-- Functorial identity law for `PaperLib.DoubleAlong.map`. -/
@[simp, grind =]
theorem map_id {X : Type*} [TopologicalSpace X] (A : Set X)
    (hf : MapsTo (ContinuousMap.id X) A A := mapsTo_id A) :
    map A A (ContinuousMap.id X) hf = ContinuousMap.id (DoubleAlong A) :=
  hom_ext A (by simp) (by simp)

/-- Functorial composition law for `PaperLib.DoubleAlong.map`. -/
@[simp, grind =]
theorem map_comp {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] (A : Set X) (B : Set Y) (C : Set Z)
    (f : C(X, Y)) (g : C(Y, Z)) (hf : MapsTo f A B) (hg : MapsTo g B C) :
    (map B C g hg).comp (map A B f hf) = map A C (g.comp f) (hg.comp hf) :=
  hom_ext A (by simp) (by simp)

/-- `PaperLib.DoubleAlong.map` intertwines the fold retractions:
`fold B (map A B f hf z) = f (fold A z)`. -/
@[simp, grind =]
theorem fold_map {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) (z : DoubleAlong A) :
    fold B (map A B f hf z) = f (fold A z) :=
  induction_on A z (by simp) (by simp)

/-- `PaperLib.DoubleAlong.map` is equivariant with respect to the sheet-swapping involutions. -/
@[simp, grind =]
theorem swap_map {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : MapsTo f A B) (z : DoubleAlong A) :
    swap B (map A B f hf z) = map A B f hf (swap A z) :=
  induction_on A z (by simp) (by simp)

/-- Reinterpreting `TauCeti.DoubleAlong.congr e he` as a continuous map agrees with
`PaperLib.DoubleAlong.map` applied to `e.toContinuousMap`. -/
theorem toContinuousMap_congr {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) :
    (congr e he).toContinuousMap = map A B e.toContinuousMap (he ▸ mapsTo_image e A) :=
  hom_ext A (by simp) (by simp)

/-- Evaluating `TauCeti.DoubleAlong.congr e he` agrees with `PaperLib.DoubleAlong.map` applied to
`e.toContinuousMap`. -/
theorem congr_apply_eq_map {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) (z : DoubleAlong A) :
    congr e he z = map A B e.toContinuousMap (he ▸ mapsTo_image e A) z :=
  DFunLike.congr_fun (toContinuousMap_congr e he) z

end Functoriality

section Coarsening

variable {X : Type*} [TopologicalSpace X] {A A' : Set X}

/-- Canonical gluing-locus coarsening map `C(DoubleAlong A, DoubleAlong A')` induced by `A ⊆ A'`. -/
@[expose] noncomputable def coarsen (hAA' : A ⊆ A') : C(DoubleAlong A, DoubleAlong A') :=
  map A A' (ContinuousMap.id X) hAA'

/-- Explicit definition of `PaperLib.DoubleAlong.coarsen`. -/
theorem coarsen_def (hAA' : A ⊆ A') :
    coarsen hAA' = map A A' (ContinuousMap.id X) hAA' := by
  rfl

/-- Evaluating `PaperLib.DoubleAlong.coarsen` on the left sheet `inl A x` gives `inl A' x`. -/
@[simp, grind =]
theorem coarsen_inl (hAA' : A ⊆ A') (x : X) :
    coarsen hAA' (inl A x) = inl A' x :=
  map_inl A A' (ContinuousMap.id X) hAA' x

/-- Evaluating `PaperLib.DoubleAlong.coarsen` on the right sheet `inr A x` gives `inr A' x`. -/
@[simp, grind =]
theorem coarsen_inr (hAA' : A ⊆ A') (x : X) :
    coarsen hAA' (inr A x) = inr A' x :=
  map_inr A A' (ContinuousMap.id X) hAA' x

/-- Postcomposing `quotientMap A` with `coarsen hAA'` recovers `quotientMap A'`. -/
@[simp, grind =]
theorem coarsen_comp_quotientMap (hAA' : A ⊆ A') :
    (coarsen hAA').comp (quotientMap A) = quotientMap A' := by
  ext w
  cases w <;> simp

/-- The gluing-locus coarsening map `coarsen hAA'` is surjective. -/
theorem surjective_coarsen (hAA' : A ⊆ A') : Surjective (coarsen hAA') := by
  intro w
  obtain ⟨s, rfl⟩ := quotientMap_surjective A' w
  exact ⟨quotientMap A s, DFunLike.congr_fun (coarsen_comp_quotientMap hAA') s⟩

/-- The gluing-locus coarsening map `coarsen hAA'` is a topological quotient map. -/
theorem isQuotientMap_coarsen (hAA' : A ⊆ A') : IsQuotientMap (coarsen hAA') := by
  refine isQuotientMap_iff_isClosed.mpr ⟨surjective_coarsen hAA', fun s ↦ ?_⟩
  rw [← (isQuotientMap_quotientMap A').isClosed_preimage,
    ← (isQuotientMap_quotientMap A).isClosed_preimage]
  have hpre : quotientMap A ⁻¹' (coarsen hAA' ⁻¹' s) = quotientMap A' ⁻¹' s := by
    ext w
    cases w <;> simp
  rw [hpre]

/-- Every point-fiber of `coarsen hAA'` is finite (of size at most `2`). -/
theorem finite_fiber_coarsen (hAA' : A ⊆ A') (w : DoubleAlong A') :
    (coarsen hAA' ⁻¹' {w}).Finite := by
  refine ((finite_fiber_quotientMap A' w).image (quotientMap A)).subset fun z hz ↦ ?_
  obtain ⟨s, rfl⟩ := quotientMap_surjective A z
  refine ⟨s, ?_, rfl⟩
  have hcomp : coarsen hAA' (quotientMap A s) = quotientMap A' s :=
    DFunLike.congr_fun (coarsen_comp_quotientMap hAA') s
  rw [mem_preimage, mem_singleton_iff, ← hcomp]
  exact hz

/-- When the coarser gluing locus `A'` is closed in `X`, `coarsen hAA'` is a closed map. -/
theorem isClosedMap_coarsen (hAA' : A ⊆ A') (hA' : IsClosed A') :
    IsClosedMap (coarsen hAA') := by
  intro F hF
  have himg : coarsen hAA' '' F = quotientMap A' '' (quotientMap A ⁻¹' F) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, rfl⟩ := quotientMap_surjective A z
      exact ⟨s, hz, (DFunLike.congr_fun (coarsen_comp_quotientMap hAA') s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨quotientMap A s, hs, DFunLike.congr_fun (coarsen_comp_quotientMap hAA') s⟩
  rw [himg]
  exact isClosedMap_quotientMap A' hA' _ (hF.preimage (quotientMap A).continuous)

/-- When the coarser gluing locus `A'` is closed in `X`, `coarsen hAA'` is a proper map. -/
theorem isProperMap_coarsen (hAA' : A ⊆ A') (hA' : IsClosed A') :
    IsProperMap (coarsen hAA') :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨(coarsen hAA').continuous, isClosedMap_coarsen hAA' hA',
      fun w ↦ (finite_fiber_coarsen hAA' w).isCompact⟩

/-- When the coarser gluing locus `A'` is closed in `X`, `coarsen hAA'` is a closed quotient map. -/
theorem isClosedQuotientMap_coarsen (hAA' : A ⊆ A') (hA' : IsClosed A') :
    IsClosedQuotientMap (coarsen hAA') :=
  (isProperMap_coarsen hAA' hA').isClosedQuotientMap (surjective_coarsen hAA')

end Coarsening

/-! ### Separation, local compactness, and metrizability hierarchy -/

section SeparationHierarchy

private lemma normalSpace_sum {X : Type*} [TopologicalSpace X] [NormalSpace X] :
    NormalSpace (X ⊕ X) where
  normal s t hs ht hst := by
    obtain ⟨U₁, V₁, hU₁, hV₁, hs₁, ht₁, hd₁⟩ :=
      normal_separation (hs.preimage continuous_inl) (ht.preimage continuous_inl)
        (hst.preimage Sum.inl)
    obtain ⟨U₂, V₂, hU₂, hV₂, hs₂, ht₂, hd₂⟩ :=
      normal_separation (hs.preimage continuous_inr) (ht.preimage continuous_inr)
        (hst.preimage Sum.inr)
    refine ⟨Sum.inl '' U₁ ∪ Sum.inr '' U₂, Sum.inl '' V₁ ∪ Sum.inr '' V₂,
      (isOpenMap_inl _ hU₁).union (isOpenMap_inr _ hU₂),
      (isOpenMap_inl _ hV₁).union (isOpenMap_inr _ hV₂), ?_, ?_, ?_⟩
    · rintro (x | x) hx
      · exact Or.inl (mem_image_of_mem _ (hs₁ hx))
      · exact Or.inr (mem_image_of_mem _ (hs₂ hx))
    · rintro (x | x) hx
      · exact Or.inl (mem_image_of_mem _ (ht₁ hx))
      · exact Or.inr (mem_image_of_mem _ (ht₂ hx))
    · rw [Set.disjoint_left]
      rintro _ (⟨x, hxU, rfl⟩ | ⟨x, hxU, rfl⟩) (⟨y, hyV, heq⟩ | ⟨y, hyV, heq⟩)
      · cases heq
        exact Set.disjoint_left.mp hd₁ hxU hyV
      · cases heq
      · cases heq
      · cases heq
        exact Set.disjoint_left.mp hd₂ hxU hyV

private lemma regularSpace_sum {X : Type*} [TopologicalSpace X] [RegularSpace X] :
    RegularSpace (X ⊕ X) :=
  RegularSpace.of_exists_mem_nhds_isClosed_subset fun w s hs ↦ by
    cases w with
    | inl x =>
      obtain ⟨t, ht_nhds, htc, hts⟩ :=
        exists_mem_nhds_isClosed_subset (continuous_inl.continuousAt hs)
      exact ⟨Sum.inl '' t, (nhds_inl (Y := X) x) ▸ image_mem_map ht_nhds, isClosedMap_inl _ htc,
        image_subset_iff.mpr hts⟩
    | inr x =>
      obtain ⟨t, ht_nhds, htc, hts⟩ :=
        exists_mem_nhds_isClosed_subset (continuous_inr.continuousAt hs)
      exact ⟨Sum.inr '' t, (nhds_inr (X := X) x) ▸ image_mem_map ht_nhds, isClosedMap_inr _ htc,
        image_subset_iff.mpr hts⟩

private lemma weaklyLocallyCompactSpace_sum {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] :
    WeaklyLocallyCompactSpace (X ⊕ X) where
  exists_compact_mem_nhds w := by
    cases w with
    | inl x =>
      obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
      exact ⟨Sum.inl '' K, hKc.image continuous_inl, (nhds_inl (Y := X) x) ▸ image_mem_map hK⟩
    | inr x =>
      obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds x
      exact ⟨Sum.inr '' K, hKc.image continuous_inr, (nhds_inr (X := X) x) ▸ image_mem_map hK⟩

private lemma locallyCompactSpace_sum {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] :
    LocallyCompactSpace (X ⊕ X) where
  local_compact_nhds w s hs := by
    cases w with
    | inl x =>
      obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (continuous_inl.continuousAt hs)
      exact ⟨Sum.inl '' K, (nhds_inl (Y := X) x) ▸ image_mem_map hK, image_subset_iff.mpr hKs,
        hKc.image continuous_inl⟩
    | inr x =>
      obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (continuous_inr.continuousAt hs)
      exact ⟨Sum.inr '' K, (nhds_inr (X := X) x) ▸ image_mem_map hK, image_subset_iff.mpr hKs,
        hKc.image continuous_inr⟩

/-- Unconditional `T₁` preservation: if `X` is a `T₁` space, then `DoubleAlong A` is a `T₁` space
for every subset `A : Set X` (without assuming `IsClosed A`). -/
@[expose] scoped instance t1Space {X : Type*} [TopologicalSpace X] [T1Space X] {A : Set X} :
    T1Space (DoubleAlong A) where
  t1 z := by
    rw [isClosed_iff]
    refine ⟨((finite_singleton (fold A z)).subset fun x hx ↦ ?_).isClosed,
      ((finite_singleton (fold A z)).subset fun x hx ↦ ?_).isClosed⟩
    · have h := congrArg (fold A) (mem_singleton_iff.mp hx)
      simpa using h
    · have h := congrArg (fold A) (mem_singleton_iff.mp hx)
      simpa using h

/-- Unconditional `T₁` equivalence: `DoubleAlong A` is a `T₁` space if and only if `X` is a `T₁`
space, with no closedness hypothesis on `A`. -/
theorem t1Space_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    T1Space (DoubleAlong A) ↔ T1Space X :=
  ⟨fun h ↦ (let _ := h; (isEmbedding_inl A).t1Space), fun h ↦ (let _ := h; inferInstance)⟩

/-- When `A` is closed in a normal space `X`, `DoubleAlong A` is a normal space. -/
theorem normalSpace {X : Type*} [TopologicalSpace X] [NormalSpace X] {A : Set X}
    (hA : IsClosed A) :
    NormalSpace (DoubleAlong A) := by
  have : NormalSpace (X ⊕ X) := normalSpace_sum
  exact (isProperMap_quotientMap A hA).normalSpace (quotientMap_surjective A)

/-- When `A` is closed in a `T₃` space `X`, `DoubleAlong A` is a `T₃` space. -/
theorem t3Space {X : Type*} [TopologicalSpace X] [T3Space X] {A : Set X} (hA : IsClosed A) :
    T3Space (DoubleAlong A) := by
  have : RegularSpace (X ⊕ X) := regularSpace_sum
  have : T3Space (X ⊕ X) := inferInstance
  exact (isProperMap_quotientMap A hA).t3Space (quotientMap_surjective A)

/-- Sharp `T₃` equivalence: `DoubleAlong A` is a `T₃` space if and only if `X` is a `T₃` space and
`A` is closed in `X`. -/
theorem t3Space_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    T3Space (DoubleAlong A) ↔ T3Space X ∧ IsClosed A := by
  constructor
  · intro h
    let _ := h
    exact ⟨(isEmbedding_inl A).t3Space, ((TauCeti.DoubleAlong.t2Space_iff A).mp inferInstance).2⟩
  · rintro ⟨hX, hA⟩
    let _ := hX
    exact t3Space hA

/-- When `A` is closed in a `T₄` space `X`, `DoubleAlong A` is a `T₄` space. -/
theorem t4Space {X : Type*} [TopologicalSpace X] [T4Space X] {A : Set X} (hA : IsClosed A) :
    T4Space (DoubleAlong A) := by
  have := normalSpace hA
  infer_instance

/-- Sharp `T₄` equivalence: `DoubleAlong A` is a `T₄` space if and only if `X` is a `T₄` space and
`A` is closed in `X`. -/
theorem t4Space_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    T4Space (DoubleAlong A) ↔ T4Space X ∧ IsClosed A := by
  constructor
  · intro h
    let _ := h
    have hA : IsClosed A := ((TauCeti.DoubleAlong.t2Space_iff A).mp inferInstance).2
    have hnorm : NormalSpace X := (isClosedEmbedding_inl A hA).normalSpace
    have ht1 : T1Space X := (isEmbedding_inl A).t1Space
    exact ⟨inferInstance, hA⟩
  · rintro ⟨hX, hA⟩
    let _ := hX
    exact t4Space hA

/-- When `A` is closed in a weakly locally compact space `X`, `DoubleAlong A` is weakly locally
compact (without separation assumptions on `X`). -/
theorem weaklyLocallyCompactSpace {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    {A : Set X} (hA : IsClosed A) :
    WeaklyLocallyCompactSpace (DoubleAlong A) := by
  have : WeaklyLocallyCompactSpace (X ⊕ X) := weaklyLocallyCompactSpace_sum
  exact (isProperMap_quotientMap A hA).weaklyLocallyCompactSpace (quotientMap_surjective A)

/-- When `A` is closed in a locally compact space `X`, `DoubleAlong A` is locally compact (without
separation assumptions on `X`). -/
theorem locallyCompactSpace {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {A : Set X} (hA : IsClosed A) :
    LocallyCompactSpace (DoubleAlong A) where
  local_compact_nhds z N hN := by
    have : LocallyCompactSpace (X ⊕ X) := locallyCompactSpace_sum
    obtain ⟨U, hUN, hUo, hzU⟩ := mem_nhds_iff.mp hN
    let F : Set (X ⊕ X) := quotientMap A ⁻¹' {z}
    have hFfin : F.Finite := finite_fiber_quotientMap A z
    have hex : ∀ w : F, ∃ K : Set (X ⊕ X),
        K ∈ 𝓝 w.val ∧ K ⊆ quotientMap A ⁻¹' U ∧ IsCompact K := fun w ↦ by
      have hwU : w.val ∈ quotientMap A ⁻¹' U := by
        rw [mem_preimage, mem_singleton_iff.mp w.property]
        exact hzU
      exact local_compact_nhds ((hUo.preimage (quotientMap A).continuous).mem_nhds hwU)
    choose K hKnhds hKsub hKcomp using hex
    have : Finite F := hFfin.to_subtype
    let K₀ : Set (X ⊕ X) := ⋃ w : F, K w
    have hK₀comp : IsCompact K₀ := isCompact_iUnion hKcomp
    have hFint : F ⊆ interior K₀ := fun w hw ↦
      mem_interior_iff_mem_nhds.mpr (mem_of_superset (hKnhds ⟨w, hw⟩) (subset_iUnion K ⟨w, hw⟩))
    have hK₀sub : K₀ ⊆ quotientMap A ⁻¹' U := iUnion_subset hKsub
    refine ⟨quotientMap A '' K₀, ?_,
      (image_mono hK₀sub).trans ((image_preimage_subset _ _).trans hUN),
      hK₀comp.image (quotientMap A).continuous⟩
    refine mem_of_superset
      ((isClosedMap_iff_kernImage.mp (isClosedMap_quotientMap A hA) isOpen_interior).mem_nhds
        (subset_kernImage_iff.mpr hFint (mem_singleton z))) fun y hy ↦ ?_
    obtain ⟨s, rfl⟩ := quotientMap_surjective A y
    exact mem_image_of_mem (quotientMap A) (interior_subset (hy rfl))

/-- When `A` is closed in a second-countable `T₃` space `X`, `DoubleAlong A` is metrizable. -/
theorem metrizableSpace {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T3Space X]
    {A : Set X} (hA : IsClosed A) :
    MetrizableSpace (DoubleAlong A) := by
  have : RegularSpace (X ⊕ X) := regularSpace_sum
  have : T3Space (X ⊕ X) := inferInstance
  exact (isProperMap_quotientMap A hA).metrizableSpace (quotientMap_surjective A)

/-- When `A` is closed in a separable metrizable space `X`, `DoubleAlong A` is metrizable. -/
theorem metrizableSpace_of_separableSpace {X : Type*} [TopologicalSpace X] [SeparableSpace X]
    [MetrizableSpace X] {A : Set X} (hA : IsClosed A) :
    MetrizableSpace (DoubleAlong A) := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact metrizableSpace hA

end SeparationHierarchy

/-! ### Sharp connectedness and path-connectedness equivalences -/

section Connectedness

/-- Over a connected space `X`, `DoubleAlong A` is connected if and only if `A.Nonempty`, without
any closedness hypothesis on `A`. -/
theorem connectedSpace_iff {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {A : Set X} :
    ConnectedSpace (DoubleAlong A) ↔ A.Nonempty := by
  constructor
  · intro hconn
    by_contra hA
    rw [not_nonempty_iff_eq_empty] at hA
    subst hA
    let _ := hconn
    have : ConnectedSpace (X ⊕ X) :=
      (emptyHomeomorph X).surjective.connectedSpace (emptyHomeomorph X).continuous
    let f : X ⊕ X → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
    have hf : Continuous f := continuous_const.sumElim continuous_const
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have heq : f (Sum.inl x₀) = f (Sum.inr x₀) :=
      (isPreconnected_univ.image f hf.continuousOn).subsingleton
        (mem_image_of_mem f (mem_univ _)) (mem_image_of_mem f (mem_univ _))
    exact Bool.false_ne_true heq
  · rintro ⟨a, ha⟩
    refine connectedSpace_iff_univ.mpr ⟨⟨inl A a, trivial⟩, ?_⟩
    have huniv : (univ : Set (DoubleAlong A)) = range (inl A) ∪ range (inr A) := by
      ext z
      simp only [mem_univ, mem_union, mem_range, true_iff]
      exact exists_inl_or_inr A z
    rw [huniv]
    exact IsPreconnected.union (s := range (inl A)) (t := range (inr A)) (inl A a)
      (mem_range_self a) ⟨a, (inl_coe_eq_inr A ⟨a, ha⟩).symm⟩
      (isPreconnected_range (inl A).continuous) (isPreconnected_range (inr A).continuous)

/-- Over a path-connected space `X`, `DoubleAlong A` is path-connected if and only if `A.Nonempty`,
without any closedness hypothesis on `A`. -/
theorem pathConnectedSpace_iff {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {A : Set X} :
    PathConnectedSpace (DoubleAlong A) ↔ A.Nonempty := by
  constructor
  · intro hpath
    let _ := hpath
    exact connectedSpace_iff.mp inferInstance
  · rintro ⟨a, ha⟩
    have hjoin : ∀ z : DoubleAlong A, Joined (inl A a) z := fun z ↦
      induction_on A z
        (fun x ↦ (PathConnectedSpace.joined a x).map (inl A).continuous)
        (fun x ↦ by
          rw [inl_coe_eq_inr A ⟨a, ha⟩]
          exact (PathConnectedSpace.joined a x).map (inr A).continuous)
    exact
      { nonempty := ⟨inl A a⟩
        joined := fun z₁ z₂ ↦ (hjoin z₁).symm.trans (hjoin z₂) }

end Connectedness

/-! ### Cofinite-topology witness separating `T₁` and connectedness from Hausdorffness -/

section Witness

/-- On `ℕ` equipped with the cofinite topology `WithTopology ℕ .cofinite` and the non-closed subset
`A = {n | Even (WithTopology.ofTopology n)}`, `DoubleAlong A` is both a `T₁` space and a connected
space, yet not Hausdorff. -/
theorem t1Space_connectedSpace_not_t2Space_cofinite_even :
    T1Space
      (DoubleAlong {n : WithTopology ℕ .cofinite | Even (WithTopology.ofTopology n)}) ∧
      ConnectedSpace
        (DoubleAlong {n : WithTopology ℕ .cofinite | Even (WithTopology.ofTopology n)}) ∧
      ¬ T2Space
        (DoubleAlong {n : WithTopology ℕ .cofinite | Even (WithTopology.ofTopology n)}) := by
  set A : Set (WithTopology ℕ .cofinite) := {n | Even (WithTopology.ofTopology n)}
  have hAne : A.Nonempty := ⟨WithTopology.toTopology .cofinite 0, Even.zero⟩
  refine ⟨inferInstance, connectedSpace_iff.mpr hAne, fun ht2 ↦ ?_⟩
  have hAclosed : IsClosed A := ((TauCeti.DoubleAlong.t2Space_iff A).mp ht2).2
  rcases (CofiniteTopology.isClosed_iff (X := ℕ)).mp hAclosed with huniv | hfin
  · have hmem : WithTopology.toTopology .cofinite 1 ∈ A := huniv ▸ mem_univ _
    exact Nat.not_even_one hmem
  · have hinj : Injective (fun k : ℕ ↦ (⟨WithTopology.toTopology .cofinite (2 * k),
        ⟨k, by ring⟩⟩ : A)) := by
      intro k₁ k₂ hk
      have hval : 2 * k₁ = 2 * k₂ :=
        (WithTopology.toTopology_inj .cofinite).mp (Subtype.ext_iff.mp hk)
      omega
    have : Finite A := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective _ hinj
    exact _root_.not_finite ℕ

/-- Existential nontrivial witness: there exists a nontrivial topological space `X` and a subset
`A : Set X` whose topological double `DoubleAlong A` is `T₁` and connected, yet not `T₂`. -/
theorem exists_t1Space_connectedSpace_not_t2Space_nontrivial :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (A : Set X),
      T1Space (DoubleAlong A) ∧ ConnectedSpace (DoubleAlong A) ∧ ¬ T2Space (DoubleAlong A) :=
  ⟨WithTopology ℕ .cofinite, inferInstance,
    (WithTopology.equiv ℕ .cofinite).nontrivial,
    {n | Even (WithTopology.ofTopology n)},
    t1Space_connectedSpace_not_t2Space_cofinite_even⟩

end Witness

end PaperLib.DoubleAlong
