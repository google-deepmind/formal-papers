module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.WithTopology
public import TauCeti.Data.Set.Prod
public import TauCeti.Topology.Constructions.Basic

/-!
# Topological Fiber Products and Separation-Free Base Change

This module develops the general-topological theory of set-theoretic and topological fiber products
(`Function.Pullback f g = {p : X × Z // f p.1 = g p.2}`), building on
`TauCeti.Topology.Constructions.Basic` and `TauCeti.Data.Set.Prod`:

1. **Subspace universal property**: inducing and embedding properties of the canonical inclusion
   into `X × Z`, the coordinatewise continuity characterization without any topology on the target
   set `Y`, and the bundled universal continuous lift `PaperLib.ContinuousMap.pullbackLift`.
2. **Diagonal closedness and compactness**: closedness of `{p : X × Z | f p.1 = g p.2}`, closed
   subspace embedding, and compactness of `f.Pullback g` for continuous maps into a Hausdorff
   space `Y`.
3. **Structural homeomorphisms**: coordinate swap (`PaperLib.Function.Pullback.swapHomeomorph`),
   cospan congruence across factor homeomorphisms and an injective target map
   (`PaperLib.Function.Pullback.congrHomeomorph`), unconditional point-fiber homeomorphisms
   (`PaperLib.Function.Pullback.fiberHomeomorph` upgrading `Function.Pullback.fstPreimageEquiv`),
   and projection homeomorphisms along `IsHomeomorph` legs
   (`PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph`,
   `PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph`).
4. **Separation-free base change**: preservation of range preimages, surjectivity, injectivity,
   `IsInducing`, `IsEmbedding`, `IsOpenEmbedding`, `IsClosedEmbedding`, `IsOpenMap`, and
   `IsOpenQuotientMap` along `Pullback.fst` and `Pullback.snd` with zero separation assumptions.
5. **Functoriality for cospan morphisms (`Function.mapPullback`)**: preservation of injectivity,
   continuity, `IsInducing`, `IsEmbedding`, `IsClosedEmbedding`, and `IsOpenEmbedding` under a
   commutative morphism `(mapX, mapY, mapZ)` of cospans, with `Injective mapY` for closed/open
   embeddings.
6. **Domain-authentic nontrivial witnesses**: positive Hausdorff closedness for `x ↦ x ^ 2` on `ℝ`
   contrasted with non-closedness of the fiber product over indiscrete `WithTopology Bool ⊤`,
   plus positive and sharpness witnesses for `Function.Pullback.isClosedEmbedding_mapPullback`.

## Main declarations

* `PaperLib.Function.Pullback.isInducing_subtypeVal`,
  `PaperLib.Function.Pullback.isEmbedding_subtypeVal`,
  `PaperLib.Function.Pullback.continuous_iff`: subspace embedding and universal continuity
  criterion.
* `PaperLib.ContinuousMap.pullbackLift`, `PaperLib.ContinuousMap.pullbackLift_def`,
  `PaperLib.ContinuousMap.fst_pullbackLift_apply`,
  `PaperLib.ContinuousMap.snd_pullbackLift_apply`,
  `PaperLib.ContinuousMap.pullbackFst_comp_pullbackLift`,
  `PaperLib.ContinuousMap.pullbackSnd_comp_pullbackLift`,
  `PaperLib.ContinuousMap.pullbackLift_unique`: universal continuous lift into `f.Pullback g`.
* `PaperLib.Function.Pullback.isClosed_setOf_eq`,
  `PaperLib.Function.Pullback.isClosedEmbedding_subtypeVal`,
  `PaperLib.Function.Pullback.compactSpace`: Hausdorff diagonal closedness and compactness.
* `PaperLib.Function.Pullback.swapHomeomorph`, `PaperLib.Function.Pullback.congrHomeomorph`,
  `PaperLib.Function.Pullback.fiberHomeomorph`,
  `PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph`,
  `PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph`: structural and fiber homeomorphisms.
* `PaperLib.Function.Pullback.range_fst`, `PaperLib.Function.Pullback.range_snd`,
  `PaperLib.Function.Pullback.surjective_fst`, `PaperLib.Function.Pullback.surjective_snd`,
  `PaperLib.Function.Pullback.injective_fst`, `PaperLib.Function.Pullback.injective_snd`,
  `PaperLib.Function.Pullback.isInducing_fst`, `PaperLib.Function.Pullback.isInducing_snd`,
  `PaperLib.Function.Pullback.isEmbedding_fst`, `PaperLib.Function.Pullback.isEmbedding_snd`,
  `PaperLib.Function.Pullback.isOpenEmbedding_fst`,
  `PaperLib.Function.Pullback.isOpenEmbedding_snd`,
  `PaperLib.Function.Pullback.isClosedEmbedding_fst`,
  `PaperLib.Function.Pullback.isClosedEmbedding_snd`,
  `PaperLib.Function.Pullback.isOpenMap_fst`, `PaperLib.Function.Pullback.isOpenMap_snd`,
  `PaperLib.Function.Pullback.isOpenQuotientMap_fst`,
  `PaperLib.Function.Pullback.isOpenQuotientMap_snd`: separation-free base change along
  `Pullback.fst` and `Pullback.snd`.
* `PaperLib.Function.Pullback.fst_mapPullback`, `PaperLib.Function.Pullback.snd_mapPullback`,
  `PaperLib.Function.Pullback.coe_mapPullback`,
  `PaperLib.Function.Pullback.injective_mapPullback`,
  `PaperLib.Function.Pullback.range_mapPullback_of_injective`,
  `PaperLib.Function.Pullback.continuous_mapPullback`,
  `PaperLib.Function.Pullback.isInducing_mapPullback`,
  `PaperLib.Function.Pullback.isEmbedding_mapPullback`,
  `PaperLib.Function.Pullback.isClosedEmbedding_mapPullback`,
  `PaperLib.Function.Pullback.isOpenEmbedding_mapPullback`: cospan-morphism functoriality and
  three-corner closed/open embedding theorems for `_root_.Function.mapPullback`.
* `PaperLib.Function.Pullback.isClosed_setOf_sq_eq_sq_real`,
  `PaperLib.Function.Pullback.isClosedEmbedding_subtypeVal_sq_real`,
  `PaperLib.Function.Pullback.indiscretePosIndicator`,
  `PaperLib.Function.Pullback.continuous_indiscretePosIndicator`,
  `PaperLib.Function.Pullback.not_isClosed_setOf_indiscretePosIndicator_eq_true`,
  `PaperLib.Function.Pullback.exists_isClosedEmbedding_subtypeVal_nontrivial`,
  `PaperLib.Function.Pullback.exists_continuous_not_isClosed_setOf_eq_nontrivial`,
  `PaperLib.Function.Pullback.exists_isClosedEmbedding_mapPullback_nontrivial`,
  `PaperLib.Function.Pullback.exists_not_isClosedEmbedding_mapPullback_of_not_injective`: concrete
  and existential nontrivial witnesses.
-/

public section

open Set Topology

/-! ### Subspace universal property -/

namespace PaperLib.Function.Pullback

open _root_.Function (Pullback)

section SubspaceUniversal

/-- The canonical subspace inclusion `Subtype.val : f.Pullback g → X × Z` is an inducing map. -/
theorem isInducing_subtypeVal {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Y} {g : Z → Y} :
    IsInducing (Subtype.val : f.Pullback g → X × Z) :=
  (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : f.Pullback g → X × Z)).isInducing

/-- The canonical subspace inclusion `Subtype.val : f.Pullback g → X × Z` is a topological
embedding. -/
theorem isEmbedding_subtypeVal {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Y} {g : Z → Y} :
    IsEmbedding (Subtype.val : f.Pullback g → X × Z) :=
  IsEmbedding.subtypeVal

/-- Continuity into a topological fiber product `f.Pullback g` holds if and only if both
postcompositions `Pullback.fst ∘ h` and `Pullback.snd ∘ h` are continuous, without any topology on
the target set `Y`. -/
theorem continuous_iff {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Y} {g : Z → Y} {h : W → f.Pullback g} :
    Continuous h ↔ Continuous (Pullback.fst ∘ h) ∧ Continuous (Pullback.snd ∘ h) := by
  rw [isInducing_subtypeVal.continuous_iff, continuous_prodMk]
  rfl

end SubspaceUniversal

end PaperLib.Function.Pullback

namespace PaperLib.ContinuousMap

open _root_.ContinuousMap (pullbackFst pullbackSnd)

section PullbackLift

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Z]
  {f : X → Y} {g : Z → Y}

/-- Universal continuous lift `⟨u, v⟩ : C(W, f.Pullback g)` of two continuous maps `u : C(W, X)`
and `v : C(W, Z)` satisfying `f (u w) = g (v w)` for all `w : W`. -/
@[expose]
def pullbackLift (u : C(W, X)) (v : C(W, Z)) (h : ∀ w, f (u w) = g (v w)) :
    C(W, f.Pullback g) :=
  ⟨fun w ↦ ⟨(u w, v w), h w⟩,
    PaperLib.Function.Pullback.continuous_iff.mpr ⟨u.continuous, v.continuous⟩⟩

/-- Explicit construction of `PaperLib.ContinuousMap.pullbackLift`. -/
theorem pullbackLift_def (u : C(W, X)) (v : C(W, Z)) (h : ∀ w, f (u w) = g (v w)) :
    pullbackLift u v h =
      ⟨fun w ↦ ⟨(u w, v w), h w⟩,
        PaperLib.Function.Pullback.continuous_iff.mpr ⟨u.continuous, v.continuous⟩⟩ := by
  rfl

/-- First projection of `PaperLib.ContinuousMap.pullbackLift u v h` evaluated at `w`. -/
@[simp, grind =]
theorem fst_pullbackLift_apply (u : C(W, X)) (v : C(W, Z)) (h : ∀ w, f (u w) = g (v w))
    (w : W) :
    (pullbackLift u v h w).fst = u w := by
  rfl

/-- Second projection of `PaperLib.ContinuousMap.pullbackLift u v h` evaluated at `w`. -/
@[simp, grind =]
theorem snd_pullbackLift_apply (u : C(W, X)) (v : C(W, Z)) (h : ∀ w, f (u w) = g (v w))
    (w : W) :
    (pullbackLift u v h w).snd = v w := by
  rfl

/-- Postcomposing `PaperLib.ContinuousMap.pullbackLift u v h` with `pullbackFst f g` recovers `u`.
-/
@[simp, grind =]
theorem pullbackFst_comp_pullbackLift (u : C(W, X)) (v : C(W, Z))
    (h : ∀ w, f (u w) = g (v w)) :
    (pullbackFst f g).comp (pullbackLift u v h) = u := by
  ext w
  simp

/-- Postcomposing `PaperLib.ContinuousMap.pullbackLift u v h` with `pullbackSnd f g` recovers `v`.
-/
@[simp, grind =]
theorem pullbackSnd_comp_pullbackLift (u : C(W, X)) (v : C(W, Z))
    (h : ∀ w, f (u w) = g (v w)) :
    (pullbackSnd f g).comp (pullbackLift u v h) = v := by
  ext w
  simp

/-- Universal uniqueness of `PaperLib.ContinuousMap.pullbackLift`: any continuous map
`k : C(W, f.Pullback g)` satisfying `(pullbackFst f g).comp k = u` and
`(pullbackSnd f g).comp k = v` equals `pullbackLift u v h`. -/
theorem pullbackLift_unique {u : C(W, X)} {v : C(W, Z)} (h : ∀ w, f (u w) = g (v w))
    {k : C(W, f.Pullback g)} (hk₁ : (pullbackFst f g).comp k = u)
    (hk₂ : (pullbackSnd f g).comp k = v) :
    k = pullbackLift u v h := by
  ext w
  · simpa using DFunLike.congr_fun hk₁ w
  · simpa using DFunLike.congr_fun hk₂ w

end PullbackLift

end PaperLib.ContinuousMap

namespace PaperLib.Function.Pullback

open _root_.Function (Pullback)
open _root_.Function.Pullback (continuous_fst continuous_snd fstPreimageEquiv
  fstPreimageEquiv_apply_coe fst_fstPreimageEquiv_symm_apply snd_fstPreimageEquiv_symm_apply)

/-! ### Diagonal closedness and compactness over Hausdorff targets -/

section DiagonalClosed

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] {f : X → Y} {g : Z → Y}

/-- For continuous maps `f : X → Y` and `g : Z → Y` into a Hausdorff space `Y`, the fiber-product
locus `{p : X × Z | f p.1 = g p.2}` is closed in `X × Z`. -/
theorem isClosed_setOf_eq (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p : X × Z | f p.1 = g p.2} :=
  isClosed_eq (hf.comp _root_.continuous_fst) (hg.comp _root_.continuous_snd)

/-- For continuous maps `f : X → Y` and `g : Z → Y` into a Hausdorff space `Y`, the canonical
inclusion `Subtype.val : f.Pullback g → X × Z` is a closed embedding. -/
theorem isClosedEmbedding_subtypeVal (hf : Continuous f) (hg : Continuous g) :
    IsClosedEmbedding (Subtype.val : f.Pullback g → X × Z) :=
  (isClosed_setOf_eq hf hg).isClosedEmbedding_subtypeVal

/-- For continuous maps `f : X → Y` and `g : Z → Y` from compact spaces `X` and `Z` into a
Hausdorff space `Y`, the topological fiber product `f.Pullback g` is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Z] (hf : Continuous f) (hg : Continuous g) :
    CompactSpace (f.Pullback g) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_eq hf hg).isCompact

end DiagonalClosed

/-! ### Structural and fiber homeomorphisms -/

section StructuralHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Coordinate-swapping homeomorphism `f.Pullback g ≃ₜ g.Pullback f`, requiring neither a topology
on `Y` nor continuity of `f` and `g`. -/
@[expose]
def swapHomeomorph (f : X → Y) (g : Z → Y) : f.Pullback g ≃ₜ g.Pullback f where
  toFun p := ⟨(p.snd, p.fst), p.property.symm⟩
  invFun q := ⟨(q.snd, q.fst), q.property.symm⟩
  left_inv _ := Pullback.ext rfl rfl
  right_inv _ := Pullback.ext rfl rfl
  continuous_toFun := continuous_iff.mpr ⟨continuous_snd, continuous_fst⟩
  continuous_invFun := continuous_iff.mpr ⟨continuous_snd, continuous_fst⟩

/-- Explicit construction of `PaperLib.Function.Pullback.swapHomeomorph`. -/
theorem swapHomeomorph_def (f : X → Y) (g : Z → Y) :
    swapHomeomorph f g =
      { toFun := fun p ↦ ⟨(p.snd, p.fst), p.property.symm⟩
        invFun := fun q ↦ ⟨(q.snd, q.fst), q.property.symm⟩
        left_inv := fun _ ↦ Pullback.ext rfl rfl
        right_inv := fun _ ↦ Pullback.ext rfl rfl
        continuous_toFun := continuous_iff.mpr ⟨continuous_snd, continuous_fst⟩
        continuous_invFun := continuous_iff.mpr ⟨continuous_snd, continuous_fst⟩ } := by
  rfl

/-- First coordinate of `PaperLib.Function.Pullback.swapHomeomorph f g p` is `p.snd`. -/
@[simp, grind =]
theorem fst_swapHomeomorph_apply (f : X → Y) (g : Z → Y) (p : f.Pullback g) :
    (swapHomeomorph f g p).fst = p.snd := by
  rfl

/-- Second coordinate of `PaperLib.Function.Pullback.swapHomeomorph f g p` is `p.fst`. -/
@[simp, grind =]
theorem snd_swapHomeomorph_apply (f : X → Y) (g : Z → Y) (p : f.Pullback g) :
    (swapHomeomorph f g p).snd = p.fst := by
  rfl

/-- The inverse of `PaperLib.Function.Pullback.swapHomeomorph f g` is `swapHomeomorph g f`. -/
@[simp, grind =]
theorem swapHomeomorph_symm (f : X → Y) (g : Z → Y) :
    (swapHomeomorph f g).symm = swapHomeomorph g f :=
  Homeomorph.ext fun _ ↦ Pullback.ext rfl rfl

/-- Applying `PaperLib.Function.Pullback.swapHomeomorph` twice recovers the original point. -/
@[simp, grind =]
theorem swapHomeomorph_apply_swapHomeomorph (f : X → Y) (g : Z → Y) (p : f.Pullback g) :
    swapHomeomorph g f (swapHomeomorph f g p) = p :=
  (swapHomeomorph f g).left_inv p

/-- Congruence homeomorphism `f.Pullback g ≃ₜ f'.Pullback g'` induced by factor homeomorphisms
`eX : X ≃ₜ X'` and `eZ : Z ≃ₜ Z'` together with an injective map `eY : Y → Y'` satisfying
`f' ∘ eX = eY ∘ f` and `g' ∘ eZ = eY ∘ g`, with no topology on `Y` or `Y'` and no continuity
assumptions on `f`, `g`, `f'`, `g'`, or `eY`. -/
@[expose]
def congrHomeomorph {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Z']
    {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) :
    f.Pullback g ≃ₜ f'.Pullback g' where
  toFun p :=
    ⟨(eX p.fst, eZ p.snd),
      (congrFun hf p.fst).trans ((congrArg eY p.property).trans (congrFun hg p.snd).symm)⟩
  invFun q :=
    ⟨(eX.symm q.fst, eZ.symm q.snd),
      heY <|
        (congrFun hf (eX.symm q.fst)).symm.trans <|
          (congrArg f' (eX.apply_symm_apply q.fst)).trans <|
            q.property.trans <|
              (congrArg g' (eZ.apply_symm_apply q.snd)).symm.trans <|
                congrFun hg (eZ.symm q.snd)⟩
  left_inv p := Pullback.ext (eX.symm_apply_apply p.fst) (eZ.symm_apply_apply p.snd)
  right_inv q := Pullback.ext (eX.apply_symm_apply q.fst) (eZ.apply_symm_apply q.snd)
  continuous_toFun :=
    continuous_iff.mpr ⟨eX.continuous.comp continuous_fst, eZ.continuous.comp continuous_snd⟩
  continuous_invFun :=
    continuous_iff.mpr
      ⟨eX.symm.continuous.comp continuous_fst, eZ.symm.continuous.comp continuous_snd⟩

/-- Explicit construction of `PaperLib.Function.Pullback.congrHomeomorph`. -/
theorem congrHomeomorph_def {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Z']
    {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) :
    congrHomeomorph eX eZ eY heY hf hg =
      { toFun := fun p ↦
          ⟨(eX p.fst, eZ p.snd),
            (congrFun hf p.fst).trans ((congrArg eY p.property).trans (congrFun hg p.snd).symm)⟩
        invFun := fun q ↦
          ⟨(eX.symm q.fst, eZ.symm q.snd),
            heY <|
              (congrFun hf (eX.symm q.fst)).symm.trans <|
                (congrArg f' (eX.apply_symm_apply q.fst)).trans <|
                  q.property.trans <|
                    (congrArg g' (eZ.apply_symm_apply q.snd)).symm.trans <|
                      congrFun hg (eZ.symm q.snd)⟩
        left_inv := fun p ↦ Pullback.ext (eX.symm_apply_apply p.fst) (eZ.symm_apply_apply p.snd)
        right_inv := fun q ↦ Pullback.ext (eX.apply_symm_apply q.fst) (eZ.apply_symm_apply q.snd)
        continuous_toFun :=
          continuous_iff.mpr ⟨eX.continuous.comp continuous_fst, eZ.continuous.comp continuous_snd⟩
        continuous_invFun :=
          continuous_iff.mpr
            ⟨eX.symm.continuous.comp continuous_fst,
              eZ.symm.continuous.comp continuous_snd⟩ } := by
  rfl

/-- First coordinate of `PaperLib.Function.Pullback.congrHomeomorph` evaluated at `p`. -/
@[simp, grind =]
theorem fst_congrHomeomorph_apply {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Z']
    {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) (p : f.Pullback g) :
    (congrHomeomorph eX eZ eY heY hf hg p).fst = eX p.fst := by
  rfl

/-- Second coordinate of `PaperLib.Function.Pullback.congrHomeomorph` evaluated at `p`. -/
@[simp, grind =]
theorem snd_congrHomeomorph_apply {X' Y' Z' : Type*} [TopologicalSpace X'] [TopologicalSpace Z']
    {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) (p : f.Pullback g) :
    (congrHomeomorph eX eZ eY heY hf hg p).snd = eZ p.snd := by
  rfl

/-- First coordinate of `(PaperLib.Function.Pullback.congrHomeomorph ...).symm` evaluated at `q`.
-/
@[simp, grind =]
theorem fst_congrHomeomorph_symm_apply {X' Y' Z' : Type*} [TopologicalSpace X']
    [TopologicalSpace Z'] {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) (q : f'.Pullback g') :
    ((congrHomeomorph eX eZ eY heY hf hg).symm q).fst = eX.symm q.fst := by
  rfl

/-- Second coordinate of `(PaperLib.Function.Pullback.congrHomeomorph ...).symm` evaluated at `q`.
-/
@[simp, grind =]
theorem snd_congrHomeomorph_symm_apply {X' Y' Z' : Type*} [TopologicalSpace X']
    [TopologicalSpace Z'] {f : X → Y} {g : Z → Y} {f' : X' → Y'} {g' : Z' → Y'}
    (eX : X ≃ₜ X') (eZ : Z ≃ₜ Z') (eY : Y → Y') (heY : Function.Injective eY)
    (hf : f' ∘ eX = eY ∘ f) (hg : g' ∘ eZ = eY ∘ g) (q : f'.Pullback g') :
    ((congrHomeomorph eX eZ eY heY hf hg).symm q).snd = eZ.symm q.snd := by
  rfl

/-- `PaperLib.Function.Pullback.congrHomeomorph` on identity homeomorphisms and `id` is
`Homeomorph.refl`. -/
@[simp, grind =]
theorem congrHomeomorph_refl (f : X → Y) (g : Z → Y) :
    congrHomeomorph (f := f) (g := g) (f' := f) (g' := g)
      (Homeomorph.refl X) (Homeomorph.refl Z) id Function.injective_id rfl rfl =
      Homeomorph.refl (f.Pullback g) :=
  Homeomorph.ext fun _ ↦ Pullback.ext rfl rfl

/-- For every `x : X`, the fiber `(Pullback.fst : f.Pullback g → X) ⁻¹' {x}` is homeomorphic to
`g ⁻¹' {f x}` for the subspace topologies, upgrading `Function.Pullback.fstPreimageEquiv x`
without any topology on `Y` or continuity assumption on `f` and `g`. -/
@[expose]
def fiberHomeomorph {f : X → Y} {g : Z → Y} (x : X) :
    (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ≃ₜ g ⁻¹' {f x} where
  toEquiv := fstPreimageEquiv x
  continuous_toFun := IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr <|
    (funext (fstPreimageEquiv_apply_coe x) :
      (Subtype.val : g ⁻¹' {f x} → Z) ∘ fstPreimageEquiv (f := f) (g := g) x =
        fun y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ↦ y.val.snd) ▸
      (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun := IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr <|
    continuous_iff.mpr
      ⟨(funext (fst_fstPreimageEquiv_symm_apply x) :
          Pullback.fst ∘
              (Subtype.val : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} → f.Pullback g) ∘
              (fstPreimageEquiv (f := f) (g := g) x).symm =
            fun _ : g ⁻¹' {f x} ↦ x) ▸ continuous_const,
        (funext (snd_fstPreimageEquiv_symm_apply x) :
          Pullback.snd ∘
              (Subtype.val : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} → f.Pullback g) ∘
              (fstPreimageEquiv (f := f) (g := g) x).symm =
            (Subtype.val : g ⁻¹' {f x} → Z)) ▸ continuous_subtypeVal⟩

/-- Explicit construction of `PaperLib.Function.Pullback.fiberHomeomorph`. -/
theorem fiberHomeomorph_def {f : X → Y} {g : Z → Y} (x : X) :
    fiberHomeomorph (f := f) (g := g) x =
      { toEquiv := fstPreimageEquiv x
        continuous_toFun := IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr <|
          (funext (fstPreimageEquiv_apply_coe x) :
            (Subtype.val : g ⁻¹' {f x} → Z) ∘ fstPreimageEquiv (f := f) (g := g) x =
              fun y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ↦ y.val.snd) ▸
            (continuous_snd.comp continuous_subtypeVal)
        continuous_invFun := IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr <|
          continuous_iff.mpr
            ⟨(funext (fst_fstPreimageEquiv_symm_apply x) :
                Pullback.fst ∘
                    (Subtype.val : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} → f.Pullback g) ∘
                    (fstPreimageEquiv (f := f) (g := g) x).symm =
                  fun _ : g ⁻¹' {f x} ↦ x) ▸ continuous_const,
              (funext (snd_fstPreimageEquiv_symm_apply x) :
                Pullback.snd ∘
                    (Subtype.val : (Pullback.fst : f.Pullback g → X) ⁻¹' {x} → f.Pullback g) ∘
                    (fstPreimageEquiv (f := f) (g := g) x).symm =
                  (Subtype.val : g ⁻¹' {f x} → Z)) ▸ continuous_subtypeVal⟩ } := by
  rfl

/-- Underlying equivalence of `PaperLib.Function.Pullback.fiberHomeomorph x`. -/
@[simp, grind =]
theorem fiberHomeomorph_toEquiv {f : X → Y} {g : Z → Y} (x : X) :
    (fiberHomeomorph (f := f) (g := g) x).toEquiv = fstPreimageEquiv x := by
  rfl

/-- Ambient `Z` value of `PaperLib.Function.Pullback.fiberHomeomorph x` at a fiber element `y`. -/
@[simp, grind =]
theorem coe_fiberHomeomorph_apply {f : X → Y} {g : Z → Y} (x : X)
    (y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x}) :
    (fiberHomeomorph x y : Z) = y.val.snd :=
  fstPreimageEquiv_apply_coe x y

/-- First coordinate of `(PaperLib.Function.Pullback.fiberHomeomorph x).symm z` is `x`. -/
@[simp, grind =]
theorem fst_coe_fiberHomeomorph_symm_apply {f : X → Y} {g : Z → Y} (x : X) (z : g ⁻¹' {f x}) :
    ((fiberHomeomorph (f := f) (g := g) x).symm z : f.Pullback g).fst = x :=
  fst_fstPreimageEquiv_symm_apply x z

/-- Second coordinate of `(PaperLib.Function.Pullback.fiberHomeomorph x).symm z` is `z`. -/
@[simp, grind =]
theorem snd_coe_fiberHomeomorph_symm_apply {f : X → Y} {g : Z → Y} (x : X) (z : g ⁻¹' {f x}) :
    ((fiberHomeomorph (f := f) (g := g) x).symm z : f.Pullback g).snd = z :=
  snd_fstPreimageEquiv_symm_apply x z

end StructuralHomeomorph

section ProjectionHomeomorph

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Z → Y}

/-- When `f : X → Y` is continuous and `g : Z → Y` is a homeomorphism, `Pullback.fst` upgrades to a
homeomorphism `f.Pullback g ≃ₜ X` with inverse
`x ↦ ⟨(x, (IsHomeomorph.homeomorph g hg).symm (f x)), ...⟩`. -/
@[expose]
noncomputable def fstHomeomorphOfIsHomeomorph (hf : Continuous f) (hg : IsHomeomorph g) :
    f.Pullback g ≃ₜ X where
  toFun := Pullback.fst
  invFun x :=
    ⟨(x, (IsHomeomorph.homeomorph g hg).symm (f x)),
      ((IsHomeomorph.homeomorph g hg).apply_symm_apply (f x)).symm.trans
        (IsHomeomorph.homeomorph_apply g hg _)⟩
  left_inv p := Pullback.ext rfl <|
    (Homeomorph.symm_apply_eq (IsHomeomorph.homeomorph g hg)).mpr
      (p.property.trans (IsHomeomorph.homeomorph_apply g hg p.snd).symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun :=
    continuous_iff.mpr ⟨continuous_id, (IsHomeomorph.homeomorph g hg).symm.continuous.comp hf⟩

/-- Explicit construction of `PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph`. -/
theorem fstHomeomorphOfIsHomeomorph_def (hf : Continuous f) (hg : IsHomeomorph g) :
    fstHomeomorphOfIsHomeomorph hf hg =
      { toFun := Pullback.fst
        invFun := fun x ↦
          ⟨(x, (IsHomeomorph.homeomorph g hg).symm (f x)),
            ((IsHomeomorph.homeomorph g hg).apply_symm_apply (f x)).symm.trans
              (IsHomeomorph.homeomorph_apply g hg _)⟩
        left_inv := fun p ↦ Pullback.ext rfl <|
          (Homeomorph.symm_apply_eq (IsHomeomorph.homeomorph g hg)).mpr
            (p.property.trans (IsHomeomorph.homeomorph_apply g hg p.snd).symm)
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_fst
        continuous_invFun :=
          continuous_iff.mpr
            ⟨continuous_id, (IsHomeomorph.homeomorph g hg).symm.continuous.comp hf⟩ } := by
  rfl

/-- Forward evaluation of `PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph hf hg` is
`p.fst`. -/
@[simp, grind =]
theorem fstHomeomorphOfIsHomeomorph_apply (hf : Continuous f) (hg : IsHomeomorph g)
    (p : f.Pullback g) :
    fstHomeomorphOfIsHomeomorph hf hg p = p.fst := by
  rfl

/-- Explicit inverse evaluation of `PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph`. -/
theorem fstHomeomorphOfIsHomeomorph_symm_apply (hf : Continuous f) (hg : IsHomeomorph g)
    (x : X) :
    (fstHomeomorphOfIsHomeomorph hf hg).symm x =
      ⟨(x, (IsHomeomorph.homeomorph g hg).symm (f x)),
        ((IsHomeomorph.homeomorph g hg).apply_symm_apply (f x)).symm.trans
          (IsHomeomorph.homeomorph_apply g hg _)⟩ := by
  rfl

/-- First coordinate of `(PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph hf hg).symm x` is
`x`. -/
@[simp, grind =]
theorem fst_fstHomeomorphOfIsHomeomorph_symm_apply (hf : Continuous f) (hg : IsHomeomorph g)
    (x : X) :
    ((fstHomeomorphOfIsHomeomorph hf hg).symm x).fst = x := by
  rfl

/-- Second coordinate of `(PaperLib.Function.Pullback.fstHomeomorphOfIsHomeomorph hf hg).symm x`
is `(IsHomeomorph.homeomorph g hg).symm (f x)`. -/
@[simp, grind =]
theorem snd_fstHomeomorphOfIsHomeomorph_symm_apply (hf : Continuous f) (hg : IsHomeomorph g)
    (x : X) :
    ((fstHomeomorphOfIsHomeomorph hf hg).symm x).snd =
      (IsHomeomorph.homeomorph g hg).symm (f x) := by
  rfl

/-- Symmetric projection homeomorphism: when `f : X → Y` is a homeomorphism and `g : Z → Y` is
continuous, `Pullback.snd` upgrades to a homeomorphism `f.Pullback g ≃ₜ Z` with inverse
`z ↦ ⟨((IsHomeomorph.homeomorph f hf).symm (g z), z), ...⟩`. -/
@[expose]
noncomputable def sndHomeomorphOfIsHomeomorph (hf : IsHomeomorph f) (hg : Continuous g) :
    f.Pullback g ≃ₜ Z where
  toFun := Pullback.snd
  invFun z :=
    ⟨((IsHomeomorph.homeomorph f hf).symm (g z), z),
      (IsHomeomorph.homeomorph_apply f hf _).symm.trans
        ((IsHomeomorph.homeomorph f hf).apply_symm_apply (g z))⟩
  left_inv p := Pullback.ext
    ((Homeomorph.symm_apply_eq (IsHomeomorph.homeomorph f hf)).mpr
      (p.property.symm.trans (IsHomeomorph.homeomorph_apply f hf p.fst).symm)) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun :=
    continuous_iff.mpr ⟨(IsHomeomorph.homeomorph f hf).symm.continuous.comp hg, continuous_id⟩

/-- Explicit construction of `PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph`. -/
theorem sndHomeomorphOfIsHomeomorph_def (hf : IsHomeomorph f) (hg : Continuous g) :
    sndHomeomorphOfIsHomeomorph hf hg =
      { toFun := Pullback.snd
        invFun := fun z ↦
          ⟨((IsHomeomorph.homeomorph f hf).symm (g z), z),
            (IsHomeomorph.homeomorph_apply f hf _).symm.trans
              ((IsHomeomorph.homeomorph f hf).apply_symm_apply (g z))⟩
        left_inv := fun p ↦ Pullback.ext
          ((Homeomorph.symm_apply_eq (IsHomeomorph.homeomorph f hf)).mpr
            (p.property.symm.trans (IsHomeomorph.homeomorph_apply f hf p.fst).symm)) rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_snd
        continuous_invFun :=
          continuous_iff.mpr
            ⟨(IsHomeomorph.homeomorph f hf).symm.continuous.comp hg, continuous_id⟩ } := by
  rfl

/-- Forward evaluation of `PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph hf hg` is
`p.snd`. -/
@[simp, grind =]
theorem sndHomeomorphOfIsHomeomorph_apply (hf : IsHomeomorph f) (hg : Continuous g)
    (p : f.Pullback g) :
    sndHomeomorphOfIsHomeomorph hf hg p = p.snd := by
  rfl

/-- Explicit inverse evaluation of `PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph`. -/
theorem sndHomeomorphOfIsHomeomorph_symm_apply (hf : IsHomeomorph f) (hg : Continuous g)
    (z : Z) :
    (sndHomeomorphOfIsHomeomorph hf hg).symm z =
      ⟨((IsHomeomorph.homeomorph f hf).symm (g z), z),
        (IsHomeomorph.homeomorph_apply f hf _).symm.trans
          ((IsHomeomorph.homeomorph f hf).apply_symm_apply (g z))⟩ := by
  rfl

/-- First coordinate of `(PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph hf hg).symm z` is
`(IsHomeomorph.homeomorph f hf).symm (g z)`. -/
@[simp, grind =]
theorem fst_sndHomeomorphOfIsHomeomorph_symm_apply (hf : IsHomeomorph f) (hg : Continuous g)
    (z : Z) :
    ((sndHomeomorphOfIsHomeomorph hf hg).symm z).fst =
      (IsHomeomorph.homeomorph f hf).symm (g z) := by
  rfl

/-- Second coordinate of `(PaperLib.Function.Pullback.sndHomeomorphOfIsHomeomorph hf hg).symm z`
is `z`. -/
@[simp, grind =]
theorem snd_sndHomeomorphOfIsHomeomorph_symm_apply (hf : IsHomeomorph f) (hg : Continuous g)
    (z : Z) :
    ((sndHomeomorphOfIsHomeomorph hf hg).symm z).snd = z := by
  rfl

end ProjectionHomeomorph

/-! ### Set-theoretic and separation-free topological base change -/

section SetBaseChange

variable {X Y Z : Type*}

/-- The range of `Pullback.fst : f.Pullback g → X` equals `f ⁻¹' Set.range g`. -/
@[simp, grind =]
theorem range_fst (f : X → Y) (g : Z → Y) :
    range (Pullback.fst : f.Pullback g → X) = f ⁻¹' range g := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.snd, p.property.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨(x, z), hz.symm⟩, rfl⟩

/-- The range of `Pullback.snd : f.Pullback g → Z` equals `g ⁻¹' Set.range f`. -/
@[simp, grind =]
theorem range_snd (f : X → Y) (g : Z → Y) :
    range (Pullback.snd : f.Pullback g → Z) = g ⁻¹' range f := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.fst, p.property⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(x, z), hx⟩, rfl⟩

/-- Base change of surjectivity along `Pullback.fst`: if `g` is surjective, then `Pullback.fst` is
surjective. -/
theorem surjective_fst {f : X → Y} {g : Z → Y} (hg : Function.Surjective g) :
    Function.Surjective (Pullback.fst : f.Pullback g → X) := by
  intro x
  obtain ⟨z, hz⟩ := hg (f x)
  exact ⟨⟨(x, z), hz.symm⟩, rfl⟩

/-- Base change of surjectivity along `Pullback.snd`: if `f` is surjective, then `Pullback.snd` is
surjective. -/
theorem surjective_snd {f : X → Y} {g : Z → Y} (hf : Function.Surjective f) :
    Function.Surjective (Pullback.snd : f.Pullback g → Z) := by
  intro z
  obtain ⟨x, hx⟩ := hf (g z)
  exact ⟨⟨(x, z), hx⟩, rfl⟩

/-- Base change of injectivity along `Pullback.fst`: if `g` is injective, then `Pullback.fst` is
injective. -/
theorem injective_fst {f : X → Y} {g : Z → Y} (hg : Function.Injective g) :
    Function.Injective (Pullback.fst : f.Pullback g → X) :=
  fun p q hpq ↦ Pullback.ext hpq (hg (p.property.symm.trans ((congrArg f hpq).trans q.property)))

/-- Base change of injectivity along `Pullback.snd`: if `f` is injective, then `Pullback.snd` is
injective. -/
theorem injective_snd {f : X → Y} {g : Z → Y} (hf : Function.Injective f) :
    Function.Injective (Pullback.snd : f.Pullback g → Z) :=
  fun p q hpq ↦ Pullback.ext (hf (p.property.trans ((congrArg g hpq).trans q.property.symm))) hpq

end SetBaseChange

section TopologicalBaseChange

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {g : Z → Y}

/-- Separation-free base change of `IsInducing` along `Pullback.fst`: if `f` is continuous and `g`
is inducing, then `Pullback.fst : f.Pullback g → X` is inducing. -/
theorem isInducing_fst (hf : Continuous f) (hg : IsInducing g) :
    IsInducing (Pullback.fst : f.Pullback g → X) := by
  rw [isInducing_iff]
  change (‹TopologicalSpace X›.induced Prod.fst ⊓ ‹TopologicalSpace Z›.induced Prod.snd).induced
      (Subtype.val : f.Pullback g → X × Z) =
    ‹TopologicalSpace X›.induced Pullback.fst
  rw [induced_inf, induced_compose, induced_compose, hg.eq_induced, induced_compose]
  have hcomm : g ∘ (Pullback.snd : f.Pullback g → Z) = f ∘ Pullback.fst :=
    (Function.pullback_comm_sq f g).symm
  change ‹TopologicalSpace X›.induced Pullback.fst ⊓
      ‹TopologicalSpace Y›.induced (g ∘ Pullback.snd) =
    ‹TopologicalSpace X›.induced Pullback.fst
  rw [hcomm, ← induced_compose]
  exact inf_eq_left.mpr (induced_mono (continuous_iff_le_induced.mp hf))

/-- Separation-free base change of `IsInducing` along `Pullback.snd`: if `f` is inducing and `g`
is continuous, then `Pullback.snd : f.Pullback g → Z` is inducing. -/
theorem isInducing_snd (hf : IsInducing f) (hg : Continuous g) :
    IsInducing (Pullback.snd : f.Pullback g → Z) :=
  (isInducing_fst hg hf).comp (swapHomeomorph f g).isInducing

/-- Separation-free base change of `IsEmbedding` along `Pullback.fst`: if `f` is continuous and `g`
is a topological embedding, then `Pullback.fst : f.Pullback g → X` is a topological embedding. -/
theorem isEmbedding_fst (hf : Continuous f) (hg : IsEmbedding g) :
    IsEmbedding (Pullback.fst : f.Pullback g → X) :=
  ⟨isInducing_fst hf hg.isInducing, injective_fst hg.injective⟩

/-- Separation-free base change of `IsEmbedding` along `Pullback.snd`: if `f` is a topological
embedding and `g` is continuous, then `Pullback.snd : f.Pullback g → Z` is a topological
embedding. -/
theorem isEmbedding_snd (hf : IsEmbedding f) (hg : Continuous g) :
    IsEmbedding (Pullback.snd : f.Pullback g → Z) :=
  (isEmbedding_fst hg hf).comp (swapHomeomorph f g).isEmbedding

/-- Separation-free base change of `IsOpenEmbedding` along `Pullback.fst`: if `f` is continuous and
`g` is an open embedding, then `Pullback.fst : f.Pullback g → X` is an open embedding. -/
theorem isOpenEmbedding_fst (hf : Continuous f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (Pullback.fst : f.Pullback g → X) :=
  ⟨isEmbedding_fst hf hg.isEmbedding, by
    rw [range_fst]
    exact hg.isOpen_range.preimage hf⟩

/-- Separation-free base change of `IsOpenEmbedding` along `Pullback.snd`: if `f` is an open
embedding and `g` is continuous, then `Pullback.snd : f.Pullback g → Z` is an open embedding. -/
theorem isOpenEmbedding_snd (hf : IsOpenEmbedding f) (hg : Continuous g) :
    IsOpenEmbedding (Pullback.snd : f.Pullback g → Z) :=
  (isOpenEmbedding_fst hg hf).comp (swapHomeomorph f g).isOpenEmbedding

/-- Separation-free base change of `IsClosedEmbedding` along `Pullback.fst`: if `f` is continuous
and `g` is a closed embedding, then `Pullback.fst : f.Pullback g → X` is a closed embedding. -/
theorem isClosedEmbedding_fst (hf : Continuous f) (hg : IsClosedEmbedding g) :
    IsClosedEmbedding (Pullback.fst : f.Pullback g → X) :=
  ⟨isEmbedding_fst hf hg.isEmbedding, by
    rw [range_fst]
    exact hg.isClosed_range.preimage hf⟩

/-- Separation-free base change of `IsClosedEmbedding` along `Pullback.snd`: if `f` is a closed
embedding and `g` is continuous, then `Pullback.snd : f.Pullback g → Z` is a closed embedding. -/
theorem isClosedEmbedding_snd (hf : IsClosedEmbedding f) (hg : Continuous g) :
    IsClosedEmbedding (Pullback.snd : f.Pullback g → Z) :=
  (isClosedEmbedding_fst hg hf).comp (swapHomeomorph f g).isClosedEmbedding

/-- Separation-free base change of `IsOpenMap` along `Pullback.fst`: if `f` is continuous and `g`
is an open map, then `Pullback.fst : f.Pullback g → X` is an open map. -/
theorem isOpenMap_fst (hf : Continuous f) (hg : IsOpenMap g) :
    IsOpenMap (Pullback.fst : f.Pullback g → X) := by
  intro O hO
  obtain ⟨W, hWo, rfl⟩ := isInducing_subtypeVal.isOpen_iff.mp hO
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨⟨⟨x, z⟩, hxz⟩, hpW, rfl⟩
  obtain ⟨U, V, hUo, hVo, hxU, hzV, hUV⟩ := isOpen_prod_iff.mp hWo x z hpW
  refine ⟨U ∩ f ⁻¹' (g '' V), ?_, hUo.inter ((hg V hVo).preimage hf), ⟨hxU, z, hzV, hxz.symm⟩⟩
  rintro x' ⟨hx'U, z', hz'V, hgz'⟩
  exact ⟨⟨(x', z'), hgz'.symm⟩, hUV ⟨hx'U, hz'V⟩, rfl⟩

/-- Separation-free base change of `IsOpenMap` along `Pullback.snd`: if `f` is an open map and `g`
is continuous, then `Pullback.snd : f.Pullback g → Z` is an open map. -/
theorem isOpenMap_snd (hf : IsOpenMap f) (hg : Continuous g) :
    IsOpenMap (Pullback.snd : f.Pullback g → Z) :=
  (isOpenMap_fst hg hf).comp (swapHomeomorph f g).isOpenMap

/-- Separation-free base change of `IsOpenQuotientMap` along `Pullback.fst`: if `f` is continuous
and `g` is an open quotient map, then `Pullback.fst : f.Pullback g → X` is an open quotient map. -/
theorem isOpenQuotientMap_fst (hf : Continuous f) (hg : IsOpenQuotientMap g) :
    IsOpenQuotientMap (Pullback.fst : f.Pullback g → X) :=
  ⟨surjective_fst hg.surjective, continuous_fst, isOpenMap_fst hf hg.isOpenMap⟩

/-- Separation-free base change of `IsOpenQuotientMap` along `Pullback.snd`: if `f` is an open
quotient map and `g` is continuous, then `Pullback.snd : f.Pullback g → Z` is an open quotient
map. -/
theorem isOpenQuotientMap_snd (hf : IsOpenQuotientMap f) (hg : Continuous g) :
    IsOpenQuotientMap (Pullback.snd : f.Pullback g → Z) :=
  ⟨surjective_snd hf.surjective, continuous_snd, isOpenMap_snd hf.isOpenMap hg⟩

end TopologicalBaseChange

/-! ### Functoriality for cospan morphisms (`Function.mapPullback`) -/

section MapPullback

variable {X₁ X₂ Z₁ Z₂ : Type*} {Y₁ : Sort*} {Y₂ : Sort*}
  {f₁ : X₁ → Y₁} {g₁ : Z₁ → Y₁} {f₂ : X₂ → Y₂} {g₂ : Z₂ → Y₂}

/-- First coordinate of `_root_.Function.mapPullback mapX mapY mapZ commX commZ p`. -/
@[simp, grind =]
theorem fst_mapPullback (mapX : X₁ → X₂) (mapY : Y₁ → Y₂) (mapZ : Z₁ → Z₂)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) (p : Pullback f₁ g₁) :
    (_root_.Function.mapPullback mapX mapY mapZ commX commZ p).fst = mapX p.fst :=
  rfl

/-- Second coordinate of `_root_.Function.mapPullback mapX mapY mapZ commX commZ p`. -/
@[simp, grind =]
theorem snd_mapPullback (mapX : X₁ → X₂) (mapY : Y₁ → Y₂) (mapZ : Z₁ → Z₂)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) (p : Pullback f₁ g₁) :
    (_root_.Function.mapPullback mapX mapY mapZ commX commZ p).snd = mapZ p.snd :=
  rfl

/-- Ambient product-space value of `_root_.Function.mapPullback mapX mapY mapZ commX commZ p`. -/
theorem coe_mapPullback (mapX : X₁ → X₂) (mapY : Y₁ → Y₂) (mapZ : Z₁ → Z₂)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) (p : Pullback f₁ g₁) :
    ((_root_.Function.mapPullback mapX mapY mapZ commX commZ p : Pullback f₂ g₂) : X₂ × Z₂) =
      Prod.map mapX mapZ (p : X₁ × Z₁) :=
  rfl

/-- Injectivity of `_root_.Function.mapPullback`: if the outer leg maps `mapX` and `mapZ` are
injective, then `_root_.Function.mapPullback mapX mapY mapZ commX commZ` is injective. -/
theorem injective_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : Function.Injective mapX) (hZ : Function.Injective mapZ)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    Function.Injective (_root_.Function.mapPullback mapX mapY mapZ commX commZ) := by
  intro p q hpq
  have hpq1 : mapX p.fst = mapX q.fst := congrArg _root_.Function.Pullback.fst hpq
  have hpq2 : mapZ p.snd = mapZ q.snd := congrArg _root_.Function.Pullback.snd hpq
  exact Subtype.ext (Prod.ext (hX hpq1) (hZ hpq2))

/-- Range preimage identity for `_root_.Function.mapPullback`: when `mapY` is injective, the range
of `_root_.Function.mapPullback mapX mapY mapZ commX commZ` is the preimage under `Subtype.val` of
`Set.range (Prod.map mapX mapZ)`. -/
theorem range_mapPullback_of_injective {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hY : Function.Injective mapY) (commX : f₂ ∘ mapX = mapY ∘ f₁)
    (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    range (_root_.Function.mapPullback mapX mapY mapZ commX commZ) =
      (Subtype.val : Pullback f₂ g₂ → X₂ × Z₂) ⁻¹' range (Prod.map mapX mapZ) := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p : X₁ × Z₁), rfl⟩
  · rintro ⟨⟨x, z⟩, hab⟩
    have hx : mapX x = q.fst := congrArg Prod.fst hab
    have hz : mapZ z = q.snd := congrArg Prod.snd hab
    have hfg : f₁ x = g₁ z := hY <| by
      calc
        mapY (f₁ x) = f₂ (mapX x) := (congrFun commX x).symm
        _ = f₂ q.fst := congrArg f₂ hx
        _ = g₂ q.snd := q.property
        _ = g₂ (mapZ z) := congrArg g₂ hz.symm
        _ = mapY (g₁ z) := congrFun commZ z
    exact ⟨⟨(x, z), hfg⟩, Subtype.ext (Prod.ext hx hz)⟩

section Topological

variable [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]

/-- Continuity of `_root_.Function.mapPullback`: if `mapX` and `mapZ` are continuous, then
`_root_.Function.mapPullback mapX mapY mapZ commX commZ` is continuous, with no topology on
`Y₁` or `Y₂`. -/
@[fun_prop]
theorem continuous_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : Continuous mapX) (hZ : Continuous mapZ)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    Continuous (_root_.Function.mapPullback mapX mapY mapZ commX commZ) := by
  refine (IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : Pullback f₂ g₂ → X₂ × Z₂)).isInducing.continuous_iff.mpr ?_
  change Continuous (Prod.map mapX mapZ ∘ (Subtype.val : Pullback f₁ g₁ → X₁ × Z₁))
  exact (hX.prodMap hZ).comp continuous_subtypeVal

/-- Preservation of `IsInducing` by `_root_.Function.mapPullback`: if `mapX` and `mapZ` are
inducing, then `_root_.Function.mapPullback mapX mapY mapZ commX commZ` is inducing. -/
theorem isInducing_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : IsInducing mapX) (hZ : IsInducing mapZ)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    IsInducing (_root_.Function.mapPullback mapX mapY mapZ commX commZ) :=
  IsInducing.of_comp (continuous_mapPullback hX.continuous hZ.continuous commX commZ)
    continuous_subtypeVal
    ((hX.prodMap hZ).comp
      (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Pullback f₁ g₁ → X₁ × Z₁)).isInducing)

/-- Preservation of `IsEmbedding` by `_root_.Function.mapPullback`: if `mapX` and `mapZ` are
topological embeddings, then `_root_.Function.mapPullback mapX mapY mapZ commX commZ` is a
topological embedding. -/
theorem isEmbedding_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : IsEmbedding mapX) (hZ : IsEmbedding mapZ)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    IsEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) :=
  ⟨isInducing_mapPullback hX.isInducing hZ.isInducing commX commZ,
    injective_mapPullback hX.injective hZ.injective commX commZ⟩

/-- Three-corner closed-embedding theorem for fiber products: if `mapX` and `mapZ` are closed
embeddings and `mapY` is injective, then `_root_.Function.mapPullback mapX mapY mapZ commX commZ`
is a closed embedding. -/
theorem isClosedEmbedding_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : IsClosedEmbedding mapX) (hZ : IsClosedEmbedding mapZ) (hY : Function.Injective mapY)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    IsClosedEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) :=
  ⟨isEmbedding_mapPullback hX.isEmbedding hZ.isEmbedding commX commZ, by
    rw [range_mapPullback_of_injective hY commX commZ]
    exact (hX.prodMap hZ).isClosed_range.preimage continuous_subtypeVal⟩

/-- Three-corner open-embedding theorem for fiber products: if `mapX` and `mapZ` are open
embeddings and `mapY` is injective, then `_root_.Function.mapPullback mapX mapY mapZ commX commZ`
is an open embedding. -/
theorem isOpenEmbedding_mapPullback {mapX : X₁ → X₂} {mapY : Y₁ → Y₂} {mapZ : Z₁ → Z₂}
    (hX : IsOpenEmbedding mapX) (hZ : IsOpenEmbedding mapZ) (hY : Function.Injective mapY)
    (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁) :
    IsOpenEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) :=
  ⟨isEmbedding_mapPullback hX.isEmbedding hZ.isEmbedding commX commZ, by
    rw [range_mapPullback_of_injective hY commX commZ]
    exact (hX.prodMap hZ).isOpen_range.preimage continuous_subtypeVal⟩

end Topological

end MapPullback

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

/-- Positive Hausdorff witness on `ℝ`: the fiber-product locus `{p : ℝ × ℝ | p.1 ^ 2 = p.2 ^ 2}` of
`x ↦ x ^ 2` with itself is closed in `ℝ × ℝ`. -/
theorem isClosed_setOf_sq_eq_sq_real :
    IsClosed {p : ℝ × ℝ | p.1 ^ 2 = p.2 ^ 2} :=
  isClosed_setOf_eq (continuous_pow 2) (continuous_pow 2)

/-- Positive Hausdorff witness on `ℝ`: the subspace inclusion of the fiber product of `x ↦ x ^ 2`
with itself into `ℝ × ℝ` is a closed embedding. -/
theorem isClosedEmbedding_subtypeVal_sq_real :
    IsClosedEmbedding
      (Subtype.val : Pullback (fun x : ℝ ↦ x ^ 2) (fun z : ℝ ↦ z ^ 2) → ℝ × ℝ) :=
  isClosedEmbedding_subtypeVal (continuous_pow 2) (continuous_pow 2)

/-- Indicator of `(0, ∞)` on `ℝ` valued in `Bool` equipped with the indiscrete topology `⊤`. -/
@[expose]
noncomputable def indiscretePosIndicator (x : ℝ) :
    WithTopology Bool (⊤ : TopologicalSpace Bool) := by
  classical
  exact WithTopology.toTopology (⊤ : TopologicalSpace Bool) (decide (0 < x))

/-- `indiscretePosIndicator x` equals `WithTopology.toTopology ⊤ true` if and only if `0 < x`. -/
@[simp, grind =]
theorem indiscretePosIndicator_eq_true_iff (x : ℝ) :
    indiscretePosIndicator x =
      WithTopology.toTopology (⊤ : TopologicalSpace Bool) true ↔ 0 < x := by
  classical
  simp [indiscretePosIndicator]

/-- Every map into `WithTopology Bool ⊤` is continuous; in particular, `indiscretePosIndicator` is
continuous. -/
theorem continuous_indiscretePosIndicator : Continuous indiscretePosIndicator := by
  refine continuous_def.mpr fun U hU ↦ ?_
  rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff] at hU
  rcases hU with hU | hU
  · have hemp : U = ∅ :=
      image_eq_empty.mp (WithTopology.preimage_toTopology (⊤ : TopologicalSpace Bool) U ▸ hU)
    rw [hemp, preimage_empty]
    exact isOpen_empty
  · have huniv : U = univ := by
      ext b
      have hb : WithTopology.ofTopology b ∈
          WithTopology.toTopology (⊤ : TopologicalSpace Bool) ⁻¹' U := by
        rw [hU]
        exact mem_univ _
      simpa using hb
    rw [huniv, preimage_univ]
    exact isOpen_univ

/-- Sharpness witness for Hausdorff diagonal closedness: both `indiscretePosIndicator` and the
constant `true` map from `ℝ` into indiscrete `WithTopology Bool ⊤` are continuous, yet their
fiber-product locus `{p : ℝ × ℝ | indiscretePosIndicator p.1 = toTopology ⊤ true}` equals
`(0, ∞) × ℝ` and is not closed in `ℝ × ℝ`. -/
theorem not_isClosed_setOf_indiscretePosIndicator_eq_true :
    Continuous indiscretePosIndicator ∧
      Continuous (fun _ : ℝ ↦ WithTopology.toTopology (⊤ : TopologicalSpace Bool) true) ∧
      ¬ IsClosed
        {p : ℝ × ℝ |
          indiscretePosIndicator p.1 =
            WithTopology.toTopology (⊤ : TopologicalSpace Bool) true} := by
  refine ⟨continuous_indiscretePosIndicator, continuous_const, fun hcl ↦ ?_⟩
  have hIoi : IsClosed (Ioi (0 : ℝ)) := by
    have hpre : IsClosed ((fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹'
        {p : ℝ × ℝ |
          indiscretePosIndicator p.1 =
            WithTopology.toTopology (⊤ : TopologicalSpace Bool) true}) :=
      hcl.preimage (continuous_id.prodMk continuous_const)
    convert hpre using 1
    ext x
    simp
  have hmem : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
    rw [← hIoi.closure_eq, closure_Ioi]
    exact le_rfl
  exact lt_irrefl 0 hmem

/-- Nontrivial positive witness: there exist nontrivial spaces `X`, `Y`, `Z` with Hausdorff `Y` and
continuous maps `f : X → Y`, `g : Z → Y` whose fiber product `f.Pullback g` is nontrivial and
embeds as a closed subspace of `X × Z`. -/
theorem exists_isClosedEmbedding_subtypeVal_nontrivial :
    ∃ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : TopologicalSpace Z) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Nontrivial Z)
      (f : X → Y) (g : Z → Y),
      Continuous f ∧ Continuous g ∧ Nontrivial (f.Pullback g) ∧
        IsClosedEmbedding (Subtype.val : f.Pullback g → X × Z) := by
  refine ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun x ↦ x ^ 2, fun z ↦ z ^ 2, continuous_pow 2,
    continuous_pow 2, ?_, isClosedEmbedding_subtypeVal_sq_real⟩
  refine ⟨⟨(0, 0), rfl⟩, ⟨(1, 1), rfl⟩, fun h ↦ zero_ne_one (α := ℝ) ?_⟩
  exact congrArg (fun p ↦ p.val.1) h

/-- Nontrivial sharpness witness: without `T2Space Y`, there exist nontrivial spaces `X`, `Y`, `Z`
and continuous maps `f : X → Y`, `g : Z → Y` whose fiber-product locus `{p : X × Z | f p.1 = g p.2}`
is not closed in `X × Z`. -/
theorem exists_continuous_not_isClosed_setOf_eq_nontrivial :
    ∃ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z)
      (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Nontrivial Z) (f : X → Y) (g : Z → Y),
      Continuous f ∧ Continuous g ∧ ¬ IsClosed {p : X × Z | f p.1 = g p.2} := by
  have hY : Nontrivial (WithTopology Bool (⊤ : TopologicalSpace Bool)) :=
    (WithTopology.equiv Bool (⊤ : TopologicalSpace Bool)).nontrivial
  obtain ⟨hf, hg, hnot⟩ := not_isClosed_setOf_indiscretePosIndicator_eq_true
  exact ⟨ℝ, WithTopology Bool (⊤ : TopologicalSpace Bool), ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, hY, inferInstance, indiscretePosIndicator,
    fun _ ↦ WithTopology.toTopology (⊤ : TopologicalSpace Bool) true, hf, hg, hnot⟩

/-- Positive nontrivial witness for `isClosedEmbedding_mapPullback`: restricting `x ^ 2 = z ^ 2`
from `[0, ∞)` to `ℝ` via `(Subtype.val, id, Subtype.val)` satisfies all closed-embedding
cospan-morphism hypotheses with nontrivial factors, base, and pullbacks. -/
theorem exists_isClosedEmbedding_mapPullback_nontrivial :
    ∃ (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type)
      (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂)
      (_ : TopologicalSpace Z₁) (_ : TopologicalSpace Z₂)
      (f₁ : X₁ → Y₁) (g₁ : Z₁ → Y₁) (f₂ : X₂ → Y₂) (g₂ : Z₂ → Y₂)
      (mapX : X₁ → X₂) (mapY : Y₁ → Y₂) (mapZ : Z₁ → Z₂)
      (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁),
      IsClosedEmbedding mapX ∧ IsClosedEmbedding mapZ ∧ Function.Injective mapY ∧
        Nontrivial X₁ ∧ Nontrivial Y₁ ∧ Nontrivial Z₁ ∧
        Nontrivial (Pullback f₁ g₁) ∧ Nontrivial (Pullback f₂ g₂) ∧
        IsClosedEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) := by
  have hX₁ : Nontrivial (Ici (0 : ℝ)) :=
    ⟨⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hpb₁ : Nontrivial (Pullback (fun x : Ici (0 : ℝ) ↦ (x : ℝ) ^ 2)
      (fun z : Ici (0 : ℝ) ↦ (z : ℝ) ^ 2)) :=
    ⟨⟨⟨(⟨0, le_rfl⟩, ⟨0, le_rfl⟩), rfl⟩, ⟨(⟨1, zero_le_one⟩, ⟨1, zero_le_one⟩), rfl⟩,
      fun h ↦ zero_ne_one (α := ℝ) (congrArg (fun p ↦ (p.fst : ℝ)) h)⟩⟩
  have hpb₂ : Nontrivial (Pullback (fun x : ℝ ↦ x ^ 2) (fun z : ℝ ↦ z ^ 2)) :=
    ⟨⟨⟨(0, 0), by norm_num⟩, ⟨(1, 1), by norm_num⟩,
      fun h ↦ zero_ne_one (α := ℝ) (congrArg (fun p ↦ p.fst) h)⟩⟩
  refine ⟨Ici (0 : ℝ), ℝ, ℝ, ℝ, Ici (0 : ℝ), ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun x ↦ (x : ℝ) ^ 2, fun z ↦ (z : ℝ) ^ 2, fun x ↦ x ^ 2, fun z ↦ z ^ 2,
    Subtype.val, id, Subtype.val, rfl, rfl,
    isClosed_Ici.isClosedEmbedding_subtypeVal, isClosed_Ici.isClosedEmbedding_subtypeVal,
    Function.injective_id, hX₁, inferInstance, hX₁, hpb₁, hpb₂,
    isClosedEmbedding_mapPullback
      (f₁ := fun x : Ici (0 : ℝ) ↦ (x : ℝ) ^ 2) (g₁ := fun z : Ici (0 : ℝ) ↦ (z : ℝ) ^ 2)
      (f₂ := fun x : ℝ ↦ x ^ 2) (g₂ := fun z : ℝ ↦ z ^ 2)
      isClosed_Ici.isClosedEmbedding_subtypeVal
      isClosed_Ici.isClosedEmbedding_subtypeVal Function.injective_id rfl rfl⟩

/-- Sharpness witness for `isClosedEmbedding_mapPullback`: `Injective mapY` cannot be dropped,
even when `mapX` and `mapZ` are closed embeddings and `X₁`, `Y₁`, `Z₁` are nontrivial; the induced
map is still a topological embedding, yet fails to be a closed embedding. -/
theorem exists_not_isClosedEmbedding_mapPullback_of_not_injective :
    ∃ (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type)
      (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂)
      (_ : TopologicalSpace Z₁) (_ : TopologicalSpace Z₂)
      (f₁ : X₁ → Y₁) (g₁ : Z₁ → Y₁) (f₂ : X₂ → Y₂) (g₂ : Z₂ → Y₂)
      (mapX : X₁ → X₂) (mapY : Y₁ → Y₂) (mapZ : Z₁ → Z₂)
      (commX : f₂ ∘ mapX = mapY ∘ f₁) (commZ : g₂ ∘ mapZ = mapY ∘ g₁),
      Nontrivial X₁ ∧ Nontrivial Y₁ ∧ Nontrivial Z₁ ∧
        IsClosedEmbedding mapX ∧ IsClosedEmbedding mapZ ∧ ¬ Function.Injective mapY ∧
        IsEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) ∧
        ¬ IsClosedEmbedding (_root_.Function.mapPullback mapX mapY mapZ commX commZ) := by
  let f₁ : ℝ → Bool := fun x ↦ decide (0 < x)
  let g₁ : ℝ → Bool := fun _ ↦ true
  let f₂ : ℝ → Unit := fun _ ↦ ()
  let g₂ : ℝ → Unit := fun _ ↦ ()
  let mapY : Bool → Unit := fun _ ↦ ()
  have hemb : IsEmbedding
      (_root_.Function.mapPullback (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂)
        id mapY id rfl rfl) :=
    isEmbedding_mapPullback (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂)
      (mapY := mapY) IsEmbedding.id IsEmbedding.id rfl rfl
  refine ⟨ℝ, ℝ, Bool, Unit, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    f₁, g₁, f₂, g₂, id, mapY, id, rfl, rfl,
    inferInstance, inferInstance, inferInstance,
    (Homeomorph.refl ℝ).isClosedEmbedding, (Homeomorph.refl ℝ).isClosedEmbedding,
    fun h ↦ Bool.false_ne_true (h rfl), hemb, fun hce ↦ ?_⟩
  let s : ℝ → Pullback f₂ g₂ := fun x ↦ ⟨(x, 0), rfl⟩
  have hs : Continuous s := continuous_iff.mpr ⟨continuous_id, continuous_const⟩
  have hpre : IsClosed (s ⁻¹' range (_root_.Function.mapPullback id mapY id rfl rfl :
      Pullback f₁ g₁ → Pullback f₂ g₂)) :=
    hce.isClosed_range.preimage hs
  have hIoi : IsClosed (Ioi (0 : ℝ)) := by
    convert hpre using 1
    ext x
    constructor
    · intro hx
      have hx0 : 0 < x := hx
      refine ⟨⟨(x, 0), ?_⟩, Pullback.ext rfl rfl⟩
      simp [f₁, g₁, hx0]
    · rintro ⟨p, hp⟩
      have hfst : p.fst = x := congrArg _root_.Function.Pullback.fst hp
      have hp2 : decide (0 < p.fst) = true := p.property
      rw [hfst, decide_eq_true_eq] at hp2
      exact hp2
  have hmem : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
    rw [← hIoi.closure_eq, closure_Ioi]
    exact le_rfl
  exact lt_irrefl 0 hmem

end Witnesses

end PaperLib.Function.Pullback
