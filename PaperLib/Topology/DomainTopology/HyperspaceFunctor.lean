module

public import PaperLib.Topology.DomainTopology.CompactSaturateds
public import PaperLib.Topology.DomainTopology.WellFilterification
public import PaperLib.Topology.Sets.LowerPowerspace
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Smyth and Hoare Hyperspace Functors on Topological Spaces

This module develops the Smyth and Hoare powerdomain endofunctors on `TopCat`:

1. **Smyth hyperspaces** $P_S(X)$ (`TopologicalSpace.SmythHyperspace X`) and
   $P_{S,\emptyset}(X)$ (`TopologicalSpace.SmythHyperspaceZero X`) on nonempty and arbitrary
   compact saturated subsets, together with upper Vietoris box sets, continuous pushforwards,
   principal singleton-saturation units, and endofunctors `TopCat.smythFunctor` and
   `TopCat.smythZeroFunctor`.
2. **Hoare hyperspaces** $P_H(X)$ (`TopologicalSpace.HoareHyperspace X`) and
   $P_{H,\emptyset}(X)$ (`TopologicalSpace.HoareHyperspaceZero X`) on nonempty and arbitrary
   closed subsets, together with lower Vietoris diamond sets, continuous pushforwards,
   principal singleton-closure units, and endofunctors `TopCat.hoareFunctor` and
   `TopCat.hoareZeroFunctor`.
3. **Non-degenerate positive and negative witnesses** separating the nonempty hyperspaces from
   their zero-included variants (`carrier_ne_empty_smythHyperspace`,
   `exists_carrier_eq_empty_smythHyperspaceZero_bool`, `carrier_ne_empty_hoareHyperspace`,
   `exists_coe_eq_empty_hoareHyperspaceZero_bool`, `smythBox_empty`, `hoareDiamond_empty`) and
   establishing nontriviality on `Bool` (`nontrivial_smythHyperspace_bool`,
   `nontrivial_hoareHyperspace_bool`).

## Main declarations

- `TopologicalSpace.SmythHyperspace`, `TopologicalSpace.SmythHyperspaceZero`,
  `TopologicalSpace.smythBox`, `TopologicalSpace.smythZeroBox`, `TopologicalSpace.smythMap`,
  `TopologicalSpace.smythZeroMap`, `TopologicalSpace.smythUnit`,
  `TopologicalSpace.smythZeroUnit`, `TopCat.smythFunctor`, `TopCat.smythZeroFunctor`: Smyth
  hyperspaces, upper Vietoris boxes, pushforwards, natural principal units, and `TopCat` functors.
- `TopologicalSpace.HoareHyperspace`, `TopologicalSpace.HoareHyperspaceZero`,
  `TopologicalSpace.hoareDiamond`, `TopologicalSpace.hoareZeroDiamond`,
  `TopologicalSpace.hoareMap`, `TopologicalSpace.hoareZeroMap`, `TopologicalSpace.hoareUnit`,
  `TopologicalSpace.hoareZeroUnit`, `TopCat.hoareFunctor`, `TopCat.hoareZeroFunctor`: Hoare
  hyperspaces, lower Vietoris diamonds, pushforwards, natural principal units, and `TopCat`
  functors.
- `TopologicalSpace.carrier_ne_empty_smythHyperspace`,
  `TopologicalSpace.exists_carrier_eq_empty_smythHyperspaceZero_bool`,
  `TopologicalSpace.carrier_ne_empty_hoareHyperspace`,
  `TopologicalSpace.exists_coe_eq_empty_hoareHyperspaceZero_bool`,
  `TopologicalSpace.nontrivial_smythHyperspace_bool`,
  `TopologicalSpace.nontrivial_hoareHyperspace_bool`: positive and negative separation witnesses.
-/

public section

open Set CategoryTheory

universe u

namespace TopologicalSpace

/-! ### 1. Smyth Hyperspaces and Endofunctors on `TopCat` -/

section Smyth

/-- The Smyth hyperspace $P_S(X)$ of nonempty compact saturated subsets of $X$ equipped with the
upper Vietoris topology, reusing `TopologicalSpace.SmythPowerSpace`. -/
abbrev SmythHyperspace (X : Type*) [TopologicalSpace X] : Type _ :=
  SmythPowerSpace X

/-- The Smyth hyperspace with empty set $P_{S,\emptyset}(X)$ of all compact saturated subsets of
$X$ equipped with the upper Vietoris topology. -/
abbrev SmythHyperspaceZero (X : Type*) [TopologicalSpace X] : Type _ :=
  UpperVietorisSpace (compactSaturateds X)

/-- Every compact saturated subset of $X$ is saturated, so `SmythHyperspaceZero X` is a $T_0$
space. -/
instance instT0SpaceSmythHyperspaceZero (X : Type*) [TopologicalSpace X] :
    T0Space (SmythHyperspaceZero X) :=
  UpperVietorisSpace.t0Space_of_forall_stableUnderGeneralization fun _ hK ↦
    hK.stableUnderGeneralization

/-- The upper Vietoris box $\Box U = \{K \in P_S(X) \mid K \subseteq U\}$ in
`SmythHyperspace X`. -/
@[expose]
def smythBox {X : Type*} [TopologicalSpace X] (U : Set X) : Set (SmythHyperspace X) :=
  UpperVietorisSpace.upperBox U

/-- Definitional unfolding of `TopologicalSpace.smythBox`. -/
theorem smythBox_def {X : Type*} [TopologicalSpace X] (U : Set X) :
    smythBox U = UpperVietorisSpace.upperBox U :=
  rfl

/-- Membership characterization for `TopologicalSpace.smythBox`. -/
@[simp, grind =]
theorem mem_smythBox_iff {X : Type*} [TopologicalSpace X] {U : Set X} {K : SmythHyperspace X} :
    K ∈ smythBox U ↔ K.carrier ⊆ U :=
  Iff.rfl

/-- For every open subset `U ⊆ X`, `smythBox U` is open in `SmythHyperspace X`. -/
theorem isOpen_smythBox {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen (smythBox U) :=
  UpperVietorisSpace.isOpen_upperBox hU

/-- The upper Vietoris box of the empty set in `SmythHyperspace X` is empty, since every
Smyth hyperspace element has nonempty carrier. -/
@[simp, grind =]
theorem smythBox_empty (X : Type*) [TopologicalSpace X] :
    smythBox (∅ : Set X) = ∅ := by
  ext K
  simp only [mem_smythBox_iff, subset_empty_iff, mem_empty_iff_false, iff_false]
  exact K.mem_family.1.ne_empty

/-- The upper Vietoris box $\Box U = \{K \in P_{S,\emptyset}(X) \mid K \subseteq U\}$ in
`SmythHyperspaceZero X`. -/
@[expose]
def smythZeroBox {X : Type*} [TopologicalSpace X] (U : Set X) : Set (SmythHyperspaceZero X) :=
  UpperVietorisSpace.upperBox U

/-- Definitional unfolding of `TopologicalSpace.smythZeroBox`. -/
theorem smythZeroBox_def {X : Type*} [TopologicalSpace X] (U : Set X) :
    smythZeroBox U = UpperVietorisSpace.upperBox U :=
  rfl

/-- Membership characterization for `TopologicalSpace.smythZeroBox`. -/
@[simp, grind =]
theorem mem_smythZeroBox_iff {X : Type*} [TopologicalSpace X] {U : Set X}
    {K : SmythHyperspaceZero X} :
    K ∈ smythZeroBox U ↔ K.carrier ⊆ U :=
  Iff.rfl

/-- For every open subset `U ⊆ X`, `smythZeroBox U` is open in `SmythHyperspaceZero X`. -/
theorem isOpen_smythZeroBox {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen (smythZeroBox U) :=
  UpperVietorisSpace.isOpen_upperBox hU

private lemma nhdsKer_image_eq_self {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompactSaturated K) :
    nhdsKer (id '' K) = K := by
  rw [image_id]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_nhdsKer
  obtain ⟨y, hy, hxy⟩ := mem_nhdsKer_iff_specializes.mp hx
  exact hK.stableUnderGeneralization hxy hy

private lemma nhdsKer_image_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) {K : Set X} (hK : IsCompactSaturated K) :
    nhdsKer ((g.comp f) '' K) = nhdsKer (g '' nhdsKer (f '' K)) := by
  have hcomp : ((g.comp f : C(X, Z)) '' K) = g '' (f '' K) := image_comp g f K
  rw [hcomp]
  refine Subset.antisymm (nhdsKer_mono (image_mono subset_nhdsKer)) ?_
  have hsat : StableUnderGeneralization (nhdsKer (g '' (f '' K))) :=
    ((hK.isCompact.image f.continuous).image
      g.continuous).isCompactSaturated_nhdsKer.stableUnderGeneralization
  refine PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization
    (fun z hz ↦ ?_) hsat
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨w, hw, hyw⟩ := mem_nhdsKer_iff_specializes.mp hy
  exact mem_nhdsKer_iff_specializes.mpr ⟨g w, mem_image_of_mem g hw, hyw.map g.continuous⟩

/-- Continuous pushforward `C(SmythHyperspace X, SmythHyperspace Y)` sending `K` to
`nhdsKer (f '' K.carrier)`. -/
@[expose]
def smythMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(SmythHyperspace X, SmythHyperspace Y) where
  toFun K :=
    ⟨nhdsKer (f '' K.carrier),
      let ⟨x, hx⟩ := K.mem_family.1
      ⟨f x, subset_nhdsKer (mem_image_of_mem f hx)⟩,
      K.mem_family.2.nhdsKer_image f.continuous⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl⟩
    have hpre : (fun K : SmythHyperspace X ↦
        (⟨nhdsKer (f '' K.carrier),
          let ⟨x, hx⟩ := K.mem_family.1
          ⟨f x, subset_nhdsKer (mem_image_of_mem f hx)⟩,
          K.mem_family.2.nhdsKer_image f.continuous⟩ : SmythHyperspace Y)) ⁻¹'
        UpperVietorisSpace.upperBox V = UpperVietorisSpace.upperBox (f ⁻¹' V) := by
      ext K
      simp only [mem_preimage, UpperVietorisSpace.mem_upperBox_iff]
      refine ⟨fun h ↦ image_subset_iff.mp (subset_nhdsKer.trans h), fun h ↦ ?_⟩
      exact nhdsKer_minimal (image_subset_iff.mpr h) hV
    exact hpre ▸ UpperVietorisSpace.isOpen_upperBox (hV.preimage f.continuous)

/-- Definitional unfolding of `TopologicalSpace.smythMap`. -/
theorem smythMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (K : SmythHyperspace X) :
    smythMap f K =
      ⟨nhdsKer (f '' K.carrier),
        let ⟨x, hx⟩ := K.mem_family.1
        ⟨f x, subset_nhdsKer (mem_image_of_mem f hx)⟩,
        K.mem_family.2.nhdsKer_image f.continuous⟩ :=
  rfl

/-- Underlying compact saturated carrier of `smythMap f K`. -/
@[simp, grind =]
theorem carrier_smythMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (K : SmythHyperspace X) :
    (smythMap f K).carrier = nhdsKer (f '' K.carrier) :=
  rfl

/-- `smythMap` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =]
theorem smythMap_id (X : Type*) [TopologicalSpace X] :
    smythMap (ContinuousMap.id X) = ContinuousMap.id (SmythHyperspace X) :=
  ContinuousMap.ext fun K ↦ UpperVietorisSpace.ext (nhdsKer_image_eq_self K.mem_family.2)

/-- Functoriality of `smythMap` under composition of continuous maps. -/
theorem smythMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    smythMap (g.comp f) = (smythMap g).comp (smythMap f) :=
  ContinuousMap.ext fun K ↦
    UpperVietorisSpace.ext (nhdsKer_image_comp g f K.mem_family.2)

/-- Continuous pushforward `C(SmythHyperspaceZero X, SmythHyperspaceZero Y)` sending `K` to
`nhdsKer (f '' K.carrier)`. -/
@[expose]
def smythZeroMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(SmythHyperspaceZero X, SmythHyperspaceZero Y) where
  toFun K := ⟨nhdsKer (f '' K.carrier), K.mem_family.nhdsKer_image f.continuous⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl⟩
    have hpre : (fun K : SmythHyperspaceZero X ↦
        (⟨nhdsKer (f '' K.carrier),
          K.mem_family.nhdsKer_image f.continuous⟩ : SmythHyperspaceZero Y)) ⁻¹'
        UpperVietorisSpace.upperBox V = UpperVietorisSpace.upperBox (f ⁻¹' V) := by
      ext K
      simp only [mem_preimage, UpperVietorisSpace.mem_upperBox_iff]
      refine ⟨fun h ↦ image_subset_iff.mp (subset_nhdsKer.trans h), fun h ↦ ?_⟩
      exact nhdsKer_minimal (image_subset_iff.mpr h) hV
    exact hpre ▸ UpperVietorisSpace.isOpen_upperBox (hV.preimage f.continuous)

/-- Definitional unfolding of `TopologicalSpace.smythZeroMap`. -/
theorem smythZeroMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (K : SmythHyperspaceZero X) :
    smythZeroMap f K = ⟨nhdsKer (f '' K.carrier), K.mem_family.nhdsKer_image f.continuous⟩ :=
  rfl

/-- Underlying compact saturated carrier of `smythZeroMap f K`. -/
@[simp, grind =]
theorem carrier_smythZeroMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (K : SmythHyperspaceZero X) :
    (smythZeroMap f K).carrier = nhdsKer (f '' K.carrier) :=
  rfl

/-- `smythZeroMap` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =]
theorem smythZeroMap_id (X : Type*) [TopologicalSpace X] :
    smythZeroMap (ContinuousMap.id X) = ContinuousMap.id (SmythHyperspaceZero X) :=
  ContinuousMap.ext fun K ↦ UpperVietorisSpace.ext (nhdsKer_image_eq_self K.mem_family)

/-- Functoriality of `smythZeroMap` under composition of continuous maps. -/
theorem smythZeroMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    smythZeroMap (g.comp f) = (smythZeroMap g).comp (smythZeroMap f) :=
  ContinuousMap.ext fun K ↦
    UpperVietorisSpace.ext (nhdsKer_image_comp g f K.mem_family)

private lemma nhdsKer_image_nhdsKer_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    nhdsKer (f '' nhdsKer ({x} : Set X)) = nhdsKer ({f x} : Set Y) := by
  refine Subset.antisymm ?_ (nhdsKer_mono (singleton_subset_iff.mpr
    (mem_image_of_mem f (subset_nhdsKer (mem_singleton x)))))
  refine PaperLib.TopologicalSpace.nhdsKer_minimal_of_stableUnderGeneralization (fun y hy ↦ ?_)
    (isCompactSaturated_nhdsKer_singleton (f x)).stableUnderGeneralization
  obtain ⟨z, hz, rfl⟩ := hy
  have hzx : z ⤳ x := by
    obtain ⟨w, hw, hzw⟩ := mem_nhdsKer_iff_specializes.mp hz
    exact mem_singleton_iff.mp hw ▸ hzw
  exact mem_nhdsKer_iff_specializes.mpr ⟨f x, mem_singleton (f x), hzx.map f.continuous⟩

/-- The canonical principal unit `X → SmythHyperspace X` sending `x ↦ nhdsKer {x}`. -/
@[expose]
def smythUnit (X : Type*) [TopologicalSpace X] : C(X, SmythHyperspace X) where
  toFun := UpperVietorisSpace.principalUpper nhdsKer_singleton_mem_nonemptyCompactSaturateds
  continuous_toFun := UpperVietorisSpace.continuous_principalUpper _

/-- Definitional unfolding of `TopologicalSpace.smythUnit`. -/
theorem smythUnit_def (X : Type*) [TopologicalSpace X] (x : X) :
    smythUnit X x =
      ⟨nhdsKer ({x} : Set X), ⟨x, subset_nhdsKer (mem_singleton x)⟩,
        isCompactSaturated_nhdsKer_singleton x⟩ :=
  rfl

/-- Underlying carrier of `smythUnit X x`. -/
@[simp, grind =]
theorem carrier_smythUnit (X : Type*) [TopologicalSpace X] (x : X) :
    (smythUnit X x).carrier = nhdsKer ({x} : Set X) :=
  rfl

/-- Naturality of `smythUnit` with respect to continuous maps. -/
theorem smythUnit_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (smythMap f).comp (smythUnit X) = (smythUnit Y).comp f :=
  ContinuousMap.ext fun x ↦ UpperVietorisSpace.ext (nhdsKer_image_nhdsKer_singleton f x)

/-- The canonical principal unit `X → SmythHyperspaceZero X` sending `x ↦ nhdsKer {x}`. -/
@[expose]
def smythZeroUnit (X : Type*) [TopologicalSpace X] : C(X, SmythHyperspaceZero X) where
  toFun := UpperVietorisSpace.principalUpper fun x ↦ isCompactSaturated_nhdsKer_singleton x
  continuous_toFun := UpperVietorisSpace.continuous_principalUpper _

/-- Definitional unfolding of `TopologicalSpace.smythZeroUnit`. -/
theorem smythZeroUnit_def (X : Type*) [TopologicalSpace X] (x : X) :
    smythZeroUnit X x = ⟨nhdsKer ({x} : Set X), isCompactSaturated_nhdsKer_singleton x⟩ :=
  rfl

/-- Underlying carrier of `smythZeroUnit X x`. -/
@[simp, grind =]
theorem carrier_smythZeroUnit (X : Type*) [TopologicalSpace X] (x : X) :
    (smythZeroUnit X x).carrier = nhdsKer ({x} : Set X) :=
  rfl

/-- Naturality of `smythZeroUnit` with respect to continuous maps. -/
theorem smythZeroUnit_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (smythZeroMap f).comp (smythZeroUnit X) = (smythZeroUnit Y).comp f :=
  ContinuousMap.ext fun x ↦ UpperVietorisSpace.ext (nhdsKer_image_nhdsKer_singleton f x)

end Smyth

end TopologicalSpace

namespace TopCat

/-- The Smyth hyperspace endofunctor $P_S : \mathbf{Top} \to \mathbf{Top}$ sending $X$ to
`TopologicalSpace.SmythHyperspace X`. -/
@[expose]
def smythFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.SmythHyperspace X)
  map f := TopCat.ofHom (TopologicalSpace.smythMap f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.smythMap_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.smythMap_comp g.hom f.hom)

/-- Object action of `TopCat.smythFunctor`. -/
@[grind =]
theorem smythFunctor_obj (X : TopCat.{u}) :
    smythFunctor.obj X = TopCat.of (TopologicalSpace.SmythHyperspace X) :=
  rfl

/-- Morphism action of `TopCat.smythFunctor`. -/
@[simp, grind =]
theorem smythFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (K : TopologicalSpace.SmythHyperspace X) :
    smythFunctor.map f K = TopologicalSpace.smythMap f.hom K :=
  rfl

/-- The Smyth hyperspace endofunctor with empty set $P_{S,\emptyset} : \mathbf{Top} \to
\mathbf{Top}$ sending $X$ to `TopologicalSpace.SmythHyperspaceZero X`. -/
@[expose]
def smythZeroFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.SmythHyperspaceZero X)
  map f := TopCat.ofHom (TopologicalSpace.smythZeroMap f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.smythZeroMap_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.smythZeroMap_comp g.hom f.hom)

/-- Object action of `TopCat.smythZeroFunctor`. -/
@[grind =]
theorem smythZeroFunctor_obj (X : TopCat.{u}) :
    smythZeroFunctor.obj X = TopCat.of (TopologicalSpace.SmythHyperspaceZero X) :=
  rfl

/-- Morphism action of `TopCat.smythZeroFunctor`. -/
@[simp, grind =]
theorem smythZeroFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (K : TopologicalSpace.SmythHyperspaceZero X) :
    smythZeroFunctor.map f K = TopologicalSpace.smythZeroMap f.hom K :=
  rfl

end TopCat

namespace TopologicalSpace

/-! ### 2. Hoare Hyperspaces and Endofunctors on `TopCat` -/

section Hoare

/-- The Hoare hyperspace $P_H(X)$ of nonempty closed subsets of $X$ equipped with the lower
Vietoris topology. -/
abbrev HoareHyperspace (X : Type*) [TopologicalSpace X] : Type _ :=
  LowerVietorisSpace {F : Set X | F.Nonempty ∧ IsClosed F}

/-- The Hoare hyperspace with empty set $P_{H,\emptyset}(X)$ of all closed subsets of $X$ equipped
with the lower Vietoris topology, reusing `TopologicalSpace.LowerPowerspace`. -/
abbrev HoareHyperspaceZero (X : Type*) [TopologicalSpace X] : Type _ :=
  LowerPowerspace X

/-- Every member of `{F : Set X | F.Nonempty ∧ IsClosed F}` is closed, so `HoareHyperspace X` is a
$T_0$ space. -/
instance instT0SpaceHoareHyperspace (X : Type*) [TopologicalSpace X] :
    T0Space (HoareHyperspace X) :=
  LowerVietorisSpace.t0Space_of_forall_isClosed fun _ hF ↦ hF.2

/-- The lower Vietoris diamond $\Diamond U = \{F \in P_H(X) \mid F \cap U \neq \emptyset\}$ in
`HoareHyperspace X`. -/
@[expose]
def hoareDiamond {X : Type*} [TopologicalSpace X] (U : Set X) : Set (HoareHyperspace X) :=
  LowerVietorisSpace.lowerDiamond U

/-- Definitional unfolding of `TopologicalSpace.hoareDiamond`. -/
theorem hoareDiamond_def {X : Type*} [TopologicalSpace X] (U : Set X) :
    hoareDiamond U = LowerVietorisSpace.lowerDiamond U :=
  rfl

/-- Membership characterization for `TopologicalSpace.hoareDiamond`. -/
@[simp, grind =]
theorem mem_hoareDiamond_iff {X : Type*} [TopologicalSpace X] {U : Set X} {F : HoareHyperspace X} :
    F ∈ hoareDiamond U ↔ (F.carrier ∩ U).Nonempty :=
  Iff.rfl

/-- For every open subset `U ⊆ X`, `hoareDiamond U` is open in `HoareHyperspace X`. -/
theorem isOpen_hoareDiamond {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen (hoareDiamond U) :=
  LowerVietorisSpace.isOpen_lowerDiamond hU

/-- The lower Vietoris diamond of the empty set in `HoareHyperspace X` is empty. -/
@[simp, grind =]
theorem hoareDiamond_empty (X : Type*) [TopologicalSpace X] :
    hoareDiamond (∅ : Set X) = ∅ := by
  ext F
  simp

/-- The lower Vietoris diamond $\Diamond U = \{F \in P_{H,\emptyset}(X) \mid F \cap U \neq
\emptyset\}$ in `HoareHyperspaceZero X`. -/
@[expose]
def hoareZeroDiamond {X : Type*} [TopologicalSpace X] (U : Set X) : Set (HoareHyperspaceZero X) :=
  LowerPowerspace.diamond U

/-- Definitional unfolding of `TopologicalSpace.hoareZeroDiamond`. -/
theorem hoareZeroDiamond_def {X : Type*} [TopologicalSpace X] (U : Set X) :
    hoareZeroDiamond U = LowerPowerspace.diamond U :=
  rfl

/-- Membership characterization for `TopologicalSpace.hoareZeroDiamond`. -/
@[simp, grind =]
theorem mem_hoareZeroDiamond_iff {X : Type*} [TopologicalSpace X] {U : Set X}
    {F : HoareHyperspaceZero X} :
    F ∈ hoareZeroDiamond U ↔ ((F : Set X) ∩ U).Nonempty :=
  LowerPowerspace.mem_diamond

/-- For every open subset `U ⊆ X`, `hoareZeroDiamond U` is open in `HoareHyperspaceZero X`. -/
theorem isOpen_hoareZeroDiamond {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    IsOpen (hoareZeroDiamond U) :=
  LowerPowerspace.isOpen_diamond hU

/-- The lower Vietoris diamond of the empty set in `HoareHyperspaceZero X` is empty. -/
@[simp, grind =]
theorem hoareZeroDiamond_empty (X : Type*) [TopologicalSpace X] :
    hoareZeroDiamond (∅ : Set X) = ∅ := by
  ext F
  simp

/-- Continuous pushforward `C(HoareHyperspace X, HoareHyperspace Y)` sending `F` to
`closure (f '' F.carrier)`. -/
@[expose]
def hoareMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(HoareHyperspace X, HoareHyperspace Y) where
  toFun F :=
    ⟨closure (f '' F.carrier),
      let ⟨x, hx⟩ := F.mem_family.1
      ⟨f x, subset_closure (mem_image_of_mem f hx)⟩,
      isClosed_closure⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl⟩
    have hpre : (fun F : HoareHyperspace X ↦
        (⟨closure (f '' F.carrier),
          let ⟨x, hx⟩ := F.mem_family.1
          ⟨f x, subset_closure (mem_image_of_mem f hx)⟩,
          isClosed_closure⟩ : HoareHyperspace Y)) ⁻¹'
        LowerVietorisSpace.lowerDiamond V = LowerVietorisSpace.lowerDiamond (f ⁻¹' V) := by
      ext F
      simp only [mem_preimage, LowerVietorisSpace.mem_lowerDiamond_iff,
        closure_inter_open_nonempty_iff hV]
      exact ⟨fun ⟨_, ⟨x, hxF, rfl⟩, hfxV⟩ ↦ ⟨x, hxF, hfxV⟩,
        fun ⟨x, hxF, hfxV⟩ ↦ ⟨f x, ⟨x, hxF, rfl⟩, hfxV⟩⟩
    exact hpre ▸ LowerVietorisSpace.isOpen_lowerDiamond (hV.preimage f.continuous)

/-- Definitional unfolding of `TopologicalSpace.hoareMap`. -/
theorem hoareMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (F : HoareHyperspace X) :
    hoareMap f F =
      ⟨closure (f '' F.carrier),
        let ⟨x, hx⟩ := F.mem_family.1
        ⟨f x, subset_closure (mem_image_of_mem f hx)⟩,
        isClosed_closure⟩ :=
  rfl

/-- Underlying closed carrier of `hoareMap f F`. -/
@[simp, grind =]
theorem carrier_hoareMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (F : HoareHyperspace X) :
    (hoareMap f F).carrier = closure (f '' F.carrier) :=
  rfl

/-- `hoareMap` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =]
theorem hoareMap_id (X : Type*) [TopologicalSpace X] :
    hoareMap (ContinuousMap.id X) = ContinuousMap.id (HoareHyperspace X) :=
  ContinuousMap.ext fun F ↦ LowerVietorisSpace.ext (by simp [F.mem_family.2.closure_eq])

/-- Functoriality of `hoareMap` under composition of continuous maps. -/
theorem hoareMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    hoareMap (g.comp f) = (hoareMap g).comp (hoareMap f) := by
  refine ContinuousMap.ext fun F ↦ LowerVietorisSpace.ext ?_
  simp only [ContinuousMap.comp_apply, carrier_hoareMap]
  change closure ((g ∘ f) '' F.carrier) = closure (g '' closure (f '' F.carrier))
  rw [image_comp]
  exact Subset.antisymm (closure_mono (image_mono subset_closure))
    (closure_minimal (image_subset_iff.mpr (closure_minimal (image_subset_iff.mp subset_closure)
      (isClosed_closure.preimage g.continuous))) isClosed_closure)

/-- Continuous pushforward `C(HoareHyperspaceZero X, HoareHyperspaceZero Y)`. -/
@[expose]
def hoareZeroMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(HoareHyperspaceZero X, HoareHyperspaceZero Y) :=
  LowerPowerspace.map f

/-- Definitional unfolding of `TopologicalSpace.hoareZeroMap`. -/
theorem hoareZeroMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    hoareZeroMap f = LowerPowerspace.map f :=
  rfl

/-- Underlying closed set of `hoareZeroMap f F`. -/
@[simp, grind =]
theorem coe_hoareZeroMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (F : HoareHyperspaceZero X) :
    ((hoareZeroMap f F : HoareHyperspaceZero Y) : Set Y) = closure (f '' (F : Set X)) :=
  LowerPowerspace.coe_map_apply f F

/-- `hoareZeroMap` sends the identity continuous map to the identity continuous map. -/
@[simp, grind =]
theorem hoareZeroMap_id (X : Type*) [TopologicalSpace X] :
    hoareZeroMap (ContinuousMap.id X) = ContinuousMap.id (HoareHyperspaceZero X) :=
  LowerPowerspace.map_id

/-- Functoriality of `hoareZeroMap` under composition of continuous maps. -/
theorem hoareZeroMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    hoareZeroMap (g.comp f) = (hoareZeroMap g).comp (hoareZeroMap f) :=
  LowerPowerspace.map_comp g f

private lemma closure_image_closure_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    closure (f '' closure ({x} : Set X)) = closure ({f x} : Set Y) := by
  refine Subset.antisymm ?_ (closure_mono (singleton_subset_iff.mpr
    (mem_image_of_mem f (subset_closure (mem_singleton x)))))
  have himg : f '' closure ({x} : Set X) ⊆ closure ({f x} : Set Y) := by
    simpa [image_singleton] using image_closure_subset_closure_image f.continuous (s := {x})
  exact closure_minimal himg isClosed_closure

/-- The canonical principal unit `X → HoareHyperspace X` sending `x ↦ closure {x}`. -/
@[expose]
def hoareUnit (X : Type*) [TopologicalSpace X] : C(X, HoareHyperspace X) where
  toFun := LowerVietorisSpace.principalLower fun x ↦
    ⟨⟨x, subset_closure (mem_singleton x)⟩, isClosed_closure⟩
  continuous_toFun := LowerVietorisSpace.continuous_principalLower _

/-- Definitional unfolding of `TopologicalSpace.hoareUnit`. -/
theorem hoareUnit_def (X : Type*) [TopologicalSpace X] (x : X) :
    hoareUnit X x =
      ⟨closure ({x} : Set X), ⟨x, subset_closure (mem_singleton x)⟩, isClosed_closure⟩ :=
  rfl

/-- Underlying carrier of `hoareUnit X x`. -/
@[simp, grind =]
theorem carrier_hoareUnit (X : Type*) [TopologicalSpace X] (x : X) :
    (hoareUnit X x).carrier = closure ({x} : Set X) :=
  rfl

/-- Naturality of `hoareUnit` with respect to continuous maps. -/
theorem hoareUnit_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (hoareMap f).comp (hoareUnit X) = (hoareUnit Y).comp f :=
  ContinuousMap.ext fun x ↦ LowerVietorisSpace.ext (closure_image_closure_singleton f x)

/-- The canonical principal unit `X → HoareHyperspaceZero X` sending `x ↦ closure {x}`. -/
@[expose]
def hoareZeroUnit (X : Type*) [TopologicalSpace X] : C(X, HoareHyperspaceZero X) where
  toFun x := ⟨Closeds.closure ({x} : Set X)⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨U, hU, rfl⟩
    have hpre : (fun x : X ↦ (⟨Closeds.closure ({x} : Set X)⟩ : HoareHyperspaceZero X)) ⁻¹'
        LowerPowerspace.diamond U = U := by
      ext x
      simp only [mem_preimage, LowerPowerspace.mem_diamond, LowerPowerspace.coe_mk,
        Closeds.coe_closure, closure_inter_open_nonempty_iff hU, singleton_inter_nonempty]
    rw [hpre]
    exact hU

/-- Definitional unfolding of `TopologicalSpace.hoareZeroUnit`. -/
theorem hoareZeroUnit_def (X : Type*) [TopologicalSpace X] (x : X) :
    hoareZeroUnit X x = ⟨Closeds.closure ({x} : Set X)⟩ :=
  rfl

/-- Underlying closed set of `hoareZeroUnit X x`. -/
@[simp, grind =]
theorem coe_hoareZeroUnit_apply (X : Type*) [TopologicalSpace X] (x : X) :
    ((hoareZeroUnit X x : HoareHyperspaceZero X) : Set X) = closure ({x} : Set X) := by
  simp [hoareZeroUnit_def, LowerPowerspace.coe_mk]

/-- Naturality of `hoareZeroUnit` with respect to continuous maps. -/
theorem hoareZeroUnit_naturality {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (hoareZeroMap f).comp (hoareZeroUnit X) = (hoareZeroUnit Y).comp f :=
  ContinuousMap.ext fun x ↦
    SetLike.coe_injective (by simp [closure_image_closure_singleton])

end Hoare

end TopologicalSpace

namespace TopCat

/-- The Hoare hyperspace endofunctor $P_H : \mathbf{Top} \to \mathbf{Top}$ sending $X$ to
`TopologicalSpace.HoareHyperspace X`. -/
@[expose]
def hoareFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.HoareHyperspace X)
  map f := TopCat.ofHom (TopologicalSpace.hoareMap f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.hoareMap_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.hoareMap_comp g.hom f.hom)

/-- Object action of `TopCat.hoareFunctor`. -/
@[grind =]
theorem hoareFunctor_obj (X : TopCat.{u}) :
    hoareFunctor.obj X = TopCat.of (TopologicalSpace.HoareHyperspace X) :=
  rfl

/-- Morphism action of `TopCat.hoareFunctor`. -/
@[simp, grind =]
theorem hoareFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : TopologicalSpace.HoareHyperspace X) :
    hoareFunctor.map f F = TopologicalSpace.hoareMap f.hom F :=
  rfl

/-- The Hoare hyperspace endofunctor with empty set $P_{H,\emptyset} : \mathbf{Top} \to
\mathbf{Top}$ sending $X$ to `TopologicalSpace.HoareHyperspaceZero X`. -/
@[expose]
def hoareZeroFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (TopologicalSpace.HoareHyperspaceZero X)
  map f := TopCat.ofHom (TopologicalSpace.hoareZeroMap f.hom)
  map_id X := TopCat.hom_ext (TopologicalSpace.hoareZeroMap_id X)
  map_comp f g := TopCat.hom_ext (TopologicalSpace.hoareZeroMap_comp g.hom f.hom)

/-- Object action of `TopCat.hoareZeroFunctor`. -/
@[grind =]
theorem hoareZeroFunctor_obj (X : TopCat.{u}) :
    hoareZeroFunctor.obj X = TopCat.of (TopologicalSpace.HoareHyperspaceZero X) :=
  rfl

/-- Morphism action of `TopCat.hoareZeroFunctor`. -/
@[simp, grind =]
theorem hoareZeroFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : TopologicalSpace.HoareHyperspaceZero X) :
    hoareZeroFunctor.map f F = TopologicalSpace.hoareZeroMap f.hom F :=
  rfl

end TopCat

namespace TopologicalSpace

/-! ### 3. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Every element of `SmythHyperspace X` has nonempty carrier. -/
theorem carrier_ne_empty_smythHyperspace {X : Type*} [TopologicalSpace X]
    (K : SmythHyperspace X) : K.carrier ≠ ∅ :=
  K.mem_family.1.ne_empty

/-- `SmythHyperspaceZero Bool` contains the empty compact saturated set, separating it from
`SmythHyperspace Bool`. -/
theorem exists_carrier_eq_empty_smythHyperspaceZero_bool :
    ∃ K : SmythHyperspaceZero Bool, K.carrier = ∅ :=
  ⟨⟨∅, isCompactSaturated_empty⟩, rfl⟩

/-- `smythZeroBox ∅` is nonempty on `Bool`, unlike `smythBox ∅`. -/
theorem exists_mem_smythZeroBox_empty_bool :
    ∃ K : SmythHyperspaceZero Bool, K ∈ smythZeroBox (∅ : Set Bool) :=
  ⟨⟨∅, isCompactSaturated_empty⟩, Subset.rfl⟩

/-- Every element of `HoareHyperspace X` has nonempty carrier. -/
theorem carrier_ne_empty_hoareHyperspace {X : Type*} [TopologicalSpace X]
    (F : HoareHyperspace X) : F.carrier ≠ ∅ :=
  F.mem_family.1.ne_empty

/-- `HoareHyperspaceZero Bool` contains the empty closed set, separating it from
`HoareHyperspace Bool`. -/
theorem exists_coe_eq_empty_hoareHyperspaceZero_bool :
    ∃ F : HoareHyperspaceZero Bool, (F : Set Bool) = ∅ :=
  ⟨⊥, LowerPowerspace.coe_bot⟩

/-- `SmythHyperspace Bool` is nontrivial (contains distinct elements `smythUnit Bool true` and
`smythUnit Bool false`). -/
theorem nontrivial_smythHyperspace_bool : Nontrivial (SmythHyperspace Bool) := by
  refine ⟨⟨smythUnit Bool true, smythUnit Bool false, fun h ↦ ?_⟩⟩
  have hmem : true ∈ (smythUnit Bool false).carrier := by
    rw [← h, carrier_smythUnit]
    exact subset_nhdsKer (mem_singleton true)
  rw [carrier_smythUnit, (isOpen_discrete ({false} : Set Bool)).nhdsKer_eq] at hmem
  simp at hmem

/-- `HoareHyperspace Bool` is nontrivial (contains distinct elements `hoareUnit Bool true` and
`hoareUnit Bool false`). -/
theorem nontrivial_hoareHyperspace_bool : Nontrivial (HoareHyperspace Bool) := by
  refine ⟨⟨hoareUnit Bool true, hoareUnit Bool false, fun h ↦ ?_⟩⟩
  have hmem : true ∈ (hoareUnit Bool false).carrier := by
    rw [← h, carrier_hoareUnit]
    exact subset_closure (mem_singleton true)
  rw [carrier_hoareUnit, isClosed_singleton.closure_eq] at hmem
  simp at hmem

end Witnesses

end TopologicalSpace
