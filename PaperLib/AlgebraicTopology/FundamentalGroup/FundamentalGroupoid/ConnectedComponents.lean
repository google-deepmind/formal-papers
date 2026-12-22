module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.Rat

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Topology.Homotopy.Sigma
import TauCeti.Topology.PathComponent

/-!
# Totally Path-Disconnected Spaces and Connected Components of Fundamental Groupoids

This module develops totally path-disconnected spaces (`PaperLib.TotallyPathDisconnectedSpace`),
the discrete characterization of the fundamental groupoid `FundamentalGroupoid X`, the component
bijection `CategoryTheory.ConnectedComponents (FundamentalGroupoid X) ≃ ZerothHomotopy X`, and
the equivalence between the fundamental groupoid of a path component and the corresponding
categorical connected component of `FundamentalGroupoid X`, all proved under standard Lean axioms:

1. **Totally path-disconnected spaces and discrete fundamental groupoids**: we define
   `PaperLib.TotallyPathDisconnectedSpace`, prove characterizations via constant paths, singleton
   path components, and injectivity of `ZerothHomotopy.mk`, establish closure under continuous
   injections, embeddings, subspaces, products, and indexed/binary disjoint unions, exhibit `ℚ` as
   a nontrivial totally path-disconnected space whose topology is not discrete (and `ℝ` as a
   nontrivial negative witness), and prove that `PaperLib.FundamentalGroupoid.discreteFunctor X` is
   an equivalence (or an isomorphism in `Grpd`) if and only if `X` is totally path-disconnected.
2. **Connected components and path-component subgroupoids**: we prove
   `Zigzag x y ↔ Nonempty (x ⟶ y)` in any groupoid, construct
   `PaperLib.FundamentalGroupoid.connectedComponentsEquivZerothHomotopy` without local assumptions
   (and `PaperLib.FundamentalGroupoid.connectedComponentsEquivTopological` under
   `LocallyPathConnectedSpace X`), establish
   `IsConnected (FundamentalGroupoid X) ↔ PathConnectedSpace X`, prove full faithfulness of
   `FundamentalGroupoid.map (ContinuousMap.subtypeVal (pathComponent x₀))`, and construct the
   explicit equivalence `PaperLib.FundamentalGroupoid.pathComponentEquivComponent` (and strict
   `Grpd` isomorphism `PaperLib.FundamentalGroupoid.pathComponentIsoComponent`).

## Main definitions

* `PaperLib.TotallyPathDisconnectedSpace`,
  `PaperLib.ZerothHomotopy.equivOfTotallyPathDisconnected`, `PaperLib.ZerothHomotopy.map`: totally
  path-disconnected spaces and induced maps and bijections on `ZerothHomotopy`.
* `PaperLib.FundamentalGroupoid.discreteFunctor`, `PaperLib.FundamentalGroupoid.toDiscrete`,
  `PaperLib.FundamentalGroupoid.discreteEquivOfTotallyPathDisconnected`,
  `PaperLib.FundamentalGroupoid.discreteIsoOfTotallyPathDisconnected`,
  `PaperLib.FundamentalGroupoid.discreteIso`, `PaperLib.FundamentalGroupoid.isInitialOfIsEmpty`:
  comparison functors with `Discrete X` and initiality of `FundamentalGroupoid X` for empty `X`.
* `PaperLib.CategoryTheory.ObjectProperty.FullSubcategory.instGroupoid`: induced groupoid
  structure on any full subcategory of a groupoid.
* `PaperLib.FundamentalGroupoid.connectedComponentsEquivZerothHomotopy`,
  `PaperLib.FundamentalGroupoid.connectedComponentsEquivTopological`: natural bijections from
  categorical connected components of `FundamentalGroupoid X` to `ZerothHomotopy X` and
  topological `ConnectedComponents X`.
* `PaperLib.FundamentalGroupoid.fullyFaithfulMapPathComponent`,
  `PaperLib.FundamentalGroupoid.pathComponentToComponent`,
  `PaperLib.FundamentalGroupoid.componentToPathComponent`,
  `PaperLib.FundamentalGroupoid.pathComponentIsoComponent`,
  `PaperLib.FundamentalGroupoid.pathComponentEquivComponent`: equivalence and `Grpd` isomorphism
  between `FundamentalGroupoid ↥(pathComponent x₀)` and the categorical component subgroupoid.

## Main results

* `PaperLib.totallyPathDisconnectedSpace_iff_forall_path_const`,
  `PaperLib.totallyPathDisconnectedSpace_iff_pathComponent_eq_singleton`,
  `PaperLib.ZerothHomotopy.mk_injective_iff_totallyPathDisconnectedSpace`: characterizations of
  totally path-disconnected spaces.
* `PaperLib.Rat.instTotallyPathDisconnectedSpace`,
  `PaperLib.exists_nontrivial_totallyPathDisconnected_not_discrete`,
  `PaperLib.not_totallyPathDisconnectedSpace_of_pathConnectedSpace`,
  `PaperLib.Real.not_totallyPathDisconnectedSpace`,
  `PaperLib.exists_nontrivial_not_totallyPathDisconnectedSpace`: permanence, positive witness `ℚ`,
  and negative witness `ℝ`.
* `PaperLib.FundamentalGroupoid.isFull_discreteFunctor_iff`,
  `PaperLib.FundamentalGroupoid.isEquivalence_discreteFunctor_iff`,
  `PaperLib.FundamentalGroupoid.isIso_discreteFunctor_iff`,
  `PaperLib.FundamentalGroupoid.isTotallyDisconnected_iff`: characterizations of when
  `FundamentalGroupoid X` is discrete or totally disconnected.
* `PaperLib.CategoryTheory.Groupoid.zag_iff_nonempty_hom`,
  `PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom`,
  `PaperLib.CategoryTheory.Groupoid.connectedComponents_mk_eq_mk_iff_nonempty_hom`,
  `PaperLib.FundamentalGroupoid.nonempty_hom_iff_joined`,
  `PaperLib.FundamentalGroupoid.zigzag_iff_joined`,
  `PaperLib.ContinuousMap.Homotopic.zerothHomotopy_map_eq`,
  `PaperLib.FundamentalGroupoid.isPreconnected_iff_forall_joined`,
  `PaperLib.FundamentalGroupoid.isConnected_iff_pathConnectedSpace`: groupoid zigzags, homotopy
  invariance of `PaperLib.ZerothHomotopy.map`, and connectedness characterizations.

## References

* R. Brown, *Topology and groupoids*, BookSurge, Deganwy (2006), ISBN 1-4196-2722-8.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York (1998), ISBN 978-0-387-98403-2.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), ISBN 978-0-13-181629-9.
* E. Riehl, *Category theory in context*, Dover Publications (2016), ISBN 978-0-486-80903-8.

## Tags

fundamental groupoid, totally path-disconnected, connected components, discrete groupoid,
path component, zeroth homotopy
-/

public section

noncomputable section

namespace PaperLib

open CategoryTheory Topology

universe v u u₁ u₂

/-! ### Totally Path-Disconnected Spaces -/

/-- A topological space `X` is *totally path-disconnected* if any two points joined by a
continuous path are equal, equivalently if every continuous path in `X` is constant. -/
@[mk_iff]
class TotallyPathDisconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Points joined by a continuous path in a totally path-disconnected space coincide. -/
  joined_imp_eq : ∀ {x y : X}, Joined x y → x = y

section TotallyPathDisconnected

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Points joined by a continuous path in a totally path-disconnected space are equal. -/
theorem Joined.eq_of_totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X]
    {x y : X} (h : Joined x y) : x = y :=
  TotallyPathDisconnectedSpace.joined_imp_eq h

/-- The endpoints of any continuous path in a totally path-disconnected space coincide. -/
theorem Path.eq_of_totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X]
    {x y : X} (γ : Path x y) : x = y :=
  Joined.eq_of_totallyPathDisconnectedSpace ⟨γ⟩

/-- Every continuous path in a totally path-disconnected space is constant at its source. -/
theorem Path.apply_eq_source_of_totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X]
    {x y : X} (γ : Path x y) (t : unitInterval) : γ t = x :=
  (Joined.eq_of_totallyPathDisconnectedSpace (X := X) ⟨γ.subpath 0 t⟩).symm.trans γ.source

/-- A topological space is totally path-disconnected if and only if every continuous path in it is
constant. -/
theorem totallyPathDisconnectedSpace_iff_forall_path_const :
    TotallyPathDisconnectedSpace X ↔
      ∀ {x y : X} (γ : _root_.Path x y) (t : unitInterval), γ t = x :=
  ⟨fun _ _ _ γ t ↦ Path.apply_eq_source_of_totallyPathDisconnectedSpace γ t,
   fun h ↦ ⟨fun ⟨γ⟩ ↦ (h γ 1).symm.trans γ.target⟩⟩

/-- Every path component in a totally path-disconnected space is a singleton. -/
theorem pathComponent_eq_singleton_of_totallyPathDisconnectedSpace
    [TotallyPathDisconnectedSpace X] (x : X) : pathComponent x = {x} :=
  Set.ext fun _ ↦ ⟨fun h ↦ Joined.eq_of_totallyPathDisconnectedSpace h.symm,
    fun h ↦ h ▸ mem_pathComponent_self x⟩

/-- A topological space is totally path-disconnected if and only if every path component is a
singleton. -/
theorem totallyPathDisconnectedSpace_iff_pathComponent_eq_singleton :
    TotallyPathDisconnectedSpace X ↔ ∀ x : X, pathComponent x = {x} :=
  ⟨fun _ ↦ pathComponent_eq_singleton_of_totallyPathDisconnectedSpace,
   fun h ↦ ⟨fun {x _} hxy ↦ (Set.mem_singleton_iff.mp (h x ▸ hxy)).symm⟩⟩

namespace Path

/-- In a totally path-disconnected space, there is at most one path between any two points. -/
scoped instance instSubsingletonOfTotallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X]
    (x y : X) : Subsingleton (_root_.Path x y) :=
  ⟨fun γ δ ↦ _root_.Path.ext (funext fun t ↦
    (Path.apply_eq_source_of_totallyPathDisconnectedSpace γ t).trans
      (Path.apply_eq_source_of_totallyPathDisconnectedSpace δ t).symm)⟩

end Path

namespace Path.Homotopic.Quotient

open scoped PaperLib.Path

/-- In a totally path-disconnected space, there is at most one path-homotopy class between any two
points. -/
scoped instance instSubsingletonOfTotallyPathDisconnectedSpace
    [TotallyPathDisconnectedSpace X] (x y : X) :
    Subsingleton (_root_.Path.Homotopic.Quotient x y) :=
  ⟨_root_.Quotient.ind₂ fun _ _ ↦ congrArg _root_.Quotient.mk'' (Subsingleton.elim _ _)⟩

end Path.Homotopic.Quotient

/-- Every subsingleton space is totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceOfSubsingleton [Subsingleton X] :
    TotallyPathDisconnectedSpace X :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩

/-- Every totally disconnected space is totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceOfTotallyDisconnectedSpace
    [TotallyDisconnectedSpace X] : TotallyPathDisconnectedSpace X :=
  ⟨fun h ↦ h.eq_of_totallyDisconnectedSpace⟩

/-- Every discrete topological space is totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceOfDiscreteTopology [DiscreteTopology X] :
    TotallyPathDisconnectedSpace X :=
  inferInstance

/-- Total path-disconnectedness pulls back along any injective continuous map. -/
theorem Continuous.totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace Y]
    {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f) :
    TotallyPathDisconnectedSpace X :=
  ⟨fun h ↦ hinj (Joined.eq_of_totallyPathDisconnectedSpace (h.map hf))⟩

/-- Total path-disconnectedness pulls back along any injective inducing map. -/
theorem Topology.IsInducing.totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsInducing f) (hinj : Function.Injective f) :
    TotallyPathDisconnectedSpace X :=
  Continuous.totallyPathDisconnectedSpace hf.continuous hinj

/-- Total path-disconnectedness pulls back along any topological embedding. -/
theorem Topology.IsEmbedding.totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsEmbedding f) : TotallyPathDisconnectedSpace X :=
  Continuous.totallyPathDisconnectedSpace hf.continuous hf.injective

/-- Homeomorphic topological spaces are simultaneously totally path-disconnected. -/
theorem Homeomorph.totallyPathDisconnectedSpace_iff (e : X ≃ₜ Y) :
    TotallyPathDisconnectedSpace X ↔ TotallyPathDisconnectedSpace Y :=
  ⟨fun _ ↦ Topology.IsEmbedding.totallyPathDisconnectedSpace e.symm.isEmbedding,
   fun _ ↦ Topology.IsEmbedding.totallyPathDisconnectedSpace e.isEmbedding⟩

/-- Any subspace of a totally path-disconnected space is totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceSubtype [TotallyPathDisconnectedSpace X] (s : Set X) :
    TotallyPathDisconnectedSpace s :=
  Continuous.totallyPathDisconnectedSpace continuous_subtypeVal Subtype.val_injective

/-- Binary products of totally path-disconnected spaces are totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceProd [TotallyPathDisconnectedSpace X]
    [TotallyPathDisconnectedSpace Y] : TotallyPathDisconnectedSpace (X × Y) :=
  ⟨fun h ↦ Prod.ext (Joined.eq_of_totallyPathDisconnectedSpace (h.map continuous_fst))
    (Joined.eq_of_totallyPathDisconnectedSpace (h.map continuous_snd))⟩

/-- Indexed products of totally path-disconnected spaces are totally path-disconnected. -/
instance instTotallyPathDisconnectedSpacePi {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, TotallyPathDisconnectedSpace (Z i)] :
    TotallyPathDisconnectedSpace (∀ i, Z i) :=
  ⟨fun h ↦ funext fun i ↦
    Joined.eq_of_totallyPathDisconnectedSpace (h.map (continuous_apply i))⟩

/-- Indexed disjoint unions of totally path-disconnected spaces are totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceSigma {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] [∀ i, TotallyPathDisconnectedSpace (Z i)] :
    TotallyPathDisconnectedSpace (Σ i, Z i) where
  joined_imp_eq {u v} := by
    rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
    rintro ⟨γ⟩
    obtain rfl : i = j := γ.sigma_fst_eq
    obtain ⟨γ', -⟩ := γ.exists_map_sigmaMk_eq
    exact congrArg (Sigma.mk i) (Path.eq_of_totallyPathDisconnectedSpace γ')

/-- `ZerothHomotopy.mk` is injective if and only if `X` is totally path-disconnected. -/
theorem ZerothHomotopy.mk_injective_iff_totallyPathDisconnectedSpace :
    Function.Injective (_root_.ZerothHomotopy.mk (X := X)) ↔ TotallyPathDisconnectedSpace X :=
  ⟨fun hinj ↦ ⟨fun ⟨γ⟩ ↦ hinj (_root_.ZerothHomotopy.sound γ)⟩,
   fun _ _ _ h ↦ Joined.eq_of_totallyPathDisconnectedSpace (Quotient.exact h)⟩

/-- Canonical bijection `ZerothHomotopy X ≃ X` for a totally path-disconnected space `X`. -/
@[expose]
def ZerothHomotopy.equivOfTotallyPathDisconnected [TotallyPathDisconnectedSpace X] :
    _root_.ZerothHomotopy X ≃ X where
  toFun := _root_.ZerothHomotopy.lift id fun _ _ γ ↦ Path.eq_of_totallyPathDisconnectedSpace γ
  invFun := _root_.ZerothHomotopy.mk
  left_inv c := by induction c with | mk _ => rfl
  right_inv _ := rfl

/-- Evaluation of `PaperLib.ZerothHomotopy.equivOfTotallyPathDisconnected` on `.mk x`. -/
@[simp, grind =]
theorem ZerothHomotopy.equivOfTotallyPathDisconnected_mk [TotallyPathDisconnectedSpace X] (x : X) :
    ZerothHomotopy.equivOfTotallyPathDisconnected (.mk x) = x := rfl

/-- Evaluation of `(PaperLib.ZerothHomotopy.equivOfTotallyPathDisconnected).symm` on `x : X`. -/
@[simp, grind =]
theorem ZerothHomotopy.equivOfTotallyPathDisconnected_symm_apply [TotallyPathDisconnectedSpace X]
    (x : X) : ZerothHomotopy.equivOfTotallyPathDisconnected.symm x = .mk x := rfl

/-- No nontrivial path-connected space is totally path-disconnected. -/
theorem not_totallyPathDisconnectedSpace_of_pathConnectedSpace
    [PathConnectedSpace X] [Nontrivial X] : ¬ TotallyPathDisconnectedSpace X := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact fun _ ↦ hxy (Joined.eq_of_totallyPathDisconnectedSpace (PathConnectedSpace.joined x y))

end TotallyPathDisconnected

private def sumFamily (X : Type u₁) (Y : Type u₂) : Bool → Type (max u₁ u₂)
  | true => ULift.{u₂} X
  | false => ULift.{u₁} Y

private instance instTopologicalSpaceSumFamily {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] : ∀ b, TopologicalSpace (sumFamily X Y b)
  | true => inferInstanceAs (TopologicalSpace (ULift.{u₂} X))
  | false => inferInstanceAs (TopologicalSpace (ULift.{u₁} Y))

private instance instTotallyPathDisconnectedSpaceSumFamily {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyPathDisconnectedSpace X]
    [TotallyPathDisconnectedSpace Y] : ∀ b, TotallyPathDisconnectedSpace (sumFamily X Y b)
  | true => Continuous.totallyPathDisconnectedSpace continuous_uliftDown ULift.down_injective
  | false => Continuous.totallyPathDisconnectedSpace continuous_uliftDown ULift.down_injective

/-- Binary disjoint unions of totally path-disconnected spaces are totally path-disconnected. -/
instance instTotallyPathDisconnectedSpaceSum {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] [TotallyPathDisconnectedSpace X]
    [TotallyPathDisconnectedSpace Y] : TotallyPathDisconnectedSpace (X ⊕ Y) := by
  have hemb : _root_.Continuous (fun s : X ⊕ Y ↦ match s with
      | .inl x => (⟨true, ULift.up x⟩ : Σ b, sumFamily X Y b)
      | .inr y => (⟨false, ULift.up y⟩ : Σ b, sumFamily X Y b)) :=
    continuous_sum_dom.mpr
      ⟨(continuous_sigmaMk (σ := sumFamily X Y) (i := true)).comp continuous_uliftUp,
       (continuous_sigmaMk (σ := sumFamily X Y) (i := false)).comp continuous_uliftUp⟩
  refine Continuous.totallyPathDisconnectedSpace hemb ?_
  rintro (x₁ | y₁) (x₂ | y₂) h
  · exact congrArg Sum.inl (ULift.up_injective (@sigma_mk_injective _ (sumFamily X Y) true _ _ h))
  · cases congrArg Sigma.fst h
  · cases congrArg Sigma.fst h
  · exact congrArg Sum.inr (ULift.up_injective (@sigma_mk_injective _ (sumFamily X Y) false _ _ h))

/-! ### Non-Vacuity and Strictness Witnesses (`ℚ` and `ℝ`) -/

namespace Rat

/-- The rational numbers `ℚ` with the Euclidean subspace topology are totally path-disconnected. -/
instance instTotallyPathDisconnectedSpace : TotallyPathDisconnectedSpace ℚ where
  joined_imp_eq {x y} h := by
    obtain ⟨γ⟩ := h
    have hlt : ∀ {a b : ℚ}, _root_.Path a b → ¬ a < b := fun p hab ↦ by
      obtain ⟨r, hr, har, hrb⟩ := exists_irrational_btwn (_root_.Rat.cast_lt.mpr hab)
      have hcont : _root_.Continuous fun t : unitInterval ↦ (p t : ℝ) :=
        _root_.Rat.continuous_coe_real.comp p.continuous
      obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval)) hcont.continuousOn
        ⟨by simpa using har.le, by simpa using hrb.le⟩
      exact hr ⟨p t, ht⟩
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hlt γ hxy).elim
    · rfl
    · exact (hlt γ.symm hyx).elim

end Rat

/-- There exists a nontrivial totally path-disconnected space (`ℚ`) whose topology is not
discrete. -/
theorem exists_nontrivial_totallyPathDisconnected_not_discrete :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ TotallyPathDisconnectedSpace X ∧ ¬ DiscreteTopology X :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance,
    fun _ ↦ not_subsingleton ℚ DenselyOrdered.subsingleton_of_discreteTopology⟩

/-- The real line `ℝ` is not totally path-disconnected. -/
theorem Real.not_totallyPathDisconnectedSpace : ¬ TotallyPathDisconnectedSpace ℝ :=
  not_totallyPathDisconnectedSpace_of_pathConnectedSpace

/-- There exists a nontrivial topological space (`ℝ`) that fails `TotallyPathDisconnectedSpace`. -/
theorem exists_nontrivial_not_totallyPathDisconnectedSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ ¬ TotallyPathDisconnectedSpace X :=
  ⟨ℝ, inferInstance, inferInstance, Real.not_totallyPathDisconnectedSpace⟩

/-! ### Discrete Characterization of the Fundamental Groupoid -/

namespace FundamentalGroupoid

section DiscreteCharacterization

open scoped PaperLib.Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X]

/-- In `_root_.FundamentalGroupoid X` for totally path-disconnected `X`, every hom-set is
subsingleton. -/
scoped instance instSubsingletonHomOfTotallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X]
    (x y : _root_.FundamentalGroupoid X) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (_root_.Path.Homotopic.Quotient x.as y.as))

variable (X) in
/-- Canonical functor `Discrete X ⥤ FundamentalGroupoid X` sending points to themselves. -/
@[expose]
def discreteFunctor : Discrete X ⥤ _root_.FundamentalGroupoid X :=
  Discrete.functor _root_.FundamentalGroupoid.mk

variable (X) in
/-- Defining formula for `PaperLib.FundamentalGroupoid.discreteFunctor X`. -/
theorem discreteFunctor_def :
    discreteFunctor X = Discrete.functor _root_.FundamentalGroupoid.mk := rfl

/-- On objects, `PaperLib.FundamentalGroupoid.discreteFunctor X` sends `x : Discrete X` to
`⟨x.as⟩`. -/
@[simp, grind =]
theorem discreteFunctor_obj (x : Discrete X) : (discreteFunctor X).obj x = ⟨x.as⟩ := rfl

/-- On a morphism `f : x ⟶ y` in `Discrete X`, `discreteFunctor X` acts as equality transport
`eqToHom`. -/
theorem discreteFunctor_map {x y : Discrete X} (f : x ⟶ y) :
    (discreteFunctor X).map f =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk (Discrete.eq_of_hom f)) := by
  rcases x with ⟨_⟩; rcases y with ⟨_⟩; rcases f with ⟨⟨⟩⟩; rfl

/-- On an identity morphism `𝟙 x`, `discreteFunctor X` yields
`𝟙 (FundamentalGroupoid.mk x.as)`. -/
@[grind =]
theorem discreteFunctor_map_id (x : Discrete X) :
    (discreteFunctor X).map (𝟙 x) = 𝟙 (_root_.FundamentalGroupoid.mk x.as) := rfl

/-- `PaperLib.FundamentalGroupoid.discreteFunctor X` is always faithful. -/
instance instFaithfulDiscreteFunctor : (discreteFunctor X).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- `PaperLib.FundamentalGroupoid.discreteFunctor X` is always essentially surjective. -/
instance instEssSurjDiscreteFunctor : (discreteFunctor X).EssSurj where
  mem_essImage x := ⟨⟨x.as⟩, ⟨Iso.refl x⟩⟩

variable (X) in
/-- Inverse functor `FundamentalGroupoid X ⥤ Discrete X` when `X` is totally path-disconnected. -/
@[expose]
def toDiscrete [TotallyPathDisconnectedSpace X] : _root_.FundamentalGroupoid X ⥤ Discrete X where
  obj x := ⟨x.as⟩
  map p := Discrete.eqToHom
    (_root_.Quotient.inductionOn p fun γ ↦ Path.eq_of_totallyPathDisconnectedSpace γ)

/-- On objects, `PaperLib.FundamentalGroupoid.toDiscrete X` sends `x : FundamentalGroupoid X` to
`⟨x.as⟩`. -/
@[simp, grind =]
theorem toDiscrete_obj [TotallyPathDisconnectedSpace X] (x : _root_.FundamentalGroupoid X) :
    (toDiscrete X).obj x = ⟨x.as⟩ := rfl

/-- On a morphism `p : x ⟶ y` in `FundamentalGroupoid X`, `toDiscrete X` yields the discrete
equality morphism induced by total path-disconnectedness. -/
theorem toDiscrete_map [TotallyPathDisconnectedSpace X] {x y : _root_.FundamentalGroupoid X}
    (p : x ⟶ y) :
    (toDiscrete X).map p =
      Discrete.eqToHom
        (_root_.Quotient.inductionOn p fun γ ↦ Path.eq_of_totallyPathDisconnectedSpace γ) := rfl

/-- `discreteFunctor X` is full when `X` is totally path-disconnected. -/
instance instFullDiscreteFunctorOfTotallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X] :
    (discreteFunctor X).Full where
  map_surjective p := ⟨Discrete.eqToHom
    (_root_.Quotient.inductionOn p fun γ ↦ Path.eq_of_totallyPathDisconnectedSpace γ),
    Subsingleton.elim _ _⟩

/-- `discreteFunctor X` is an equivalence when `X` is totally path-disconnected. -/
instance instIsEquivalenceDiscreteFunctorOfTotallyPathDisconnectedSpace
    [TotallyPathDisconnectedSpace X] : (discreteFunctor X).IsEquivalence where

variable (X) in
/-- Explicit equivalence `Discrete X ≌ FundamentalGroupoid X` for totally path-disconnected `X`. -/
@[expose]
def discreteEquivOfTotallyPathDisconnected [TotallyPathDisconnectedSpace X] :
    Discrete X ≌ _root_.FundamentalGroupoid X where
  functor := discreteFunctor X
  inverse := toDiscrete X
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The forward functor of `discreteEquivOfTotallyPathDisconnected X` is `discreteFunctor X`. -/
@[simp, grind =]
theorem discreteEquivOfTotallyPathDisconnected_functor [TotallyPathDisconnectedSpace X] :
    (discreteEquivOfTotallyPathDisconnected X).functor = discreteFunctor X := rfl

/-- The inverse functor of `discreteEquivOfTotallyPathDisconnected X` is `toDiscrete X`. -/
@[simp, grind =]
theorem discreteEquivOfTotallyPathDisconnected_inverse [TotallyPathDisconnectedSpace X] :
    (discreteEquivOfTotallyPathDisconnected X).inverse = toDiscrete X := rfl

/-- `discreteFunctor X` is full if and only if `X` is totally path-disconnected. -/
theorem isFull_discreteFunctor_iff :
    (discreteFunctor X).Full ↔ TotallyPathDisconnectedSpace X := by
  refine ⟨fun h ↦ ⟨fun {a b} ⟨γ⟩ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨f, -⟩ := @Functor.Full.map_surjective _ _ _ _ (discreteFunctor X) h ⟨a⟩ ⟨b⟩ ⟦γ⟧
  exact Discrete.eq_of_hom f

/-- `discreteFunctor X` is an equivalence of categories if and only if `X` is totally
path-disconnected. -/
theorem isEquivalence_discreteFunctor_iff :
    (discreteFunctor X).IsEquivalence ↔ TotallyPathDisconnectedSpace X :=
  ⟨fun h ↦ isFull_discreteFunctor_iff.mp h.full, fun _ ↦ inferInstance⟩

/-- `FundamentalGroupoid X` satisfies `Groupoid.IsTotallyDisconnected` if and only if `X` is
totally path-disconnected. -/
theorem isTotallyDisconnected_iff :
    Groupoid.IsTotallyDisconnected (_root_.FundamentalGroupoid X) ↔
      TotallyPathDisconnectedSpace X :=
  ⟨fun h ↦ ⟨fun ⟨γ⟩ ↦ congrArg _root_.FundamentalGroupoid.as (h _ _ ⟦γ⟧)⟩,
   fun _ _ _ p ↦ congrArg _root_.FundamentalGroupoid.mk
     (_root_.Quotient.inductionOn p fun γ ↦ Path.eq_of_totallyPathDisconnectedSpace γ)⟩

end DiscreteCharacterization

section DiscreteGrpdIso

/-- Strict isomorphism `Grpd.of (Discrete X) ≅ Grpd.of (FundamentalGroupoid X)` in `Grpd` for a
totally path-disconnected space `X`. -/
@[expose]
def discreteIsoOfTotallyPathDisconnected (X : Type u) [TopologicalSpace X]
    [TotallyPathDisconnectedSpace X] :
    Grpd.of (Discrete X) ≅ Grpd.of (_root_.FundamentalGroupoid X) where
  hom := discreteFunctor X
  inv := toDiscrete X
  hom_inv_id := by
    change discreteFunctor X ⋙ toDiscrete X = 𝟭 _
    exact _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    change toDiscrete X ⋙ discreteFunctor X = 𝟭 _
    exact _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The forward morphism of `discreteIsoOfTotallyPathDisconnected X` is `discreteFunctor X`. -/
@[simp, grind =]
theorem discreteIsoOfTotallyPathDisconnected_hom (X : Type u) [TopologicalSpace X]
    [TotallyPathDisconnectedSpace X] :
    (discreteIsoOfTotallyPathDisconnected X).hom = discreteFunctor X := rfl

/-- The inverse morphism of `discreteIsoOfTotallyPathDisconnected X` is `toDiscrete X`. -/
@[simp, grind =]
theorem discreteIsoOfTotallyPathDisconnected_inv (X : Type u) [TopologicalSpace X]
    [TotallyPathDisconnectedSpace X] :
    (discreteIsoOfTotallyPathDisconnected X).inv = toDiscrete X := rfl

/-- `discreteFunctor X` is an isomorphism in `Grpd` if and only if `X` is totally
path-disconnected. -/
theorem isIso_discreteFunctor_iff {X : Type u} [TopologicalSpace X] :
    IsIso (X := Grpd.of (Discrete X)) (Y := Grpd.of (_root_.FundamentalGroupoid X))
      (discreteFunctor X) ↔ TotallyPathDisconnectedSpace X := by
  refine ⟨fun h ↦ ⟨fun {a b} ⟨γ⟩ ↦ ?_⟩,
    fun _ ↦ (discreteIsoOfTotallyPathDisconnected X).isIso_hom⟩
  let e : Grpd.of (Discrete X) ≅ Grpd.of (_root_.FundamentalGroupoid X) :=
    @asIso _ _ (Grpd.of (Discrete X)) (Grpd.of (_root_.FundamentalGroupoid X)) (discreteFunctor X) h
  have ha : (e.inv.obj ⟨a⟩).as = a :=
    congrArg Discrete.as (_root_.CategoryTheory.Functor.congr_obj e.hom_inv_id ⟨a⟩)
  have hb : (e.inv.obj ⟨b⟩).as = b :=
    congrArg Discrete.as (_root_.CategoryTheory.Functor.congr_obj e.hom_inv_id ⟨b⟩)
  exact ha.symm.trans ((Discrete.eq_of_hom (e.inv.map ⟦γ⟧)).trans hb)

/-- Canonical `Grpd` isomorphism `Grpd.of (Discrete X) ≅ Grpd.of (FundamentalGroupoid X)` for a
discrete space `X`. -/
@[expose]
def discreteIso (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    Grpd.of (Discrete X) ≅ Grpd.of (_root_.FundamentalGroupoid X) :=
  discreteIsoOfTotallyPathDisconnected X

/-- Defining formula for `PaperLib.FundamentalGroupoid.discreteIso X`. -/
theorem discreteIso_def (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    discreteIso X = discreteIsoOfTotallyPathDisconnected X := rfl

/-- The forward morphism of `PaperLib.FundamentalGroupoid.discreteIso X` is `discreteFunctor X`.
-/
@[simp, grind =]
theorem discreteIso_hom (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (discreteIso X).hom = discreteFunctor X := rfl

/-- The inverse morphism of `PaperLib.FundamentalGroupoid.discreteIso X` is `toDiscrete X`. -/
@[simp, grind =]
theorem discreteIso_inv (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (discreteIso X).inv = toDiscrete X := rfl

/-- The fundamental groupoid of an empty topological space is initial in `Grpd`. -/
@[expose]
def isInitialOfIsEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    Limits.IsInitial (Grpd.of (_root_.FundamentalGroupoid X)) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ { obj := fun x ↦ isEmptyElim x.as
               map := fun {x} ↦ isEmptyElim x.as
               map_id := fun x ↦ isEmptyElim x.as
               map_comp := fun {x} ↦ isEmptyElim x.as })
    (fun _ _ ↦ _root_.CategoryTheory.Functor.ext (fun x ↦ isEmptyElim x.as)
      (fun x ↦ isEmptyElim x.as))

end DiscreteGrpdIso

end FundamentalGroupoid

/-! ### Groupoid Zigzags and Full Subgroupoids -/

namespace CategoryTheory

namespace Groupoid

/-- In a groupoid, `Zag x y` holds if and only if `Nonempty (x ⟶ y)`. -/
theorem zag_iff_nonempty_hom {C : Type u} [Category.{v} C] [IsGroupoid C] {x y : C} :
    Zag x y ↔ Nonempty (x ⟶ y) :=
  ⟨fun h ↦ h.elim id (Nonempty.map fun g ↦ _root_.CategoryTheory.inv g), fun ⟨f⟩ ↦ Zag.of_hom f⟩

/-- In a groupoid, `Zigzag x y` holds if and only if `Nonempty (x ⟶ y)`. -/
theorem zigzag_iff_nonempty_hom {C : Type u} [Category.{v} C] [IsGroupoid C] {x y : C} :
    Zigzag x y ↔ Nonempty (x ⟶ y) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ Zigzag.of_hom f⟩
  induction h with
  | refl => exact ⟨𝟙 x⟩
  | tail _ hstep ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨g⟩ := zag_iff_nonempty_hom.mp hstep
    exact ⟨f ≫ g⟩

/-- Two objects in a groupoid lie in the same connected component iff `Nonempty (x ⟶ y)`. -/
theorem connectedComponents_mk_eq_mk_iff_nonempty_hom {C : Type u} [Category.{v} C] [IsGroupoid C]
    {x y : C} :
    _root_.CategoryTheory.ConnectedComponents.mk x =
        _root_.CategoryTheory.ConnectedComponents.mk y ↔
      Nonempty (x ⟶ y) :=
  _root_.Quotient.eq''.trans zigzag_iff_nonempty_hom

end Groupoid

/-- Any full subcategory of a groupoid is a groupoid. -/
scoped instance ObjectProperty.FullSubcategory.instGroupoid {C : Type u}
    [_root_.CategoryTheory.Groupoid.{v} C] (P : _root_.CategoryTheory.ObjectProperty C) :
    _root_.CategoryTheory.Groupoid.{v} P.FullSubcategory :=
  InducedCategory.groupoid C _root_.CategoryTheory.ObjectProperty.FullSubcategory.obj

end CategoryTheory

/-! ### Functoriality of `ZerothHomotopy` and $\pi_0(\Pi_1(X)) \simeq \pi_0(X)$ -/

namespace ZerothHomotopy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Map on `ZerothHomotopy` induced by a continuous map `f : C(X, Y)`. -/
@[expose]
def map (f : C(X, Y)) : _root_.ZerothHomotopy X → _root_.ZerothHomotopy Y :=
  _root_.ZerothHomotopy.lift (fun x ↦ .mk (f x))
    fun _ _ γ ↦ _root_.ZerothHomotopy.sound (γ.map f.continuous)

/-- Defining formula for `PaperLib.ZerothHomotopy.map`. -/
theorem map_def (f : C(X, Y)) :
    map f = _root_.ZerothHomotopy.lift (fun x ↦ .mk (f x))
      (fun _ _ γ ↦ _root_.ZerothHomotopy.sound (γ.map f.continuous)) := rfl

/-- Evaluation of `PaperLib.ZerothHomotopy.map f` on a path-component class `.mk x`. -/
@[simp, grind =]
theorem map_mk (f : C(X, Y)) (x : X) : map f (.mk x) = .mk (f x) := rfl

/-- `PaperLib.ZerothHomotopy.map` preserves identity maps. -/
@[simp, grind =]
theorem map_id : map (ContinuousMap.id X) = id := by
  ext c; induction c with | mk _ => rfl

/-- `PaperLib.ZerothHomotopy.map` preserves composition of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = map g ∘ map f := by
  ext c; induction c with | mk _ => rfl

/-- Pointwise evaluation of `PaperLib.ZerothHomotopy.map (g.comp f)`. -/
@[grind =]
theorem map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (c : _root_.ZerothHomotopy X) :
    map (g.comp f) c = map g (map f c) := by
  induction c with | mk _ => rfl

end ZerothHomotopy

/-- Homotopic continuous maps induce equal maps on `ZerothHomotopy`. -/
theorem ContinuousMap.Homotopic.zerothHomotopy_map_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) :
    ZerothHomotopy.map f = ZerothHomotopy.map g := by
  obtain ⟨H⟩ := h
  ext c; induction c with | mk x => exact _root_.ZerothHomotopy.sound (H.evalAt x)

namespace FundamentalGroupoid

section ConnectedComponents

open scoped PaperLib.CategoryTheory.ObjectProperty.FullSubcategory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two objects of `FundamentalGroupoid X` have a morphism iff the underlying points are joined. -/
theorem nonempty_hom_iff_joined {x y : _root_.FundamentalGroupoid X} :
    Nonempty (x ⟶ y) ↔ _root_.Joined x.as y.as :=
  ⟨fun ⟨p⟩ ↦ _root_.Quotient.inductionOn p fun γ ↦ ⟨γ⟩, fun ⟨γ⟩ ↦ ⟨⟦γ⟧⟩⟩

/-- `Zigzag x y` in `FundamentalGroupoid X` holds iff `Joined x.as y.as`. -/
theorem zigzag_iff_joined {x y : _root_.FundamentalGroupoid X} :
    Zigzag x y ↔ _root_.Joined x.as y.as :=
  CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.trans nonempty_hom_iff_joined

variable (X) in
/-- Natural bijection between categorical connected components of `FundamentalGroupoid X` and
`ZerothHomotopy X`, valid for all spaces `X` without local path-connectedness hypotheses. -/
@[expose]
def connectedComponentsEquivZerothHomotopy :
    _root_.CategoryTheory.ConnectedComponents (_root_.FundamentalGroupoid X) ≃
      _root_.ZerothHomotopy X where
  toFun := _root_.Quotient.lift (fun x ↦ _root_.ZerothHomotopy.mk x.as)
    fun _ _ h ↦ _root_.Quotient.sound (zigzag_iff_joined.mp h)
  invFun := _root_.ZerothHomotopy.lift
    (fun x ↦ _root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x))
    fun _ _ γ ↦ _root_.Quotient.sound (Zigzag.of_hom ⟦γ⟧)
  left_inv c := Quotient.inductionOn c fun _ ↦ rfl
  right_inv c := by induction c with | mk _ => rfl

/-- Evaluation of `connectedComponentsEquivZerothHomotopy X` on a categorical component class. -/
@[simp, grind =]
theorem connectedComponentsEquivZerothHomotopy_mk (x : _root_.FundamentalGroupoid X) :
    connectedComponentsEquivZerothHomotopy X (_root_.CategoryTheory.ConnectedComponents.mk x) =
      _root_.ZerothHomotopy.mk x.as := rfl

/-- Evaluation of `(connectedComponentsEquivZerothHomotopy X).symm` on a path component class. -/
@[simp, grind =]
theorem connectedComponentsEquivZerothHomotopy_symm_mk (x : X) :
    (connectedComponentsEquivZerothHomotopy X).symm (_root_.ZerothHomotopy.mk x) =
      _root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x) := rfl

/-- Pointwise naturality of `connectedComponentsEquivZerothHomotopy` with respect to `map f`. -/
@[simp, grind =]
theorem connectedComponentsEquivZerothHomotopy_map (f : C(X, Y))
    (c : _root_.CategoryTheory.ConnectedComponents (_root_.FundamentalGroupoid X)) :
    connectedComponentsEquivZerothHomotopy Y
        ((_root_.FundamentalGroupoid.map f).mapConnectedComponents c) =
      ZerothHomotopy.map f (connectedComponentsEquivZerothHomotopy X c) :=
  Quotient.inductionOn c fun _ ↦ rfl

/-- Function-level naturality of `connectedComponentsEquivZerothHomotopy` with respect to
`FundamentalGroupoid.map f`. -/
theorem connectedComponentsEquivZerothHomotopy_comp_mapConnectedComponents (f : C(X, Y)) :
    ⇑(connectedComponentsEquivZerothHomotopy Y) ∘
        (_root_.FundamentalGroupoid.map f).mapConnectedComponents =
      ZerothHomotopy.map f ∘ ⇑(connectedComponentsEquivZerothHomotopy X) :=
  funext (connectedComponentsEquivZerothHomotopy_map f)

/-- Naturality of `(connectedComponentsEquivZerothHomotopy _).symm` with respect to `map f`. -/
@[simp, grind =]
theorem mapConnectedComponents_connectedComponentsEquivZerothHomotopy_symm (f : C(X, Y))
    (c : _root_.ZerothHomotopy X) :
    (_root_.FundamentalGroupoid.map f).mapConnectedComponents
        ((connectedComponentsEquivZerothHomotopy X).symm c) =
      (connectedComponentsEquivZerothHomotopy Y).symm (ZerothHomotopy.map f c) := by
  induction c with | mk _ => rfl

/-- `FundamentalGroupoid X` is preconnected iff every pair of points in `X` is joined by a path. -/
theorem isPreconnected_iff_forall_joined :
    _root_.CategoryTheory.IsPreconnected (_root_.FundamentalGroupoid X) ↔
      ∀ x y : X, _root_.Joined x y :=
  ⟨fun _ x y ↦ zigzag_iff_joined.mp
     (isPreconnected_zigzag (_root_.FundamentalGroupoid.mk x) (_root_.FundamentalGroupoid.mk y)),
   fun h ↦ zigzag_isPreconnected fun x y ↦ zigzag_iff_joined.mpr (h x.as y.as)⟩

/-- `FundamentalGroupoid X` is a connected category if and only if `X` is path-connected. -/
theorem isConnected_iff_pathConnectedSpace :
    _root_.CategoryTheory.IsConnected (_root_.FundamentalGroupoid X) ↔ PathConnectedSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · exact { nonempty := (_root_.FundamentalGroupoid.nonempty_iff X).mp h.is_nonempty
            joined := isPreconnected_iff_forall_joined.mp h.toIsPreconnected }
  · exact { is_nonempty := inferInstance
            toIsPreconnected := isPreconnected_iff_forall_joined.mpr PathConnectedSpace.joined }

/-- The fundamental groupoid of a path-connected space is a connected category. -/
scoped instance instIsConnectedOfPathConnectedSpace [PathConnectedSpace X] :
    _root_.CategoryTheory.IsConnected (_root_.FundamentalGroupoid X) :=
  isConnected_iff_pathConnectedSpace.mpr inferInstance

variable (X) in
/-- Under `LocallyPathConnectedSpace X`, categorical connected components of
`FundamentalGroupoid X` correspond bijectively to topological `ConnectedComponents X`. -/
@[expose]
def connectedComponentsEquivTopological [LocallyPathConnectedSpace X] :
    _root_.CategoryTheory.ConnectedComponents (_root_.FundamentalGroupoid X) ≃
      _root_.ConnectedComponents X :=
  (connectedComponentsEquivZerothHomotopy X).trans
    _root_.connectedComponentsEquivZerothHomotopy.symm

variable (X) in
/-- Defining formula for `connectedComponentsEquivTopological X`. -/
theorem connectedComponentsEquivTopological_def [LocallyPathConnectedSpace X] :
    connectedComponentsEquivTopological X =
      (connectedComponentsEquivZerothHomotopy X).trans
        _root_.connectedComponentsEquivZerothHomotopy.symm := rfl

/-- Evaluation of `connectedComponentsEquivTopological X` on a categorical component class. -/
@[simp, grind =]
theorem connectedComponentsEquivTopological_mk [LocallyPathConnectedSpace X]
    (x : _root_.FundamentalGroupoid X) :
    connectedComponentsEquivTopological X (_root_.CategoryTheory.ConnectedComponents.mk x) =
      _root_.ConnectedComponents.mk x.as :=
  _root_.connectedComponentsEquivZerothHomotopy_symm_apply x.as

/-- Evaluation of `(connectedComponentsEquivTopological X).symm` on a topological component class.
-/
@[simp, grind =]
theorem connectedComponentsEquivTopological_symm_mk [LocallyPathConnectedSpace X] (x : X) :
    (connectedComponentsEquivTopological X).symm (_root_.ConnectedComponents.mk x) =
      _root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x) := by
  change (connectedComponentsEquivZerothHomotopy X).symm
    (_root_.connectedComponentsEquivZerothHomotopy ⟦x⟧) = _
  rw [_root_.connectedComponentsEquivZerothHomotopy_apply,
    connectedComponentsEquivZerothHomotopy_symm_mk]

/-! ### Path-Component Full Subgroupoid Equivalence -/

/-- The inclusion functor from a path component to the ambient fundamental groupoid is full. -/
scoped instance instFullMapPathComponent (x₀ : X) :
    (_root_.FundamentalGroupoid.map (_root_.ContinuousMap.subtypeVal (pathComponent x₀))).Full where
  map_surjective {a b} p :=
    _root_.Quotient.inductionOn (p : _root_.Path.Homotopic.Quotient (a.as : X) (b.as : X))
      fun γ ↦
        ⟨_root_.Path.Homotopic.Quotient.mk (γ.codRestrict
          (γ.mem_pathComponent_of_mem a.as.property)), by
          change (_root_.Path.Homotopic.Quotient.mk _).map (_root_.ContinuousMap.subtypeVal _) = _
          rw [← _root_.Path.Homotopic.Quotient.mk_map]
          exact congrArg _root_.Path.Homotopic.Quotient.mk (_root_.Path.map_codRestrict γ _)⟩

/-- The inclusion functor from a path component to the ambient fundamental groupoid is faithful. -/
scoped instance instFaithfulMapPathComponent (x₀ : X) :
    (_root_.FundamentalGroupoid.map
      (_root_.ContinuousMap.subtypeVal (pathComponent x₀))).Faithful where
  map_injective {_ _} {q₁ q₂} h :=
    _root_.Quotient.inductionOn₂ q₁ q₂ (fun _ _ hγδ ↦
      _root_.Quotient.sound <|
        TauCeti.homotopic_pathComponent_of_map_subtypeVal_homotopic x₀ <|
          _root_.Quotient.exact hγδ) h

/-- The functor `FundamentalGroupoid ↥(pathComponent x₀) ⥤ FundamentalGroupoid X` induced by the
subspace inclusion of a path component is fully faithful. -/
@[expose]
def fullyFaithfulMapPathComponent (x₀ : X) :
    (_root_.FundamentalGroupoid.map
      (_root_.ContinuousMap.subtypeVal (pathComponent x₀))).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful
    (_root_.FundamentalGroupoid.map (_root_.ContinuousMap.subtypeVal (pathComponent x₀)))

/-- Forward functor from `FundamentalGroupoid ↥(pathComponent x₀)` to the categorical connected
component of `FundamentalGroupoid.mk x₀`. -/
@[expose]
def pathComponentToComponent (x₀ : X) :
    _root_.FundamentalGroupoid ↥(pathComponent x₀) ⥤
      (_root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x₀)).Component :=
  (_root_.CategoryTheory.ConnectedComponents.mk
    (_root_.FundamentalGroupoid.mk x₀)).objectProperty.lift
    (_root_.FundamentalGroupoid.map (_root_.ContinuousMap.subtypeVal (pathComponent x₀)))
    (fun a ↦ _root_.Quotient.sound' (zigzag_iff_joined.mpr a.as.property.symm))

/-- On objects, `pathComponentToComponent x₀` preserves the underlying point in `X`. -/
@[simp, grind =]
theorem pathComponentToComponent_obj_obj (x₀ : X)
    (a : _root_.FundamentalGroupoid ↥(pathComponent x₀)) :
    ((pathComponentToComponent x₀).obj a).obj = ⟨(a.as : X)⟩ := rfl

/-- On morphisms, `pathComponentToComponent x₀` acts as `map (ContinuousMap.subtypeVal _)`. -/
@[simp, grind =]
theorem pathComponentToComponent_map_hom (x₀ : X)
    {a b : _root_.FundamentalGroupoid ↥(pathComponent x₀)} (p : a ⟶ b) :
    ((pathComponentToComponent x₀).map p).hom =
      (_root_.FundamentalGroupoid.map (_root_.ContinuousMap.subtypeVal (pathComponent x₀))).map p :=
  rfl

/-- Inverse functor from the categorical connected component of `FundamentalGroupoid.mk x₀` to
`FundamentalGroupoid ↥(pathComponent x₀)`. -/
@[expose]
def componentToPathComponent (x₀ : X) :
    (_root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x₀)).Component ⥤
      _root_.FundamentalGroupoid ↥(pathComponent x₀) where
  obj z := ⟨⟨z.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z.property)).symm⟩⟩
  map {z₁ z₂} f :=
    (fullyFaithfulMapPathComponent x₀).preimage
      (X := ⟨⟨z₁.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₁.property)).symm⟩⟩)
      (Y := ⟨⟨z₂.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₂.property)).symm⟩⟩) f.hom
  map_id z :=
    (fullyFaithfulMapPathComponent x₀).preimage_id
      (X := ⟨⟨z.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z.property)).symm⟩⟩)
  map_comp {z₁ z₂ z₃} f g :=
    (fullyFaithfulMapPathComponent x₀).preimage_comp
      (X := ⟨⟨z₁.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₁.property)).symm⟩⟩)
      (Y := ⟨⟨z₂.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₂.property)).symm⟩⟩)
      (Z := ⟨⟨z₃.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₃.property)).symm⟩⟩)
      f.hom g.hom

/-- On objects, `componentToPathComponent x₀` preserves the underlying point in `X`. -/
@[simp, grind =]
theorem componentToPathComponent_obj_as_coe (x₀ : X)
    (z : (_root_.CategoryTheory.ConnectedComponents.mk
      (_root_.FundamentalGroupoid.mk x₀)).Component) :
    (((componentToPathComponent x₀).obj z).as : X) = z.obj.as := rfl

end ConnectedComponents

section PathComponentIso

open scoped PaperLib.CategoryTheory.ObjectProperty.FullSubcategory

/-- `pathComponentToComponent x₀` followed by `componentToPathComponent x₀` is the identity
functor. -/
@[simp, grind =]
theorem pathComponentToComponent_comp_componentToPathComponent {X : Type*} [TopologicalSpace X]
    (x₀ : X) : pathComponentToComponent x₀ ⋙ componentToPathComponent x₀ = 𝟭 _ :=
  _root_.CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq ((fullyFaithfulMapPathComponent x₀).preimage_map f)

/-- `componentToPathComponent x₀` followed by `pathComponentToComponent x₀` is the identity
functor. -/
@[simp, grind =]
theorem componentToPathComponent_comp_pathComponentToComponent {X : Type*} [TopologicalSpace X]
    (x₀ : X) : componentToPathComponent x₀ ⋙ pathComponentToComponent x₀ = 𝟭 _ :=
  _root_.CategoryTheory.Functor.hext (fun _ ↦ rfl) fun z₁ z₂ f ↦ heq_of_eq <| by
    ext
    exact (fullyFaithfulMapPathComponent x₀).map_preimage
      (X := ⟨⟨z₁.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₁.property)).symm⟩⟩)
      (Y := ⟨⟨z₂.obj.as, (zigzag_iff_joined.mp (_root_.Quotient.exact' z₂.property)).symm⟩⟩) f.hom

/-- Strict isomorphism in `Grpd` between `FundamentalGroupoid ↥(pathComponent x₀)` and the full
subgroupoid `(ConnectedComponents.mk ⟨x₀⟩).Component` of `FundamentalGroupoid X`. -/
@[expose]
def pathComponentIsoComponent {X : Type u} [TopologicalSpace X] (x₀ : X) :
    Grpd.of (_root_.FundamentalGroupoid ↥(pathComponent x₀)) ≅
      Grpd.of (_root_.CategoryTheory.ConnectedComponents.mk
        (_root_.FundamentalGroupoid.mk x₀)).Component where
  hom := pathComponentToComponent x₀
  inv := componentToPathComponent x₀
  hom_inv_id := pathComponentToComponent_comp_componentToPathComponent x₀
  inv_hom_id := componentToPathComponent_comp_pathComponentToComponent x₀

/-- Explicit equivalence of groupoids between `FundamentalGroupoid ↥(pathComponent x₀)` and the
categorical connected component of `FundamentalGroupoid.mk x₀`. -/
@[expose]
def pathComponentEquivComponent {X : Type*} [TopologicalSpace X] (x₀ : X) :
    _root_.FundamentalGroupoid ↥(pathComponent x₀) ≌
      (_root_.CategoryTheory.ConnectedComponents.mk (_root_.FundamentalGroupoid.mk x₀)).Component
    where
  functor := pathComponentToComponent x₀
  inverse := componentToPathComponent x₀
  unitIso := eqToIso (pathComponentToComponent_comp_componentToPathComponent x₀).symm
  counitIso := eqToIso (componentToPathComponent_comp_pathComponentToComponent x₀)
  functor_unitIso_comp _ := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- The forward functor of `pathComponentEquivComponent x₀` is `pathComponentToComponent x₀`. -/
@[simp, grind =]
theorem pathComponentEquivComponent_functor {X : Type*} [TopologicalSpace X] (x₀ : X) :
    (pathComponentEquivComponent x₀).functor = pathComponentToComponent x₀ := rfl

/-- The inverse functor of `pathComponentEquivComponent x₀` is `componentToPathComponent x₀`. -/
@[simp, grind =]
theorem pathComponentEquivComponent_inverse {X : Type*} [TopologicalSpace X] (x₀ : X) :
    (pathComponentEquivComponent x₀).inverse = componentToPathComponent x₀ := rfl

end PathComponentIso

end FundamentalGroupoid

end PaperLib
