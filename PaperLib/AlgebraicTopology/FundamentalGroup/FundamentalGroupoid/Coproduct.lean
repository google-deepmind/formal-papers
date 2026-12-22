module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected

import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Sigma

/-!
# Coproducts in `Grpd` and Fundamental Groupoids of Disjoint Unions

This module equips indexed and binary disjoint unions of groupoids with `Groupoid` structures,
constructs arbitrary indexed and binary coproducts in `Grpd`, and proves that the fundamental
groupoid functor preserves indexed (`Σ i, X i`) and binary (`X ⊕ Y`) disjoint unions up to strict
`Grpd` isomorphism and categorical equivalence, all proved under standard Lean axioms:

1. **Groupoid coproducts**: we construct `PaperLib.CategoryTheory.Sigma.instGroupoid` on `Σ i, C i`
   and `PaperLib.CategoryTheory.Sum.instGroupoid` on `C ⊕ D`, build explicit colimit cofans
   `PaperLib.CategoryTheory.Grpd.sigmaCofan` and `PaperLib.CategoryTheory.Grpd.binaryCofan`, and
   register `Limits.HasCoproducts.{u} Grpd.{u, u}` (`PaperLib.CategoryTheory.Grpd.hasCoproducts`)
   and `Limits.HasBinaryCoproducts Grpd.{u, u}`
   (`PaperLib.CategoryTheory.Grpd.hasBinaryCoproducts`).
2. **Fundamental groupoids of indexed disjoint unions**: via
   `Path.Homotopic.Quotient.sigma_fst_eq` and `exists_map_sigmaMk_eq`, we prove
   `PaperLib.FundamentalGroupoid.sigmaMk_homotopic_iff`, construct mutually inverse functors
   `PaperLib.FundamentalGroupoid.sigmaToSigmaTop` and
   `PaperLib.FundamentalGroupoid.sigmaTopToSigma`, bundle them into
   `PaperLib.FundamentalGroupoid.sigmaIso` and `PaperLib.FundamentalGroupoid.sigmaEquiv`, and
   prove that `FundamentalGroupoid (Σ i, X i)` is a colimit cofan in `Grpd.{u, u}`
   (`PaperLib.FundamentalGroupoid.isColimitSigmaCofan`).
3. **Fundamental groupoids of binary disjoint unions**: we construct mutually inverse functors
   `PaperLib.FundamentalGroupoid.sumToSumTop` and `PaperLib.FundamentalGroupoid.sumTopToSum`,
   bundle them into `PaperLib.FundamentalGroupoid.sumIso` and
   `PaperLib.FundamentalGroupoid.sumEquiv`, and prove that `FundamentalGroupoid (X ⊕ Y)` is a
   binary coproduct cofan in `Grpd.{u, u}` (`PaperLib.FundamentalGroupoid.isColimitSumBinaryCofan`).
4. **Locally path-connected decomposition**: under `[LocallyPathConnectedSpace X]`, we construct
   `PaperLib.ZerothHomotopy.sigmaPathComponentHomeomorph`,
   `PaperLib.FundamentalGroupoid.zerothHomotopySigmaIso`, and
   `PaperLib.FundamentalGroupoid.zerothHomotopySigmaEquiv`.

## Main definitions

* `PaperLib.CategoryTheory.Sigma.SigmaHom.inv`, `PaperLib.CategoryTheory.Sigma.instGroupoid`,
  `PaperLib.CategoryTheory.Sum.instGroupoid`: groupoid structures on indexed and binary disjoint
  unions of groupoids.
* `PaperLib.CategoryTheory.Grpd.sigmaCofan`, `PaperLib.CategoryTheory.Grpd.sigmaCofanIsColimit`,
  `PaperLib.CategoryTheory.Grpd.hasCoproducts`, `PaperLib.CategoryTheory.Grpd.sigmaIsoSigma`,
  `PaperLib.CategoryTheory.Grpd.binaryCofan`, `PaperLib.CategoryTheory.Grpd.binaryCofanIsColimit`,
  `PaperLib.CategoryTheory.Grpd.hasBinaryCoproduct`,
  `PaperLib.CategoryTheory.Grpd.hasBinaryCoproducts`,
  `PaperLib.CategoryTheory.Grpd.sumIsoCoprod`: explicit indexed and binary coproduct cofans and
  canonical isomorphisms in `Grpd.{u, u}`.
* `PaperLib.FundamentalGroupoid.sigmaToSigmaTop`,
  `PaperLib.FundamentalGroupoid.fullyFaithfulSigmaToSigmaTop`,
  `PaperLib.FundamentalGroupoid.sigmaTopToSigma`, `PaperLib.FundamentalGroupoid.sigmaIso`,
  `PaperLib.FundamentalGroupoid.sigmaEquiv`, `PaperLib.FundamentalGroupoid.sigmaTopCofan`,
  `PaperLib.FundamentalGroupoid.isColimitSigmaCofan`: comparison functors, strict `Grpd`
  isomorphism, equivalence, and colimit cofan for `FundamentalGroupoid (Σ i, X i)`.
* `PaperLib.FundamentalGroupoid.sumToSumTop`,
  `PaperLib.FundamentalGroupoid.fullyFaithfulSumToSumTop`,
  `PaperLib.FundamentalGroupoid.sumTopToSum`, `PaperLib.FundamentalGroupoid.sumIso`,
  `PaperLib.FundamentalGroupoid.sumEquiv`, `PaperLib.FundamentalGroupoid.sumTopBinaryCofan`,
  `PaperLib.FundamentalGroupoid.isColimitSumBinaryCofan`: comparison functors, strict `Grpd`
  isomorphism, equivalence, and binary colimit cofan for `FundamentalGroupoid (X ⊕ Y)`.
* `PaperLib.ZerothHomotopy.sigmaPathComponentHomeomorph`,
  `PaperLib.FundamentalGroupoid.zerothHomotopySigmaIso`,
  `PaperLib.FundamentalGroupoid.zerothHomotopySigmaEquiv`: locally path-connected coproduct
  decomposition over `ZerothHomotopy X`.

## Main results

* `PaperLib.CategoryTheory.Sigma.groupoidInv_mk`, `PaperLib.CategoryTheory.Sigma.inv_mk`,
  `PaperLib.CategoryTheory.Sum.inv_inl_down`, `PaperLib.CategoryTheory.Sum.inv_inr_down`:
  inversion formulas in disjoint-union groupoids.
* `PaperLib.Joined.not_inl_inr`, `PaperLib.FundamentalGroupoid.sigmaMk_homotopic_iff`,
  `PaperLib.FundamentalGroupoid.instFullSigmaToSigmaTop`,
  `PaperLib.FundamentalGroupoid.instFaithfulSigmaToSigmaTop`,
  `PaperLib.FundamentalGroupoid.sigmaToSigmaTop_comp_sigmaTopToSigma`,
  `PaperLib.FundamentalGroupoid.sigmaTopToSigma_comp_sigmaToSigmaTop`: homotopy separation across
  summands and strict inverse functor laws for indexed disjoint unions.
* `PaperLib.FundamentalGroupoid.instFullSumToSumTop`,
  `PaperLib.FundamentalGroupoid.instFaithfulSumToSumTop`,
  `PaperLib.FundamentalGroupoid.sumToSumTop_comp_sumTopToSum`,
  `PaperLib.FundamentalGroupoid.sumTopToSum_comp_sumToSumTop`: full faithfulness and strict
  inverse functor laws for binary disjoint unions.
* `PaperLib.ZerothHomotopy.mk_preimage_singleton`,
  `PaperLib.ZerothHomotopy.isOpen_mk_preimage_singleton`,
  `PaperLib.FundamentalGroupoid.incl_comp_zerothHomotopySigmaIso_hom`: open path-component fibres
  and summand-inclusion compatibility.

## References

* R. Brown, *Topology and groupoids*, BookSurge, Deganwy (2006), ISBN 1-4196-2722-8.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York (1998), ISBN 978-0-387-98403-2.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall (2000), ISBN 978-0-13-181629-9.
* E. Riehl, *Category theory in context*, Dover Publications (2016), ISBN 978-0-486-80903-8.

## Tags

fundamental groupoid, groupoid, coproduct, disjoint union, locally path-connected, path component
-/

public section

noncomputable section

namespace PaperLib

open CategoryTheory Topology

universe w v v₁ v₂ u u₁ u₂

private lemma exists_lift_sum_inl {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Z, X ⊕ Y)) (z₀ : Z) {x₀ : X} (hz₀ : f z₀ = .inl x₀) :
    ∃ g : C(Z, X), ∀ z, f z = .inl (g z) := by
  have hsub := isPreconnected_univ.subset_left_of_subset_union
    (isOpen_range_inl.preimage f.continuous) (isOpen_range_inr.preimage f.continuous)
    (Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ by cases hx.trans hy.symm)
    (fun z _ ↦ match h : f z with | .inl x => Or.inl ⟨x, h.symm⟩ | .inr y => Or.inr ⟨y, h.symm⟩)
    ⟨z₀, Set.mem_univ z₀, x₀, hz₀.symm⟩
  have hall : ∀ z : Z, ∃ x : X, f z = .inl x := fun z ↦
    let ⟨x, hx⟩ := hsub (Set.mem_univ z); ⟨x, hx.symm⟩
  choose g hg using hall
  refine ⟨⟨g, (Topology.IsEmbedding.inl (X := X) (Y := Y)).isInducing.continuous_iff.mpr ?_⟩, hg⟩
  have heq : (Sum.inl : X → X ⊕ Y) ∘ g = f := funext fun z ↦ (hg z).symm
  exact heq ▸ f.continuous

private lemma exists_lift_sum_inr {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Z, X ⊕ Y)) (z₀ : Z) {y₀ : Y} (hz₀ : f z₀ = .inr y₀) :
    ∃ g : C(Z, Y), ∀ z, f z = .inr (g z) := by
  let swapMap : C(X ⊕ Y, Y ⊕ X) :=
    ⟨Sum.swap, continuous_sum_dom.mpr ⟨continuous_inr, continuous_inl⟩⟩
  have hz₀' : swapMap.comp f z₀ = .inl y₀ := by simp [swapMap, hz₀]
  obtain ⟨g, hg⟩ := exists_lift_sum_inl (swapMap.comp f) z₀ hz₀'
  refine ⟨g, fun z ↦ ?_⟩
  have hz : Sum.swap (f z) = .inl (g z) := hg z
  rcases h : f z with x | y
  · rw [h] at hz; cases hz
  · rw [h] at hz; exact congrArg Sum.inr (Sum.inl_injective hz)

/-- No continuous path in a binary disjoint union `X ⊕ Y` connects a left-summand point to a
right-summand point. -/
theorem Joined.not_inl_inr {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (h : Joined (Sum.inl x) (Sum.inr y)) : False := by
  obtain ⟨γ⟩ := h
  obtain ⟨g, hg⟩ := exists_lift_sum_inl γ.toContinuousMap 0 γ.source
  cases (hg 1).symm.trans γ.target

/-! ### Groupoid Instances on `Σ i, C i` and `C ⊕ D`, and Coproducts in `Grpd` -/

namespace CategoryTheory

namespace Sigma

/-- Inverse of a morphism in an indexed disjoint union of groupoids. -/
@[expose]
def SigmaHom.inv {I : Type w} {C : I → Type u} [∀ i, _root_.CategoryTheory.Groupoid.{v} (C i)] :
    ∀ {X Y : Σ i, C i},
      _root_.CategoryTheory.Sigma.SigmaHom X Y → _root_.CategoryTheory.Sigma.SigmaHom Y X
  | _, _, _root_.CategoryTheory.Sigma.SigmaHom.mk f =>
    _root_.CategoryTheory.Sigma.SigmaHom.mk (_root_.CategoryTheory.Groupoid.inv f)

/-- An indexed disjoint union `Σ i, C i` of groupoids is a groupoid. -/
scoped instance instGroupoid {I : Type w} {C : I → Type u}
    [∀ i, _root_.CategoryTheory.Groupoid.{v} (C i)] :
    _root_.CategoryTheory.Groupoid.{max w v u} (Σ i, C i) where
  inv := SigmaHom.inv
  inv_comp := by
    rintro _ _ ⟨f⟩
    exact congrArg _root_.CategoryTheory.Sigma.SigmaHom.mk
      (_root_.CategoryTheory.Groupoid.inv_comp f)
  comp_inv := by
    rintro _ _ ⟨f⟩
    exact congrArg _root_.CategoryTheory.Sigma.SigmaHom.mk
      (_root_.CategoryTheory.Groupoid.comp_inv f)

/-- Computing `SigmaHom.inv` on a wrapped morphism `SigmaHom.mk f`. -/
@[simp, grind =]
theorem groupoidInv_mk {I : Type w} {C : I → Type u}
    [∀ i, _root_.CategoryTheory.Groupoid.{v} (C i)]
    {i : I} {X Y : C i} (f : X ⟶ Y) :
    SigmaHom.inv (_root_.CategoryTheory.Sigma.SigmaHom.mk f) =
      _root_.CategoryTheory.Sigma.SigmaHom.mk (_root_.CategoryTheory.inv f) := by
  simp only [SigmaHom.inv, _root_.CategoryTheory.Groupoid.inv_eq_inv]

/-- The categorical inverse of `SigmaHom.mk f` in `Σ i, C i` is `SigmaHom.mk (inv f)`. -/
theorem inv_mk {I : Type w} {C : I → Type u} [∀ i, _root_.CategoryTheory.Groupoid.{v} (C i)]
    {i : I} {X Y : C i} (f : X ⟶ Y) :
    _root_.CategoryTheory.inv (X := (⟨i, X⟩ : Σ j, C j)) (Y := ⟨i, Y⟩)
        (_root_.CategoryTheory.Sigma.SigmaHom.mk f) =
      (_root_.CategoryTheory.Sigma.SigmaHom.mk (_root_.CategoryTheory.inv f) :
        (⟨i, Y⟩ : Σ j, C j) ⟶ ⟨i, X⟩) :=
  ((_root_.CategoryTheory.Sigma.incl i).map_inv f).symm

end Sigma

namespace Sum

/-- A binary disjoint union `C ⊕ D` of groupoids is a groupoid. -/
scoped instance instGroupoid {C : Type u₁} {D : Type u₂}
    [_root_.CategoryTheory.Groupoid.{v₁} C] [_root_.CategoryTheory.Groupoid.{v₂} D] :
    _root_.CategoryTheory.Groupoid.{max v₁ v₂} (C ⊕ D) where
  inv {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => ULift.up (_root_.CategoryTheory.Groupoid.inv f.down)
    | .inr _, .inr _, f => ULift.up (_root_.CategoryTheory.Groupoid.inv f.down)
  inv_comp {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => congrArg ULift.up (_root_.CategoryTheory.Groupoid.inv_comp f.down)
    | .inr _, .inr _, f => congrArg ULift.up (_root_.CategoryTheory.Groupoid.inv_comp f.down)
  comp_inv {X Y} f := match X, Y, f with
    | .inl _, .inl _, f => congrArg ULift.up (_root_.CategoryTheory.Groupoid.comp_inv f.down)
    | .inr _, .inr _, f => congrArg ULift.up (_root_.CategoryTheory.Groupoid.comp_inv f.down)

/-- The underlying morphism of the inverse of a left-summand morphism in `C ⊕ D`. -/
theorem inv_inl_down {C : Type u₁} {D : Type u₂}
    [_root_.CategoryTheory.Groupoid.{v₁} C] [_root_.CategoryTheory.Groupoid.{v₂} D]
    {x y : C} (f : _root_.Sum.inl (β := D) x ⟶ _root_.Sum.inl y) :
    (_root_.CategoryTheory.inv f).down = _root_.CategoryTheory.inv f.down := by
  rw [← _root_.CategoryTheory.Groupoid.inv_eq_inv, ← _root_.CategoryTheory.Groupoid.inv_eq_inv]
  rfl

/-- The underlying morphism of the inverse of a right-summand morphism in `C ⊕ D`. -/
theorem inv_inr_down {C : Type u₁} {D : Type u₂}
    [_root_.CategoryTheory.Groupoid.{v₁} C] [_root_.CategoryTheory.Groupoid.{v₂} D]
    {x y : D} (f : _root_.Sum.inr (α := C) x ⟶ _root_.Sum.inr y) :
    (_root_.CategoryTheory.inv f).down = _root_.CategoryTheory.inv f.down := by
  rw [← _root_.CategoryTheory.Groupoid.inv_eq_inv, ← _root_.CategoryTheory.Groupoid.inv_eq_inv]
  rfl

end Sum

namespace Grpd

open scoped PaperLib.CategoryTheory.Sigma PaperLib.CategoryTheory.Sum

/-- Explicit coproduct cofan in `Grpd.{u, u}` for `F : J → Grpd.{u, u}` (`J : Type u`). -/
@[expose]
def sigmaCofan {J : Type u} (F : J → _root_.CategoryTheory.Grpd.{u, u}) : Limits.Cofan F :=
  Limits.Cofan.mk (_root_.CategoryTheory.Grpd.of (Σ j : J, F j)) fun j ↦
    (_root_.CategoryTheory.Sigma.incl (C := fun i ↦ F i) j :
      F j ⟶ _root_.CategoryTheory.Grpd.of (Σ i : J, F i))

/-- The cocone point of `PaperLib.CategoryTheory.Grpd.sigmaCofan F` is `Grpd.of (Σ j, F j)`. -/
@[simp, grind =]
theorem sigmaCofan_pt {J : Type u} (F : J → _root_.CategoryTheory.Grpd.{u, u}) :
    (sigmaCofan F).pt = _root_.CategoryTheory.Grpd.of (Σ j : J, F j) := rfl

/-- The `j`-th coprojection of `PaperLib.CategoryTheory.Grpd.sigmaCofan F` is `Sigma.incl j`. -/
@[simp, grind =]
theorem sigmaCofan_inj {J : Type u} (F : J → _root_.CategoryTheory.Grpd.{u, u}) (j : J) :
    (sigmaCofan F).inj j =
      (_root_.CategoryTheory.Sigma.incl (C := fun i ↦ F i) j :
        F j ⟶ _root_.CategoryTheory.Grpd.of (Σ i : J, F i)) := rfl

/-- `sigmaCofan F` is a colimit cocone in `Grpd.{u, u}`. -/
@[expose]
def sigmaCofanIsColimit {J : Type u} (F : J → _root_.CategoryTheory.Grpd.{u, u}) :
    Limits.IsColimit (sigmaCofan F) :=
  Limits.Cofan.IsColimit.mk (sigmaCofan F)
    (fun s ↦
      (_root_.CategoryTheory.Sigma.desc (fun j ↦ s.inj j) :
        _root_.CategoryTheory.Grpd.of (Σ i : J, F i) ⟶ s.pt))
    (fun _ _ ↦ rfl)
    (fun s m w ↦ by
      change (m : (Σ i : J, F i) ⥤ s.pt) = _root_.CategoryTheory.Sigma.desc (fun i ↦ s.inj i)
      exact _root_.CategoryTheory.Functor.ext
        (fun ⟨j, x⟩ ↦ _root_.CategoryTheory.Functor.congr_obj (w j) x)
        (fun ⟨j, _⟩ ⟨_, _⟩ ⟨f⟩ ↦ _root_.CategoryTheory.Functor.congr_hom (w j) f))

/-- The category `Grpd.{u, u}` of groupoids has all `u`-indexed coproducts. -/
scoped instance hasCoproducts : Limits.HasCoproducts.{u} _root_.CategoryTheory.Grpd.{u, u} :=
  Limits.hasCoproducts_of_colimit_cofans (fun f ↦ sigmaCofan f) (fun f ↦ sigmaCofanIsColimit f)

/-- Canonical isomorphism `Grpd.of (Σ j, F j) ≅ ∐ F` in `Grpd.{u, u}`. -/
@[expose]
def sigmaIsoSigma {J : Type u} (F : J → _root_.CategoryTheory.Grpd.{u, u}) :
    _root_.CategoryTheory.Grpd.of (Σ j : J, F j) ≅ ∐ F :=
  Limits.IsColimit.coconePointUniqueUpToIso (sigmaCofanIsColimit F)
    (Limits.colimit.isColimit (Discrete.functor F))

/-- Explicit binary coproduct cofan in `Grpd.{u, u}` with point `Grpd.of (C ⊕ D)`. -/
@[expose]
def binaryCofan (C D : _root_.CategoryTheory.Grpd.{u, u}) : Limits.BinaryCofan C D :=
  Limits.BinaryCofan.mk (P := _root_.CategoryTheory.Grpd.of (C ⊕ D))
    (_root_.CategoryTheory.Sum.inl_ C D : C ⟶ _root_.CategoryTheory.Grpd.of (C ⊕ D))
    (_root_.CategoryTheory.Sum.inr_ C D : D ⟶ _root_.CategoryTheory.Grpd.of (C ⊕ D))

/-- The cocone point of `PaperLib.CategoryTheory.Grpd.binaryCofan C D` is `Grpd.of (C ⊕ D)`. -/
@[simp, grind =]
theorem binaryCofan_pt (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    (binaryCofan C D).pt = _root_.CategoryTheory.Grpd.of (C ⊕ D) := rfl

/-- The left coprojection of `PaperLib.CategoryTheory.Grpd.binaryCofan C D` is `Sum.inl_ C D`. -/
@[simp, grind =]
theorem binaryCofan_inl (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    (binaryCofan C D).inl =
      (_root_.CategoryTheory.Sum.inl_ C D : C ⟶ _root_.CategoryTheory.Grpd.of (C ⊕ D)) := rfl

/-- The right coprojection of `PaperLib.CategoryTheory.Grpd.binaryCofan C D` is `Sum.inr_ C D`. -/
@[simp, grind =]
theorem binaryCofan_inr (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    (binaryCofan C D).inr =
      (_root_.CategoryTheory.Sum.inr_ C D : D ⟶ _root_.CategoryTheory.Grpd.of (C ⊕ D)) := rfl

/-- `binaryCofan C D` is a colimit cocone in `Grpd.{u, u}`. -/
@[expose]
def binaryCofanIsColimit (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    Limits.IsColimit (binaryCofan C D) :=
  Limits.BinaryCofan.IsColimit.mk (binaryCofan C D)
    (fun {T} (f : C ⥤ T) (g : D ⥤ T) ↦
      (f.sum' g : _root_.CategoryTheory.Grpd.of (C ⊕ D) ⟶ T))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ hl hr ↦
      _root_.CategoryTheory.Functor.ext
        (fun | .inl x => _root_.CategoryTheory.Functor.congr_obj hl x
             | .inr x => _root_.CategoryTheory.Functor.congr_obj hr x)
        (fun _ _ φ ↦ _root_.CategoryTheory.Sum.homInduction
          (fun _ _ ψ ↦ _root_.CategoryTheory.Functor.congr_hom hl ψ)
          (fun _ _ ψ ↦ _root_.CategoryTheory.Functor.congr_hom hr ψ) φ))

/-- Any pair of groupoids in `Grpd.{u, u}` has a binary coproduct given by `C ⊕ D`. -/
scoped instance hasBinaryCoproduct (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    Limits.HasBinaryCoproduct C D :=
  Limits.HasColimit.mk ⟨binaryCofan C D, binaryCofanIsColimit C D⟩

/-- The category `Grpd.{u, u}` of groupoids has all binary coproducts. -/
scoped instance hasBinaryCoproducts :
    Limits.HasBinaryCoproducts _root_.CategoryTheory.Grpd.{u, u} :=
  Limits.hasBinaryCoproducts_of_hasColimit_pair _root_.CategoryTheory.Grpd.{u, u}

/-- Canonical isomorphism `Grpd.of (C ⊕ D) ≅ C ⨿ D` in `Grpd.{u, u}`. -/
@[expose]
def sumIsoCoprod (C D : _root_.CategoryTheory.Grpd.{u, u}) :
    _root_.CategoryTheory.Grpd.of (C ⊕ D) ≅ C ⨿ D :=
  Limits.IsColimit.coconePointUniqueUpToIso (binaryCofanIsColimit C D)
    (Limits.colimit.isColimit (Limits.pair C D))

end Grpd

end CategoryTheory

/-! ### Fundamental Groupoid of Indexed and Binary Disjoint Unions -/

namespace FundamentalGroupoid

open scoped PaperLib.CategoryTheory.Sigma PaperLib.CategoryTheory.Sum

section SigmaCoproduct

variable {ι : Type w} (X : ι → Type u) [∀ i, TopologicalSpace (X i)]

/-- Two paths in `X i` have homotopic images in `Σ j, X j` iff they are homotopic in `X i`. -/
theorem sigmaMk_homotopic_iff {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    {i : ι} {a b : X i} {γ δ : Path a b} :
    (γ.map (continuous_sigmaMk (σ := X))).Homotopic
      (δ.map (continuous_sigmaMk (σ := X))) ↔ γ.Homotopic δ := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun h ↦ h.map (ContinuousMap.sigmaMk i)⟩
  obtain ⟨j, H', hH'⟩ := ContinuousMap.exists_lift_sigma H.toContinuousMap
  have hpt : ∀ p, H p = ⟨j, H' p⟩ := fun p ↦ DFunLike.congr_fun hH' p
  have h00 : (⟨i, a⟩ : Σ k, X k) = ⟨j, H' (0, 0)⟩ := by
    simpa using (H.map_zero_left 0).symm.trans (hpt (0, 0))
  obtain rfl : i = j := congrArg Sigma.fst h00
  exact Path.homotopic_of_continuous_square H' H'.continuous
    (fun s ↦ sigma_mk_injective ((hpt (0, s)).symm.trans (H.map_zero_left s)))
    (fun s ↦ sigma_mk_injective ((hpt (1, s)).symm.trans (H.map_one_left s)))
    (fun t ↦ sigma_mk_injective ((hpt (t, 0)).symm.trans (H.source t)))
    (fun t ↦ sigma_mk_injective ((hpt (t, 1)).symm.trans (H.target t)))

/-- Canonical functor `(Σ i, FundamentalGroupoid (X i)) ⥤ FundamentalGroupoid (Σ i, X i)`. -/
@[expose]
def sigmaToSigmaTop :
    (Σ i, _root_.FundamentalGroupoid (X i)) ⥤ _root_.FundamentalGroupoid (Σ i, X i) :=
  _root_.CategoryTheory.Sigma.desc fun i ↦ _root_.FundamentalGroupoid.map (ContinuousMap.sigmaMk i)

/-- Explicit definition of `PaperLib.FundamentalGroupoid.sigmaToSigmaTop`. -/
theorem sigmaToSigmaTop_def :
    sigmaToSigmaTop X =
      _root_.CategoryTheory.Sigma.desc fun i ↦
        _root_.FundamentalGroupoid.map (ContinuousMap.sigmaMk i) := rfl

/-- Object formula for `PaperLib.FundamentalGroupoid.sigmaToSigmaTop X`. -/
@[simp, grind =]
theorem sigmaToSigmaTop_obj (i : ι) (x : _root_.FundamentalGroupoid (X i)) :
    (sigmaToSigmaTop X).obj ⟨i, x⟩ = ⟨⟨i, x.as⟩⟩ := rfl

/-- Morphism formula for `PaperLib.FundamentalGroupoid.sigmaToSigmaTop X` on `SigmaHom.mk p`. -/
@[simp, grind =]
theorem sigmaToSigmaTop_map {i : ι} {x y : _root_.FundamentalGroupoid (X i)} (p : x ⟶ y) :
    (sigmaToSigmaTop X).map (_root_.CategoryTheory.Sigma.SigmaHom.mk p) =
      p.map (ContinuousMap.sigmaMk i) := rfl

/-- Precomposing `sigmaToSigmaTop X` with `Sigma.incl i` recovers `map (ContinuousMap.sigmaMk i)`.
-/
@[simp, grind =]
theorem incl_comp_sigmaToSigmaTop (i : ι) :
    _root_.CategoryTheory.Sigma.incl i ⋙ sigmaToSigmaTop X =
      _root_.FundamentalGroupoid.map (ContinuousMap.sigmaMk i) := rfl

/-- `sigmaToSigmaTop X` is full on morphisms. -/
instance instFullSigmaToSigmaTop : (sigmaToSigmaTop X).Full where
  map_surjective {u v} p := by
    rcases u with ⟨i, ⟨a⟩⟩; rcases v with ⟨j, ⟨b⟩⟩
    obtain rfl : i = j := Path.Homotopic.Quotient.sigma_fst_eq p
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.exists_map_sigmaMk_eq p
    exact ⟨_root_.CategoryTheory.Sigma.SigmaHom.mk q, hq⟩

/-- `sigmaToSigmaTop X` is faithful on morphisms. -/
instance instFaithfulSigmaToSigmaTop : (sigmaToSigmaTop X).Faithful where
  map_injective {_ _} f₁ f₂ h := by
    rcases f₁ with @⟨_, ⟨_⟩, ⟨_⟩, q₁⟩; rcases f₂ with @⟨_, _, _, q₂⟩
    exact congrArg _root_.CategoryTheory.Sigma.SigmaHom.mk <| Quotient.inductionOn₂ q₁ q₂
      (fun _ _ hγδ ↦ Quotient.sound (sigmaMk_homotopic_iff.mp (Quotient.exact hγδ))) h

/-- `sigmaToSigmaTop X` is fully faithful. -/
@[expose]
def fullyFaithfulSigmaToSigmaTop : (sigmaToSigmaTop X).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (sigmaToSigmaTop X)

/-- Inverse functor `FundamentalGroupoid (Σ i, X i) ⥤ Σ i, FundamentalGroupoid (X i)`. -/
@[expose]
def sigmaTopToSigma :
    _root_.FundamentalGroupoid (Σ i, X i) ⥤ Σ i, _root_.FundamentalGroupoid (X i) where
  obj z := ⟨z.as.1, ⟨z.as.2⟩⟩
  map {z₁ z₂} p :=
    (fullyFaithfulSigmaToSigmaTop X).preimage
      (X := ⟨z₁.as.1, ⟨z₁.as.2⟩⟩) (Y := ⟨z₂.as.1, ⟨z₂.as.2⟩⟩) p
  map_id z := (fullyFaithfulSigmaToSigmaTop X).preimage_id (X := ⟨z.as.1, ⟨z.as.2⟩⟩)
  map_comp {z₁ z₂ z₃} p q :=
    (fullyFaithfulSigmaToSigmaTop X).preimage_comp
      (X := ⟨z₁.as.1, ⟨z₁.as.2⟩⟩) (Y := ⟨z₂.as.1, ⟨z₂.as.2⟩⟩) (Z := ⟨z₃.as.1, ⟨z₃.as.2⟩⟩) p q

/-- Object formula for `PaperLib.FundamentalGroupoid.sigmaTopToSigma X`. -/
@[simp, grind =]
theorem sigmaTopToSigma_obj (z : _root_.FundamentalGroupoid (Σ i, X i)) :
    (sigmaTopToSigma X).obj z = ⟨z.as.1, ⟨z.as.2⟩⟩ := rfl

/-- `sigmaTopToSigma X` sends the image of `p` under `ContinuousMap.sigmaMk i` back to
`SigmaHom.mk p`. -/
@[simp, grind =]
theorem sigmaTopToSigma_map_sigmaMk {i : ι} {x y : _root_.FundamentalGroupoid (X i)} (p : x ⟶ y) :
    (sigmaTopToSigma X).map
        (p.map (ContinuousMap.sigmaMk i) :
          (⟨⟨i, x.as⟩⟩ : _root_.FundamentalGroupoid (Σ j, X j)) ⟶ ⟨⟨i, y.as⟩⟩) =
      _root_.CategoryTheory.Sigma.SigmaHom.mk p :=
  (fullyFaithfulSigmaToSigmaTop X).preimage_map (_root_.CategoryTheory.Sigma.SigmaHom.mk p)

/-- `sigmaToSigmaTop X ⋙ sigmaTopToSigma X` is strictly the identity functor. -/
@[simp, grind =]
theorem sigmaToSigmaTop_comp_sigmaTopToSigma :
    sigmaToSigmaTop X ⋙ sigmaTopToSigma X = 𝟭 _ :=
  _root_.CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq ((fullyFaithfulSigmaToSigmaTop X).preimage_map f)

/-- `sigmaTopToSigma X ⋙ sigmaToSigmaTop X` is strictly the identity functor. -/
@[simp, grind =]
theorem sigmaTopToSigma_comp_sigmaToSigmaTop :
    sigmaTopToSigma X ⋙ sigmaToSigmaTop X = 𝟭 _ :=
  _root_.CategoryTheory.Functor.hext (fun _ ↦ rfl) fun z₁ z₂ p ↦
    heq_of_eq ((fullyFaithfulSigmaToSigmaTop X).map_preimage
      (X := ⟨z₁.as.1, ⟨z₁.as.2⟩⟩) (Y := ⟨z₂.as.1, ⟨z₂.as.2⟩⟩) p)

/-- Strict `Grpd` isomorphism `Grpd.of (Σ i, FundamentalGroupoid (X i)) ≅
Grpd.of (FundamentalGroupoid (Σ i, X i))`. -/
@[expose]
def sigmaIso :
    _root_.CategoryTheory.Grpd.of (Σ i, _root_.FundamentalGroupoid (X i)) ≅
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (Σ i, X i)) where
  hom := sigmaToSigmaTop X
  inv := sigmaTopToSigma X
  hom_inv_id := sigmaToSigmaTop_comp_sigmaTopToSigma X
  inv_hom_id := sigmaTopToSigma_comp_sigmaToSigmaTop X

/-- Forward morphism of `PaperLib.FundamentalGroupoid.sigmaIso X` is `sigmaToSigmaTop X`. -/
@[simp, grind =]
theorem sigmaIso_hom : (sigmaIso X).hom = sigmaToSigmaTop X := rfl

/-- Inverse morphism of `PaperLib.FundamentalGroupoid.sigmaIso X` is `sigmaTopToSigma X`. -/
@[simp, grind =]
theorem sigmaIso_inv : (sigmaIso X).inv = sigmaTopToSigma X := rfl

/-- Equivalence of groupoids `(Σ i, FundamentalGroupoid (X i)) ≌ FundamentalGroupoid (Σ i, X i)`.
-/
@[expose]
def sigmaEquiv : (Σ i, _root_.FundamentalGroupoid (X i)) ≌ _root_.FundamentalGroupoid (Σ i, X i) :=
  _root_.CategoryTheory.Equivalence.mk (sigmaToSigmaTop X) (sigmaTopToSigma X)
    (eqToIso (sigmaToSigmaTop_comp_sigmaTopToSigma X).symm)
    (eqToIso (sigmaTopToSigma_comp_sigmaToSigmaTop X))

/-- Forward functor of `PaperLib.FundamentalGroupoid.sigmaEquiv X` is `sigmaToSigmaTop X`. -/
@[simp, grind =]
theorem sigmaEquiv_functor : (sigmaEquiv X).functor = sigmaToSigmaTop X := rfl

/-- Inverse functor of `PaperLib.FundamentalGroupoid.sigmaEquiv X` is `sigmaTopToSigma X`. -/
@[simp, grind =]
theorem sigmaEquiv_inverse : (sigmaEquiv X).inverse = sigmaTopToSigma X := rfl

end SigmaCoproduct

section SigmaColimit

variable {ι : Type u} (X : ι → Type u) [∀ i, TopologicalSpace (X i)]

/-- Cofan in `Grpd.{u, u}` with point `FundamentalGroupoid (Σ i, X i)`. -/
@[expose]
def sigmaTopCofan :
    Limits.Cofan (fun i ↦ _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X i))) :=
  Limits.Cofan.mk (_root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (Σ i, X i))) fun i ↦
    (_root_.FundamentalGroupoid.map (ContinuousMap.sigmaMk i) :
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X i)) ⟶
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (Σ j, X j)))

/-- The cocone point of `PaperLib.FundamentalGroupoid.sigmaTopCofan X`. -/
@[simp, grind =]
theorem sigmaTopCofan_pt :
    (sigmaTopCofan X).pt =
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (Σ i, X i)) := rfl

/-- The `i`-th coprojection of `PaperLib.FundamentalGroupoid.sigmaTopCofan X`. -/
@[simp, grind =]
theorem sigmaTopCofan_inj (i : ι) :
    (sigmaTopCofan X).inj i =
      (_root_.FundamentalGroupoid.map (ContinuousMap.sigmaMk i) :
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X i)) ⟶
          _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (Σ j, X j))) := rfl

/-- `FundamentalGroupoid (Σ i, X i)` is the coproduct in `Grpd.{u, u}` of
`i ↦ FundamentalGroupoid (X i)`. -/
@[expose]
def isColimitSigmaCofan : Limits.IsColimit (sigmaTopCofan X) :=
  Limits.IsColimit.ofIsoColimit
    (CategoryTheory.Grpd.sigmaCofanIsColimit
      (fun i ↦ _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X i))))
    (Limits.Cofan.ext (sigmaIso X) fun i ↦ (incl_comp_sigmaToSigmaTop X i).symm)

end SigmaColimit

section SumCoproduct

private lemma inl_homotopic_iff {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] {a b : X} {γ δ : Path a b} :
    (γ.map (continuous_inl (Y := Y))).Homotopic (δ.map (continuous_inl (Y := Y))) ↔
      γ.Homotopic δ := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun h ↦ h.map ⟨_root_.Sum.inl, continuous_inl⟩⟩
  have h0 : H.toContinuousMap (0, 0) = .inl (γ 0) := H.map_zero_left 0
  obtain ⟨H', hH'⟩ := exists_lift_sum_inl H.toContinuousMap (0, 0) h0
  exact Path.homotopic_of_continuous_square H' H'.continuous
    (fun s ↦ _root_.Sum.inl_injective ((hH' (0, s)).symm.trans (H.map_zero_left s)))
    (fun s ↦ _root_.Sum.inl_injective ((hH' (1, s)).symm.trans (H.map_one_left s)))
    (fun t ↦ _root_.Sum.inl_injective ((hH' (t, 0)).symm.trans (H.source t)))
    (fun t ↦ _root_.Sum.inl_injective ((hH' (t, 1)).symm.trans (H.target t)))

private lemma inr_homotopic_iff {X : Type u₁} {Y : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Y] {a b : Y} {γ δ : Path a b} :
    (γ.map (continuous_inr (X := X))).Homotopic (δ.map (continuous_inr (X := X))) ↔
      γ.Homotopic δ := by
  refine ⟨fun ⟨H⟩ ↦ ?_, fun h ↦ h.map ⟨_root_.Sum.inr, continuous_inr⟩⟩
  have h0 : H.toContinuousMap (0, 0) = .inr (γ 0) := H.map_zero_left 0
  obtain ⟨H', hH'⟩ := exists_lift_sum_inr H.toContinuousMap (0, 0) h0
  exact Path.homotopic_of_continuous_square H' H'.continuous
    (fun s ↦ _root_.Sum.inr_injective ((hH' (0, s)).symm.trans (H.map_zero_left s)))
    (fun s ↦ _root_.Sum.inr_injective ((hH' (1, s)).symm.trans (H.map_one_left s)))
    (fun t ↦ _root_.Sum.inr_injective ((hH' (t, 0)).symm.trans (H.source t)))
    (fun t ↦ _root_.Sum.inr_injective ((hH' (t, 1)).symm.trans (H.target t)))

variable (X : Type u₁) (Y : Type u₂) [TopologicalSpace X] [TopologicalSpace Y]

/-- Comparison functor `FundamentalGroupoid X ⊕ FundamentalGroupoid Y ⥤
FundamentalGroupoid (X ⊕ Y)`. -/
@[expose]
def sumToSumTop :
    _root_.FundamentalGroupoid X ⊕ _root_.FundamentalGroupoid Y ⥤
      _root_.FundamentalGroupoid (X ⊕ Y) :=
  (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inl, continuous_inl⟩).sum'
    (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inr, continuous_inr⟩)

/-- Explicit definition of `PaperLib.FundamentalGroupoid.sumToSumTop`. -/
theorem sumToSumTop_def :
    sumToSumTop X Y =
      (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inl, continuous_inl⟩).sum'
        (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inr, continuous_inr⟩) := rfl

/-- Object formula for `PaperLib.FundamentalGroupoid.sumToSumTop X Y` on left-summand objects. -/
@[simp, grind =]
theorem sumToSumTop_obj_inl (x : _root_.FundamentalGroupoid X) :
    (sumToSumTop X Y).obj (.inl x) = ⟨.inl x.as⟩ := rfl

/-- Object formula for `PaperLib.FundamentalGroupoid.sumToSumTop X Y` on right-summand objects. -/
@[simp, grind =]
theorem sumToSumTop_obj_inr (y : _root_.FundamentalGroupoid Y) :
    (sumToSumTop X Y).obj (.inr y) = ⟨.inr y.as⟩ := rfl

/-- Morphism formula for `PaperLib.FundamentalGroupoid.sumToSumTop X Y` on left-summand morphisms.
-/
@[simp, grind =]
theorem sumToSumTop_map_inl {x₁ x₂ : _root_.FundamentalGroupoid X} (p : x₁ ⟶ x₂) :
    (sumToSumTop X Y).map ((_root_.CategoryTheory.Sum.inl_ _ _).map p) =
      p.map ⟨_root_.Sum.inl, continuous_inl⟩ := rfl

/-- Morphism formula for `PaperLib.FundamentalGroupoid.sumToSumTop X Y` on right-summand morphisms.
-/
@[simp, grind =]
theorem sumToSumTop_map_inr {y₁ y₂ : _root_.FundamentalGroupoid Y} (p : y₁ ⟶ y₂) :
    (sumToSumTop X Y).map ((_root_.CategoryTheory.Sum.inr_ _ _).map p) =
      p.map ⟨_root_.Sum.inr, continuous_inr⟩ := rfl

/-- Precomposing `sumToSumTop X Y` with `Sum.inl_` recovers `map ⟨Sum.inl, continuous_inl⟩`. -/
@[simp, grind =]
theorem inl_comp_sumToSumTop :
    _root_.CategoryTheory.Sum.inl_ (_root_.FundamentalGroupoid X) (_root_.FundamentalGroupoid Y) ⋙
        sumToSumTop X Y =
      _root_.FundamentalGroupoid.map ⟨_root_.Sum.inl, continuous_inl⟩ := rfl

/-- Precomposing `sumToSumTop X Y` with `Sum.inr_` recovers `map ⟨Sum.inr, continuous_inr⟩`. -/
@[simp, grind =]
theorem inr_comp_sumToSumTop :
    _root_.CategoryTheory.Sum.inr_ (_root_.FundamentalGroupoid X) (_root_.FundamentalGroupoid Y) ⋙
        sumToSumTop X Y =
      _root_.FundamentalGroupoid.map ⟨_root_.Sum.inr, continuous_inr⟩ := rfl

/-- `sumToSumTop X Y` is full on morphisms. -/
instance instFullSumToSumTop : (sumToSumTop X Y).Full where
  map_surjective {u v} p := by
    rcases u with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ <;> rcases v with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
    · refine Quotient.inductionOn
          (p : Path.Homotopic.Quotient (_root_.Sum.inl a) (_root_.Sum.inl b)) fun γ ↦ ?_
      obtain ⟨g, hg⟩ := exists_lift_sum_inl γ.toContinuousMap 0 γ.source
      let γ' : Path a b := ⟨g, _root_.Sum.inl_injective ((hg 0).symm.trans γ.source),
        _root_.Sum.inl_injective ((hg 1).symm.trans γ.target)⟩
      refine ⟨(_root_.CategoryTheory.Sum.inl_ _ _).map (Path.Homotopic.Quotient.mk γ'), ?_⟩
      change (Path.Homotopic.Quotient.mk γ').map _ = _
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ (hg t).symm))
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ.symm⟩)).elim
    · refine Quotient.inductionOn
          (p : Path.Homotopic.Quotient (_root_.Sum.inr a) (_root_.Sum.inr b)) fun γ ↦ ?_
      obtain ⟨g, hg⟩ := exists_lift_sum_inr γ.toContinuousMap 0 γ.source
      let γ' : Path a b := ⟨g, _root_.Sum.inr_injective ((hg 0).symm.trans γ.source),
        _root_.Sum.inr_injective ((hg 1).symm.trans γ.target)⟩
      refine ⟨(_root_.CategoryTheory.Sum.inr_ _ _).map (Path.Homotopic.Quotient.mk γ'), ?_⟩
      change (Path.Homotopic.Quotient.mk γ').map _ = _
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ (hg t).symm))

/-- `sumToSumTop X Y` is faithful on morphisms. -/
instance instFaithfulSumToSumTop : (sumToSumTop X Y).Faithful where
  map_injective {_ _} f₁ f₂ h := by
    induction f₁ using _root_.CategoryTheory.Sum.homInduction with
    | inl _ _ q₁ =>
      cases f₂ using _root_.CategoryTheory.Sum.homInduction with
      | inl _ _ q₂ =>
        exact congrArg (_root_.CategoryTheory.Sum.inl_ _ _).map <| Quotient.inductionOn₂ q₁ q₂
          (fun _ _ hγδ ↦ Quotient.sound (inl_homotopic_iff.mp (Quotient.exact hγδ))) h
    | inr _ _ q₁ =>
      cases f₂ using _root_.CategoryTheory.Sum.homInduction with
      | inr _ _ q₂ =>
        exact congrArg (_root_.CategoryTheory.Sum.inr_ _ _).map <| Quotient.inductionOn₂ q₁ q₂
          (fun _ _ hγδ ↦ Quotient.sound (inr_homotopic_iff.mp (Quotient.exact hγδ))) h

/-- `sumToSumTop X Y` is fully faithful. -/
@[expose]
def fullyFaithfulSumToSumTop : (sumToSumTop X Y).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (sumToSumTop X Y)

/-- Inverse functor `FundamentalGroupoid (X ⊕ Y) ⥤ FundamentalGroupoid X ⊕ FundamentalGroupoid Y`.
-/
@[expose]
def sumTopToSum :
    _root_.FundamentalGroupoid (X ⊕ Y) ⥤
      _root_.FundamentalGroupoid X ⊕ _root_.FundamentalGroupoid Y where
  obj | ⟨.inl x⟩ => .inl ⟨x⟩ | ⟨.inr y⟩ => .inr ⟨y⟩
  map {z₁ z₂} p := match z₁, z₂, p with
    | ⟨.inl x₁⟩, ⟨.inl x₂⟩, p =>
      (fullyFaithfulSumToSumTop X Y).preimage (X := .inl ⟨x₁⟩) (Y := .inl ⟨x₂⟩) p
    | ⟨.inr y₁⟩, ⟨.inr y₂⟩, p =>
      (fullyFaithfulSumToSumTop X Y).preimage (X := .inr ⟨y₁⟩) (Y := .inr ⟨y₂⟩) p
    | ⟨.inl _⟩, ⟨.inr _⟩, p => (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ⟩)).elim
    | ⟨.inr _⟩, ⟨.inl _⟩, p => (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ.symm⟩)).elim
  map_id | ⟨.inl x⟩ => (fullyFaithfulSumToSumTop X Y).preimage_id (X := .inl ⟨x⟩)
         | ⟨.inr y⟩ => (fullyFaithfulSumToSumTop X Y).preimage_id (X := .inr ⟨y⟩)
  map_comp {z₁ z₂ z₃} p q := by
    rcases z₁ with ⟨x₁ | y₁⟩ <;> rcases z₂ with ⟨x₂ | y₂⟩ <;> rcases z₃ with ⟨x₃ | y₃⟩
    · exact (fullyFaithfulSumToSumTop X Y).preimage_comp
        (X := .inl ⟨x₁⟩) (Y := .inl ⟨x₂⟩) (Z := .inl ⟨x₃⟩) p q
    · exact (Joined.not_inl_inr (Quotient.inductionOn q fun γ ↦ ⟨γ⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ.symm⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ.symm⟩)).elim
    · exact (Joined.not_inl_inr (Quotient.inductionOn q fun γ ↦ ⟨γ.symm⟩)).elim
    · exact (fullyFaithfulSumToSumTop X Y).preimage_comp
        (X := .inr ⟨y₁⟩) (Y := .inr ⟨y₂⟩) (Z := .inr ⟨y₃⟩) p q

/-- Object formula for `PaperLib.FundamentalGroupoid.sumTopToSum X Y` on left-summand points. -/
@[simp, grind =]
theorem sumTopToSum_obj_inl (x : X) : (sumTopToSum X Y).obj ⟨.inl x⟩ = .inl ⟨x⟩ := rfl

/-- Object formula for `PaperLib.FundamentalGroupoid.sumTopToSum X Y` on right-summand points. -/
@[simp, grind =]
theorem sumTopToSum_obj_inr (y : Y) : (sumTopToSum X Y).obj ⟨.inr y⟩ = .inr ⟨y⟩ := rfl

/-- `sumToSumTop X Y ⋙ sumTopToSum X Y` is strictly the identity functor. -/
@[simp, grind =]
theorem sumToSumTop_comp_sumTopToSum : sumToSumTop X Y ⋙ sumTopToSum X Y = 𝟭 _ := by
  refine _root_.CategoryTheory.Functor.hext (fun w ↦ by rcases w with ⟨_⟩ | ⟨_⟩ <;> rfl)
    fun _ _ f ↦ ?_
  induction f using _root_.CategoryTheory.Sum.homInduction with
  | inl _ _ q =>
    exact heq_of_eq
      ((fullyFaithfulSumToSumTop X Y).preimage_map ((_root_.CategoryTheory.Sum.inl_ _ _).map q))
  | inr _ _ q =>
    exact heq_of_eq
      ((fullyFaithfulSumToSumTop X Y).preimage_map ((_root_.CategoryTheory.Sum.inr_ _ _).map q))

/-- `sumTopToSum X Y ⋙ sumToSumTop X Y` is strictly the identity functor. -/
@[simp, grind =]
theorem sumTopToSum_comp_sumToSumTop : sumTopToSum X Y ⋙ sumToSumTop X Y = 𝟭 _ := by
  refine _root_.CategoryTheory.Functor.hext (fun z ↦ by rcases z with ⟨_ | _⟩ <;> rfl)
    fun z₁ z₂ p ↦ ?_
  rcases z₁ with ⟨x₁ | y₁⟩ <;> rcases z₂ with ⟨x₂ | y₂⟩
  · exact heq_of_eq <| (fullyFaithfulSumToSumTop X Y).map_preimage
      (X := .inl ⟨x₁⟩) (Y := .inl ⟨x₂⟩) p
  · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ⟩)).elim
  · exact (Joined.not_inl_inr (Quotient.inductionOn p fun γ ↦ ⟨γ.symm⟩)).elim
  · exact heq_of_eq ((fullyFaithfulSumToSumTop X Y).map_preimage (X := .inr ⟨y₁⟩) (Y := .inr ⟨y₂⟩)
      p)

/-- Strict `Grpd` isomorphism `Grpd.of (FundamentalGroupoid X ⊕ FundamentalGroupoid Y) ≅
Grpd.of (FundamentalGroupoid (X ⊕ Y))`. -/
@[expose]
def sumIso :
    _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X ⊕ _root_.FundamentalGroupoid Y) ≅
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y)) where
  hom := sumToSumTop X Y
  inv := sumTopToSum X Y
  hom_inv_id := sumToSumTop_comp_sumTopToSum X Y
  inv_hom_id := sumTopToSum_comp_sumToSumTop X Y

/-- Forward morphism of `PaperLib.FundamentalGroupoid.sumIso X Y` is `sumToSumTop X Y`. -/
@[simp, grind =]
theorem sumIso_hom : (sumIso X Y).hom = sumToSumTop X Y := rfl

/-- Inverse morphism of `PaperLib.FundamentalGroupoid.sumIso X Y` is `sumTopToSum X Y`. -/
@[simp, grind =]
theorem sumIso_inv : (sumIso X Y).inv = sumTopToSum X Y := rfl

/-- Equivalence `FundamentalGroupoid X ⊕ FundamentalGroupoid Y ≌ FundamentalGroupoid (X ⊕ Y)`. -/
@[expose]
def sumEquiv :
    _root_.FundamentalGroupoid X ⊕ _root_.FundamentalGroupoid Y ≌
      _root_.FundamentalGroupoid (X ⊕ Y) :=
  _root_.CategoryTheory.Equivalence.mk (sumToSumTop X Y) (sumTopToSum X Y)
    (eqToIso (sumToSumTop_comp_sumTopToSum X Y).symm)
    (eqToIso (sumTopToSum_comp_sumToSumTop X Y))

/-- Forward functor of `PaperLib.FundamentalGroupoid.sumEquiv X Y` is `sumToSumTop X Y`. -/
@[simp, grind =]
theorem sumEquiv_functor : (sumEquiv X Y).functor = sumToSumTop X Y := rfl

/-- Inverse functor of `PaperLib.FundamentalGroupoid.sumEquiv X Y` is `sumTopToSum X Y`. -/
@[simp, grind =]
theorem sumEquiv_inverse : (sumEquiv X Y).inverse = sumTopToSum X Y := rfl

end SumCoproduct

section SumColimit

variable (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

/-- Binary cofan in `Grpd.{u, u}` with point `FundamentalGroupoid (X ⊕ Y)`. -/
@[expose]
def sumTopBinaryCofan :
    Limits.BinaryCofan (_root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X))
      (_root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid Y)) :=
  Limits.BinaryCofan.mk (P := _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y)))
    (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inl, continuous_inl⟩ :
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X) ⟶
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y)))
    (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inr, continuous_inr⟩ :
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid Y) ⟶
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y)))

/-- The cocone point of `PaperLib.FundamentalGroupoid.sumTopBinaryCofan X Y`. -/
@[simp, grind =]
theorem sumTopBinaryCofan_pt :
    (sumTopBinaryCofan X Y).pt =
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y)) := rfl

/-- The left coprojection of `PaperLib.FundamentalGroupoid.sumTopBinaryCofan X Y`. -/
@[simp, grind =]
theorem sumTopBinaryCofan_inl :
    (sumTopBinaryCofan X Y).inl =
      (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inl, continuous_inl⟩ :
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X) ⟶
          _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y))) := rfl

/-- The right coprojection of `PaperLib.FundamentalGroupoid.sumTopBinaryCofan X Y`. -/
@[simp, grind =]
theorem sumTopBinaryCofan_inr :
    (sumTopBinaryCofan X Y).inr =
      (_root_.FundamentalGroupoid.map ⟨_root_.Sum.inr, continuous_inr⟩ :
        _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid Y) ⟶
          _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid (X ⊕ Y))) := rfl

/-- `FundamentalGroupoid (X ⊕ Y)` is the binary coproduct in `Grpd.{u, u}` of
`FundamentalGroupoid X` and `FundamentalGroupoid Y`. -/
@[expose]
def isColimitSumBinaryCofan : Limits.IsColimit (sumTopBinaryCofan X Y) :=
  Limits.IsColimit.ofIsoColimit
    (CategoryTheory.Grpd.binaryCofanIsColimit
      (_root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X))
      (_root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid Y)))
    (Limits.BinaryCofan.ext (sumIso X Y)
      ((sumIso X Y).eq_comp_inv.mpr (inl_comp_sumToSumTop X Y))
      ((sumIso X Y).eq_comp_inv.mpr (inr_comp_sumToSumTop X Y)))

end SumColimit

end FundamentalGroupoid

/-! ### Locally Path-Connected Coproduct Decomposition -/

namespace ZerothHomotopy

/-- Each fibre of `ZerothHomotopy.mk` over `ZerothHomotopy.mk x` is `pathComponent x`. -/
theorem mk_preimage_singleton {X : Type*} [TopologicalSpace X] (x : X) :
    _root_.ZerothHomotopy.mk ⁻¹' {_root_.ZerothHomotopy.mk x} = pathComponent x :=
  Set.ext fun _ ↦ ⟨fun h ↦ (Quotient.exact h).symm, fun h ↦ Quotient.sound h.symm⟩

/-- Every fibre of `ZerothHomotopy.mk` in a locally path-connected space is open. -/
theorem isOpen_mk_preimage_singleton {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (C : _root_.ZerothHomotopy X) :
    IsOpen (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X) :=
  _root_.ZerothHomotopy.rec (fun x ↦ mk_preimage_singleton x ▸ IsOpen.pathComponent x) C

/-- Canonical homeomorphism from the disjoint union of path-component fibres of a locally
path-connected space `X` onto `X`. -/
@[expose]
def sigmaPathComponentHomeomorph (X : Type u) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    (Σ C : _root_.ZerothHomotopy X, (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ≃ₜ X :=
  (Equiv.sigmaPreimageEquiv (_root_.ZerothHomotopy.mk (X := X))).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ ↦ continuous_subtypeVal)
    (isOpenMap_sigma.mpr fun C ↦ (isOpen_mk_preimage_singleton C).isOpenMap_subtypeVal)

/-- Explicit formula for `PaperLib.ZerothHomotopy.sigmaPathComponentHomeomorph`. -/
theorem sigmaPathComponentHomeomorph_def (X : Type u) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] :
    sigmaPathComponentHomeomorph X =
      (Equiv.sigmaPreimageEquiv (_root_.ZerothHomotopy.mk (X := X))).toHomeomorphOfContinuousOpen
        (continuous_sigma fun _ ↦ continuous_subtypeVal)
        (isOpenMap_sigma.mpr fun C ↦ (isOpen_mk_preimage_singleton C).isOpenMap_subtypeVal) := rfl

/-- Evaluation formula for `PaperLib.ZerothHomotopy.sigmaPathComponentHomeomorph X`. -/
@[simp, grind =]
theorem sigmaPathComponentHomeomorph_apply {X : Type u} [TopologicalSpace X]
    [LocallyPathConnectedSpace X]
    (z : Σ C : _root_.ZerothHomotopy X, (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) :
    sigmaPathComponentHomeomorph X z = z.2 := rfl

/-- Inverse evaluation formula for `PaperLib.ZerothHomotopy.sigmaPathComponentHomeomorph X`. -/
@[simp, grind =]
theorem sigmaPathComponentHomeomorph_symm_apply {X : Type u} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (x : X) :
    (sigmaPathComponentHomeomorph X).symm x =
      ⟨_root_.ZerothHomotopy.mk x, ⟨x, Set.mem_singleton _⟩⟩ := rfl

end ZerothHomotopy

namespace FundamentalGroupoid

open scoped PaperLib.CategoryTheory.Sigma

/-- Strict `Grpd` isomorphism decomposing the fundamental groupoid of a locally path-connected
space `X` as the indexed coproduct over `C : ZerothHomotopy X` of the fundamental groupoids of its
path-component fibres `ZerothHomotopy.mk ⁻¹' {C}`. -/
@[expose]
def zerothHomotopySigmaIso (X : Type u) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    _root_.CategoryTheory.Grpd.of
        (Σ C : _root_.ZerothHomotopy X,
          _root_.FundamentalGroupoid (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ≅
      _root_.CategoryTheory.Grpd.of (_root_.FundamentalGroupoid X) :=
  let e := ZerothHomotopy.sigmaPathComponentHomeomorph X
  sigmaIso (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ≪≫
    _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.mapIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of X) e)

/-- Forward morphism of `PaperLib.FundamentalGroupoid.zerothHomotopySigmaIso X`. -/
@[simp, grind =]
theorem zerothHomotopySigmaIso_hom (X : Type u) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    (zerothHomotopySigmaIso X).hom =
      sigmaToSigmaTop
          (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ⋙
        _root_.FundamentalGroupoid.map ⟨ZerothHomotopy.sigmaPathComponentHomeomorph X,
          (ZerothHomotopy.sigmaPathComponentHomeomorph X).continuous⟩ := rfl

/-- Inverse morphism of `PaperLib.FundamentalGroupoid.zerothHomotopySigmaIso X`. -/
@[simp, grind =]
theorem zerothHomotopySigmaIso_inv (X : Type u) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    (zerothHomotopySigmaIso X).inv =
      _root_.FundamentalGroupoid.map ⟨(ZerothHomotopy.sigmaPathComponentHomeomorph X).symm,
          (ZerothHomotopy.sigmaPathComponentHomeomorph X).symm.continuous⟩ ⋙
        sigmaTopToSigma
          (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) := rfl

/-- On each path-component summand `C : ZerothHomotopy X`, `zerothHomotopySigmaIso X` restricts to
the functor induced by the subspace inclusion `ContinuousMap.subtypeVal _`. -/
@[grind =]
theorem incl_comp_zerothHomotopySigmaIso_hom (X : Type u) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (C : _root_.ZerothHomotopy X) :
    _root_.CategoryTheory.Sigma.incl C ⋙ (zerothHomotopySigmaIso X).hom =
      _root_.FundamentalGroupoid.map
        (ContinuousMap.subtypeVal (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) := by
  change (_root_.CategoryTheory.Sigma.incl C ⋙ sigmaToSigmaTop _) ⋙
    _root_.FundamentalGroupoid.map ⟨ZerothHomotopy.sigmaPathComponentHomeomorph X,
      (ZerothHomotopy.sigmaPathComponentHomeomorph X).continuous⟩ = _
  rw [incl_comp_sigmaToSigmaTop, ← _root_.FundamentalGroupoid.map_comp]; rfl

/-- Equivalence of groupoids decomposing `FundamentalGroupoid X` over `C : ZerothHomotopy X` for
any locally path-connected space `X`. -/
@[expose]
def zerothHomotopySigmaEquiv (X : Type*) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    (Σ C : _root_.ZerothHomotopy X,
        _root_.FundamentalGroupoid (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ≌
      _root_.FundamentalGroupoid X :=
  let e := ZerothHomotopy.sigmaPathComponentHomeomorph X
  _root_.CategoryTheory.Equivalence.mk
    (sigmaToSigmaTop
        (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ⋙
      _root_.FundamentalGroupoid.map ⟨e, e.continuous⟩)
    (_root_.FundamentalGroupoid.map ⟨e.symm, e.symm.continuous⟩ ⋙
      sigmaTopToSigma
        (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)))
    (eqToIso (by
      have h := (zerothHomotopySigmaIso X).hom_inv_id
      rw [zerothHomotopySigmaIso_hom, zerothHomotopySigmaIso_inv] at h; exact h.symm))
    (eqToIso (by
      have h := (zerothHomotopySigmaIso X).inv_hom_id
      rw [zerothHomotopySigmaIso_inv, zerothHomotopySigmaIso_hom] at h; exact h))

/-- Forward functor of `PaperLib.FundamentalGroupoid.zerothHomotopySigmaEquiv X`. -/
@[simp, grind =]
theorem zerothHomotopySigmaEquiv_functor (X : Type*) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] :
    (zerothHomotopySigmaEquiv X).functor =
      sigmaToSigmaTop
          (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) ⋙
        _root_.FundamentalGroupoid.map ⟨ZerothHomotopy.sigmaPathComponentHomeomorph X,
          (ZerothHomotopy.sigmaPathComponentHomeomorph X).continuous⟩ := rfl

/-- Inverse functor of `PaperLib.FundamentalGroupoid.zerothHomotopySigmaEquiv X`. -/
@[simp, grind =]
theorem zerothHomotopySigmaEquiv_inverse (X : Type*) [TopologicalSpace X]
    [LocallyPathConnectedSpace X] :
    (zerothHomotopySigmaEquiv X).inverse =
      _root_.FundamentalGroupoid.map ⟨(ZerothHomotopy.sigmaPathComponentHomeomorph X).symm,
          (ZerothHomotopy.sigmaPathComponentHomeomorph X).symm.continuous⟩ ⋙
        sigmaTopToSigma
          (fun C : _root_.ZerothHomotopy X ↦ (_root_.ZerothHomotopy.mk ⁻¹' {C} : Set X)) := rfl

end FundamentalGroupoid

end PaperLib
