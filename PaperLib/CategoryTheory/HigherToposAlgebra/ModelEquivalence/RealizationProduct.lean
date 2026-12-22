module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationTopology
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Realization
public import TauCeti.Topology.Category.TopCat.MappingSpace

import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod

/-!
# Geometric Realization Preserves Products with Finite Simplicial Sets

This module proves that the canonical comparison morphism
`SSet.toTopProdComparison K F : |K ⊗ F| ⟶ |K| ⊗ |F|` in `TopCat.{u}` is an isomorphism for every
finite simplicial set `K` and every simplicial set `F` (`SSet.isIso_toTopProdComparison_of_finite`,
yielding `SSet.toTopProdIsoOfFinite`), delegating to `SSet.isHomeomorph_prodComparison_toTop` in
`TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Simplicial Topology

namespace SSet

/-- The canonical comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` in `TopCat`. -/
noncomputable def toTopProdComparison (X Y : SSet.{u}) : |X ⊗ Y| ⟶ |X| ⊗ |Y| :=
  CartesianMonoidalCategory.prodComparison toTop X Y

@[simp]
lemma toTopProdComparison_fst (X Y : SSet.{u}) :
    toTopProdComparison X Y ≫ fst |X| |Y| = toTop.map (fst X Y) :=
  CartesianMonoidalCategory.lift_fst _ _

@[simp]
lemma toTopProdComparison_snd (X Y : SSet.{u}) :
    toTopProdComparison X Y ≫ snd |X| |Y| = toTop.map (snd X Y) :=
  CartesianMonoidalCategory.lift_snd _ _

lemma toTopProdComparison_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    toTop.map (f ⊗ₘ g) ≫ toTopProdComparison X' Y' =
      toTopProdComparison X Y ≫ (toTop.map f ⊗ₘ toTop.map g) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [toTopProdComparison, CartesianMonoidalCategory.prodComparison, ← Functor.map_comp]

/-- The comparison map `|Δ[p] ⊗ Δ[q]| ⟶ |Δ[p]| ⊗ |Δ[q]|` is an isomorphism in `TopCat`. -/
theorem isIso_toTopProdComparison_stdSimplex (p q : ℕ) :
    IsIso (toTopProdComparison (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})) :=
  (TopCat.isIso_iff_isHomeomorph _).2 isHomeomorph_prodComparison_toTop_stdSimplex

/-- For every `p : ℕ` and every `F : SSet.{u}`, `|Δ[p] ⊗ F| ⟶ |Δ[p]| ⊗ |F|` is an isomorphism. -/
theorem isIso_toTopProdComparison_stdSimplex_left (p : ℕ) (F : SSet.{u}) :
    IsIso (toTopProdComparison (Δ[p] : SSet.{u}) F) := by
  have : CompactSpace |(Δ[p] : SSet.{u})| := compactSpace_toTop_obj_of_finite Δ[p]
  exact (TopCat.isIso_iff_isHomeomorph _).2
    (isHomeomorph_prodComparison_toTop _ _ (Or.inl inferInstance))

/-- For every finite simplicial set `K` and every `F : SSet.{u}`, `|K ⊗ F| ⟶ |K| ⊗ |F|` is an
isomorphism in `TopCat`. -/
theorem isIso_toTopProdComparison_of_finite (K : SSet.{u}) [K.Finite] (F : SSet.{u}) :
    IsIso (toTopProdComparison K F) := by
  have : CompactSpace |K| := compactSpace_toTop_obj_of_finite K
  exact (TopCat.isIso_iff_isHomeomorph _).2
    (isHomeomorph_prodComparison_toTop _ _ (Or.inl inferInstance))

/-- The natural isomorphism `|K ⊗ F| ≅ |K| ⊗ |F|` in `TopCat` for any finite `K : SSet.{u}`. -/
noncomputable def toTopProdIsoOfFinite (K : SSet.{u}) [K.Finite] (F : SSet.{u}) :
    |K ⊗ F| ≅ |K| ⊗ |F| :=
  @asIso _ _ _ _ (toTopProdComparison K F) (isIso_toTopProdComparison_of_finite K F)

end SSet
