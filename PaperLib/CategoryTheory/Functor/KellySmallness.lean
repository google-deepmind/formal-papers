/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Generator.Basic

import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# Kelly's Smallness Criteria for Natural Transformations

When `L : Type u₁` and `K : Type u₂` are locally small categories (`Category.{v₁} L` and
`Category.{v₂} K`) with `L` large (`u₁ > v₂`), the type `F ⟶ G` of natural transformations between
two functors `F G : L ⥤ K` lives in `Type (max u₁ v₂)` and need not be `v₂`-small in general.
Kelly's smallness theorem provides four dual sufficient conditions under which `F ⟶ G` is small:

1. `K` has a separator `C` and `F` admits a left adjoint `A ⊣ F`, injecting `F ⟶ G` into
   `C ⟶ G.obj (A.obj C)` (`Small.{v₂} (F ⟶ G)`).
2. `K` has a coseparator `C` and `G` admits a right adjoint `G ⊣ R`, injecting `F ⟶ G` into
   `F.obj (R.obj C) ⟶ C` (`Small.{v₂} (F ⟶ G)`).
3. `L` has a separator `C` and `F` admits a right adjoint `F ⊣ R`, injecting `F ⟶ G` into
   `C ⟶ R.obj (G.obj C)` (`Small.{v₁} (F ⟶ G)`).
4. `L` has a coseparator `C` and `G` admits a left adjoint `A ⊣ G`, injecting `F ⟶ G` into
   `A.obj (F.obj C) ⟶ C` (`Small.{v₁} (F ⟶ G)`).

We also record a positive witness on the large category `AddCommGrpCat.{0}` via the separator
`AddCommGrpCat.of ℤ` and the free-forgetful adjunction `AddCommGrpCat.adj`, and a sharpness
counterexample showing that placing the separator in the source category `L` while requiring the
target functor `G` to be a right adjoint does not force `Small.{0} (F ⟶ G)`.
All results are proved unconditionally under standard Lean axioms.

## Main results

- `CategoryTheory.small_natTrans_of_isSeparator_of_adjunction`,
  `CategoryTheory.small_natTrans_of_hasSeparator_isRightAdjoint`: Kelly's first smallness criterion
  (separator in the target category and left adjoint to the source functor).
- `CategoryTheory.small_natTrans_of_isCoseparator_of_adjunction`,
  `CategoryTheory.small_natTrans_of_hasCoseparator_isLeftAdjoint`: Kelly's second smallness
  criterion (coseparator in the target category and right adjoint to the target functor).
- `CategoryTheory.small_natTrans_of_isSeparator_of_leftAdjunction`,
  `CategoryTheory.small_natTrans_of_hasSeparator_isLeftAdjoint`: Kelly's third smallness criterion
  (separator in the source category and right adjoint to the source functor).
- `CategoryTheory.small_natTrans_of_isCoseparator_of_rightAdjunction`,
  `CategoryTheory.small_natTrans_of_hasCoseparator_isRightAdjoint`: Kelly's fourth smallness
  criterion (coseparator in the source category and left adjoint to the target functor).
- `CategoryTheory.isSeparator_addCommGrpCat_int`,
  `CategoryTheory.small_natTrans_forget_addCommGrpCat`: positive non-vacuity witness on
  `AddCommGrpCat.{0}`.
- `CategoryTheory.not_small_natTrans_of_isSeparator_isRightAdjoint_target`: sharpness
  counterexample for `IsSeparator` on the source category paired with `G.IsRightAdjoint`.

## References

* F. E. J. Linton, *Autonomous categories and duality of functors*, J. Algebra 2 (1965),
  315–349, doi:10.1016/0021-8693(65)90013-x, Theorem (1.5).
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Cambridge University Press (1982).
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Cambridge University Press (1994), ISBN 0-521-44178-1.
* Alex Martsinkovsky, *The defect, the Malgrange functor, and linear control systems*,
  arXiv:2403.13520 (2024) (source licensed under CC BY 4.0).

## Tags

category theory, natural transformation, smallness, separator, coseparator, adjunction
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

section KellySmallness

variable {L : Type u₁} [Category.{v₁} L] {K : Type u₂} [Category.{v₂} K]

/-- **Kelly's smallness criterion (i)**: if `C : K` is a separator in `K` and `A ⊣ F` is an
adjunction with `F G : L ⥤ K`, then `η ↦ adj.unit.app C ≫ η.app (A.obj C)` embeds `F ⟶ G` into
`C ⟶ G.obj (A.obj C)`, so `F ⟶ G` is `v₂`-small. -/
theorem small_natTrans_of_isSeparator_of_adjunction
    {F G : L ⥤ K} {C : K} (hC : IsSeparator C) {A : K ⥤ L} (adj : A ⊣ F) :
    Small.{v₂} (F ⟶ G) := by
  refine small_of_injective (f := fun η : F ⟶ G ↦ adj.unit.app C ≫ η.app (A.obj C)) ?_
  intro η₁ η₂ hη
  dsimp only at hη
  ext X
  refine hC.def _ _ fun h ↦ ?_
  obtain ⟨h', rfl⟩ := (adj.homEquiv C X).surjective h
  simp only [Adjunction.homEquiv_unit, Category.assoc]
  rw [η₁.naturality, η₂.naturality, ← Category.assoc, ← Category.assoc, hη]

/-- Typeclass form of `small_natTrans_of_isSeparator_of_adjunction`: if `K` has a separator and
`F : L ⥤ K` is a right adjoint, then `F ⟶ G` is `v₂`-small for every `G : L ⥤ K`. -/
theorem small_natTrans_of_hasSeparator_isRightAdjoint
    [HasSeparator K] (F G : L ⥤ K) [F.IsRightAdjoint] :
    Small.{v₂} (F ⟶ G) :=
  small_natTrans_of_isSeparator_of_adjunction (isSeparator_separator K)
    (Adjunction.ofIsRightAdjoint F)

/-- **Kelly's smallness criterion (ii)**: if `C : K` is a coseparator in `K` and `G ⊣ R` is an
adjunction with `F G : L ⥤ K`, then `η ↦ η.app (R.obj C) ≫ adj.counit.app C` embeds `F ⟶ G` into
`F.obj (R.obj C) ⟶ C`, so `F ⟶ G` is `v₂`-small. -/
theorem small_natTrans_of_isCoseparator_of_adjunction
    {F G : L ⥤ K} {C : K} (hC : IsCoseparator C) {R : K ⥤ L} (adj : G ⊣ R) :
    Small.{v₂} (F ⟶ G) := by
  refine small_of_injective (f := fun η : F ⟶ G ↦ η.app (R.obj C) ≫ adj.counit.app C) ?_
  intro η₁ η₂ hη
  dsimp only at hη
  ext X
  refine hC.def _ _ fun h ↦ ?_
  obtain ⟨h', rfl⟩ := (adj.homEquiv X C).symm.surjective h
  simp only [Adjunction.homEquiv_counit, ← Category.assoc]
  rw [← η₁.naturality, ← η₂.naturality, Category.assoc, Category.assoc, hη]

/-- Typeclass form of `small_natTrans_of_isCoseparator_of_adjunction`: if `K` has a coseparator and
`G : L ⥤ K` is a left adjoint, then `F ⟶ G` is `v₂`-small for every `F : L ⥤ K`. -/
theorem small_natTrans_of_hasCoseparator_isLeftAdjoint
    [HasCoseparator K] (F G : L ⥤ K) [G.IsLeftAdjoint] :
    Small.{v₂} (F ⟶ G) :=
  small_natTrans_of_isCoseparator_of_adjunction (isCoseparator_coseparator K)
    (Adjunction.ofIsLeftAdjoint G)

/-- **Kelly's smallness criterion (iii)**: if `C : L` is a separator in `L` and `F ⊣ R` is an
adjunction with `F G : L ⥤ K`, then `η ↦ adj.homEquiv C (G.obj C) (η.app C)` embeds `F ⟶ G` into
`C ⟶ R.obj (G.obj C)`, so `F ⟶ G` is `v₁`-small. -/
theorem small_natTrans_of_isSeparator_of_leftAdjunction
    {F G : L ⥤ K} {C : L} (hC : IsSeparator C) {R : K ⥤ L} (adj : F ⊣ R) :
    Small.{v₁} (F ⟶ G) := by
  refine small_of_injective (f := fun η : F ⟶ G ↦ adj.homEquiv C (G.obj C) (η.app C)) ?_
  intro η₁ η₂ hη
  dsimp only at hη
  ext X
  refine (adj.homEquiv X (G.obj X)).injective (hC.def _ _ fun h ↦ ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left,
    η₁.naturality, η₂.naturality, adj.homEquiv_naturality_right,
    adj.homEquiv_naturality_right, hη]

/-- Typeclass form of `small_natTrans_of_isSeparator_of_leftAdjunction`: if `L` has a separator and
`F : L ⥤ K` is a left adjoint, then `F ⟶ G` is `v₁`-small for every `G : L ⥤ K`. -/
theorem small_natTrans_of_hasSeparator_isLeftAdjoint
    [HasSeparator L] (F G : L ⥤ K) [F.IsLeftAdjoint] :
    Small.{v₁} (F ⟶ G) :=
  small_natTrans_of_isSeparator_of_leftAdjunction (isSeparator_separator L)
    (Adjunction.ofIsLeftAdjoint F)

/-- **Kelly's smallness criterion (iv)**: if `C : L` is a coseparator in `L` and `A ⊣ G` is an
adjunction with `F G : L ⥤ K`, then `η ↦ (adj.homEquiv (F.obj C) C).symm (η.app C)` embeds
`F ⟶ G` into `A.obj (F.obj C) ⟶ C`, so `F ⟶ G` is `v₁`-small. -/
theorem small_natTrans_of_isCoseparator_of_rightAdjunction
    {F G : L ⥤ K} {C : L} (hC : IsCoseparator C) {A : K ⥤ L} (adj : A ⊣ G) :
    Small.{v₁} (F ⟶ G) := by
  refine small_of_injective
    (f := fun η : F ⟶ G ↦ (adj.homEquiv (F.obj C) C).symm (η.app C)) ?_
  intro η₁ η₂ hη
  dsimp only at hη
  ext X
  refine (adj.homEquiv (F.obj X) X).symm.injective (hC.def _ _ fun h ↦ ?_)
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
    ← η₁.naturality, ← η₂.naturality, adj.homEquiv_naturality_left_symm,
    adj.homEquiv_naturality_left_symm, hη]

/-- Typeclass form of `small_natTrans_of_isCoseparator_of_rightAdjunction`: if `L` has a
coseparator and `G : L ⥤ K` is a right adjoint, then `F ⟶ G` is `v₁`-small for every
`F : L ⥤ K`. -/
theorem small_natTrans_of_hasCoseparator_isRightAdjoint
    [HasCoseparator L] (F G : L ⥤ K) [G.IsRightAdjoint] :
    Small.{v₁} (F ⟶ G) :=
  small_natTrans_of_isCoseparator_of_rightAdjunction (isCoseparator_coseparator L)
    (Adjunction.ofIsRightAdjoint G)

end KellySmallness

section Witnesses

/-- The infinite cyclic group `ℤ` is a separator in `AddCommGrpCat.{0}`. -/
theorem isSeparator_addCommGrpCat_int : IsSeparator (AddCommGrpCat.of ℤ) := by
  refine (isSeparator_def _).2 fun X Y f g hfg ↦ ?_
  ext x
  let h : AddCommGrpCat.of ℤ ⟶ X :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ ↦ n • x) fun m n ↦ add_smul m n x)
  simpa [h] using ConcreteCategory.congr_hom (hfg h) (1 : ℤ)

/-- For every functor `G : AddCommGrpCat.{0} ⥤ Type 0`, the type of natural transformations
`forget AddCommGrpCat.{0} ⟶ G` is `Type 0`-small, even though `AddCommGrpCat.{0}` is large. -/
theorem small_natTrans_forget_addCommGrpCat (G : AddCommGrpCat.{0} ⥤ Type 0) :
    Small.{0} (forget AddCommGrpCat.{0} ⟶ G) := by
  have hSep : IsSeparator (PUnit.{1} : Type 0) := by
    refine (isSeparator_def _).2 fun X Y f g hfg ↦ ?_
    ext x
    exact ConcreteCategory.congr_hom (hfg (↾fun _ ↦ x)) PUnit.unit
  exact small_natTrans_of_isSeparator_of_adjunction hSep AddCommGrpCat.adj

end Witnesses

section Sharpness

private inductive SharpnessCat : Type 2
  | init : SharpnessCat
  | pt : SharpnessCat
  | leaf : Type 1 → SharpnessCat

private abbrev sharpnessHom : SharpnessCat → SharpnessCat → Type 0
  | .init, _ => PUnit
  | .pt, .pt => PUnit
  | .pt, .leaf _ => Bool
  | .leaf i, .leaf j => PLift (i = j)
  | _, _ => Empty

private local instance instCategorySharpnessCat : Category.{0} SharpnessCat where
  Hom := sharpnessHom
  id
    | .init => PUnit.unit
    | .pt => PUnit.unit
    | .leaf _ => PLift.up rfl
  comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | .init, _, _, _, _ => PUnit.unit
    | .pt, .pt, .pt, _, _ => PUnit.unit
    | .pt, .pt, .leaf _, _, b => b
    | .pt, .leaf _, .leaf _, b, _ => b
    | .leaf _, .leaf _, .leaf _, h₁, h₂ => PLift.up (h₁.down.trans h₂.down)
  id_comp {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_id {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl

private theorem isSeparator_sharpnessCat_pt : IsSeparator SharpnessCat.pt := by
  refine (isSeparator_def _).2 fun X Y f g hfg ↦ ?_
  cases X with
  | init => cases f; cases g; rfl
  | pt => simpa using hfg (𝟙 SharpnessCat.pt)
  | leaf i =>
    cases Y with
    | init => cases f
    | pt => cases f
    | leaf j =>
      rcases f with ⟨rfl⟩
      rcases g with ⟨_⟩
      rfl

private noncomputable def sharpnessF : SharpnessCat ⥤ SharpnessCat where
  obj
    | .init => .init
    | .pt => .init
    | .leaf _ => .pt
  map {X Y} f :=
    match X, Y, f with
    | .init, _, _ => PUnit.unit
    | .pt, .pt, _ => PUnit.unit
    | .pt, .leaf _, _ => PUnit.unit
    | .leaf _, .leaf _, _ => PUnit.unit
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> rfl

private noncomputable def sharpnessNatTrans (α : Type 1 → Bool) :
    sharpnessF ⟶ 𝟭 SharpnessCat where
  app
    | .init => PUnit.unit
    | .pt => PUnit.unit
    | .leaf i => α i
  naturality {X Y} f := by
    cases X with
    | init => rfl
    | pt => cases Y <;> cases f <;> rfl
    | leaf i =>
      cases Y with
      | init => exact Empty.elim f
      | pt => exact Empty.elim f
      | leaf j =>
        rcases f with ⟨rfl⟩
        rfl

/-- **Sharpness counterexample**: having a separator `C` in the source category `L` together with a
right adjoint `G : L ⥤ K` does not imply that `F ⟶ G` is `Type 0`-small for arbitrary
`F : L ⥤ K`. -/
theorem not_small_natTrans_of_isSeparator_isRightAdjoint_target :
    ∃ (L : Type 2) (_ : Category.{0} L) (K : Type 2) (_ : Category.{0} K)
      (C : L) (F G : L ⥤ K),
      IsSeparator C ∧ G.IsRightAdjoint ∧ ¬ Small.{0} (F ⟶ G) := by
  classical
  refine ⟨SharpnessCat, instCategorySharpnessCat, SharpnessCat, instCategorySharpnessCat,
    SharpnessCat.pt, sharpnessF, 𝟭 SharpnessCat, isSeparator_sharpnessCat_pt,
    ⟨𝟭 SharpnessCat, ⟨Adjunction.id⟩⟩, fun hSmall ↦ ?_⟩
  have hBoolSmall : Small.{0} (Type 1 → Bool) :=
    small_of_injective (f := sharpnessNatTrans) fun α β h ↦ by
      funext i
      exact congrFun (congrArg NatTrans.app h) (SharpnessCat.leaf i)
  have hType1Small : Small.{0} (Type 1) :=
    small_of_injective (f := fun (i : Type 1) (j : Type 1) ↦ decide (i = j)) fun i j h ↦ by
      have hij : decide (i = i) = decide (j = i) := congrFun h i
      simp only [decide_true] at hij
      exact (of_decide_eq_true hij.symm).symm
  exact not_small_type.{0, 1} hType1Small

end Sharpness

end CategoryTheory

end
