module

public import PaperLib.CategoryTheory.Extriangulated.Basic
public import PaperLib.CategoryTheory.Extriangulated.ExactStructureBridge
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# Exact Categories as Extriangulated Categories

Bridge from Quillen exact categories (`TauCeti.ExactStructure C`) and abelian categories
(`ExtriangulatedStructure.abelian C`) to `CategoryTheory.Extriangulated.ExtriangulatedStructure`,
delegating to `CategoryTheory.ExtriangulatedStructure.ofExactStructure` and `ofAbelian` from
`PaperLib.CategoryTheory.Extriangulated.ExactStructureBridge`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `TauCeti.ExactStructure.toExtriangulatedStructure`: constructs an
  `ExtriangulatedStructure.{max u v} C` from any `TauCeti.ExactStructure C` via `ofExactStructure`.
- `TauCeti.ExactStructure.toExtriangulatedStructure_EObj`,
  `toExtriangulatedStructure_pushout`, `toExtriangulatedStructure_pullback`,
  `toExtriangulatedStructure_isETriangle_iff`,
  `toExtriangulatedStructure_exists_isETriangle_iff`,
  `toExtriangulatedStructure_exists_isETriangle_shortComplex_iff`: `@[simp]` and equivalence
  characterizations of `E.toExtriangulatedStructure`.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.abelian`: the canonical extriangulated
  structure on an abelian category `C`, via `ofAbelian C`, with `@[simp]` characterizations of
  `IsETriangle` in terms of `ShortComplex.ShortExact`.
- `CategoryTheory.Extriangulated.nontrivial_EObj_abelian_intMod`,
  `exists_isETriangle_ne_zero_abelian_intMod`, `exists_isETriangle_zero_abelian_intMod`:
  `[Nontrivial]` witnesses on `ModuleCat.{0} ℤ` exhibiting both a non-split `E`-triangle
  (`0 → ℤ → ℤ → ℤ/2ℤ → 0`, `δ ≠ 0`) and a split `E`-triangle (`δ = 0`).

## References

* Yu Liu, Panyue Zhou, *Hearts of twin cotorsion pairs revisited: integral and abelian hearts*,
  arXiv:2306.16603 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Extriangulated

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Every Quillen exact structure `E` on an additive category `C` induces a Nakaoka–Palu
extriangulated structure `E.toExtriangulatedStructure` whose extension groups are `E.Ext1 Z X`
with Baer sum, functorial cobase/base change, and `E`-triangles given by `E`-conflations. -/
@[expose] noncomputable def toExtriangulatedStructure (E : ExactStructure C) :
    Extriangulated.ExtriangulatedStructure.{max u v} C :=
  CategoryTheory.ExtriangulatedStructure.ofExactStructure E

lemma toExtriangulatedStructure_EObj (E : ExactStructure C) (Z X : C) :
    (E.toExtriangulatedStructure).EObj Z X = E.Ext1 Z X := rfl

@[simp]
lemma toExtriangulatedStructure_pushout (E : ExactStructure C) {Z X X' : C} (a : X ⟶ X')
    (ξ : E.Ext1 Z X) :
    (E.toExtriangulatedStructure).pushout a ξ = ξ.pushout a := rfl

@[simp]
lemma toExtriangulatedStructure_pullback (E : ExactStructure C) {Z' Z X : C} (c : Z' ⟶ Z)
    (ξ : E.Ext1 Z X) :
    (E.toExtriangulatedStructure).pullback c ξ = ξ.pullback c := rfl

lemma toExtriangulatedStructure_isETriangle_iff (E : ExactStructure C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : E.Ext1 D A) :
    (E.toExtriangulatedStructure).IsETriangle x y δ ↔
      ∃ (h : x ≫ y = 0) (hc : E.Conflation (ShortComplex.mk x y h)),
        Ext1.mk ⟨B, x, y, h, hc⟩ = δ :=
  CategoryTheory.ExtriangulatedStructure.ofExactStructure_realizes_iff E δ x y

@[simp]
theorem toExtriangulatedStructure_isETriangle_mk (E : ExactStructure C) {A D : C}
    (e : E.Extension D A) :
    (E.toExtriangulatedStructure).IsETriangle e.f e.g (Ext1.mk e) :=
  CategoryTheory.ExtriangulatedStructure.ofExactStructure_realizes_mk E e

@[simp]
theorem toExtriangulatedStructure_exists_isETriangle_iff (E : ExactStructure C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) :
    (∃ δ, (E.toExtriangulatedStructure).IsETriangle x y δ) ↔
      ∃ h : x ≫ y = 0, E.Conflation (ShortComplex.mk x y h) :=
  CategoryTheory.ExtriangulatedStructure.ofExactStructure_isConflation_iff E x y

/-- A short complex `S` underlies an `E`-triangle of `E.toExtriangulatedStructure` iff `S` is a
conflation of `E`. -/
theorem toExtriangulatedStructure_exists_isETriangle_shortComplex_iff (E : ExactStructure C)
    (S : ShortComplex C) :
    (∃ δ, (E.toExtriangulatedStructure).IsETriangle S.f S.g δ) ↔ E.Conflation S :=
  CategoryTheory.ExtriangulatedStructure.ofExactStructure_isConflation_shortComplex_iff E S

end TauCeti.ExactStructure

namespace CategoryTheory.Extriangulated

/-- The canonical extriangulated structure on an abelian category `C`, induced by
`TauCeti.ExactStructure.abelian C`. -/
@[expose] noncomputable def ExtriangulatedStructure.abelian (C : Type u) [Category.{v} C]
    [Abelian C] : ExtriangulatedStructure.{max u v} C :=
  CategoryTheory.ExtriangulatedStructure.ofAbelian C

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma ExtriangulatedStructure.abelian_def :
    ExtriangulatedStructure.abelian C =
      (TauCeti.ExactStructure.abelian C).toExtriangulatedStructure := rfl

lemma ExtriangulatedStructure.abelian_EObj (Z X : C) :
    (ExtriangulatedStructure.abelian C).EObj Z X =
      (TauCeti.ExactStructure.abelian C).Ext1 Z X := rfl

@[simp]
lemma ExtriangulatedStructure.abelian_pushout {Z X X' : C} (a : X ⟶ X')
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z X) :
    (ExtriangulatedStructure.abelian C).pushout a ξ = ξ.pushout a := rfl

@[simp]
lemma ExtriangulatedStructure.abelian_pullback {Z' Z X : C} (c : Z' ⟶ Z)
    (ξ : (TauCeti.ExactStructure.abelian C).Ext1 Z X) :
    (ExtriangulatedStructure.abelian C).pullback c ξ = ξ.pullback c := rfl

lemma ExtriangulatedStructure.abelian_isETriangle_iff {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : (TauCeti.ExactStructure.abelian C).Ext1 D A) :
    (ExtriangulatedStructure.abelian C).IsETriangle x y δ ↔
      ∃ (h : x ≫ y = 0) (hs : (ShortComplex.mk x y h).ShortExact),
        TauCeti.ExactStructure.Ext1.mk ⟨B, x, y, h,
          (TauCeti.ExactStructure.abelian_conflation _).mpr hs⟩ = δ :=
  CategoryTheory.ExtriangulatedStructure.ofAbelian_realizes_iff δ x y

@[simp]
theorem ExtriangulatedStructure.abelian_exists_isETriangle_iff {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) :
    (∃ δ, (ExtriangulatedStructure.abelian C).IsETriangle x y δ) ↔
      ∃ h : x ≫ y = 0, (ShortComplex.mk x y h).ShortExact :=
  CategoryTheory.ExtriangulatedStructure.ofAbelian_isConflation_iff x y

/-- A short complex `S` underlies an `E`-triangle of `ExtriangulatedStructure.abelian C` iff
`S.ShortExact`. -/
theorem ExtriangulatedStructure.abelian_exists_isETriangle_shortComplex_iff
    (S : ShortComplex C) :
    (∃ δ, (ExtriangulatedStructure.abelian C).IsETriangle S.f S.g δ) ↔ S.ShortExact :=
  CategoryTheory.ExtriangulatedStructure.ofAbelian_isConflation_shortComplex_iff S

end Abelian

section Witnesses

/-- In `ModuleCat.{0} ℤ`, `EObj (ℤ/2ℤ) ℤ` for the canonical abelian extriangulated structure
is nontrivial. -/
theorem nontrivial_EObj_abelian_intMod :
    Nontrivial ((ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj
      (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ)) :=
  CategoryTheory.ExtriangulatedStructure.nontrivial_ext_ofAbelian_intMod

/-- Positive non-split witness on `ModuleCat.{0} ℤ`: the multiplication-by-`2` sequence
`0 → ℤ → ℤ → ℤ/2ℤ → 0` is a non-split `E`-triangle (`δ ≠ 0`) with nontrivial objects. -/
theorem exists_isETriangle_ne_zero_abelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D)
      (δ : (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).EObj D A),
      (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsETriangle x y δ ∧
        δ ≠ 0 ∧ Nontrivial A ∧ Nontrivial B ∧ Nontrivial D :=
  CategoryTheory.ExtriangulatedStructure.exists_realizes_ne_zero_ofAbelian_intMod

/-- Positive split witness on `ModuleCat.{0} ℤ`: `ℤ → ℤ ⊞ ℤ → ℤ` is a split `E`-triangle
(`δ = 0`) with nontrivial objects. -/
theorem exists_isETriangle_zero_abelian_intMod :
    ∃ (A B D : ModuleCat.{0} ℤ) (x : A ⟶ B) (y : B ⟶ D),
      (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsETriangle x y 0 ∧
        Nontrivial A ∧ Nontrivial B ∧ Nontrivial D :=
  CategoryTheory.ExtriangulatedStructure.exists_realizes_zero_ofAbelian_intMod

end Witnesses

end CategoryTheory.Extriangulated
