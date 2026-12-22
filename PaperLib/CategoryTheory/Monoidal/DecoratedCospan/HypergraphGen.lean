module

public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.Cospan
public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.SingleObj
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetric Monoidal Generation of Finite-Set Cospans

This module establishes the Frobenius-generator presentation of `PaperLib.FintypeCat.Cospan.{u}`:

1. Inductive monoidal closures `PaperLib.CategoryTheory.StrictTensorCompGen`,
   `PaperLib.CategoryTheory.MonoidalGen`, and `PaperLib.CategoryTheory.SymmMonoidalGen`,
   monotonicity, whiskering closure, and functorial vanishing into `SingleObj M` for reduced
   commutative monoids (`[Subsingleton Mˣ]`).
2. Frobenius generators `cospanMu`, `cospanEta`, `cospanDelta`, `cospanEpsilon`, tensor forms
   `cospanMuTensor`, `cospanDeltaTensor`, and boundary cospans `boundaryEta S`, `boundaryEpsilon S`
   with bubble, disjoint-union, and iterated-bubble identities.
3. Fong–Spivak symmetric monoidal generation of `PaperLib.FintypeCat.Cospan.{u}` by
   `CospanTensorGen` on `finTensor.{u} n`, arbitrary-object conjugation, and universal vanishing on
   `Cospan.{u}`.

## Main declarations

* `PaperLib.CategoryTheory.StrictTensorCompGen`, `PaperLib.CategoryTheory.MonoidalGen`,
  `PaperLib.CategoryTheory.SymmMonoidalGen`,
  `PaperLib.CategoryTheory.SymmMonoidalGen.map_eq_one_of_monoidal`:
  monoidal generation closures and reduced-monoid functorial vanishing.
* `PaperLib.FintypeCat.cospanMu`, `PaperLib.FintypeCat.cospanEta`,
  `PaperLib.FintypeCat.cospanDelta`, `PaperLib.FintypeCat.cospanEpsilon`,
  `PaperLib.FintypeCat.cospanMuTensor`, `PaperLib.FintypeCat.cospanDeltaTensor`,
  `PaperLib.FintypeCat.boundaryEta`, `PaperLib.FintypeCat.boundaryEpsilon`:
  Frobenius generators and boundary laws.
* `PaperLib.FintypeCat.finTensor`, `PaperLib.FintypeCat.finTensorEquiv`,
  `PaperLib.FintypeCat.CospanTensorGen`, `PaperLib.FintypeCat.symmMonoidalGen_isoOfEquiv_finTensor`,
  `PaperLib.FintypeCat.symmMonoidalGen_finTensor`,
  `PaperLib.FintypeCat.exists_conj_symmMonoidalGen`,
  `PaperLib.FintypeCat.map_eq_one_of_cospanGenerators`:
  symmetric monoidal generation and vanishing on `PaperLib.FintypeCat.Cospan.{u}`.

## References

* Benjamin Merlin Bumpus, Sophie Libkind, Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka,
  *Additive Invariants of Open Petri Nets*, arXiv:2303.01643 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v₁ u₁ u₂

open CategoryTheory MonoidalCategory

namespace PaperLib.CategoryTheory

section GenerationPredicates

/-- Strict tensor-and-composition closure of a morphism predicate `G` in a monoidal category `C`,
closed under `G`, identity morphisms, composition, and `tensorHom`. -/
inductive StrictTensorCompGen {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (G : MorphismProperty C) : MorphismProperty C where
  | of {X Y : C} {f : X ⟶ Y} (hf : G f) : StrictTensorCompGen G f
  | id (X : C) : StrictTensorCompGen G (𝟙 X)
  | comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : StrictTensorCompGen G f) (hg : StrictTensorCompGen G g) :
      StrictTensorCompGen G (f ≫ g)
  | tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : StrictTensorCompGen G f) (hg : StrictTensorCompGen G g) :
      StrictTensorCompGen G (f ⊗ₘ g)

/-- Non-braided monoidal closure of a morphism predicate `G` in a monoidal category `C`, closed
under `G`, identities, composition, `tensorHom`, associators, and left/right unitors. -/
inductive MonoidalGen {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (G : MorphismProperty C) : MorphismProperty C where
  | of {X Y : C} {f : X ⟶ Y} (hf : G f) : MonoidalGen G f
  | id (X : C) : MonoidalGen G (𝟙 X)
  | comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : MonoidalGen G f) (hg : MonoidalGen G g) : MonoidalGen G (f ≫ g)
  | tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : MonoidalGen G f) (hg : MonoidalGen G g) : MonoidalGen G (f ⊗ₘ g)
  | associator_hom (X Y Z : C) : MonoidalGen G (α_ X Y Z).hom
  | associator_inv (X Y Z : C) : MonoidalGen G (α_ X Y Z).inv
  | leftUnitor_hom (X : C) : MonoidalGen G (λ_ X).hom
  | leftUnitor_inv (X : C) : MonoidalGen G (λ_ X).inv
  | rightUnitor_hom (X : C) : MonoidalGen G (ρ_ X).hom
  | rightUnitor_inv (X : C) : MonoidalGen G (ρ_ X).inv

/-- Symmetric (braided) monoidal closure of a morphism predicate `G` in a braided monoidal
category `C`, closed under `G`, identities, composition, `tensorHom`, associators, left/right
unitors, and braiding isomorphisms. -/
inductive SymmMonoidalGen {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    (G : MorphismProperty C) : MorphismProperty C where
  | of {X Y : C} {f : X ⟶ Y} (hf : G f) : SymmMonoidalGen G f
  | id (X : C) : SymmMonoidalGen G (𝟙 X)
  | comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : SymmMonoidalGen G f) (hg : SymmMonoidalGen G g) : SymmMonoidalGen G (f ≫ g)
  | tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
      (hf : SymmMonoidalGen G f) (hg : SymmMonoidalGen G g) : SymmMonoidalGen G (f ⊗ₘ g)
  | associator_hom (X Y Z : C) : SymmMonoidalGen G (α_ X Y Z).hom
  | associator_inv (X Y Z : C) : SymmMonoidalGen G (α_ X Y Z).inv
  | leftUnitor_hom (X : C) : SymmMonoidalGen G (λ_ X).hom
  | leftUnitor_inv (X : C) : SymmMonoidalGen G (λ_ X).inv
  | rightUnitor_hom (X : C) : SymmMonoidalGen G (ρ_ X).hom
  | rightUnitor_inv (X : C) : SymmMonoidalGen G (ρ_ X).inv
  | braiding_hom (X Y : C) : SymmMonoidalGen G (β_ X Y).hom
  | braiding_inv (X Y : C) : SymmMonoidalGen G (β_ X Y).inv

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Monotonicity of `StrictTensorCompGen` in the generator predicate `G`. -/
theorem StrictTensorCompGen.mono {G₁ G₂ : MorphismProperty C}
    (hG : ∀ {X Y : C} {f : X ⟶ Y}, G₁ f → G₂ f)
    {X Y : C} {f : X ⟶ Y} (hf : StrictTensorCompGen G₁ f) : StrictTensorCompGen G₂ f := by
  induction hf; exacts [.of (hG ‹_›), .id _, .comp ‹_› ‹_›, .tensorHom ‹_› ‹_›]

/-- Monotonicity of `MonoidalGen` in the generator predicate `G`. -/
theorem MonoidalGen.mono {G₁ G₂ : MorphismProperty C}
    (hG : ∀ {X Y : C} {f : X ⟶ Y}, G₁ f → G₂ f)
    {X Y : C} {f : X ⟶ Y} (hf : MonoidalGen G₁ f) : MonoidalGen G₂ f := by
  induction hf; exacts [.of (hG ‹_›), .id _, .comp ‹_› ‹_›, .tensorHom ‹_› ‹_›,
    .associator_hom _ _ _, .associator_inv _ _ _, .leftUnitor_hom _, .leftUnitor_inv _,
    .rightUnitor_hom _, .rightUnitor_inv _]

/-- Monotonicity of `SymmMonoidalGen` in the generator predicate `G`. -/
theorem SymmMonoidalGen.mono [BraidedCategory C] {G₁ G₂ : MorphismProperty C}
    (hG : ∀ {X Y : C} {f : X ⟶ Y}, G₁ f → G₂ f)
    {X Y : C} {f : X ⟶ Y} (hf : SymmMonoidalGen G₁ f) : SymmMonoidalGen G₂ f := by
  induction hf; exacts [.of (hG ‹_›), .id _, .comp ‹_› ‹_›, .tensorHom ‹_› ‹_›,
    .associator_hom _ _ _, .associator_inv _ _ _, .leftUnitor_hom _, .leftUnitor_inv _,
    .rightUnitor_hom _, .rightUnitor_inv _, .braiding_hom _ _, .braiding_inv _ _]

/-- Strict tensor-and-composition generation implies non-braided monoidal generation. -/
theorem StrictTensorCompGen.to_monoidalGen {G : MorphismProperty C}
    {X Y : C} {f : X ⟶ Y} (hf : StrictTensorCompGen G f) : MonoidalGen G f := by
  induction hf; exacts [.of ‹_›, .id _, .comp ‹_› ‹_›, .tensorHom ‹_› ‹_›]

/-- Non-braided monoidal generation implies symmetric monoidal generation. -/
theorem MonoidalGen.to_symmMonoidalGen [BraidedCategory C]
    {G : MorphismProperty C} {X Y : C} {f : X ⟶ Y} (hf : MonoidalGen G f) :
    SymmMonoidalGen G f := by
  induction hf; exacts [.of ‹_›, .id _, .comp ‹_› ‹_›, .tensorHom ‹_› ‹_›,
    .associator_hom _ _ _, .associator_inv _ _ _, .leftUnitor_hom _, .leftUnitor_inv _,
    .rightUnitor_hom _, .rightUnitor_inv _]

/-- Strict generation is closed under left whiskering. -/
theorem StrictTensorCompGen.whiskerLeft {G : MorphismProperty C}
    (X : C) {Y Z : C} {g : Y ⟶ Z} (hg : StrictTensorCompGen G g) :
    StrictTensorCompGen G (X ◁ g) := by rw [← id_tensorHom]; exact .tensorHom (.id X) hg

/-- Strict generation is closed under right whiskering. -/
theorem StrictTensorCompGen.whiskerRight {G : MorphismProperty C}
    {X Y : C} {f : X ⟶ Y} (hf : StrictTensorCompGen G f) (Z : C) :
    StrictTensorCompGen G (f ▷ Z) := by rw [← tensorHom_id]; exact .tensorHom hf (.id Z)

/-- Non-braided monoidal generation is closed under left whiskering. -/
theorem MonoidalGen.whiskerLeft {G : MorphismProperty C}
    (X : C) {Y Z : C} {g : Y ⟶ Z} (hg : MonoidalGen G g) :
    MonoidalGen G (X ◁ g) := by rw [← id_tensorHom]; exact .tensorHom (.id X) hg

/-- Non-braided monoidal generation is closed under right whiskering. -/
theorem MonoidalGen.whiskerRight {G : MorphismProperty C}
    {X Y : C} {f : X ⟶ Y} (hf : MonoidalGen G f) (Z : C) :
    MonoidalGen G (f ▷ Z) := by rw [← tensorHom_id]; exact .tensorHom hf (.id Z)

/-- Symmetric monoidal generation is closed under left whiskering. -/
theorem SymmMonoidalGen.whiskerLeft [BraidedCategory C] {G : MorphismProperty C}
    (X : C) {Y Z : C} {g : Y ⟶ Z} (hg : SymmMonoidalGen G g) :
    SymmMonoidalGen G (X ◁ g) := by rw [← id_tensorHom]; exact .tensorHom (.id X) hg

/-- Symmetric monoidal generation is closed under right whiskering. -/
theorem SymmMonoidalGen.whiskerRight [BraidedCategory C] {G : MorphismProperty C}
    {X Y : C} {f : X ⟶ Y} (hf : SymmMonoidalGen G f) (Z : C) :
    SymmMonoidalGen G (f ▷ Z) := by rw [← tensorHom_id]; exact .tensorHom hf (.id Z)

section Vanishing

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

/-- Functorial vanishing on symmetric monoidal closure: if a strong monoidal functor `F` from a
braided monoidal category `C` into `SingleObj M` for a reduced commutative monoid `M`
(`[Subsingleton Mˣ]`) maps every generator in `G` to `1`, then `F` maps every morphism in
`SymmMonoidalGen G` to `1`. -/
theorem SymmMonoidalGen.map_eq_one_of_monoidal [BraidedCategory C]
    {G : MorphismProperty C} {M : Type u₂} [CommMonoid M] [Subsingleton Mˣ]
    (F : C ⥤ SingleObj M) [F.Monoidal]
    (hG : ∀ {X Y : C} {g : X ⟶ Y}, G g → F.map g = 1)
    {X Y : C} {f : X ⟶ Y} (hf : SymmMonoidalGen G f) : F.map f = 1 := by
  induction hf with
  | of hg => exact hG hg
  | id X => exact F.map_id X
  | comp _ _ ih₁ ih₂ => rw [F.map_comp, SingleObj.comp_as_mul, ih₁, ih₂, mul_one]
  | tensorHom _ _ ih₁ ih₂ => rw [Functor.map_tensor_eq_mul F, ih₁, ih₂, mul_one]
  | _ => exact Functor.map_eq_one_of_isIso F _

/-- Additive form of `SymmMonoidalGen.map_eq_one_of_monoidal` for functors into
`SingleObj (Multiplicative A)` with `[Subsingleton (Multiplicative A)ˣ]`. -/
theorem SymmMonoidalGen.valAdd_eq_zero_of_monoidal [BraidedCategory C]
    {G : MorphismProperty C} {A : Type u₂} [AddCommMonoid A]
    [Subsingleton (Multiplicative A)ˣ] (F : C ⥤ SingleObj (Multiplicative A)) [F.Monoidal]
    (hG : ∀ {X Y : C} {g : X ⟶ Y}, G g → Functor.valAdd F g = 0)
    {X Y : C} {f : X ⟶ Y} (hf : SymmMonoidalGen G f) : Functor.valAdd F f = 0 := by
  rw [Functor.valAdd_def, hf.map_eq_one_of_monoidal F fun {X Y} {g} hg ↦
    Multiplicative.toAdd.injective (by simpa [Functor.valAdd_def] using hG hg), toAdd_one]

end Vanishing

end GenerationPredicates

end PaperLib.CategoryTheory

open CategoryTheory Category Limits MonoidalCategory Opposite FintypeCat
open PaperLib.CategoryTheory

namespace PaperLib.FintypeCat

/-! ### Section 2: Frobenius Generators and Boundary Cospans in
`PaperLib.FintypeCat.Cospan.{u}` -/

section FrobeniusGenerators

/-- Canonical equivalence `(Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1) : Cospan.{u}) ≃
Cospan.of (finObj.{u} 2)` identifying `Sum (ULift (Fin 1)) (ULift (Fin 1))` with
`ULift (Fin 2)`. -/
def finTwoEquiv :
    (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1) : Cospan.{u}) ≃
      Cospan.of (finObj.{u} 2) :=
  (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
    ((finSumFinEquiv (m := 1) (n := 1)).trans Equiv.ulift.symm)

/-- Unfolding equation for `PaperLib.FintypeCat.finTwoEquiv`. -/
theorem finTwoEquiv_def :
    finTwoEquiv.{u} = (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
      ((finSumFinEquiv (m := 1) (n := 1)).trans Equiv.ulift.symm) := (rfl)

@[grind =] theorem finTwoEquiv_inl (x : finObj.{u} 1) :
    finTwoEquiv.{u} (Sum.inl x) = ULift.up (0 : Fin 2) := by
  change ULift.up (finSumFinEquiv (m := 1) (n := 1) (Sum.inl x.down)) = ULift.up (0 : Fin 2)
  rw [finSumFinEquiv_apply_left, Subsingleton.elim x.down 0]; rfl

@[grind =] theorem finTwoEquiv_inr (y : finObj.{u} 1) :
    finTwoEquiv.{u} (Sum.inr y) = ULift.up (1 : Fin 2) := by
  change ULift.up (finSumFinEquiv (m := 1) (n := 1) (Sum.inr y.down)) = ULift.up (1 : Fin 2)
  rw [finSumFinEquiv_apply_right, Subsingleton.elim y.down 0]; rfl

/-- Frobenius multiplication generator `2 ⟶ 1` (`2 → 1 ← 1`) in
`PaperLib.FintypeCat.Cospan.{u}`. -/
def cospanMu : Cospan.of (finObj.{u} 2) ⟶ Cospan.of (finObj.{u} 1) :=
  toCospan.map (terminalHom (finObj.{u} 2))

/-- Unfolding equation for `PaperLib.FintypeCat.cospanMu`. -/
theorem cospanMu_def : cospanMu.{u} = toCospan.map (terminalHom (finObj.{u} 2)) := (rfl)

/-- Frobenius unit generator `0 ⟶ 1` (`0 → 1 ← 1`) in `PaperLib.FintypeCat.Cospan.{u}`. -/
def cospanEta : Cospan.of (finObj.{u} 0) ⟶ Cospan.of (finObj.{u} 1) :=
  toCospan.map (initialHom (finObj.{u} 1))

/-- Unfolding equation for `PaperLib.FintypeCat.cospanEta`. -/
theorem cospanEta_def : cospanEta.{u} = toCospan.map (initialHom (finObj.{u} 1)) := (rfl)

/-- Frobenius comultiplication generator `1 ⟶ 2` (`1 → 1 ← 2`) in
`PaperLib.FintypeCat.Cospan.{u}`. -/
def cospanDelta : Cospan.of (finObj.{u} 1) ⟶ Cospan.of (finObj.{u} 2) := Cospan.flip cospanMu.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.cospanDelta`. -/
theorem cospanDelta_def : cospanDelta.{u} = Cospan.flip cospanMu.{u} := (rfl)

/-- Frobenius counit generator `1 ⟶ 0` (`1 → 1 ← 0`) in `PaperLib.FintypeCat.Cospan.{u}`. -/
def cospanEpsilon : Cospan.of (finObj.{u} 1) ⟶ Cospan.of (finObj.{u} 0) :=
  Cospan.flip cospanEta.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.cospanEpsilon`. -/
theorem cospanEpsilon_def : cospanEpsilon.{u} = Cospan.flip cospanEta.{u} := (rfl)

/-- Tensor-product form of Frobenius multiplication `1 ⊗ 1 ⟶ 1` in
`PaperLib.FintypeCat.Cospan.{u}`. -/
noncomputable def cospanMuTensor :
    Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1) ⟶ Cospan.of (finObj.{u} 1) :=
  (Cospan.isoOfEquiv finTwoEquiv.{u}).hom ≫ cospanMu.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.cospanMuTensor`. -/
theorem cospanMuTensor_def :
    cospanMuTensor.{u} = (Cospan.isoOfEquiv finTwoEquiv.{u}).hom ≫ cospanMu.{u} := (rfl)

/-- Tensor-product form of Frobenius comultiplication `1 ⟶ 1 ⊗ 1` in
`PaperLib.FintypeCat.Cospan.{u}`. -/
noncomputable def cospanDeltaTensor :
    Cospan.of (finObj.{u} 1) ⟶ Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1) :=
  Cospan.flip cospanMuTensor.{u}

/-- Unfolding equation for `PaperLib.FintypeCat.cospanDeltaTensor`. -/
theorem cospanDeltaTensor_def : cospanDeltaTensor.{u} = Cospan.flip cospanMuTensor.{u} := (rfl)

/-- Reversing `f : X ⟶ Y` twice in `PaperLib.FintypeCat.Cospan.{u}` recovers `f`. -/
@[simp, grind =] theorem Cospan.flip_flip {X Y : Cospan.{u}} (f : X ⟶ Y) :
    Cospan.flip (Cospan.flip f) = f := by
  obtain ⟨P, rfl⟩ := Cospan.exists_mk f
  rw [Cospan.flip_mk, Cospan.flip_mk, CospanRep.flip_def, CospanRep.flip_def]

@[simp, grind =] theorem flip_cospanMu : Cospan.flip cospanMu.{u} = cospanDelta.{u} := by
  rw [cospanDelta_def]

@[simp, grind =] theorem flip_cospanDelta : Cospan.flip cospanDelta.{u} = cospanMu.{u} := by
  rw [cospanDelta_def, Cospan.flip_flip]

@[simp, grind =] theorem flip_cospanEta : Cospan.flip cospanEta.{u} = cospanEpsilon.{u} := by
  rw [cospanEpsilon_def]

@[simp, grind =] theorem flip_cospanEpsilon : Cospan.flip cospanEpsilon.{u} = cospanEta.{u} := by
  rw [cospanEpsilon_def, Cospan.flip_flip]

@[simp, grind =] theorem flip_cospanMuTensor :
    Cospan.flip cospanMuTensor.{u} = cospanDeltaTensor.{u} := by rw [cospanDeltaTensor_def]

@[simp, grind =] theorem flip_cospanDeltaTensor :
    Cospan.flip cospanDeltaTensor.{u} = cospanMuTensor.{u} := by
  rw [cospanDeltaTensor_def, Cospan.flip_flip]

/-- Reversing `(Cospan.isoOfEquiv e).hom` yields `(Cospan.isoOfEquiv e).inv`. -/
@[grind =] theorem Cospan.flip_isoOfEquiv_hom {X Y : Cospan.{u}} (e : X ≃ Y) :
    Cospan.flip (Cospan.isoOfEquiv e).hom = (Cospan.isoOfEquiv e).inv := by
  rw [Cospan.isoOfEquiv_hom, Cospan.flip_mk, Cospan.isoOfEquiv_inv, CospanRep.flip_def]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨e.symm, fun _ ↦ rfl, fun y ↦ by simp [homMk_apply]⟩⟩

/-- Reversing `(Cospan.isoOfEquiv e).inv` yields `(Cospan.isoOfEquiv e).hom`. -/
@[grind =] theorem Cospan.flip_isoOfEquiv_inv {X Y : Cospan.{u}} (e : X ≃ Y) :
    Cospan.flip (Cospan.isoOfEquiv e).inv = (Cospan.isoOfEquiv e).hom := by
  rw [← Cospan.flip_isoOfEquiv_hom, Cospan.flip_flip]

/-- Presenting `(Cospan.isoOfEquiv e).hom` as `toCospan.map (homMk e)`. -/
theorem Cospan.isoOfEquiv_hom_eq_toCospan {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).hom = toCospan.map (homMk e : X.asFintype ⟶ Y.asFintype) := by
  rw [Cospan.isoOfEquiv_hom, toCospan_map]

/-- Presenting `(Cospan.isoOfEquiv e).inv` as `toCospan.map (homMk e.symm)`. -/
theorem Cospan.isoOfEquiv_inv_eq_toCospan {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).inv = toCospan.map (homMk e.symm : Y.asFintype ⟶ X.asFintype) := by
  rw [Cospan.isoOfEquiv_inv, toCospan_map]

private theorem toCospan_map_tensor {X₁ Y₁ X₂ Y₂ : FintypeCat.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (toCospan.map f : Cospan.of X₁ ⟶ Cospan.of Y₁) ⊗ₘ
      (toCospan.map g : Cospan.of X₂ ⟶ Cospan.of Y₂) =
      (toCospan.map (homMk (Sum.map f g)) :
        Cospan.of (FintypeCat.of (X₁ ⊕ X₂)) ⟶ Cospan.of (FintypeCat.of (Y₁ ⊕ Y₂))) :=
  toCospan_map_tensorHom f g

/-- Direct cospan representative formula for `cospanDeltaTensor`. -/
theorem cospanDeltaTensor_eq_comp_inv :
    cospanDeltaTensor.{u} = cospanDelta.{u} ≫ (Cospan.isoOfEquiv finTwoEquiv.{u}).inv := by
  rw [cospanDeltaTensor_def, cospanMuTensor_def, Cospan.flip_comp, flip_cospanMu,
    Cospan.flip_isoOfEquiv_hom]

/-- Representative presentation of `cospanMu`. -/
theorem cospanMu_eq_mk :
    cospanMu.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 2)) (Y := Cospan.of (finObj.{u} 1))
      ⟨finObj.{u} 1, terminalHom (finObj.{u} 2), 𝟙 (finObj.{u} 1)⟩ :=
  cospanMu_def ▸ toCospan_map _

/-- Representative presentation of `cospanDelta`. -/
theorem cospanDelta_eq_mk :
    cospanDelta.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 1)) (Y := Cospan.of (finObj.{u} 2))
      ⟨finObj.{u} 1, 𝟙 (finObj.{u} 1), terminalHom (finObj.{u} 2)⟩ := by
  rw [cospanDelta_def, cospanMu_eq_mk, Cospan.flip_mk, CospanRep.flip_def]

/-- Representative presentation of `cospanEta`. -/
theorem cospanEta_eq_mk :
    cospanEta.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 0)) (Y := Cospan.of (finObj.{u} 1))
      ⟨finObj.{u} 1, initialHom (finObj.{u} 1), 𝟙 (finObj.{u} 1)⟩ :=
  cospanEta_def ▸ toCospan_map _

/-- Representative presentation of `cospanEpsilon`. -/
theorem cospanEpsilon_eq_mk :
    cospanEpsilon.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 1)) (Y := Cospan.of (finObj.{u} 0))
      ⟨finObj.{u} 1, 𝟙 (finObj.{u} 1), initialHom (finObj.{u} 1)⟩ := by
  rw [cospanEpsilon_def, cospanEta_eq_mk, Cospan.flip_mk, CospanRep.flip_def]

/-- Direct `toCospan` presentation of `cospanMuTensor`. -/
theorem cospanMuTensor_eq_toCospan :
    cospanMuTensor.{u} = toCospan.map
      (terminalHom (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)).asFintype) := by
  have h1 : cospanMuTensor.{u} =
      toCospan.map (homMk finTwoEquiv.{u} ≫ terminalHom (finObj.{u} 2)) := by
    rw [cospanMuTensor_def, cospanMu_def, Cospan.isoOfEquiv_hom_eq_toCospan]
    exact (toCospan.map_comp _ _).symm
  exact h1.trans (congrArg toCospan.map (to_finObj_one_ext _ _))

/-- Representative presentation of `cospanMuTensor`. -/
theorem cospanMuTensor_eq_mk :
    cospanMuTensor.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))
      (Y := Cospan.of (finObj.{u} 1)) ⟨finObj.{u} 1,
        terminalHom (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)).asFintype,
        𝟙 (finObj.{u} 1)⟩ := by
  rw [cospanMuTensor_eq_toCospan]; exact toCospan_map _

/-- Representative presentation of `cospanDeltaTensor`. -/
theorem cospanDeltaTensor_eq_mk :
    cospanDeltaTensor.{u} = Cospan.mk (X := Cospan.of (finObj.{u} 1))
      (Y := Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)) ⟨finObj.{u} 1, 𝟙 (finObj.{u} 1),
        terminalHom (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)).asFintype⟩ := by
  rw [cospanDeltaTensor_def, cospanMuTensor_eq_mk, Cospan.flip_mk, CospanRep.flip_def]

/-- Frobenius bubble relation `cospanDelta ≫ cospanMu = 𝟙 1`. -/
@[simp, grind =] theorem cospanDelta_comp_cospanMu :
    cospanDelta.{u} ≫ cospanMu.{u} = 𝟙 (Cospan.of (finObj.{u} 1)) := by
  have hsurj : Function.Surjective (terminalHom (finObj.{u} 2)) :=
    fun _ ↦ ⟨ULift.up (0 : Fin 2), Subsingleton.elim _ _⟩
  rw [cospanDelta_eq_mk, cospanMu_eq_mk, Cospan.mk_comp_mk, Cospan.id_eq_mk]
  refine (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨pushoutSurjectiveSelfEquiv _ hsurj,
    fun x ↦ pushoutInl_apply .. ▸ pushoutSurjectiveSelfEquiv_mk_inl _ hsurj x,
    fun y ↦ pushoutInr_apply .. ▸ pushoutSurjectiveSelfEquiv_mk_inr _ hsurj y⟩⟩

/-- Tensor-form Frobenius bubble relation `cospanDeltaTensor ≫ cospanMuTensor = 𝟙 1`. -/
@[simp, grind =] theorem cospanDeltaTensor_comp_cospanMuTensor :
    cospanDeltaTensor.{u} ≫ cospanMuTensor.{u} = 𝟙 (Cospan.of (finObj.{u} 1)) := by
  rw [cospanDeltaTensor_eq_comp_inv, cospanMuTensor_def, Category.assoc,
    ← Category.assoc (Cospan.isoOfEquiv finTwoEquiv.{u}).inv, Iso.inv_hom_id,
    Category.id_comp, cospanDelta_comp_cospanMu]

/-- Boundary creation cospan `0 ⟶ S` (`0 → S ← S`) in `PaperLib.FintypeCat.Cospan.{u}`. -/
def boundaryEta (S : FintypeCat.{u}) : Cospan.of (finObj.{u} 0) ⟶ Cospan.of S :=
  toCospan.map (initialHom S)

/-- Unfolding equation for `PaperLib.FintypeCat.boundaryEta`. -/
theorem boundaryEta_def (S : FintypeCat.{u}) :
    boundaryEta S = toCospan.map (initialHom S) := (rfl)

/-- Boundary annihilation cospan `S ⟶ 0` (`S → S ← 0`) in `PaperLib.FintypeCat.Cospan.{u}`. -/
def boundaryEpsilon (S : FintypeCat.{u}) : Cospan.of S ⟶ Cospan.of (finObj.{u} 0) :=
  opToCospan.map (op (initialHom S))

/-- Unfolding equation for `PaperLib.FintypeCat.boundaryEpsilon`. -/
theorem boundaryEpsilon_def (S : FintypeCat.{u}) :
    boundaryEpsilon S = opToCospan.map (op (initialHom S)) := (rfl)

@[simp, grind =] theorem flip_boundaryEta (S : FintypeCat.{u}) :
    Cospan.flip (boundaryEta S) = boundaryEpsilon S := by
  rw [boundaryEta_def, boundaryEpsilon_def]; exact flip_toCospan_map (initialHom S)

@[simp, grind =] theorem flip_boundaryEpsilon (S : FintypeCat.{u}) :
    Cospan.flip (boundaryEpsilon S) = boundaryEta S := by
  rw [← flip_boundaryEta, Cospan.flip_flip]

/-- Representative presentation of `boundaryEta S`. -/
theorem boundaryEta_eq_mk (S : FintypeCat.{u}) :
    boundaryEta S = Cospan.mk (X := Cospan.of (finObj.{u} 0)) (Y := Cospan.of S)
      ⟨S, initialHom S, 𝟙 S⟩ := by rw [boundaryEta_def]; exact toCospan_map _

/-- Representative presentation of `boundaryEpsilon S`. -/
theorem boundaryEpsilon_eq_mk (S : FintypeCat.{u}) :
    boundaryEpsilon S = Cospan.mk (X := Cospan.of S) (Y := Cospan.of (finObj.{u} 0))
      ⟨S, 𝟙 S, initialHom S⟩ := by
  rw [← flip_boundaryEta, boundaryEta_eq_mk, Cospan.flip_mk, CospanRep.flip_def]

@[simp, grind =] theorem boundaryEta_finObj_one :
    boundaryEta (finObj.{u} 1) = cospanEta.{u} := by rw [boundaryEta_def, cospanEta_def]

@[simp, grind =] theorem boundaryEpsilon_finObj_one :
    boundaryEpsilon (finObj.{u} 1) = cospanEpsilon.{u} := by
  rw [← flip_boundaryEta, boundaryEta_finObj_one, flip_cospanEta]

@[simp, grind =] theorem boundaryEta_finObj_two_comp_mu :
    boundaryEta (finObj.{u} 2) ≫ cospanMu.{u} = cospanEta.{u} := by
  rw [boundaryEta_def, cospanMu_def, cospanEta_def]
  exact (toCospan.map_comp _ _).symm.trans (congrArg toCospan.map (from_finObj_zero_ext _ _))

@[simp, grind =] theorem cospanDelta_comp_boundaryEpsilon_finObj_two :
    cospanDelta.{u} ≫ boundaryEpsilon (finObj.{u} 2) = cospanEpsilon.{u} := by
  rw [← Cospan.flip_flip (cospanDelta.{u} ≫ boundaryEpsilon (finObj.{u} 2)), Cospan.flip_comp,
    flip_boundaryEpsilon, flip_cospanDelta, boundaryEta_finObj_two_comp_mu, flip_cospanEta]

/-- Disjoint-union decomposition of `boundaryEta`:
`(λ_ 0).inv ≫ (boundaryEta S ⊗ₘ boundaryEta T) = boundaryEta (of (S ⊕ T))`. -/
theorem boundaryEta_sum (S T : FintypeCat.{u}) :
    (λ_ (Cospan.of (finObj.{u} 0))).inv ≫ (boundaryEta S ⊗ₘ boundaryEta T) =
      boundaryEta (FintypeCat.of (S ⊕ T)) := by
  have hten : (boundaryEta S ⊗ₘ boundaryEta T) =
      (toCospan.map (homMk (Sum.map (initialHom S) (initialHom T)) :
        FintypeCat.of (finObj.{u} 0 ⊕ finObj.{u} 0) ⟶ FintypeCat.of (S ⊕ T)) :
        (Cospan.of (finObj.{u} 0) ⊗ Cospan.of (finObj.{u} 0) : Cospan.{u}) ⟶ _) := by
    rw [boundaryEta_def, boundaryEta_def]; exact toCospan_map_tensorHom _ _
  rw [hten, boundaryEta_def, Cospan.leftUnitor_inv_eq, Cospan.isoOfEquiv_inv_eq_toCospan]
  exact (toCospan.map_comp _ _).symm.trans (congrArg toCospan.map (from_finObj_zero_ext _ _))

/-- Disjoint-union decomposition of `boundaryEpsilon`:
`(boundaryEpsilon S ⊗ₘ boundaryEpsilon T) ≫ (λ_ 0).hom = boundaryEpsilon (of (S ⊕ T))`. -/
theorem boundaryEpsilon_sum (S T : FintypeCat.{u}) :
    (boundaryEpsilon S ⊗ₘ boundaryEpsilon T) ≫ (λ_ (Cospan.of (finObj.{u} 0))).hom =
      boundaryEpsilon (FintypeCat.of (S ⊕ T)) := by
  have h := congrArg Cospan.flip (boundaryEta_sum S T)
  rwa [Cospan.flip_comp, Cospan.flip_tensorHom, flip_boundaryEta, flip_boundaryEta,
    flip_boundaryEta, Cospan.leftUnitor_inv_eq, Cospan.flip_isoOfEquiv_inv,
    ← Cospan.leftUnitor_hom_eq] at h

/-- Precomposing a covariant map `toCospan.map f` with `boundaryEta X` yields `boundaryEta S`. -/
@[grind =] theorem boundaryEta_comp_toCospan_map {X S : FintypeCat.{u}} (f : X ⟶ S) :
    boundaryEta X ≫ toCospan.map f = boundaryEta S := by
  rw [boundaryEta_def, boundaryEta_def]
  exact (toCospan.map_comp _ _).symm.trans (congrArg toCospan.map (from_finObj_zero_ext _ _))

/-- Postcomposing a contravariant map `opToCospan.map (op g)` with `boundaryEpsilon Y` yields
`boundaryEpsilon S`. -/
@[grind =] theorem opToCospan_map_comp_boundaryEpsilon {Y S : FintypeCat.{u}} (g : Y ⟶ S) :
    opToCospan.map (op g) ≫ boundaryEpsilon Y = boundaryEpsilon S := by
  rw [boundaryEpsilon_def, boundaryEpsilon_def]
  exact (opToCospan.map_comp (op g) (op (initialHom Y))).symm.trans
    (congrArg (fun k ↦ opToCospan.map (op k)) (from_finObj_zero_ext _ _))

/-- Postcomposing `toCospan.map f` with `boundaryEpsilon S` yields `X → S ← 0`. -/
theorem toCospan_map_comp_boundaryEpsilon {X S : FintypeCat.{u}} (f : X ⟶ S) :
    toCospan.map f ≫ boundaryEpsilon S =
      Cospan.mk (X := Cospan.of X) (Y := Cospan.of (finObj.{u} 0)) ⟨S, f, initialHom S⟩ := by
  rw [boundaryEpsilon_eq_mk]; exact mk_comp_mk_id_inr ⟨S, f, 𝟙 S⟩ (initialHom S)

/-- Precomposing `opToCospan.map (op g)` with `boundaryEta S` yields `0 → S ← Y`. -/
theorem boundaryEta_comp_opToCospan_map {Y S : FintypeCat.{u}} (g : Y ⟶ S) :
    boundaryEta S ≫ opToCospan.map (op g) =
      Cospan.mk (X := Cospan.of (finObj.{u} 0)) (Y := Cospan.of Y) ⟨S, initialHom S, g⟩ := by
  rw [boundaryEta_eq_mk]; exact mk_inl_id_comp_mk (initialHom S) ⟨S, 𝟙 S, g⟩

/-- Representative presentation of `boundaryEta S ≫ boundaryEpsilon S` as `0 → S ← 0`. -/
theorem boundaryEta_comp_boundaryEpsilon_eq_mk (S : FintypeCat.{u}) :
    boundaryEta S ≫ boundaryEpsilon S =
      Cospan.mk (X := Cospan.of (finObj.{u} 0)) (Y := Cospan.of (finObj.{u} 0))
        ⟨S, initialHom S, initialHom S⟩ := by
  rw [boundaryEta_eq_mk, boundaryEpsilon_eq_mk]
  exact mk_comp_mk_id_inr ⟨S, initialHom S, 𝟙 S⟩ (initialHom S)

/-- Capping both ends of an arbitrary cospan `X → S ← Y` with boundary cospans contracts it to
`boundaryEta S ≫ boundaryEpsilon S`. -/
@[simp, grind =] theorem boundaryEta_comp_cospan_comp_boundaryEpsilon {X Y S : FintypeCat.{u}}
    (i : X ⟶ S) (o : Y ⟶ S) :
    boundaryEta X ≫ Cospan.mk (X := Cospan.of X) (Y := Cospan.of Y) ⟨S, i, o⟩ ≫
      boundaryEpsilon Y = boundaryEta S ≫ boundaryEpsilon S := by
  rw [← Category.assoc, boundaryEta_eq_mk, mk_inl_id_comp_mk,
    from_finObj_zero_ext (initialHom X ≫ i) (initialHom S), boundaryEpsilon_eq_mk,
    mk_comp_mk_id_inr, from_finObj_zero_ext (initialHom Y ≫ o) (initialHom S),
    boundaryEta_comp_boundaryEpsilon_eq_mk]

private theorem boundaryEta_comp_boundaryEpsilon_congr {S T : FintypeCat.{u}} (e : S ≃ T) :
    boundaryEta S ≫ boundaryEpsilon S = boundaryEta T ≫ boundaryEpsilon T := by
  rw [boundaryEta_comp_boundaryEpsilon_eq_mk, boundaryEta_comp_boundaryEpsilon_eq_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨e, fun x ↦ Fin.elim0 x.down, fun x ↦ Fin.elim0 x.down⟩⟩

private theorem boundaryEta_comp_boundaryEpsilon_sum (S T : FintypeCat.{u}) :
    (boundaryEta S ≫ boundaryEpsilon S) ≫ (boundaryEta T ≫ boundaryEpsilon T) =
      boundaryEta (FintypeCat.of (S ⊕ T)) ≫ boundaryEpsilon (FintypeCat.of (S ⊕ T)) := by
  rw [boundaryEta_comp_boundaryEpsilon_eq_mk, boundaryEta_comp_boundaryEpsilon_eq_mk,
    boundaryEta_comp_boundaryEpsilon_eq_mk, Cospan.mk_comp_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨pushoutEmptyEquiv (initialHom S) (initialHom T),
    fun x ↦ Fin.elim0 x.down, fun x ↦ Fin.elim0 x.down⟩⟩

/-- Iterated-bubble formula on standard finite sets:
`boundaryEta (finObj n) ≫ boundaryEpsilon (finObj n)` equals the `n`-fold right-composition with
the closed bubble `cospanEta ≫ cospanEpsilon`. -/
theorem boundaryEta_comp_boundaryEpsilon_finObj_n (n : ℕ) :
    boundaryEta (finObj.{u} n) ≫ boundaryEpsilon (finObj.{u} n) =
      Nat.iterate (fun f ↦ f ≫ (cospanEta.{u} ≫ cospanEpsilon.{u})) n
        (𝟙 (Cospan.of (finObj.{u} 0))) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, boundaryEta_comp_boundaryEpsilon_eq_mk, Cospan.id_eq_mk]
    exact (Cospan.mk_eq_mk_iff _ _).mpr
      ⟨⟨Equiv.refl _, fun x ↦ Fin.elim0 x.down, fun x ↦ Fin.elim0 x.down⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    let e : finObj.{u} (n + 1) ≃ FintypeCat.of (finObj.{u} n ⊕ finObj.{u} 1) :=
      Equiv.ulift.trans ((finSumFinEquiv (m := n) (n := 1)).symm.trans
        (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))
    rw [boundaryEta_comp_boundaryEpsilon_congr e, ← boundaryEta_comp_boundaryEpsilon_sum,
      boundaryEta_finObj_one, boundaryEpsilon_finObj_one]

/-- Iterated-bubble formula for an arbitrary finite set `S : FintypeCat.{u}`:
`boundaryEta S ≫ boundaryEpsilon S` equals the `(Nat.card S)`-fold closed bubble. -/
theorem boundaryEta_comp_boundaryEpsilon_eq_iterComp (S : FintypeCat.{u}) :
    boundaryEta S ≫ boundaryEpsilon S =
      Nat.iterate (fun f ↦ f ≫ (cospanEta.{u} ≫ cospanEpsilon.{u})) (Nat.card S)
        (𝟙 (Cospan.of (finObj.{u} 0))) := by
  rw [boundaryEta_comp_boundaryEpsilon_congr (equivEquivIso.symm (isoFinObj S)),
    boundaryEta_comp_boundaryEpsilon_finObj_n]

end FrobeniusGenerators

/-! ### Section 3: Symmetric Monoidal Generation of `PaperLib.FintypeCat.Cospan.{u}` -/

section SymmetricMonoidalGeneration

/-- Standard `n`-fold left-associated tensor power of `Cospan.of (finObj.{u} 1)` in
`PaperLib.FintypeCat.Cospan.{u}`. -/
@[expose] noncomputable def finTensor : ℕ → Cospan.{u}
  | 0 => 𝟙_ Cospan.{u}
  | n + 1 => finTensor n ⊗ Cospan.of (finObj.{u} 1)

@[simp, grind =] theorem finTensor_zero : finTensor.{u} 0 = 𝟙_ Cospan.{u} := rfl

@[simp, grind =] theorem finTensor_succ (n : ℕ) :
    finTensor.{u} (n + 1) = finTensor.{u} n ⊗ Cospan.of (finObj.{u} 1) := rfl

/-- Canonical equivalence identifying `finTensor.{u} n` with `Cospan.of (finObj.{u} n)`. -/
@[expose] def finTensorEquiv : (n : ℕ) → finTensor.{u} n ≃ Cospan.of (finObj.{u} n)
  | 0 => Equiv.refl _
  | n + 1 =>
    (Equiv.sumCongr ((finTensorEquiv n).trans Equiv.ulift) Equiv.ulift).trans
      ((finSumFinEquiv (m := n) (n := 1)).trans Equiv.ulift.symm)

/-- Unfolding equation for `finTensorEquiv 0`. -/
@[simp, grind =] theorem finTensorEquiv_zero : finTensorEquiv.{u} 0 = Equiv.refl _ := rfl

private theorem finTensorEquiv_succ_inl (n : ℕ) (x : finTensor.{u} n) :
    finTensorEquiv.{u} (n + 1) (Sum.inl x) = ULift.up ((finTensorEquiv.{u} n x).down.castSucc) := by
  change ULift.up (finSumFinEquiv (m := n) (n := 1) (Sum.inl (finTensorEquiv.{u} n x).down)) = _
  rw [finSumFinEquiv_apply_left]; rfl

private theorem finTensorEquiv_succ_inr (n : ℕ) (y : finObj.{u} 1) :
    finTensorEquiv.{u} (n + 1) (Sum.inr y) = ULift.up (Fin.last n) := by
  change ULift.up (finSumFinEquiv (m := n) (n := 1) (Sum.inr y.down)) = _
  rw [finSumFinEquiv_apply_right, Subsingleton.elim y.down 0]; rfl

private noncomputable def finTensorToFin (n : ℕ) : finTensor.{u} n ≃ Fin n :=
  (finTensorEquiv.{u} n).trans Equiv.ulift

private theorem finTensorToFin_succ_inl (n : ℕ) (x : finTensor.{u} n) :
    finTensorToFin.{u} (n + 1) (Sum.inl x) = (finTensorToFin.{u} n x).castSucc :=
  congrArg ULift.down (finTensorEquiv_succ_inl n x)

private theorem finTensorToFin_succ_inr (n : ℕ) (y : finObj.{u} 1) :
    finTensorToFin.{u} (n + 1) (Sum.inr y) = Fin.last n :=
  congrArg ULift.down (finTensorEquiv_succ_inr n y)

private theorem natCard_finTensor (n : ℕ) : Nat.card (finTensor.{u} n) = n := by
  rw [Nat.card_congr (finTensorToFin.{u} n), Nat.card_fin]

/-- The four special commutative Frobenius generators in `PaperLib.FintypeCat.Cospan.{u}`:
`cospanMuTensor`, `cospanEta`, `cospanDeltaTensor`, and `cospanEpsilon`. -/
inductive CospanTensorGen : MorphismProperty Cospan.{u} where
  | mu : CospanTensorGen cospanMuTensor.{u}
  | eta : CospanTensorGen cospanEta.{u}
  | delta : CospanTensorGen cospanDeltaTensor.{u}
  | epsilon : CospanTensorGen cospanEpsilon.{u}

/-- Reversal `Cospan.flip` preserves `CospanTensorGen`. -/
theorem CospanTensorGen.flip {X Y : Cospan.{u}} {g : X ⟶ Y} (hg : CospanTensorGen g) :
    CospanTensorGen (Cospan.flip g) := by
  cases hg
  · rw [flip_cospanMuTensor]; exact .delta
  · rw [flip_cospanEta]; exact .epsilon
  · rw [flip_cospanDeltaTensor]; exact .mu
  · rw [flip_cospanEpsilon]; exact .eta

/-- Symmetric monoidal closure `SymmMonoidalGen CospanTensorGen` is closed under `Cospan.flip`. -/
theorem symmMonoidalGen_cospanTensorGen_flip {X Y : Cospan.{u}} {f : X ⟶ Y}
    (hf : SymmMonoidalGen CospanTensorGen f) :
    SymmMonoidalGen CospanTensorGen (Cospan.flip f) := by
  induction hf with
  | of hg => exact .of hg.flip
  | id X => rw [Cospan.flip_id]; exact .id X
  | comp _ _ a b => rw [Cospan.flip_comp]; exact .comp b a
  | tensorHom _ _ a b => rw [Cospan.flip_tensorHom]; exact .tensorHom a b
  | associator_hom X Y Z =>
    rw [Cospan.associator_hom_eq, Cospan.flip_isoOfEquiv_hom, ← Cospan.associator_inv_eq]
    exact .associator_inv X Y Z
  | associator_inv X Y Z =>
    rw [Cospan.associator_inv_eq, Cospan.flip_isoOfEquiv_inv, ← Cospan.associator_hom_eq]
    exact .associator_hom X Y Z
  | leftUnitor_hom X =>
    rw [Cospan.leftUnitor_hom_eq, Cospan.flip_isoOfEquiv_hom, ← Cospan.leftUnitor_inv_eq]
    exact .leftUnitor_inv X
  | leftUnitor_inv X =>
    rw [Cospan.leftUnitor_inv_eq, Cospan.flip_isoOfEquiv_inv, ← Cospan.leftUnitor_hom_eq]
    exact .leftUnitor_hom X
  | rightUnitor_hom X =>
    rw [Cospan.rightUnitor_hom_eq, Cospan.flip_isoOfEquiv_hom, ← Cospan.rightUnitor_inv_eq]
    exact .rightUnitor_inv X
  | rightUnitor_inv X =>
    rw [Cospan.rightUnitor_inv_eq, Cospan.flip_isoOfEquiv_inv, ← Cospan.rightUnitor_hom_eq]
    exact .rightUnitor_hom X
  | braiding_hom X Y =>
    rw [Cospan.braiding_hom_eq, Cospan.flip_isoOfEquiv_hom]; exact .braiding_inv X Y
  | braiding_inv X Y =>
    change SymmMonoidalGen CospanTensorGen
      (Cospan.flip (Cospan.isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y)).inv)
    rw [Cospan.flip_isoOfEquiv_inv, ← Cospan.braiding_hom_eq]; exact .braiding_hom X Y

private theorem isoOfEquiv_refl_hom (X : Cospan.{u}) :
    (Cospan.isoOfEquiv (Equiv.refl X)).hom = 𝟙 X := by
  rw [Cospan.isoOfEquiv_hom, Cospan.id_eq_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

private theorem isoOfEquiv_whiskerLeft (A : Cospan.{u}) {B C : Cospan.{u}} (e : B ≃ C) :
    A ◁ (Cospan.isoOfEquiv e).hom =
      (Cospan.isoOfEquiv (X := A ⊗ B) (Y := A ⊗ C) (Equiv.sumCongr (Equiv.refl A) e)).hom := by
  rw [Cospan.whiskerLeft_eq, Cospan.id_eq_mk, Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom,
    Cospan.mk_tensorHom_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr
    ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun y ↦ by rcases y with a | c <;> rfl⟩⟩

private theorem isoOfEquiv_whiskerRight {A B : Cospan.{u}} (e : A ≃ B) (C : Cospan.{u}) :
    (Cospan.isoOfEquiv e).hom ▷ C =
      (Cospan.isoOfEquiv (X := A ⊗ C) (Y := B ⊗ C) (Equiv.sumCongr e (Equiv.refl C))).hom := by
  rw [Cospan.whiskerRight_eq, Cospan.id_eq_mk, Cospan.isoOfEquiv_hom, Cospan.isoOfEquiv_hom,
    Cospan.mk_tensorHom_mk]
  exact (Cospan.mk_eq_mk_iff _ _).mpr
    ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun y ↦ by rcases y with b | c <;> rfl⟩⟩

private theorem isoOfEquiv_associator_inv (X Y Z : Cospan.{u}) :
    (α_ X Y Z).inv = (Cospan.isoOfEquiv (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (Equiv.sumAssoc X Y Z).symm).hom := by
  rw [Cospan.associator_inv_eq, Cospan.isoOfEquiv_inv, Cospan.isoOfEquiv_hom]

private theorem isoOfEquiv_inv_eq_symm_hom {X Y : Cospan.{u}} (e : X ≃ Y) :
    (Cospan.isoOfEquiv e).inv = (Cospan.isoOfEquiv e.symm).hom := by
  rw [Cospan.isoOfEquiv_inv, Cospan.isoOfEquiv_hom]

private theorem finTensorToFin_succ_inl_inl (k : ℕ) (x : finTensor.{u} k) :
    finTensorToFin.{u} (k + 2) (Sum.inl (Sum.inl x : finTensor.{u} (k + 1))) =
      (finTensorToFin.{u} k x).castSucc.castSucc :=
  (finTensorToFin_succ_inl (k + 1) (Sum.inl x)).trans
    (congrArg Fin.castSucc (finTensorToFin_succ_inl k x))

private theorem finTensorToFin_succ_inl_inr (k : ℕ) (y : finObj.{u} 1) :
    finTensorToFin.{u} (k + 2) (Sum.inl (Sum.inr y : finTensor.{u} (k + 1))) =
      (Fin.last k).castSucc :=
  (finTensorToFin_succ_inl (k + 1) (Sum.inr y)).trans
    (congrArg Fin.castSucc (finTensorToFin_succ_inr k y))

private theorem symmMonoidalGen_isoOfEquiv_adjSwap :
    ∀ (n : ℕ) (i : Fin n), SymmMonoidalGen CospanTensorGen
      (Cospan.isoOfEquiv ((finTensorToFin.{u} (n + 1)).symm.permCongr
        (Equiv.swap i.castSucc i.succ))).hom
  | 0, i => Fin.elim0 i
  | k + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hEq :
          (Cospan.isoOfEquiv ((finTensorToFin.{u} (k + 2)).symm.permCongr
            (Equiv.swap (Fin.last k).castSucc (Fin.last k).succ))).hom =
            (α_ (finTensor.{u} k) (Cospan.of (finObj.{u} 1)) (Cospan.of (finObj.{u} 1))).hom ≫
              (finTensor.{u} k ◁
                (β_ (Cospan.of (finObj.{u} 1)) (Cospan.of (finObj.{u} 1))).hom) ≫
              (α_ (finTensor.{u} k) (Cospan.of (finObj.{u} 1)) (Cospan.of (finObj.{u} 1))).inv := by
        rw [Cospan.associator_hom_eq, Cospan.braiding_hom_eq, isoOfEquiv_whiskerLeft,
          isoOfEquiv_associator_inv, Cospan.isoOfEquiv_hom_comp, Cospan.isoOfEquiv_hom_comp]
        refine congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom) (Equiv.ext fun s ↦ ?_)
        apply (finTensorToFin.{u} (k + 2)).injective
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rcases s with (x | y₁) | y₂
        · change Equiv.swap (Fin.last k).castSucc (Fin.last k).succ
              (finTensorToFin.{u} (k + 2) (Sum.inl (Sum.inl x : finTensor.{u} (k + 1)))) =
            finTensorToFin.{u} (k + 2) (Sum.inl (Sum.inl x : finTensor.{u} (k + 1)))
          rw [finTensorToFin_succ_inl_inl, Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
        · refine Eq.trans ?_ (finTensorToFin_succ_inr (k + 1) y₁).symm
          change Equiv.swap (Fin.last k).castSucc (Fin.last k).succ
            (finTensorToFin.{u} (k + 2) (Sum.inl (Sum.inr y₁ : finTensor.{u} (k + 1)))) =
              Fin.last (k + 1)
          rw [finTensorToFin_succ_inl_inr, Equiv.swap_apply_left]; rfl
        · refine Eq.trans ?_ (finTensorToFin_succ_inl_inr k y₂).symm
          change Equiv.swap (Fin.last k).castSucc (Fin.last k).succ
            (finTensorToFin.{u} (k + 2) (Sum.inr y₂)) = (Fin.last k).castSucc
          rw [finTensorToFin_succ_inr, show Fin.last (k + 1) = (Fin.last k).succ from rfl,
            Equiv.swap_apply_right]
      rw [hEq]
      exact .comp (.associator_hom _ _ _)
        (.comp (SymmMonoidalGen.whiskerLeft _ (.braiding_hom _ _)) (.associator_inv _ _ _))
    · have ih := symmMonoidalGen_isoOfEquiv_adjSwap k j
      have hEq :
          (Cospan.isoOfEquiv ((finTensorToFin.{u} (k + 2)).symm.permCongr
            (Equiv.swap j.castSucc.castSucc j.castSucc.succ))).hom =
            (Cospan.isoOfEquiv ((finTensorToFin.{u} (k + 1)).symm.permCongr
              (Equiv.swap j.castSucc j.succ))).hom ▷ Cospan.of (finObj.{u} 1) := by
        rw [isoOfEquiv_whiskerRight]
        refine congrArg (fun e ↦ (Cospan.isoOfEquiv e).hom) (Equiv.ext fun s ↦ ?_)
        apply (finTensorToFin.{u} (k + 2)).injective
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rcases s with x | y
        · change Equiv.swap j.castSucc.castSucc j.castSucc.succ
              (finTensorToFin.{u} (k + 2) (Sum.inl x)) =
            finTensorToFin.{u} (k + 2) (Sum.inl ((finTensorToFin.{u} (k + 1)).symm
              (Equiv.swap j.castSucc j.succ (finTensorToFin.{u} (k + 1) x))))
          rw [finTensorToFin_succ_inl, finTensorToFin_succ_inl, Equiv.apply_symm_apply,
            show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
          rcases eq_or_ne (finTensorToFin.{u} (k + 1) x) j.castSucc with hx | hx1
          · rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · rcases eq_or_ne (finTensorToFin.{u} (k + 1) x) j.succ with hx2 | hx3
            · rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx3,
                Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne hx1)
                  (Fin.castSucc_injective _ |>.ne hx3)]
        · change Equiv.swap j.castSucc.castSucc j.castSucc.succ
            (finTensorToFin.{u} (k + 2) (Sum.inr y)) = finTensorToFin.{u} (k + 2) (Sum.inr y)
          rw [finTensorToFin_succ_inr, Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
      rw [hEq]; exact ih.whiskerRight (Cospan.of (finObj.{u} 1))

/-- Every permutation equivalence `e : finTensor.{u} n ≃ finTensor.{u} n` induces a morphism
`(Cospan.isoOfEquiv e).hom` in `SymmMonoidalGen CospanTensorGen`. -/
theorem symmMonoidalGen_isoOfEquiv_finTensor (n : ℕ) (e : finTensor.{u} n ≃ finTensor.{u} n) :
    SymmMonoidalGen CospanTensorGen (Cospan.isoOfEquiv e).hom := by
  cases n with
  | zero =>
    rw [show e = Equiv.refl _ from Equiv.ext fun x ↦ Fin.elim0 x.down, isoOfEquiv_refl_hom]
    exact .id _
  | succ m =>
    let τ := finTensorToFin.{u} (m + 1)
    let σ : Equiv.Perm (Fin (m + 1)) := τ.permCongr e
    have he : e = τ.symm.permCongr σ := Equiv.ext fun x ↦ by
      simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]; trivial
    rw [he]
    refine Submonoid.closure_induction (motive := fun s _ ↦
      SymmMonoidalGen CospanTensorGen (Cospan.isoOfEquiv (τ.symm.permCongr s)).hom)
      (fun g hg ↦ by obtain ⟨i, rfl⟩ := hg; exact symmMonoidalGen_isoOfEquiv_adjSwap m i)
      ?_ (fun g₁ g₂ _ _ ih₁ ih₂ ↦ ?_) hmem
    · rw [show τ.symm.permCongr (1 : Equiv.Perm (Fin (m + 1))) = Equiv.refl _ from Equiv.ext fun x ↦
        by simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.coe_one, id_eq,
          Equiv.symm_apply_apply, Equiv.refl_apply], isoOfEquiv_refl_hom]; exact .id _
    · rw [show τ.symm.permCongr (g₁ * g₂) = (τ.symm.permCongr g₂).trans (τ.symm.permCongr g₁) from
        Equiv.ext fun x ↦ by simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.coe_mul,
          Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply],
        ← Cospan.isoOfEquiv_hom_comp]; exact .comp ih₂ ih₁

private theorem symmMonoidalGen_isoOfEquiv_of_eq {m k : ℕ} (h : m = k)
    (e : finTensor.{u} m ≃ finTensor.{u} k) :
    SymmMonoidalGen CospanTensorGen (Cospan.isoOfEquiv e).hom := by
  subst h; exact symmMonoidalGen_isoOfEquiv_finTensor m e

private noncomputable def mergeToOne : (k : ℕ) → (finTensor.{u} k ⟶ Cospan.of (finObj.{u} 1))
  | 0 => cospanEta.{u}
  | k + 1 => (mergeToOne k ▷ Cospan.of (finObj.{u} 1)) ≫ cospanMuTensor.{u}

private theorem symmMonoidalGen_mergeToOne :
    ∀ k : ℕ, SymmMonoidalGen CospanTensorGen (mergeToOne.{u} k)
  | 0 => .of .eta
  | k + 1 => .comp ((symmMonoidalGen_mergeToOne k).whiskerRight _) (.of .mu)

private theorem mergeToOne_eq_toCospan (k : ℕ) :
    mergeToOne.{u} k = toCospan.map (terminalHom (finTensor.{u} k).asFintype) := by
  induction k with
  | zero => rw [mergeToOne, cospanEta_def]; exact congrArg toCospan.map (to_finObj_one_ext _ _)
  | succ k ih =>
    rw [mergeToOne, Cospan.whiskerRight_eq]
    let f0 : (finTensor.{u} k ⊗ Cospan.of (finObj.{u} 1)).asFintype ⟶
        (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1)).asFintype :=
      homMk (Sum.map (terminalHom (finTensor.{u} k).asFintype) (𝟙 (finObj.{u} 1)))
    have hten : mergeToOne.{u} k ⊗ₘ 𝟙 (Cospan.of (finObj.{u} 1)) =
        (toCospan.map f0 : _ ⟶ (Cospan.of (finObj.{u} 1) ⊗ Cospan.of (finObj.{u} 1))) :=
      (congrArg₂ (· ⊗ₘ ·) ih (toCospan.map_id (finObj.{u} 1)).symm).trans
        (toCospan_map_tensorHom _ _)
    rw [hten, cospanMuTensor_eq_toCospan]
    exact (toCospan.map_comp _ _).symm.trans (congrArg toCospan.map (to_finObj_one_ext _ _))

private noncomputable def finTensorSumEquiv (a : ℕ) :
    (b : ℕ) → (finTensor.{u} a ⊗ finTensor.{u} b : Cospan.{u}) ≃ finTensor.{u} (a + b)
  | 0 => Equiv.sumEmpty (finTensor.{u} a) (Cospan.of (finObj.{u} 0))
  | b + 1 =>
    (Equiv.sumAssoc (finTensor.{u} a) (finTensor.{u} b) (Cospan.of (finObj.{u} 1))).symm.trans
      (Equiv.sumCongr (finTensorSumEquiv a b) (Equiv.refl (Cospan.of (finObj.{u} 1))))

private theorem symmMonoidalGen_finTensorSumEquiv (a : ℕ) :
    ∀ b : ℕ, SymmMonoidalGen CospanTensorGen (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a b)).hom
  | 0 => by
    change SymmMonoidalGen CospanTensorGen (Cospan.isoOfEquiv (X := finTensor.{u} a ⊗
      Cospan.of (finObj.{u} 0)) (Y := finTensor.{u} a) (Equiv.sumEmpty _ _)).hom
    rw [← Cospan.rightUnitor_hom_eq]; exact .rightUnitor_hom _
  | b + 1 => by
    have ih := symmMonoidalGen_finTensorSumEquiv a b
    have hEq : (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a (b + 1))).hom =
        (α_ (finTensor.{u} a) (finTensor.{u} b) (Cospan.of (finObj.{u} 1))).inv ≫
          (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a b)).hom ▷ Cospan.of (finObj.{u} 1) := by
      rw [isoOfEquiv_associator_inv, isoOfEquiv_whiskerRight, Cospan.isoOfEquiv_hom_comp]; rfl
    rw [hEq]; exact .comp (.associator_inv _ _ _) (ih.whiskerRight _)

private noncomputable def splitLeftSubtype {α β γ : Type u} (φ : α → β ⊕ γ) :
    α ≃ { x : α // (φ x).isLeft = true } ⊕ { x : α // (φ x).isLeft = false } where
  toFun x := if hx : (φ x).isLeft = true then Sum.inl ⟨x, hx⟩ else
    Sum.inr ⟨x, Bool.eq_false_iff.mpr hx⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by dsimp; split_ifs <;> rfl
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
    · dsimp; split_ifs; rfl
    · dsimp; split_ifs with h
      · exact False.elim (Bool.false_ne_true (hx ▸ h))
      · rfl

/-- Every covariant map `toCospan.map φ : finTensor.{u} m ⟶ finTensor.{u} n` belongs to
`SymmMonoidalGen CospanTensorGen`. -/
theorem symmMonoidalGen_toCospan_finTensor :
    ∀ {n m : ℕ} (φ : (finTensor.{u} m).asFintype ⟶ (finTensor.{u} n).asFintype),
      SymmMonoidalGen CospanTensorGen (toCospan.map φ)
  | 0, 0, φ => by
    rw [show φ = 𝟙 (finTensor.{u} 0).asFintype from from_finObj_zero_ext φ _, toCospan.map_id]
    exact .id _
  | 0, m + 1, φ => Fin.elim0 (φ (Sum.inr (ULift.up (0 : Fin 1)))).down
  | n + 1, m, φ => by
    let S₁ := { x : finTensor.{u} m // (φ x).isLeft = true }
    let S₂ := { x : finTensor.{u} m // (φ x).isLeft = false }
    let a := Nat.card S₁; let b := Nat.card S₂
    let e₁ : S₁ ≃ finTensor.{u} a :=
      (equivEquivIso.symm (isoFinObj (FintypeCat.of S₁))).trans (finTensorEquiv.{u} a).symm
    let e₂ : S₂ ≃ finTensor.{u} b :=
      (equivEquivIso.symm (isoFinObj (FintypeCat.of S₂))).trans (finTensorEquiv.{u} b).symm
    let eSplit : finTensor.{u} m ≃ (finTensor.{u} a ⊗ finTensor.{u} b : Cospan.{u}) :=
      (splitLeftSubtype φ).trans (Equiv.sumCongr e₁ e₂)
    have hcard : m = a + b := by
      have hm := Nat.card_congr eSplit
      change Nat.card (finTensor.{u} m) = Nat.card (finTensor.{u} a ⊕ finTensor.{u} b) at hm
      rwa [natCard_finTensor m, Nat.card_sum, natCard_finTensor a, natCard_finTensor b] at hm
    let eToSum := eSplit.trans (finTensorSumEquiv.{u} a b)
    have hEx : ∀ x : finTensor.{u} a,
        ∃ y : finTensor.{u} n, φ (eSplit.symm (Sum.inl x)) = Sum.inl y := fun x ↦ by
      have hmem : (φ (eSplit.symm (Sum.inl x))).isLeft = true := (e₁.symm x).property
      cases hq : φ (eSplit.symm (Sum.inl x)) with
      | inl y => exact ⟨y, rfl⟩
      | inr z => rw [hq] at hmem; exact False.elim (Bool.false_ne_true hmem)
    let φ₁ : (finTensor.{u} a).asFintype ⟶ (finTensor.{u} n).asFintype :=
      homMk fun x ↦ (hEx x).choose
    have hten : (toCospan.map φ₁ : finTensor.{u} a ⟶ finTensor.{u} n) ⊗ₘ mergeToOne.{u} b =
        Cospan.mk (X := finTensor.{u} a ⊗ finTensor.{u} b) (Y := finTensor.{u} (n + 1))
          ⟨_, homMk (Sum.map φ₁ (terminalHom (finTensor.{u} b).asFintype)), 𝟙 _⟩ := by
      have h1 : (toCospan.map φ₁ : finTensor.{u} a ⟶ finTensor.{u} n) ⊗ₘ mergeToOne.{u} b =
          toCospan.map (homMk (Sum.map φ₁ (terminalHom (finTensor.{u} b).asFintype)) :
            (finTensor.{u} a ⊗ finTensor.{u} b).asFintype ⟶ (finTensor.{u} (n + 1)).asFintype) := by
        rw [mergeToOne_eq_toCospan]; exact toCospan_map_tensorHom _ _
      exact h1.trans (toCospan_map _)
    have hphi' : (toCospan.map φ : finTensor.{u} m ⟶ finTensor.{u} (n + 1)) =
        (Cospan.isoOfEquiv eToSum).hom ≫
          (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a b).symm).hom ≫
            Cospan.mk (X := finTensor.{u} a ⊗ finTensor.{u} b) (Y := finTensor.{u} (n + 1))
              ⟨_, homMk (Sum.map φ₁ (terminalHom (finTensor.{u} b).asFintype)), 𝟙 _⟩ := by
      rw [isoOfEquiv_hom_comp_mk, isoOfEquiv_hom_comp_mk]
      refine (toCospan_map φ).trans ((Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨Equiv.refl _, fun t ↦ ?_,
        fun _ ↦ rfl⟩⟩)
      change φ t = Sum.map φ₁ (terminalHom (finTensor.{u} b).asFintype)
        ((finTensorSumEquiv.{u} a b).symm (eToSum t))
      rw [show (finTensorSumEquiv.{u} a b).symm (eToSum t) = eSplit t from by simp [eToSum]]
      cases hs : eSplit t with
      | inl x =>
        rw [show t = eSplit.symm (Sum.inl x) from (eSplit.symm_apply_eq.mpr hs.symm).symm]
        exact (hEx x).choose_spec
      | inr z =>
        have ht : t = eSplit.symm (Sum.inr z) := (eSplit.symm_apply_eq.mpr hs.symm).symm
        have hmem : (φ (eSplit.symm (Sum.inr z))).isLeft = false := (e₂.symm z).property
        cases hq : φ t with
        | inl y => rw [← ht, hq] at hmem; exact False.elim (Bool.false_ne_true hmem.symm)
        | inr w => exact congrArg Sum.inr (Subsingleton.elim _ _)
    have hφ : (toCospan.map φ : finTensor.{u} m ⟶ finTensor.{u} (n + 1)) =
        (Cospan.isoOfEquiv eToSum).hom ≫ (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a b)).inv ≫
          ((toCospan.map φ₁ : finTensor.{u} a ⟶ finTensor.{u} n) ⊗ₘ mergeToOne.{u} b) :=
      hphi'.trans (congrArg ((Cospan.isoOfEquiv eToSum).hom ≫ ·)
        (congrArg₂ (· ≫ ·) (isoOfEquiv_inv_eq_symm_hom _).symm hten.symm))
    change SymmMonoidalGen CospanTensorGen
      (toCospan.map φ : finTensor.{u} m ⟶ finTensor.{u} (n + 1))
    rw [hφ]
    have hSumInv : SymmMonoidalGen CospanTensorGen
        (Cospan.isoOfEquiv (finTensorSumEquiv.{u} a b)).inv := by
      rw [← Cospan.flip_isoOfEquiv_hom]
      exact symmMonoidalGen_cospanTensorGen_flip (symmMonoidalGen_finTensorSumEquiv a b)
    exact .comp (symmMonoidalGen_isoOfEquiv_of_eq hcard eToSum)
      (.comp hSumInv (.tensorHom (symmMonoidalGen_toCospan_finTensor φ₁)
        (symmMonoidalGen_mergeToOne.{u} b)))

/-- Fong–Spivak symmetric monoidal generation theorem: every morphism `f : finTensor.{u} m ⟶
finTensor.{u} n` in `PaperLib.FintypeCat.Cospan.{u}` lies in `SymmMonoidalGen CospanTensorGen`. -/
theorem symmMonoidalGen_finTensor {m n : ℕ} (f : finTensor.{u} m ⟶ finTensor.{u} n) :
    SymmMonoidalGen CospanTensorGen f := by
  obtain ⟨P, rfl⟩ := Cospan.exists_mk f
  let k := Nat.card P.apex
  let e : P.apex ≃ (finTensor.{u} k).asFintype :=
    (equivEquivIso.symm (isoFinObj P.apex)).trans (finTensorEquiv.{u} k).symm
  have hP : Cospan.mk (X := finTensor.{u} m) (Y := finTensor.{u} n) P =
      (toCospan.map (P.inl ≫ homMk e) : finTensor.{u} m ⟶ finTensor.{u} k) ≫
        (opToCospan.map (op (P.inr ≫ homMk e)) : finTensor.{u} k ⟶ finTensor.{u} n) :=
    ((Cospan.mk_eq_mk_iff _ _).mpr ⟨⟨e, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩).trans
      (cospan_mk_eq_toCospan_comp_opToCospan _ _)
  rw [hP, show (opToCospan.map (op (P.inr ≫ homMk e)) : finTensor.{u} k ⟶ finTensor.{u} n) =
      Cospan.flip (toCospan.map (P.inr ≫ homMk e)) from (flip_toCospan_map _).symm]
  exact .comp (symmMonoidalGen_toCospan_finTensor (P.inl ≫ homMk e))
    (symmMonoidalGen_cospanTensorGen_flip (symmMonoidalGen_toCospan_finTensor (P.inr ≫ homMk e)))

/-- Arbitrary-object conjugation form of symmetric monoidal generation: every morphism
`f : X ⟶ Y` in `PaperLib.FintypeCat.Cospan.{u}` conjugates via boundary equivalences to a morphism
in `SymmMonoidalGen CospanTensorGen`. -/
theorem exists_conj_symmMonoidalGen {X Y : Cospan.{u}} (f : X ⟶ Y) :
    ∃ (eX : X ≃ finTensor.{u} (Nat.card X)) (eY : Y ≃ finTensor.{u} (Nat.card Y))
      (g : finTensor.{u} (Nat.card X) ⟶ finTensor.{u} (Nat.card Y)),
      SymmMonoidalGen CospanTensorGen g ∧
        f = (Cospan.isoOfEquiv eX).hom ≫ g ≫ (Cospan.isoOfEquiv eY).inv := by
  let eX : X ≃ finTensor.{u} (Nat.card X) :=
    (equivEquivIso.symm (isoFinObj X.asFintype)).trans (finTensorEquiv.{u} (Nat.card X)).symm
  let eY : Y ≃ finTensor.{u} (Nat.card Y) :=
    (equivEquivIso.symm (isoFinObj Y.asFintype)).trans (finTensorEquiv.{u} (Nat.card Y)).symm
  let g := (Cospan.isoOfEquiv eX).inv ≫ f ≫ (Cospan.isoOfEquiv eY).hom
  exact ⟨eX, eY, g, symmMonoidalGen_finTensor g,
    by simp only [g, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

section CospanVanishing

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

/-- Universal vanishing theorem on `PaperLib.FintypeCat.Cospan.{u}`: any strong monoidal functor
`F` from `PaperLib.FintypeCat.Cospan.{u}` into `SingleObj M` for a reduced commutative monoid `M`
(`[Subsingleton Mˣ]`) that maps the four Frobenius generators `cospanMu`, `cospanEta`,
`cospanDelta`, `cospanEpsilon` to `1` vanishes identically (`F.map f = 1`) on every morphism
`f : X ⟶ Y`. -/
theorem map_eq_one_of_cospanGenerators {M : Type u₂} [CommMonoid M] [Subsingleton Mˣ]
    (F : Cospan.{u} ⥤ SingleObj M) [F.Monoidal]
    (hmu : F.map cospanMu.{u} = 1) (heta : F.map cospanEta.{u} = 1)
    (hdelta : F.map cospanDelta.{u} = 1) (hepsilon : F.map cospanEpsilon.{u} = 1)
    {X Y : Cospan.{u}} (f : X ⟶ Y) : F.map f = 1 := by
  have hgen : ∀ {A B : Cospan.{u}} {g : A ⟶ B}, CospanTensorGen g → F.map g = 1 := by
    intro A B g hg; cases hg with
    | mu => rw [cospanMuTensor_def, F.map_comp, SingleObj.comp_as_mul,
        Functor.map_eq_one_of_isIso F (Cospan.isoOfEquiv finTwoEquiv.{u}).hom, hmu, mul_one]
    | eta => exact heta
    | delta => rw [cospanDeltaTensor_eq_comp_inv, F.map_comp, SingleObj.comp_as_mul,
        Functor.map_eq_one_of_isIso F (Cospan.isoOfEquiv finTwoEquiv.{u}).inv, hdelta, mul_one]
    | epsilon => exact hepsilon
  obtain ⟨eX, eY, g, hg, rfl⟩ := exists_conj_symmMonoidalGen f
  rw [F.map_comp, F.map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
    Functor.map_eq_one_of_isIso F (Cospan.isoOfEquiv eX).hom,
    Functor.map_eq_one_of_isIso F (Cospan.isoOfEquiv eY).inv,
    hg.map_eq_one_of_monoidal F hgen, mul_one, mul_one]

/-- Additive universal vanishing theorem on `PaperLib.FintypeCat.Cospan.{u}` for strong monoidal
functors into `SingleObj (Multiplicative A)` with `[Subsingleton (Multiplicative A)ˣ]`. -/
theorem valAdd_eq_zero_of_cospanGenerators {A : Type u₂} [AddCommMonoid A]
    [Subsingleton (Multiplicative A)ˣ] (F : Cospan.{u} ⥤ SingleObj (Multiplicative A))
    [F.Monoidal]
    (hmu : Functor.valAdd F cospanMu.{u} = 0) (heta : Functor.valAdd F cospanEta.{u} = 0)
    (hdelta : Functor.valAdd F cospanDelta.{u} = 0)
    (hepsilon : Functor.valAdd F cospanEpsilon.{u} = 0)
    {X Y : Cospan.{u}} (f : X ⟶ Y) : Functor.valAdd F f = 0 := by
  rw [Functor.valAdd_def, map_eq_one_of_cospanGenerators F
    (Multiplicative.toAdd.injective (by simpa [Functor.valAdd_def] using hmu))
    (Multiplicative.toAdd.injective (by simpa [Functor.valAdd_def] using heta))
    (Multiplicative.toAdd.injective (by simpa [Functor.valAdd_def] using hdelta))
    (Multiplicative.toAdd.injective (by simpa [Functor.valAdd_def] using hepsilon)) f, toAdd_one]

end CospanVanishing

end SymmetricMonoidalGeneration

end PaperLib.FintypeCat
