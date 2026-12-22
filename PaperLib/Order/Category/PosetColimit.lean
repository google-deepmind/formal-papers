/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Category.NonemptyFinLinOrd
public import Mathlib.Order.Category.PartOrd

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

/-!
# Small Colimits, Epimorphisms, and Retractions in Categories of Orders

This module develops categorical order theory for `Preord`, `PartOrd`, `LinOrd`, and
`NonemptyFinLinOrd`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Split monomorphisms out of finite nonempty linear orders**: every injective monotone map
   `f : N →o T` from a finite nonempty linear order `N` into any linear order `T` admits a
   monotone retraction `g : T →o N` (`OrderHom.exists_retraction_of_injective`,
   `LinOrd.exists_retraction_of_injective`, `NonemptyFinLinOrd.exists_isSplitMono_of_injective`).
2. **Monomorphisms and epimorphisms**: monomorphisms in `Preord`, `PartOrd`, and `LinOrd` are
   precisely injective monotone maps, and epimorphisms are precisely surjective monotone maps
   (`Preord.mono_iff_injective`, `Preord.epi_iff_surjective`,
   `PartOrd.mono_iff_function_injective`, `PartOrd.epi_iff_function_surjective`,
   `LinOrd.mono_iff_injective`, `LinOrd.epi_iff_surjective`).
3. **Small colimits in `Preord` and `PartOrd`**: explicit colimit cocones obtained by equipping the
   colimit in `Type u` with the smallest preorder making the cocone legs monotone
   (`Preord.ColimitCarrier`, `Preord.colimitCocone`, `Preord.isColimitColimitCocone`) and applying
   the antisymmetrization reflection `preordToPartOrd` (`PartOrd.antisymColimitCocone`,
   `PartOrd.isColimitAntisymColimitCocone`), establishing small cocompleteness
   (`Preord.hasColimits`, `PartOrd.hasColimits`), colimit preservation by `forget Preord`, and joint
   surjectivity of colimit cocones in both `Preord` and `PartOrd`.
4. **Sharpness and nontriviality examples**: `ℕ →o WithTop ℕ` has no monotone retraction
   (finiteness of `N` is necessary), `Empty →o Bool` has no retraction (nonemptiness of `N` is
   necessary), and binary coproducts of `PUnit` in `PartOrd` yield discrete two-point posets.

## Main definitions

- `OrderHom.retractOfInjective`: explicit monotone retraction of an injective monotone map out of
  a finite nonempty linear order.
- `Preord.ColimitRel`, `Preord.ColimitCarrier`, `Preord.ColimitCarrier.instPreorder`,
  `Preord.ColimitCarrier.equivColimit`, `Preord.colimitCocone`: generated preorder relation,
  colimit carrier, and canonical colimit cocone in `Preord`.
- `PartOrd.toPreordToPartOrd`, `PartOrd.antisymColimitCocone`: inverse to the antisymmetrization
  counit and explicit colimit cocone in `PartOrd`.

## Main results

- `OrderHom.exists_retraction_of_injective`, `LinOrd.exists_retraction_of_injective`,
  `LinOrd.exists_isSplitMono_of_injective`, `NonemptyFinLinOrd.exists_isSplitMono_of_injective`:
  monotone retractions and split monomorphisms out of finite nonempty linear orders.
- `Preord.mono_iff_injective`, `Preord.epi_iff_surjective`,
  `PartOrd.mono_iff_function_injective`, `PartOrd.epi_iff_function_surjective`,
  `LinOrd.mono_iff_injective`, `LinOrd.epi_iff_surjective`: characterizations of monomorphisms and
  epimorphisms in `Preord`, `PartOrd`, and `LinOrd`.
- `Preord.isColimitColimitCocone`, `Preord.hasColimits`, `Preord.preservesColimits_forget`,
  `Preord.jointly_surjective_of_isColimit`: small cocompleteness of `Preord`, colimit preservation
  by `forget Preord`, and joint surjectivity of colimit cocones.
- `PartOrd.isIso_counit_preordToPartOrd`, `PartOrd.isLeftAdjoint_preordToPartOrd`,
  `PartOrd.preservesColimits_preordToPartOrd`, `PartOrd.isColimitAntisymColimitCocone`,
  `PartOrd.hasColimits`, `PartOrd.jointly_surjective_of_isColimit`: small cocompleteness of
  `PartOrd` via antisymmetrization and joint surjectivity of colimit cocones.
- `OrderHom.not_exists_retraction_nat_withTop`, `OrderHom.not_exists_retraction_empty_bool`,
  `PartOrd.nontrivial`, `PartOrd.not_le_coprod_inl_inr`: sharpness and nontriviality results.

## References

- J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*,
  Wiley-Interscience, New York, 1990.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN 0-521-78451-4, doi:10.1017/cbo9780511809088.
* Calin Tataru, *Partial orders are the free conservative cocompletion of total orders*,
  arXiv:2404.12924 (2024) (source licensed under CC BY 4.0).

## Tags

order theory, preorders, partial orders, linear orders, colimits, epimorphisms, monomorphisms
-/

public section

open CategoryTheory Limits

universe w v u

section Retractions

namespace OrderHom

section FiniteHelpers

variable {N T : Type*} [LinearOrder N] [Fintype N] [Nonempty N] [LinearOrder T]

private def retractFun (f : N →o T) (t : T) : N :=
  if h : (Finset.univ.filter fun x : N ↦ f x ≤ t).Nonempty then
    (Finset.univ.filter fun x : N ↦ f x ≤ t).max' h
  else
    Finset.univ.min' Finset.univ_nonempty

private def retractAux (f : N →o T) : T →o N where
  toFun := retractFun f
  monotone' t₁ t₂ ht := by
    dsimp only [retractFun]
    have hsub : (Finset.univ.filter fun x : N ↦ f x ≤ t₁) ⊆
        (Finset.univ.filter fun x : N ↦ f x ≤ t₂) := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans ht
    split_ifs with h₁ h₂ h₂
    · exact Finset.le_max' _ _ (hsub (Finset.max'_mem _ h₁))
    · exact False.elim (h₂ (h₁.mono hsub))
    · exact Finset.min'_le _ _ (Finset.mem_univ _)
    · exact le_rfl

private lemma retractAux_apply_self (f : N →o T) (hf : Function.Injective f)
    (x : N) : retractAux f (f x) = x := by
  have hmem : x ∈ (Finset.univ.filter fun y : N ↦ f y ≤ f x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
  have hne : (Finset.univ.filter fun y : N ↦ f y ≤ f x).Nonempty := ⟨x, hmem⟩
  change retractFun f (f x) = x
  dsimp only [retractFun]
  split_ifs
  apply le_antisymm
  · have hmax := Finset.max'_mem _ hne
    rw [Finset.mem_filter] at hmax
    exact (f.monotone.strictMono_of_injective hf).le_iff_le.mp hmax.2
  · exact Finset.le_max' _ _ hmem

end FiniteHelpers

section FiniteNonempty

variable {N T : Type*} [LinearOrder N] [Finite N] [Nonempty N] [LinearOrder T]

/-- Explicit monotone retraction of an injective monotone map `f : N →o T` out of a finite
nonempty linear order `N` into a linear order `T`: maps `t : T` to the maximum `x : N` with
`f x ≤ t`, or the minimum element of `N` when no such `x` exists. -/
noncomputable def retractOfInjective (f : N →o T) : T →o N :=
  let _ := Fintype.ofFinite N
  retractAux f

/-- `OrderHom.retractOfInjective f` is a left inverse to `f` whenever `f` is injective. -/
@[simp]
theorem retractOfInjective_apply_self (f : N →o T) (hf : Function.Injective f) (x : N) :
    retractOfInjective f (f x) = x := by
  let _ := Fintype.ofFinite N
  exact retractAux_apply_self f hf x

/-- Left-inverse composition identity for `OrderHom.retractOfInjective`. -/
@[simp]
theorem retractOfInjective_comp (f : N →o T) (hf : Function.Injective f) :
    (retractOfInjective f).comp f = OrderHom.id := by
  ext x
  exact retractOfInjective_apply_self f hf x

/-- Every injective monotone map `f : N →o T` from a finite nonempty linear order `N` into a
linear order `T` admits a monotone retraction `g : T →o N`. -/
theorem exists_retraction_of_injective (f : N →o T) (hf : Function.Injective f) :
    ∃ g : T →o N, g.comp f = OrderHom.id :=
  ⟨retractOfInjective f, retractOfInjective_comp f hf⟩

end FiniteNonempty

section Sharpness

/-- Negative witness: the canonical embedding `ℕ →o WithTop ℕ` admits no monotone retraction,
showing finiteness of `N` cannot be omitted in `OrderHom.exists_retraction_of_injective`. -/
theorem not_exists_retraction_nat_withTop :
    ¬ ∃ g : WithTop ℕ →o ℕ, g.comp ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.mpr h⟩ =
      OrderHom.id := by
  rintro ⟨g, hg⟩
  have hle : g (↑(g ⊤ + 1) : WithTop ℕ) ≤ g ⊤ := g.monotone le_top
  have hid : g (↑(g ⊤ + 1) : WithTop ℕ) = g ⊤ + 1 := DFunLike.congr_fun hg (g ⊤ + 1)
  omega

/-- Negative witness: `Empty →o Bool` admits no retraction, showing nonemptiness of `N` cannot be
omitted in `OrderHom.exists_retraction_of_injective`. -/
theorem not_exists_retraction_empty_bool :
    ¬ ∃ g : Bool →o Empty, g.comp ⟨Empty.elim, fun x ↦ x.elim⟩ = OrderHom.id := by
  rintro ⟨g, -⟩
  exact Empty.elim (g false)

end Sharpness

end OrderHom

namespace LinOrd

/-- Every injective morphism `f : LinOrd.of N ⟶ T` from a finite nonempty linear order `N`
into a linear order `T : LinOrd.{u}` is split monic in `LinOrd.{u}`. -/
theorem exists_retraction_of_injective {N : Type u} [LinearOrder N] [Finite N] [Nonempty N]
    {T : LinOrd.{u}} (f : LinOrd.of N ⟶ T) (hf : Function.Injective f) :
    ∃ g : T ⟶ LinOrd.of N, f ≫ g = 𝟙 (LinOrd.of N) := by
  obtain ⟨g, hg⟩ := OrderHom.exists_retraction_of_injective f.hom hf
  exact ⟨LinOrd.ofHom g, LinOrd.hom_ext hg⟩

/-- Every injective morphism `f : LinOrd.of N ⟶ T` out of a finite nonempty linear order admits
an `IsSplitMono` structure in `LinOrd.{u}`. -/
theorem exists_isSplitMono_of_injective {N : Type u} [LinearOrder N] [Finite N] [Nonempty N]
    {T : LinOrd.{u}} (f : LinOrd.of N ⟶ T) (hf : Function.Injective f) :
    Nonempty (IsSplitMono f) := by
  obtain ⟨g, hg⟩ := exists_retraction_of_injective f hf
  exact ⟨IsSplitMono.mk' ⟨g, hg⟩⟩

end LinOrd

namespace NonemptyFinLinOrd

/-- Every injective morphism `f : N ⟶ T` in `NonemptyFinLinOrd.{u}` is a split monomorphism. -/
theorem exists_isSplitMono_of_injective {N T : NonemptyFinLinOrd.{u}} (f : N ⟶ T)
    (hf : Function.Injective f) :
    Nonempty (IsSplitMono f) := by
  obtain ⟨g, hg⟩ := OrderHom.exists_retraction_of_injective f.hom.hom hf
  exact ⟨IsSplitMono.mk' ⟨NonemptyFinLinOrd.ofHom g, NonemptyFinLinOrd.hom_ext hg⟩⟩

end NonemptyFinLinOrd

end Retractions

section MonoEpi

private lemma mono_iff_injective_of_const {C : Type*} [Category C] {FC : C → C → Type*}
    {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X Y : C} (f : X ⟶ Y) (pt : C) (p : ToType pt) (constHom : ToType X → (pt ⟶ X))
    (hconst : ∀ x q, constHom x q = x) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, ConcreteCategory.mono_of_injective f⟩
  have hcomp : constHom x₁ ≫ f = constHom x₂ ≫ f :=
    ConcreteCategory.hom_ext _ _ fun q ↦ by
      simp only [ConcreteCategory.comp_apply]
      rw [hconst, hconst, hx]
  have h12 : constHom x₁ = constHom x₂ := (cancel_mono f).mp hcomp
  simpa only [hconst] using ConcreteCategory.congr_hom h12 p

@[instance_reducible]
private def twoDiscreteIndiscretePreorder : Preorder (ULift.{u} Bool) where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

namespace Preord

/-- A morphism `f : X ⟶ Y` in `Preord.{u}` is a monomorphism if and only if its underlying
function is injective. -/
theorem mono_iff_injective {X Y : Preord.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  mono_iff_injective_of_const f (Preord.of (ULift.{u} PUnit)) (ULift.up PUnit.unit)
    (fun x ↦ Preord.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩) (fun _ _ ↦ rfl)

/-- A morphism `f : X ⟶ Y` in `Preord.{u}` is an epimorphism if and only if its underlying
function is surjective. -/
theorem epi_iff_surjective {X Y : Preord.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  classical
  refine ⟨fun _ ↦ ?_, ConcreteCategory.epi_of_surjective f⟩
  by_contra hns
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨m, hm⟩ := hns
  let instPre : Preorder (ULift.{u} Bool) := twoDiscreteIndiscretePreorder
  let Q : Preord.{u} := @Preord.of (ULift.{u} Bool) instPre
  let p₁ : Y ⟶ Q := @Preord.ofHom Y (ULift.{u} Bool) Y.str instPre
    ⟨fun _ ↦ ULift.up false, fun _ _ _ ↦ trivial⟩
  let p₂ : Y ⟶ Q := @Preord.ofHom Y (ULift.{u} Bool) Y.str instPre
    ⟨fun b ↦ ULift.up (decide (b = m)), fun _ _ _ ↦ trivial⟩
  have heq : f ≫ p₁ = f ≫ p₂ := by
    refine Preord.hom_ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    change (ULift.up false : ULift.{u} Bool) = ULift.up (decide (f x = m))
    simp [hm x]
  have hp : p₁ = p₂ := (cancel_epi f).mp heq
  have hpm := congrArg ULift.down (ConcreteCategory.congr_hom hp m)
  change false = decide (m = m) at hpm
  simp at hpm

end Preord

namespace PartOrd

/-- A morphism `f : X ⟶ Y` in `PartOrd.{u}` is a monomorphism if and only if its underlying
function is injective. -/
theorem mono_iff_function_injective {X Y : PartOrd.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  mono_iff_injective_of_const f (PartOrd.of (ULift.{u} PUnit)) (ULift.up PUnit.unit)
    (fun x ↦ PartOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩) (fun _ _ ↦ rfl)

private noncomputable def pointBumpHom {Y : PartOrd.{u}} (m : Y) :
    Y →o ULift.{u} (Fin 3) := by
  classical
  exact
    { toFun := fun b ↦
        if b ≤ m then (if b = m then ULift.up (1 : Fin 3) else ULift.up (0 : Fin 3)) else
          ULift.up (2 : Fin 3)
      monotone' := fun a b hab ↦ by
        dsimp only
        by_cases hbm : b ≤ m
        · have ham : a ≤ m := hab.trans hbm
          by_cases hbeq : b = m <;> by_cases haeq : a = m
          · subst haeq hbeq; simp
          · subst hbeq; simp [ham, haeq, ULift.up_le]
          · exact absurd (le_antisymm hbm (haeq ▸ hab)) hbeq
          · simp [ham, hbm, haeq, hbeq]
        · by_cases ham : a ≤ m
          · by_cases haeq : a = m <;> simp [ham, hbm, haeq, ULift.up_le]
          · simp [ham, hbm] }

private noncomputable def belowTwoHom {Y : PartOrd.{u}} (m : Y) :
    Y →o ULift.{u} (Fin 3) := by
  classical
  exact
    { toFun := fun b ↦ if b ≤ m then ULift.up (0 : Fin 3) else ULift.up (2 : Fin 3)
      monotone' := fun a b hab ↦ by
        dsimp only
        split_ifs with ham hbm hbm
        · exact le_rfl
        · exact ULift.up_le.mpr (by decide : (0 : Fin 3) ≤ 2)
        · exact absurd (hab.trans hbm) ham
        · exact le_rfl }

private lemma pointBumpHom_apply_of_ne {Y : PartOrd.{u}} {m b : Y} (hbm : b ≠ m) :
    pointBumpHom m b =
      let _ := Classical.propDecidable; if b ≤ m then ULift.up (0 : Fin 3) else ULift.up 2 := by
  classical
  change (if b ≤ m then (if b = m then ULift.up (1 : Fin 3) else ULift.up 0) else ULift.up 2) = _
  simp [hbm]

private lemma pointBumpHom_self {Y : PartOrd.{u}} (m : Y) :
    pointBumpHom m m = ULift.up (1 : Fin 3) := by
  classical
  change (if m ≤ m then (if m = m then ULift.up (1 : Fin 3) else ULift.up 0) else ULift.up 2) = _
  simp

private lemma belowTwoHom_self {Y : PartOrd.{u}} (m : Y) :
    belowTwoHom m m = ULift.up (0 : Fin 3) := by
  classical
  change (if m ≤ m then ULift.up (0 : Fin 3) else ULift.up 2) = _
  simp

private lemma belowTwoHom_apply {Y : PartOrd.{u}} (m b : Y) :
    belowTwoHom m b =
      let _ := Classical.propDecidable; if b ≤ m then ULift.up (0 : Fin 3) else ULift.up 2 := rfl

/-- A morphism `f : X ⟶ Y` in `PartOrd.{u}` is an epimorphism if and only if its underlying
function is surjective. -/
theorem epi_iff_function_surjective {X Y : PartOrd.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  classical
  refine ⟨fun _ ↦ ?_, ConcreteCategory.epi_of_surjective f⟩
  by_contra hns
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨m, hm⟩ := hns
  let p₁ : Y ⟶ PartOrd.of (ULift.{u} (Fin 3)) := PartOrd.ofHom (pointBumpHom m)
  let p₂ : Y ⟶ PartOrd.of (ULift.{u} (Fin 3)) := PartOrd.ofHom (belowTwoHom m)
  have heq : f ≫ p₁ = f ≫ p₂ := by
    refine PartOrd.hom_ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    change pointBumpHom m (f x) = belowTwoHom m (f x)
    rw [pointBumpHom_apply_of_ne (hm x), belowTwoHom_apply]
  have hp : p₁ = p₂ := (cancel_epi f).mp heq
  have hpm := congrArg ULift.down (ConcreteCategory.congr_hom hp m)
  change (pointBumpHom m m).down = (belowTwoHom m m).down at hpm
  rw [pointBumpHom_self, belowTwoHom_self] at hpm
  exact absurd hpm (by decide)

end PartOrd

namespace LinOrd

/-- A morphism `f : X ⟶ Y` in `LinOrd.{u}` is a monomorphism if and only if its underlying
function is injective. -/
theorem mono_iff_injective {X Y : LinOrd.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  mono_iff_injective_of_const f (LinOrd.of (ULift.{u} PUnit)) (ULift.up PUnit.unit)
    (fun x ↦ LinOrd.ofHom ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩) (fun _ _ ↦ rfl)

private def ltIndicator {Y : Type u} [LinearOrder Y] (m : Y) : Y →o ULift.{u} (Fin 2) where
  toFun b := if b < m then ULift.up 0 else ULift.up 1
  monotone' _ _ hab := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact False.elim (h₁ (lt_of_le_of_lt hab h₂))
    · exact le_rfl

private def leIndicator {Y : Type u} [LinearOrder Y] (m : Y) : Y →o ULift.{u} (Fin 2) where
  toFun b := if b ≤ m then ULift.up 0 else ULift.up 1
  monotone' _ _ hab := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact False.elim (h₁ (hab.trans h₂))
    · exact le_rfl

private lemma ltIndicator_eq_leIndicator_of_ne {Y : Type u} [LinearOrder Y] {m b : Y}
    (hb : b ≠ m) : ltIndicator m b = leIndicator m b := by
  change (if b < m then ULift.up (0 : Fin 2) else ULift.up 1) =
    (if b ≤ m then ULift.up (0 : Fin 2) else ULift.up 1)
  by_cases hlt : b < m
  · simp [hlt, hlt.le]
  · have hnle : ¬ b ≤ m := fun hle ↦ hb (eq_of_le_of_not_lt hle hlt)
    simp [hlt, hnle]

private lemma ltIndicator_self {Y : Type u} [LinearOrder Y] (m : Y) :
    ltIndicator m m = ULift.up (1 : Fin 2) := by
  change (if m < m then ULift.up (0 : Fin 2) else ULift.up 1) = _
  simp

private lemma leIndicator_self {Y : Type u} [LinearOrder Y] (m : Y) :
    leIndicator m m = ULift.up (0 : Fin 2) := by
  change (if m ≤ m then ULift.up (0 : Fin 2) else ULift.up 1) = _
  simp

/-- A morphism `f : X ⟶ Y` in `LinOrd.{u}` is an epimorphism if and only if its underlying
function is surjective. -/
theorem epi_iff_surjective {X Y : LinOrd.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun _ ↦ ?_, ConcreteCategory.epi_of_surjective f⟩
  by_contra hns
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨m, hm⟩ := hns
  let p₁ : Y ⟶ LinOrd.of (ULift.{u} (Fin 2)) := LinOrd.ofHom (ltIndicator m)
  let p₂ : Y ⟶ LinOrd.of (ULift.{u} (Fin 2)) := LinOrd.ofHom (leIndicator m)
  have heq : f ≫ p₁ = f ≫ p₂ := by
    refine LinOrd.hom_ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    exact ltIndicator_eq_leIndicator_of_ne (hm x)
  have hp : p₁ = p₂ := (cancel_epi f).mp heq
  have hpm := congrArg ULift.down (ConcreteCategory.congr_hom hp m)
  change (ltIndicator m m).down = (leIndicator m m).down at hpm
  rw [ltIndicator_self, leIndicator_self] at hpm
  exact absurd hpm (by decide)

end LinOrd

end MonoEpi

section PreordColimits

namespace Preord

section Diagram

variable {J : Type w} [Category.{v} J] [Small.{u} J] (D : J ⥤ Preord.{u})

/-- One-step preorder relation on the underlying set colimit `colimit (D ⋙ forget Preord.{u})`
induced by inequalities `a ≤ b` inside the diagram objects `D.obj j`. -/
@[expose]
def ColimitRel (x y : colimit (D ⋙ forget Preord.{u})) : Prop :=
  ∃ (j : J) (a b : D.obj j), a ≤ b ∧
    colimit.ι (D ⋙ forget Preord.{u}) j a = x ∧
    colimit.ι (D ⋙ forget Preord.{u}) j b = y

/-- Definitional unfolding of `Preord.ColimitRel`. -/
theorem colimitRel_def (x y : colimit (D ⋙ forget Preord.{u})) :
    ColimitRel D x y = ∃ (j : J) (a b : D.obj j), a ≤ b ∧
      colimit.ι (D ⋙ forget Preord.{u}) j a = x ∧
      colimit.ι (D ⋙ forget Preord.{u}) j b = y :=
  (rfl)

/-- Characterization of `Preord.ColimitRel`. -/
@[simp, grind =]
theorem colimitRel_iff (x y : colimit (D ⋙ forget Preord.{u})) :
    ColimitRel D x y ↔ ∃ (j : J) (a b : D.obj j), a ≤ b ∧
      colimit.ι (D ⋙ forget Preord.{u}) j a = x ∧
      colimit.ι (D ⋙ forget Preord.{u}) j b = y :=
  Iff.rfl

/-- Concrete colimit carrier for a diagram `D : J ⥤ Preord.{u}` with `[Small.{u} J]`, wrapping
`colimit (D ⋙ forget Preord.{u})` with the smallest preorder making all cocone maps monotone. -/
@[ext]
structure ColimitCarrier where
  /-- Underlying point in the set-level colimit `colimit (D ⋙ forget Preord.{u})`. -/
  val : colimit (D ⋙ forget Preord.{u})

namespace ColimitCarrier

variable {D}

/-- `Preorder` structure on `Preord.ColimitCarrier D` generated by `Preord.ColimitRel D`. -/
@[expose, instance_reducible]
def instPreorder : Preorder (ColimitCarrier D) where
  le x y := Relation.ReflTransGen (ColimitRel D) x.val y.val
  lt x y := Relation.ReflTransGen (ColimitRel D) x.val y.val ∧
    ¬ Relation.ReflTransGen (ColimitRel D) y.val x.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  lt_iff_le_not_ge _ _ := Iff.rfl

attribute [instance] instPreorder

/-- Unfolding characterization of `≤` on `Preord.ColimitCarrier D`. -/
@[simp, grind =]
theorem le_iff (x y : ColimitCarrier D) :
    x ≤ y ↔ Relation.ReflTransGen (ColimitRel D) x.val y.val :=
  Iff.rfl

/-- Equivalence between `Preord.ColimitCarrier D` and `colimit (D ⋙ forget Preord.{u})`. -/
@[expose, simps]
def equivColimit : ColimitCarrier D ≃ colimit (D ⋙ forget Preord.{u}) where
  toFun := ColimitCarrier.val
  invFun := ColimitCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

end ColimitCarrier

/-- Canonical colimit cocone for `D : J ⥤ Preord.{u}` when `[Small.{u} J]`. -/
@[expose]
noncomputable def colimitCocone : Cocone D where
  pt := Preord.of (ColimitCarrier D)
  ι :=
    { app j := Preord.ofHom
        ⟨fun a ↦ ⟨colimit.ι (D ⋙ forget Preord.{u}) j a⟩,
          fun a b hab ↦ Relation.ReflTransGen.single ⟨j, a, b, hab, rfl, rfl⟩⟩
      naturality {j₁ j₂} f := by
        ext a
        exact congrArg ColimitCarrier.mk
          (ConcreteCategory.congr_hom (colimit.w (D ⋙ forget Preord.{u}) f) a) }

/-- Underlying `val` of a cocone leg of `Preord.colimitCocone D`. -/
theorem colimitCocone_ι_app_val (j : J) (a : D.obj j) :
    ((colimitCocone D).ι.app j a : ColimitCarrier D).val =
      colimit.ι (D ⋙ forget Preord.{u}) j a :=
  (rfl)

private noncomputable def colimitDescFun (s : Cocone D) :
    colimit (D ⋙ forget Preord.{u}) → s.pt :=
  colimit.desc (D ⋙ forget Preord.{u}) ((forget Preord.{u}).mapCocone s)

private lemma colimitDesc_monotone (s : Cocone D) {u v : colimit (D ⋙ forget Preord.{u})}
    (huv : Relation.ReflTransGen (ColimitRel D) u v) :
    colimitDescFun D s u ≤ colimitDescFun D s v := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | @head a b hab _ ih =>
    rcases hab with ⟨j, x₀, y₀, hxy₀, rfl, rfl⟩
    have h1 : colimitDescFun D s (colimit.ι (D ⋙ forget Preord.{u}) j x₀) = s.ι.app j x₀ :=
      ConcreteCategory.congr_hom (colimit.ι_desc ((forget Preord.{u}).mapCocone s) j) x₀
    have h2 : colimitDescFun D s (colimit.ι (D ⋙ forget Preord.{u}) j y₀) = s.ι.app j y₀ :=
      ConcreteCategory.congr_hom (colimit.ι_desc ((forget Preord.{u}).mapCocone s) j) y₀
    have hmono : (s.ι.app j x₀ : s.pt) ≤ s.ι.app j y₀ := (s.ι.app j).hom.monotone hxy₀
    rw [← h1, ← h2] at hmono
    exact hmono.trans ih

/-- Universal property of `Preord.colimitCocone D`. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone D) where
  desc s := Preord.ofHom
    { toFun := fun x ↦ colimitDescFun D s x.val
      monotone' := fun _ _ hxy ↦ colimitDesc_monotone D s hxy }
  fac s j := by
    ext a
    exact ConcreteCategory.congr_hom (colimit.ι_desc ((forget Preord.{u}).mapCocone s) j) a
  uniq s m hm := by
    refine Preord.hom_ext (OrderHom.ext _ _ (funext fun x ↦ ?_))
    let g : colimit (D ⋙ forget Preord.{u}) ⟶ (forget Preord.{u}).obj s.pt :=
      TypeCat.ofHom fun y ↦ (m ⟨y⟩ : s.pt)
    have hdesc : g = colimit.desc (D ⋙ forget Preord.{u}) ((forget Preord.{u}).mapCocone s) := by
      refine colimit.hom_ext fun j ↦ ?_
      ext a
      exact (ConcreteCategory.congr_hom (hm j) a).trans
        (ConcreteCategory.congr_hom (colimit.ι_desc ((forget Preord.{u}).mapCocone s) j) a).symm
    exact ConcreteCategory.congr_hom hdesc x.val

end Diagram

/-- `Preord.{u}` has colimits of every shape `J` with `[Small.{u} J]`. -/
theorem hasColimitsOfShape (J : Type w) [Category.{v} J] [Small.{u} J] :
    HasColimitsOfShape J Preord.{u} :=
  ⟨fun D ↦ ⟨⟨colimitCocone D, isColimitColimitCocone D⟩⟩⟩

/-- `Preord.{u}` has all colimits of size `{v, w}` whenever `[UnivLE.{w, u}]`. -/
theorem hasColimitsOfSize [UnivLE.{w, u}] : HasColimitsOfSize.{v, w} Preord.{u} :=
  ⟨fun J _ ↦ hasColimitsOfShape J⟩

/-- `Preord.{u}` has all small colimits (`HasColimits`). -/
theorem hasColimits : HasColimits Preord.{u} :=
  hasColimitsOfSize.{u, u, u}

/-- The forgetful functor `forget Preord.{u} : Preord.{u} ⥤ Type u` preserves colimits of shape `J`
for every `[Small.{u} J]`. -/
theorem preservesColimitsOfShape_forget (J : Type w) [Category.{v} J] [Small.{u} J] :
    PreservesColimitsOfShape J (forget Preord.{u}) where
  preservesColimit {D} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D) (by
      refine IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ forget Preord.{u})) ?_
      refine Cocone.ext (Equiv.toIso (ColimitCarrier.equivColimit).symm) fun j ↦ ?_
      ext a
      rfl)

/-- The forgetful functor `forget Preord.{u}` preserves small colimits. -/
theorem preservesColimits_forget [UnivLE.{w, u}] :
    PreservesColimitsOfSize.{v, w} (forget Preord.{u}) where
  preservesColimitsOfShape := preservesColimitsOfShape_forget _

/-- Every colimit cocone in `Preord.{u}` has jointly surjective legs. -/
theorem jointly_surjective_of_isColimit {J : Type w} [Category.{v} J] [Small.{u} J]
    {D : J ⥤ Preord.{u}} {c : Cocone D} (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : D.obj j), c.ι.app j y = x := by
  let _ : PreservesColimitsOfShape J (forget Preord.{u}) := preservesColimitsOfShape_forget J
  have hcol : IsColimit ((forget Preord.{u}).mapCocone c) := isColimitOfPreserves (forget _) hc
  exact Types.jointly_surjective_of_isColimit hcol x

end Preord

end PreordColimits

section PartOrdColimits

namespace PartOrd

/-- The forgetful functor `forget₂ PartOrd.{u} Preord.{u}` is full. -/
theorem full_forget₂_preord : (forget₂ PartOrd.{u} Preord.{u}).Full where
  map_surjective f := ⟨PartOrd.ofHom f.hom, rfl⟩

/-- The forgetful functor `forget₂ PartOrd.{u} Preord.{u}` is faithful. -/
theorem faithful_forget₂_preord : (forget₂ PartOrd.{u} Preord.{u}).Faithful where
  map_injective h := PartOrd.hom_ext (congrArg Preord.Hom.hom h)

/-- Canonical order-preserving bijection from `P : PartOrd.{u}` into its antisymmetrization
`preordToPartOrd.obj ((forget₂ PartOrd Preord).obj P)`, inverse to the counit of
`preordToPartOrdForgetAdjunction`. -/
@[expose]
def toPreordToPartOrd (P : PartOrd.{u}) :
    P ⟶ preordToPartOrd.{u}.obj ((forget₂ PartOrd.{u} Preord.{u}).obj P) :=
  PartOrd.ofHom
    { toFun := fun x ↦ toAntisymmetrization (· ≤ ·) x
      monotone' := fun _ _ h ↦ toAntisymmetrization_mono h }

/-- Every counit component of `preordToPartOrdForgetAdjunction.{u}` is an isomorphism. -/
theorem isIso_counit_preordToPartOrd (P : PartOrd.{u}) :
    IsIso (preordToPartOrdForgetAdjunction.{u}.counit.app P) := by
  refine ⟨toPreordToPartOrd P, ?_, ?_⟩
  · ext x
    induction x using Quotient.inductionOn with | _ a =>
    rfl
  · ext x
    rfl

/-- Naturality of `PartOrd.toPreordToPartOrd`. -/
@[reassoc]
lemma toPreordToPartOrd_naturality {P Q : PartOrd.{u}} (f : P ⟶ Q) :
    f ≫ toPreordToPartOrd Q =
      toPreordToPartOrd P ≫ preordToPartOrd.{u}.map ((forget₂ PartOrd.{u} Preord.{u}).map f) := by
  ext x
  rfl

/-- `preordToPartOrd` is a left adjoint (from `preordToPartOrdForgetAdjunction`). -/
theorem isLeftAdjoint_preordToPartOrd : preordToPartOrd.{u}.IsLeftAdjoint :=
  preordToPartOrdForgetAdjunction.isLeftAdjoint

/-- `preordToPartOrd` preserves all colimits. -/
theorem preservesColimits_preordToPartOrd :
    PreservesColimitsOfSize.{v, w} preordToPartOrd.{u} :=
  preordToPartOrdForgetAdjunction.{u}.leftAdjoint_preservesColimits

/-- Canonical colimit cocone for a diagram `D : J ⥤ PartOrd.{u}` with `[Small.{u} J]`,
constructed as the antisymmetrization of the `Preord` colimit cocone. -/
@[expose]
noncomputable def antisymColimitCocone {J : Type w} [Category.{v} J] [Small.{u} J]
    (D : J ⥤ PartOrd.{u}) : Cocone D where
  pt := preordToPartOrd.{u}.obj (Preord.colimitCocone (D ⋙ forget₂ PartOrd.{u} Preord.{u})).pt
  ι :=
    { app j := toPreordToPartOrd (D.obj j) ≫
        preordToPartOrd.{u}.map ((Preord.colimitCocone
          (D ⋙ forget₂ PartOrd.{u} Preord.{u})).ι.app j)
      naturality {j₁ j₂} f := by
        dsimp
        rw [Category.comp_id, toPreordToPartOrd_naturality_assoc]
        congr 1
        exact (preordToPartOrd.{u}.mapCocone
          (Preord.colimitCocone (D ⋙ forget₂ PartOrd.{u} Preord.{u}))).w f }

private def liftAntisymCocone {J : Type w} [Category.{v} J] (D : J ⥤ PartOrd.{u})
    (s : Cocone D) :
    Cocone ((D ⋙ forget₂ PartOrd.{u} Preord.{u}) ⋙ preordToPartOrd.{u}) where
  pt := s.pt
  ι :=
    { app j := preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫ s.ι.app j
      naturality {j₁ j₂} f := by
        have hnat := preordToPartOrdForgetAdjunction.{u}.counit.naturality (D.map f)
        have hw := s.w f
        dsimp at hnat hw ⊢
        rw [Category.comp_id]
        change (preordToPartOrd.{u}.map ((forget₂ PartOrd.{u} Preord.{u}).map (D.map f)) ≫
          preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j₂)) ≫ s.ι.app j₂ = _
        rw [hnat, Category.assoc, hw] }

/-- Universal property of `PartOrd.antisymColimitCocone D`. -/
noncomputable def isColimitAntisymColimitCocone {J : Type w} [Category.{v} J] [Small.{u} J]
    (D : J ⥤ PartOrd.{u}) : IsColimit (antisymColimitCocone D) := by
  let _ : PreservesColimitsOfSize.{v, w} preordToPartOrd.{u} := preservesColimits_preordToPartOrd
  let Dp := D ⋙ forget₂ PartOrd.{u} Preord.{u}
  have hc : IsColimit (preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)) :=
    isColimitOfPreserves preordToPartOrd.{u} (Preord.isColimitColimitCocone Dp)
  have hcomp_iso (j : J) :
      toPreordToPartOrd (D.obj j) ≫
        preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) = 𝟙 (D.obj j) := by
    ext x
    rfl
  have hcomp_iso' (j : J) :
      preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫
        toPreordToPartOrd (D.obj j) = 𝟙 _ := by
    ext x
    induction x using Quotient.inductionOn with | _ a =>
    rfl
  refine
    { desc := fun s ↦ hc.desc (liftAntisymCocone D s)
      fac := fun s j ↦ by
        have hfac := hc.fac (liftAntisymCocone D s) j
        change (toPreordToPartOrd (D.obj j) ≫
          (preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)).ι.app j) ≫
            hc.desc (liftAntisymCocone D s) = s.ι.app j
        rw [Category.assoc, hfac]
        dsimp [liftAntisymCocone]
        rw [← Category.assoc, hcomp_iso, Category.id_comp]
      uniq := fun s m hm ↦ by
        refine hc.uniq (liftAntisymCocone D s) m fun j ↦ ?_
        have hhm : toPreordToPartOrd (D.obj j) ≫
            ((preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)).ι.app j ≫ m) =
              s.ι.app j :=
          (Category.assoc _ _ _).symm.trans (hm j)
        dsimp [liftAntisymCocone]
        calc
          (preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)).ι.app j ≫ m
              = (preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫
                  toPreordToPartOrd (D.obj j)) ≫
                  ((preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)).ι.app j ≫ m) := by
                rw [hcomp_iso', Category.id_comp]
          _ = preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫
                (toPreordToPartOrd (D.obj j) ≫
                  ((preordToPartOrd.{u}.mapCocone (Preord.colimitCocone Dp)).ι.app j ≫ m)) :=
                Category.assoc _ _ _
          _ = preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫ s.ι.app j :=
                congrArg (preordToPartOrdForgetAdjunction.{u}.counit.app (D.obj j) ≫ ·) hhm }

/-- `PartOrd.{u}` has colimits of every shape `J` with `[Small.{u} J]`. -/
theorem hasColimitsOfShape (J : Type w) [Category.{v} J] [Small.{u} J] :
    HasColimitsOfShape J PartOrd.{u} :=
  ⟨fun D ↦ ⟨⟨antisymColimitCocone D, isColimitAntisymColimitCocone D⟩⟩⟩

/-- `PartOrd.{u}` has all colimits of size `{v, w}` whenever `[UnivLE.{w, u}]`. -/
theorem hasColimitsOfSize [UnivLE.{w, u}] : HasColimitsOfSize.{v, w} PartOrd.{u} :=
  ⟨fun J _ ↦ hasColimitsOfShape J⟩

/-- `PartOrd.{u}` has all small colimits (`HasColimits`). -/
theorem hasColimits : HasColimits PartOrd.{u} :=
  hasColimitsOfSize.{u, u, u}

/-- Every colimit cocone in `PartOrd.{u}` has jointly surjective legs. -/
theorem jointly_surjective_of_isColimit {J : Type w} [Category.{v} J] [Small.{u} J]
    {D : J ⥤ PartOrd.{u}} {c : Cocone D} (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : D.obj j), c.ι.app j y = x := by
  let e := (isColimitAntisymColimitCocone D).coconePointUniqueUpToIso hc
  let x₀ : Antisymmetrization (Preord.colimitCocone (D ⋙ forget₂ PartOrd.{u} Preord.{u})).pt
      (· ≤ ·) := e.inv x
  let u := Quotient.out x₀
  obtain ⟨j, y₀, hy₀⟩ := Preord.jointly_surjective_of_isColimit
    (Preord.isColimitColimitCocone (D ⋙ forget₂ PartOrd.{u} Preord.{u})) u
  refine ⟨j, y₀, ?_⟩
  have hfac := ConcreteCategory.congr_hom
    ((isColimitAntisymColimitCocone D).comp_coconePointUniqueUpToIso_hom hc j) y₀
  simp only [PartOrd.comp_apply] at hfac
  have hpre : (antisymColimitCocone D).ι.app j y₀ =
      toAntisymmetrization (· ≤ ·)
        ((Preord.colimitCocone (D ⋙ forget₂ PartOrd.{u} Preord.{u})).ι.app j y₀) := rfl
  rw [← hfac, hpre, hy₀]
  change e.hom (Quotient.mk'' u) = x
  rw [Quotient.out_eq' x₀]
  exact ConcreteCategory.congr_hom e.inv_hom_id x

end PartOrd

end PartOrdColimits

section Witnesses

namespace PartOrd

/-- Nontriviality witness: `PartOrd.{u}` is nontrivial (`PUnit` and `Bool` are non-isomorphic). -/
theorem nontrivial : Nontrivial PartOrd.{u} :=
  ⟨PartOrd.of (ULift.{u} PUnit), PartOrd.of (ULift.{u} Bool), fun h ↦ by
    let _ : Subsingleton (PartOrd.of (ULift.{u} Bool)) :=
      h ▸ (inferInstance : Subsingleton (PartOrd.of (ULift.{u} PUnit)))
    exact Bool.false_ne_true
      (congrArg ULift.down (Subsingleton.elim (ULift.up false) (ULift.up true)))⟩

/-- Concrete coproduct witness in `PartOrd.{u}`: the binary coproduct `∐` of two singletons
`PUnit` is nontrivial and order-isomorphic to a two-element discrete poset (`(false : Bool)` and
`(true : Bool)` are incomparable in the coproduct, unlike in `LinOrd`). -/
theorem not_le_coprod_inl_inr :
    have : HasColimitsOfShape (Discrete (Fin 2)) PartOrd.{u} :=
      hasColimitsOfShape.{0, 0, u} (Discrete (Fin 2))
    let X : Fin 2 → PartOrd.{u} := fun _ ↦ PartOrd.of (ULift.{u} PUnit)
    ¬ (Sigma.ι X 0 (ULift.up PUnit.unit) ≤ Sigma.ι X 1 (ULift.up PUnit.unit)) := by
  intro _ X hle
  let c : Cofan X := Cofan.mk (PartOrd.of (ULift.{u} Bool)) fun i ↦
    if i = 0 then PartOrd.ofHom ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ le_rfl⟩
    else PartOrd.ofHom ⟨fun _ ↦ ULift.up false, fun _ _ _ ↦ le_rfl⟩
  let desc := (colimit.isColimit (Discrete.functor X)).desc c
  have hmono := desc.hom.monotone hle
  have h0 : desc (Sigma.ι X 0 (ULift.up PUnit.unit)) = ULift.up true :=
    ConcreteCategory.congr_hom (colimit.ι_desc c ⟨0⟩) (ULift.up PUnit.unit)
  have h1 : desc (Sigma.ι X 1 (ULift.up PUnit.unit)) = ULift.up false :=
    ConcreteCategory.congr_hom (colimit.ι_desc c ⟨1⟩) (ULift.up PUnit.unit)
  rw [h0, h1] at hmono
  have htf : (true : Bool) ≤ false := hmono
  exact absurd htf (by decide)

end PartOrd

end Witnesses
