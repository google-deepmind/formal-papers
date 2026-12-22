module

public import PaperLib.CategoryTheory.Monoidal.Hopf.ModuleAlgebra

/-!
# Left Adjoint Action of a Hopf Object

This module constructs the left adjoint action of a Hopf object `H` on itself in a braided
monoidal category and proves that it turns `H` into a left `H`-module algebra and preserves the
counit:

1. `CategoryTheory.HopfObj.adjointAction`: the adjoint action morphism
   `φ_H^ad : H ⊗ H ⟶ H`, together with `CategoryTheory.HopfObj.adjointAction_def`.
2. `CategoryTheory.HopfObj.adjointModObj`: the left `H`-module structure on `H`, with
   `CategoryTheory.HopfObj.adjointModObj_smul`.
3. `CategoryTheory.HopfObj.isLeftModAlgebra_adjointModObj`: `H` equipped with `adjointModObj H` is
   a left `H`-module algebra.
4. `CategoryTheory.HopfObj.adjointAction_counit`: counit compatibility of `adjointAction H`.

## Main declarations

* `CategoryTheory.HopfObj.adjointAction`, `CategoryTheory.HopfObj.adjointAction_def`,
  `CategoryTheory.HopfObj.adjointModObj`, `CategoryTheory.HopfObj.adjointModObj_smul`,
  `CategoryTheory.HopfObj.isLeftModAlgebra_adjointModObj`,
  `CategoryTheory.HopfObj.adjointAction_counit`.

## References

* Ramón González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, *On modules over a
  Hopf brace*, arXiv:2603.22932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

namespace HopfObj

section BraidedAdjoint

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]

/-- The left adjoint action `φ_H^ad : H ⊗ H ⟶ H` of a Hopf object `H` on itself, given in
Sweedler notation by `h ▷ x = ∑ h_{(1)} x 𝒮(h_{(2)})`. -/
def adjointAction (H : C) [HopfObj H] : H ⊗ H ⟶ H :=
  (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
    (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]

/-- Definitional expansion of `HopfObj.adjointAction H`. -/
lemma adjointAction_def (H : C) [HopfObj H] :
    adjointAction H =
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H] := rfl

private lemma adjointAction_one_smul (H : C) [HopfObj H] :
    η[H] ▷ H ≫ adjointAction H = (λ_ H).hom := by
  rw [adjointAction, ← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc]
  have h1 :
      ((η[H] ⊗ₘ η[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv =
        (α_ (𝟙_ C) (𝟙_ C) H).hom ≫ (𝟙 (𝟙_ C) ⊗ₘ (β_ (𝟙_ C) H).hom) ≫
          (α_ (𝟙_ C) H (𝟙_ C)).inv ≫ ((η[H] ▷ H) ⊗ₘ η[H]) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BraidedCategory.braiding_naturality_left, ← Category.id_comp η[H],
      ← tensorHom_comp_tensorHom_assoc, Category.id_comp, ← id_tensorHom H η[H],
      associator_inv_naturality, tensorHom_id]
  rw [reassoc_of% h1, tensorHom_comp_tensorHom_assoc, MonObj.one_mul, HopfObj.one_antipode,
    tensorHom_def_assoc ((λ_ H).hom) η[H], MonObj.mul_one]
  simp only [braiding_tensorUnit_left]
  monoidal

private lemma adjointAction_mul_smul_braid (H : C) :
    ((tensorμ H H H H ▷ H) ≫ (α_ (H ⊗ H) (H ⊗ H) H).hom ≫
        ((H ⊗ H) ◁ (β_ (H ⊗ H) H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv ≫
        (((H ⊗ H) ⊗ H) ◁ (β_ H H).hom)) =
      (α_ (H ⊗ H) (H ⊗ H) H).hom ≫ ((H ⊗ H) ◁ (α_ H H H).hom) ≫
        ((H ⊗ H) ◁ (H ◁ (β_ H H).hom)) ≫ ((H ⊗ H) ◁ (α_ H H H).inv) ≫
        (α_ H H ((H ⊗ H) ⊗ H)).hom ≫ (H ◁ (β_ H ((H ⊗ H) ⊗ H)).hom) ≫
        (α_ H ((H ⊗ H) ⊗ H) H).inv ≫ ((α_ H (H ⊗ H) H).inv ▷ H) ≫
        (((α_ H H H).inv ▷ H) ▷ H) ≫ (α_ ((H ⊗ H) ⊗ H) H H).hom := by
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫
        (((H ◁ (β_ H H).hom) ▷ (H ⊗ H)) ≫ ((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom)) ⊗≫
          (H ⊗ H) ◁ (β_ H H).hom ▷ H ⊗≫
            (((H ⊗ H) ⊗ H) ◁ (β_ H H).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫
        (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ≫ ((H ◁ (β_ H H).hom) ▷ (H ⊗ H))) ⊗≫
          (H ⊗ H) ◁ (β_ H H).hom ▷ H ⊗≫
            (((H ⊗ H) ⊗ H) ◁ (β_ H H).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

private lemma adjointAction_mul_smul_lhs (H : C) [HopfObj H] :
    μ[H] ▷ H ≫ adjointAction H =
      ((Δ[H] ⊗ₘ Δ[H]) ▷ H) ≫ (tensorμ H H H H ▷ H) ≫ (α_ (H ⊗ H) (H ⊗ H) H).hom ≫
        ((H ⊗ H) ◁ (β_ (H ⊗ H) H).hom) ≫ (α_ (H ⊗ H) H (H ⊗ H)).inv ≫
        (((H ⊗ H) ⊗ H) ◁ (β_ H H).hom) ≫ (α_ ((H ⊗ H) ⊗ H) H H).inv ≫
        (((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫ ((H ◁ 𝒮[H]) ▷ H) ≫
        (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
  rw [adjointAction, ← comp_whiskerRight_assoc, BimonObj.mul_comul, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc]
  have hpush :
      (((μ[H] ⊗ₘ μ[H]) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
          (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) =
        (α_ (H ⊗ H) (H ⊗ H) H).hom ≫ ((H ⊗ H) ◁ (β_ (H ⊗ H) H).hom) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).inv ≫ (((H ⊗ H) ⊗ H) ◁ (β_ H H).hom) ≫
          (α_ ((H ⊗ H) ⊗ H) H H).inv ≫
          (((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫ ((H ◁ 𝒮[H]) ▷ H) ≫
          (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BraidedCategory.braiding_naturality_left, ← Category.id_comp μ[H],
      ← tensorHom_comp_tensorHom_assoc, Category.id_comp, ← id_tensorHom H μ[H],
      associator_inv_naturality_assoc, tensorHom_id, tensorHom_comp_tensorHom_assoc,
      HopfObj.mul_antipode]
    have hsplit :
        ((μ[H] ▷ H ≫ μ[H]) ⊗ₘ ((𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ[H])) ≫ μ[H] =
          ((H ⊗ H) ⊗ H) ◁ (β_ H H).hom ≫ ((μ[H] ▷ H ≫ μ[H]) ⊗ₘ (𝒮[H] ⊗ₘ 𝒮[H])) ≫
            (H ◁ μ[H]) ≫ μ[H] := by
      rw [← Category.assoc (𝒮[H] ⊗ₘ 𝒮[H]), BraidedCategory.braiding_naturality,
        Category.assoc (β_ H H).hom, ← Category.id_comp (μ[H] ▷ H ≫ μ[H]),
        ← tensorHom_comp_tensorHom, Category.id_comp,
        ← Category.comp_id (μ[H] ▷ H ≫ μ[H]), ← tensorHom_comp_tensorHom, Category.comp_id,
        id_tensorHom, id_tensorHom, Category.assoc, Category.assoc]
    rw [hsplit, id_tensorHom]
    have hmul5 :
        ((α_ ((H ⊗ H) ⊗ H) H H).hom ≫ (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ (𝒮[H] ⊗ₘ 𝒮[H])) ≫
            (H ◁ μ[H]) ≫ μ[H]) =
          (((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫ ((H ◁ 𝒮[H]) ▷ H) ≫
            (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
      have hpull :
          (α_ ((H ⊗ H) ⊗ H) H H).hom ≫ (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ (𝒮[H] ▷ H)) =
            ((((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫ ((H ◁ 𝒮[H]) ▷ H)) ≫
              (α_ H H H).hom := by
        rw [← tensorHom_id 𝒮[H] H, ← associator_naturality, tensorHom_id, tensorHom_def]
        simp only [comp_whiskerRight, Category.assoc]
      have hss :
          (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ (𝒮[H] ⊗ₘ 𝒮[H])) =
            (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ (𝒮[H] ▷ H)) ≫ (H ◁ (H ◁ 𝒮[H])) := by
        rw [tensorHom_def 𝒮[H] 𝒮[H]]
        nth_rw 1 [← Category.comp_id (μ[H] ▷ H ≫ μ[H])]
        rw [← tensorHom_comp_tensorHom]
        simp only [id_tensorHom]
      rw [hss, Category.assoc, reassoc_of% hpull, MonObj.mul_assoc_flip,
        ← Category.assoc (α_ H H H).hom, ← associator_naturality_right,
        Category.assoc ((H ⊗ H) ◁ 𝒮[H]), Iso.hom_inv_id_assoc,
        ← Category.assoc (μ[H] ▷ H), ← whisker_exchange]
      simp only [Category.assoc]
    have hmul5' := congrArg ((α_ ((H ⊗ H) ⊗ H) H H).inv ≫ ·) hmul5
    simp only [Iso.inv_hom_id_assoc] at hmul5'
    rw [hmul5']
  rw [hpush]

private lemma adjointAction_mul_smul (H : C) [HopfObj H] :
    μ[H] ▷ H ≫ adjointAction H =
      (α_ H H H).hom ≫ (H ◁ adjointAction H) ≫ adjointAction H := by
  have hcomul :
      (α_ H H H).hom ≫ (H ◁ (Δ[H] ▷ H)) ≫ (Δ[H] ▷ ((H ⊗ H) ⊗ H)) =
        ((Δ[H] ⊗ₘ Δ[H]) ▷ H) ≫ (α_ (H ⊗ H) (H ⊗ H) H).hom := by
    rw [← tensorHom_id (Δ[H] ⊗ₘ Δ[H]) H, associator_naturality, tensorHom_id, tensorHom_def,
      ← whisker_exchange]
  have hslide :
      ∀ (f : (H ⊗ H) ⊗ H ⟶ H),
        ((H ⊗ H) ◁ f) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
            (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H] =
          (α_ H H ((H ⊗ H) ⊗ H)).hom ≫ (H ◁ (β_ H ((H ⊗ H) ⊗ H)).hom) ≫
            (α_ H ((H ⊗ H) ⊗ H) H).inv ≫ (((H ◁ f) ≫ μ[H]) ⊗ₘ 𝒮[H]) ≫ μ[H] := by
    intro f
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← tensorHom_id (H ◁ f) H,
      ← Category.id_comp 𝒮[H], tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have hmulR :
      ((((H ◁ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) ≫ μ[H]) ⊗ₘ 𝒮[H]) ≫ μ[H]) =
        ((α_ H (H ⊗ H) H).inv ▷ H) ≫ (((α_ H H H).inv ▷ H) ▷ H) ≫
          (((μ[H] ▷ H) ▷ H) ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫ ((H ◁ 𝒮[H]) ▷ H) ≫
          (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
    have hinner :
        (H ◁ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) ≫ μ[H] =
          (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) ≫ ((μ[H] ▷ H) ▷ H) ≫
            (μ[H] ▷ H) ≫ ((H ◁ 𝒮[H]) ≫ μ[H]) := by
      rw [tensorHom_def, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        MonObj.mul_assoc_flip, associator_inv_naturality_right_assoc,
        associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, MonObj.mul_assoc_flip]
      simp only [comp_whiskerRight, Category.assoc]
    rw [tensorHom_def _ 𝒮[H], hinner]
    simp only [comp_whiskerRight, Category.assoc]
  rw [adjointAction_mul_smul_lhs, reassoc_of% (adjointAction_mul_smul_braid H),
    Iso.hom_inv_id_assoc]
  have hswap :
      (H ◁ ((Δ[H] ▷ H) ≫ (((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv) ≫
          ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])))) ≫ (Δ[H] ▷ H) =
        (H ◁ (Δ[H] ▷ H)) ≫ (Δ[H] ▷ ((H ⊗ H) ⊗ H)) ≫
          ((H ⊗ H) ◁ ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) ≫
          ((H ⊗ H) ◁ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange, whiskerLeft_comp,
      whiskerLeft_comp, Category.assoc]
  have hswap' :
      (H ◁ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫
          (μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) ≫ Δ[H] ▷ H =
        (H ◁ (Δ[H] ▷ H)) ≫ (Δ[H] ▷ ((H ⊗ H) ⊗ H)) ≫
          ((H ⊗ H) ◁ ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) ≫
          ((H ⊗ H) ◁ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
    simpa only [Category.assoc] using hswap
  rw [adjointAction, reassoc_of% hswap', reassoc_of% hcomul,
    hslide ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]), hmulR]
  simp only [whiskerLeft_comp, Category.assoc]

/-- Equip a Hopf object `H` in a braided monoidal category `C` with its left adjoint module
structure `adjointModObj H`. -/
@[instance_reducible]
def adjointModObj (H : C) [HopfObj H] : ModObj H H where
  smul := adjointAction H
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    exact adjointAction_one_smul H
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso]
    exact adjointAction_mul_smul H

/-- The underlying action morphism of `HopfObj.adjointModObj H` is `HopfObj.adjointAction H`. -/
@[simp]
lemma adjointModObj_smul (H : C) [HopfObj H] :
    (adjointModObj H).smul = adjointAction H := rfl

private lemma adjointAction_smul_mul_lhs (H : C) [HopfObj H] :
    H ◁ μ[H] ≫ adjointAction H =
      (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
        (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) ≫
        ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
  rw [adjointAction, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, tensorHom_def μ[H] 𝒮[H],
    ← Category.assoc ((H ◁ μ[H]) ▷ H), ← comp_whiskerRight_assoc, MonObj.mul_assoc_flip]
  simp only [comp_whiskerRight, Category.assoc]

omit [BraidedCategory C] in
private lemma comul_four_assoc (H : C) [ComonObj H] :
    Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) =
      Δ[H] ≫ (H ◁ Δ[H]) ≫ (α_ H H H).inv ≫ ((H ◁ Δ[H]) ▷ H) ≫
        ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom := by
  have hca := congrArg (· ≫ (α_ H H H).inv) (ComonObj.comul_assoc H).symm
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hca
  rw [tensorHom_def, ← Category.assoc, hca, Category.assoc, Category.assoc,
    ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, ComonObj.comul_assoc,
    whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
  have hpent :
      (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv =
        (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom := by monoidal
  rw [hpent, ← Category.assoc (H ◁ (Δ[H] ▷ H)), associator_inv_naturality_middle]
  simp only [Category.assoc]

private lemma adjointAction_smul_mul_rhs_braid (H : C) [ComonObj H] :
    ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (((H ◁ Δ[H]) ▷ H) ▷ (H ⊗ H)) ≫
        (((α_ H H H).inv ▷ H) ▷ (H ⊗ H)) ≫ ((α_ (H ⊗ H) H H).hom ▷ (H ⊗ H)) ≫
        tensorμ (H ⊗ H) (H ⊗ H) H H ≫
        (((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv) ⊗ₘ
          ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) =
      (α_ H (H ⊗ H) (H ⊗ H)).hom ≫ (H ◁ (α_ H H (H ⊗ H)).hom) ≫
        (H ◁ (H ◁ (β_ H (H ⊗ H)).hom)) ≫ (H ◁ (H ◁ (α_ H H H).hom)) ≫
        (H ◁ (α_ H H (H ⊗ H)).inv) ≫ (H ◁ ((β_ H H).hom ▷ (H ⊗ H))) ≫
        (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
        (((H ⊗ H) ◁ Δ[H]) ▷ (H ⊗ H)) ≫ ((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫
        (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫ (((H ⊗ H) ⊗ H) ◁ (α_ H H H).inv) := by
  have hpre :
      ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (((H ◁ Δ[H]) ▷ H) ▷ (H ⊗ H)) =
        ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ≫ ((α_ H (H ⊗ H) H).inv ▷ (H ⊗ H)) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← associator_inv_naturality_middle]
  dsimp only [tensorμ]
  simp only [BraidedCategory.braiding_tensor_left_hom, tensorHom_def, whiskerLeft_comp,
    comp_whiskerRight]
  rw [reassoc_of% hpre]
  calc
    _ = 𝟙 _ ⊗≫
        ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ⊗≫
        (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ▷ H) ⊗≫
        ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ⊗≫
        ((H ⊗ ((H ⊗ H) ⊗ H)) ◁ (β_ H H).hom) ⊗≫ 𝟙 _ := by
      simp only [BraidedCategory.braiding_tensor_left_hom, whiskerLeft_comp, comp_whiskerRight,
        Category.assoc]
      monoidal
    _ = 𝟙 _ ⊗≫
        ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ⊗≫
        (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ▷ H) ⊗≫
        ((H ⊗ ((H ⊗ H) ⊗ H)) ◁ (β_ H H).hom) ⊗≫
        ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ⊗≫ 𝟙 _ := by
      have hexch :
          ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ≫
              ((H ⊗ (H ⊗ (H ⊗ H))) ◁ (β_ H H).hom) =
            ((H ⊗ ((H ⊗ H) ⊗ H)) ◁ (β_ H H).hom) ≫
              ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) := by
        rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫
            ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ⊗≫
            (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ▷ H) ⊗≫
            (((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ≫
              ((H ⊗ (H ⊗ (H ⊗ H))) ◁ (β_ H H).hom)) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫
            ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ⊗≫
            (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ▷ H) ⊗≫
            (((H ⊗ ((H ⊗ H) ⊗ H)) ◁ (β_ H H).hom) ≫
              ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H))) ⊗≫ 𝟙 _ := by rw [hexch]
        _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫
        ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ⊗≫
        (H ◁ (H ◁ (H ◁ (β_ H (H ⊗ H)).hom))) ⊗≫
        ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ⊗≫ 𝟙 _ := by
      simp only [BraidedCategory.braiding_tensor_right_hom, whiskerLeft_comp]
      monoidal
    _ = 𝟙 _ ⊗≫
        (H ◁ (H ◁ (β_ H (H ⊗ H)).hom)) ⊗≫
        ((H ◁ ((Δ[H] ▷ H) ≫ (β_ (H ⊗ H) H).hom)) ▷ (H ⊗ H)) ⊗≫ 𝟙 _ := by
      have hΔ1 :
          ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) =
            ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
              ((H ◁ Δ[H]) ▷ (H ⊗ (H ⊗ H))) ≫ (α_ (H ⊗ (H ⊗ H)) H (H ⊗ H)).inv ≫
              ((α_ H (H ⊗ H) H).hom ▷ (H ⊗ H)) := by
        symm
        rw [associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc,
          ← comp_whiskerRight, ← comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
          Iso.inv_hom_id, Category.comp_id]
      have hΔ1' :
          ((H ◁ Δ[H]) ▷ (H ⊗ (H ⊗ H))) =
            (α_ (H ⊗ H) H (H ⊗ H)).inv ≫ ((α_ H H H).hom ▷ (H ⊗ H)) ≫
              ((H ◁ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ≫ ((α_ H (H ⊗ H) H).inv ▷ (H ⊗ H)) ≫
              (α_ (H ⊗ (H ⊗ H)) H (H ⊗ H)).hom := by
        symm
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
        have hmid :
            (α_ H H H).hom ≫ (H ◁ (Δ[H] ▷ H)) ≫ (α_ H (H ⊗ H) H).inv =
              (H ◁ Δ[H]) ▷ H := by
          rw [associator_inv_naturality_middle, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        simp only [Category.assoc]
        rw [hmid, ← associator_inv_naturality_left_assoc, Iso.inv_hom_id, Category.comp_id]
      calc
        _ = 𝟙 _ ⊗≫
            (((H ◁ Δ[H]) ▷ (H ⊗ (H ⊗ H))) ≫
              ((H ⊗ (H ⊗ H)) ◁ (β_ H (H ⊗ H)).hom)) ⊗≫
            ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ⊗≫ 𝟙 _ := by
          rw [hΔ1]
          monoidal
        _ = 𝟙 _ ⊗≫
            (((H ⊗ H) ◁ (β_ H (H ⊗ H)).hom) ≫
              ((H ◁ Δ[H]) ▷ ((H ⊗ H) ⊗ H))) ⊗≫
            ((H ◁ (β_ (H ⊗ H) H).hom) ▷ (H ⊗ H)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
        _ = _ := by
          have hΔ2 :
              ((H ◁ Δ[H]) ▷ ((H ⊗ H) ⊗ H)) =
                ((H ⊗ H) ◁ (α_ H H H).hom) ≫ ((H ◁ Δ[H]) ▷ (H ⊗ (H ⊗ H))) ≫
                  ((H ⊗ (H ⊗ H)) ◁ (α_ H H H).inv) := by
            rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
              Category.comp_id]
          rw [hΔ2, hΔ1', whiskerLeft_comp, comp_whiskerRight]
          simp only [Category.assoc]
          monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_left, whiskerLeft_comp, comp_whiskerRight]
      have hΔR :
          ((H ◁ (H ◁ Δ[H])) ▷ (H ⊗ H)) =
            ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (((H ⊗ H) ◁ Δ[H]) ▷ (H ⊗ H)) ≫
              ((α_ H H (H ⊗ H)).hom ▷ (H ⊗ H)) := by
        have h0 :
            H ◁ (H ◁ Δ[H]) =
              (α_ H H H).inv ≫ ((H ⊗ H) ◁ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom := by
          rw [← associator_inv_naturality_right_assoc, Iso.inv_hom_id, Category.comp_id]
        rw [h0, comp_whiskerRight, comp_whiskerRight]
      rw [hΔR]
      monoidal

omit [BraidedCategory C] in
private lemma mul_four_reassoc (H : C) [MonObj H] :
    (H ◁ ((μ[H] ▷ H) ≫ μ[H])) ≫ μ[H] =
      (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) ≫
        ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] := by
  rw [whiskerLeft_comp, Category.assoc, MonObj.mul_assoc_flip,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    MonObj.mul_assoc_flip]
  simp only [comp_whiskerRight, Category.assoc]

omit [BraidedCategory C] in
private lemma mul_five_reassoc (H : C) [MonObj H] (s : H ⟶ H) :
    ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
        ((H ⊗ H) ◁ (α_ H H H).inv) ≫
        (((H ◁ s) ≫ μ[H]) ⊗ₘ ((μ[H] ▷ H) ≫ μ[H])) ≫ μ[H] =
      ((H ◁ (s ▷ H)) ▷ (H ⊗ H)) ≫ ((H ◁ μ[H]) ▷ (H ⊗ H)) ≫
        (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) ≫
        (H ◁ ((μ[H] ▷ H) ≫ μ[H])) ≫ μ[H] := by
  have hs :
      ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (α_ H H H).inv) ≫ ((H ◁ s) ▷ ((H ⊗ H) ⊗ H)) =
        ((H ◁ (s ▷ H)) ▷ (H ⊗ H)) ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) := by
    rw [whisker_exchange, ← Category.assoc _ ((H ◁ s) ▷ _), ← associator_naturality_left,
      ← Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle]
    simp only [comp_whiskerRight, Category.assoc]
  rw [tensorHom_def ((H ◁ s) ≫ μ[H]), comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hs]
  congr 1
  have hL :
      ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (α_ H H H).inv) ≫ (μ[H] ▷ ((H ⊗ H) ⊗ H)) ≫
          (H ◁ ((μ[H] ▷ H) ≫ μ[H])) ≫ μ[H] =
        ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (α_ H H H).inv) ≫ ((H ⊗ H) ◁ ((μ[H] ▷ H) ≫ μ[H])) ≫
          (α_ H H H).hom ≫ (H ◁ μ[H]) ≫ μ[H] := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc]
  rw [hL, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, mul_four_reassoc]
  have hpushR :
      ((H ◁ μ[H]) ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) =
        (α_ H (H ⊗ H) (H ⊗ H)).hom ≫ (H ◁ (α_ (H ⊗ H) H H).inv) ≫
          (H ◁ ((μ[H] ▷ H) ▷ H)) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp,
      associator_inv_naturality_left, whiskerLeft_comp]
  rw [reassoc_of% hpushR]
  simp only [whiskerLeft_comp, Category.assoc]
  have hcoh :
      ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (α_ H H H).inv) ≫ (α_ H H ((H ⊗ H) ⊗ H)).hom ≫
          (H ◁ (α_ H (H ⊗ H) H).inv) ≫ (H ◁ ((α_ H H H).inv ▷ H)) =
        (α_ H (H ⊗ H) (H ⊗ H)).hom ≫ (H ◁ (α_ (H ⊗ H) H H).inv) := by monoidal
  rw [reassoc_of% hcoh, ← whiskerLeft_comp_assoc _ (μ[H] ▷ H) μ[H], mul_four_reassoc]

private lemma adjointAction_smul_mul_cancel (H : C) [HopfObj H] :
    (((H ⊗ H) ◁ Δ[H]) ▷ (H ⊗ H)) ≫ ((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫
        (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫ (((H ⊗ H) ⊗ H) ◁ (α_ H H H).inv) ≫
        (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) ≫ μ[H] =
      (((H ⊗ H) ◁ ε[H]) ▷ (H ⊗ H)) ≫ ((ρ_ (H ⊗ H)).hom ▷ (H ⊗ H)) ≫
        (μ[H] ⊗ₘ (H ◁ 𝒮[H])) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
  have hfactor :
      (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) =
        ((μ[H] ▷ H) ⊗ₘ ((H ⊗ H) ◁ 𝒮[H])) ≫
          (((H ◁ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ▷ H) ≫ μ[H])) := by
    nth_rw 1 [tensorHom_def μ[H] 𝒮[H]]
    nth_rw 1 [tensorHom_def' μ[H] 𝒮[H]]
    rw [Category.assoc, Category.assoc, ← tensorHom_comp_tensorHom]
  have hpull1_mu :
      ((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫ (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫
          (((H ⊗ H) ⊗ H) ◁ (α_ H H H).inv) ≫ ((μ[H] ▷ H) ▷ ((H ⊗ H) ⊗ H)) =
        ((μ[H] ▷ (H ⊗ H)) ▷ (H ⊗ H)) ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) := by
    rw [whisker_exchange, ← Category.assoc _ ((μ[H] ▷ H) ▷ _),
      ← associator_naturality_left, ← Category.assoc, ← comp_whiskerRight_assoc,
      ← associator_inv_naturality_left, comp_whiskerRight_assoc]
    simp only [Category.assoc]
  have hpull1_S :
      ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
          ((H ⊗ H) ◁ (α_ H H H).inv) ≫ ((H ⊗ H) ◁ ((H ⊗ H) ◁ 𝒮[H])) =
        ((H ⊗ (H ⊗ H)) ◁ (H ◁ 𝒮[H])) ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) := by
    rw [← whiskerLeft_comp, ← associator_inv_naturality_right, whiskerLeft_comp,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
  have hpull1 :
      ((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫ (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫
          (((H ⊗ H) ⊗ H) ◁ (α_ H H H).inv) ≫
          ((μ[H] ▷ H) ⊗ₘ ((H ⊗ H) ◁ 𝒮[H])) =
        ((μ[H] ▷ (H ⊗ H)) ⊗ₘ (H ◁ 𝒮[H])) ≫ ((α_ H H H).inv ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ ((H ⊗ H) ◁ (α_ H H H).inv) := by
    rw [tensorHom_def (μ[H] ▷ H) ((H ⊗ H) ◁ 𝒮[H]),
      tensorHom_def (μ[H] ▷ (H ⊗ H)) (H ◁ 𝒮[H]),
      reassoc_of% hpull1_mu]
    simp only [Category.assoc]
    rw [hpull1_S]
  have hpull0 :
      (((H ⊗ H) ◁ Δ[H]) ▷ (H ⊗ H)) ≫ ((μ[H] ▷ (H ⊗ H)) ⊗ₘ (H ◁ 𝒮[H])) =
        ((μ[H] ▷ H) ⊗ₘ (H ◁ 𝒮[H])) ≫ ((H ◁ Δ[H]) ▷ (H ⊗ H)) := by
    rw [tensorHom_def (μ[H] ▷ (H ⊗ H)) (H ◁ 𝒮[H]), tensorHom_def (μ[H] ▷ H) (H ◁ 𝒮[H]),
      ← Category.assoc _ ((μ[H] ▷ (H ⊗ H)) ▷ (H ⊗ H)), ← comp_whiskerRight,
      (show ((H ⊗ H) ◁ Δ[H]) ≫ (μ[H] ▷ (H ⊗ H)) = (μ[H] ▷ H) ≫ (H ◁ Δ[H]) by
        rw [whisker_exchange]),
      comp_whiskerRight]
    simp only [Category.assoc]
    congr 1
    exact (whisker_exchange _ _).symm
  rw [hfactor, Category.assoc, reassoc_of% hpull1, reassoc_of% hpull0,
    mul_five_reassoc H 𝒮[H]]
  have hant :
      ((H ◁ Δ[H]) ▷ (H ⊗ H)) ≫ ((H ◁ (𝒮[H] ▷ H)) ▷ (H ⊗ H)) ≫ ((H ◁ μ[H]) ▷ (H ⊗ H)) =
        ((H ◁ (ε[H] ≫ η[H])) ▷ (H ⊗ H)) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← whiskerLeft_comp, ← whiskerLeft_comp,
      HopfObj.antipode_left]
  rw [reassoc_of% hant, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hunit :
      ((H ◁ η[H]) ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) ≫
          (H ◁ ((μ[H] ▷ H) ≫ μ[H])) ≫ μ[H] =
        ((ρ_ H).hom ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
    have hleft :
        (η[H] ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) =
          (α_ (𝟙_ C) H H).inv ≫ ((λ_ H).hom ▷ H) := by
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    rw [associator_naturality_middle_assoc, whiskerLeft_comp_assoc _ (μ[H] ▷ H) μ[H],
      ← whiskerLeft_comp_assoc _ (α_ H H H).inv,
      ← whiskerLeft_comp_assoc _ (η[H] ▷ (H ⊗ H)), hleft, whiskerLeft_comp_assoc,
      ← Category.assoc (α_ H (𝟙_ C) (H ⊗ H)).hom]
    have hcoh :
        (α_ H (𝟙_ C) (H ⊗ H)).hom ≫ (H ◁ (α_ (𝟙_ C) H H).inv) ≫
            (H ◁ ((λ_ H).hom ▷ H)) =
          ((ρ_ H).hom ▷ (H ⊗ H)) := by monoidal
    rw [Category.assoc, reassoc_of% hcoh, MonObj.mul_assoc_flip]
  rw [hunit]
  have hpushBack :
      ((μ[H] ▷ H) ⊗ₘ (H ◁ 𝒮[H])) ≫ ((H ◁ ε[H]) ▷ (H ⊗ H)) ≫ ((ρ_ H).hom ▷ (H ⊗ H)) =
        (((H ⊗ H) ◁ ε[H]) ▷ (H ⊗ H)) ≫ ((ρ_ (H ⊗ H)).hom ▷ (H ⊗ H)) ≫
          (μ[H] ⊗ₘ (H ◁ 𝒮[H])) := by
    have hfront :
        ((μ[H] ▷ H) ≫ (H ◁ ε[H]) ≫ (ρ_ H).hom) ▷ (H ⊗ H) =
          (((H ⊗ H) ◁ ε[H]) ≫ (ρ_ (H ⊗ H)).hom ≫ μ[H]) ▷ (H ⊗ H) := by
      rw [← whisker_exchange_assoc, rightUnitor_naturality]
    rw [tensorHom_def (μ[H] ▷ H) (H ◁ 𝒮[H]), tensorHom_def μ[H] (H ◁ 𝒮[H]),
      Category.assoc, whisker_exchange_assoc, whisker_exchange,
      ← Category.assoc _ ((H ◁ ε[H]) ▷ (H ⊗ H)),
      ← Category.assoc _ ((ρ_ H).hom ▷ (H ⊗ H)), ← comp_whiskerRight, ← comp_whiskerRight,
      Category.assoc (μ[H] ▷ H), hfront, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
  rw [reassoc_of% hpushBack]

/-- A Hopf object `H` equipped with its left adjoint action `HopfObj.adjointModObj H` is a left
`H`-module algebra. -/
theorem isLeftModAlgebra_adjointModObj (H : C) [HopfObj H] :
    let _ := adjointModObj H
    IsLeftModAlgebra H H := by
  let _ := adjointModObj H
  refine ⟨?_, ?_⟩
  · change H ◁ η[H] ≫ adjointAction H = (ρ_ H).hom ≫ ε[H] ≫ η[H]
    rw [adjointAction, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, tensorHom_def μ[H] 𝒮[H],
      ← Category.assoc ((H ◁ η[H]) ▷ H), ← comp_whiskerRight_assoc, MonObj.mul_one,
      braiding_tensorUnit_right, Category.assoc]
    have h1 :
        (α_ H H (𝟙_ C)).hom ≫ (H ◁ ((ρ_ H).hom ≫ (λ_ H).inv)) ≫ (α_ H (𝟙_ C) H).inv ≫
            ((ρ_ H).hom ▷ H) =
          (ρ_ (H ⊗ H)).hom := by monoidal
    rw [reassoc_of% h1, rightUnitor_naturality_assoc, HopfObj.antipode_right]
  · change H ◁ μ[H] ≫ adjointAction H =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (adjointAction H ⊗ₘ adjointAction H) ≫ μ[H]
    rw [adjointAction_smul_mul_lhs]
    symm
    have hadj :
        (adjointAction H ⊗ₘ adjointAction H) =
          ((Δ[H] ▷ H) ⊗ₘ (Δ[H] ▷ H)) ≫
            (((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv) ⊗ₘ
              ((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) ≫
            (((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
      simp only [adjointAction, tensorHom_comp_tensorHom, Category.assoc]
    rw [hadj, Category.assoc, Category.assoc, ← tensorμ_natural_left_assoc,
      ← comp_whiskerRight_assoc, comul_four_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (adjointAction_smul_mul_rhs_braid H), adjointAction_smul_mul_cancel]
    have hcounit :
        (H ◁ ((β_ H H).hom ▷ (H ⊗ H))) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv ≫
            ((α_ H H H).inv ▷ (H ⊗ H)) ≫ (((H ⊗ H) ◁ ε[H]) ▷ (H ⊗ H)) =
          (H ◁ (((β_ H H).hom ≫ (H ◁ ε[H])) ▷ (H ⊗ H))) ≫
            (α_ H (H ⊗ 𝟙_ C) (H ⊗ H)).inv ≫ ((α_ H H (𝟙_ C)).inv ▷ (H ⊗ H)) := by
      rw [← comp_whiskerRight, ← associator_inv_naturality_right, comp_whiskerRight,
        ← Category.assoc _ ((H ◁ (H ◁ ε[H])) ▷ _), ← associator_inv_naturality_middle,
        Category.assoc, ← whiskerLeft_comp_assoc, comp_whiskerRight]
    rw [reassoc_of% hcounit, ← BraidedCategory.braiding_naturality_left, comp_whiskerRight,
      whiskerLeft_comp]
    have hεpull :
        ((Δ[H] ≫ (H ◁ Δ[H])) ▷ (H ⊗ H)) ≫
            (α_ H (H ⊗ H) (H ⊗ H)).hom ≫ (H ◁ (α_ H H (H ⊗ H)).hom) ≫
            (H ◁ (H ◁ (β_ H (H ⊗ H)).hom)) ≫ (H ◁ (H ◁ (α_ H H H).hom)) ≫
            (H ◁ (α_ H H (H ⊗ H)).inv) ≫ (H ◁ ((ε[H] ▷ H) ▷ (H ⊗ H))) =
          ((Δ[H] ≫ (H ◁ (Δ[H] ≫ (ε[H] ▷ H)))) ▷ (H ⊗ H)) ≫
            (α_ H (𝟙_ C ⊗ H) (H ⊗ H)).hom ≫ (H ◁ (α_ (𝟙_ C) H (H ⊗ H)).hom) ≫
            (H ◁ (𝟙_ C ◁ (β_ H (H ⊗ H)).hom)) ≫ (H ◁ (𝟙_ C ◁ (α_ H H H).hom)) ≫
            (H ◁ (α_ (𝟙_ C) H (H ⊗ H)).inv) := by
      have hinner :
          (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫ (H ◁ (α_ H H H).hom) ≫
              (α_ H H (H ⊗ H)).inv ≫ ((ε[H] ▷ H) ▷ (H ⊗ H)) =
            ((ε[H] ▷ H) ▷ (H ⊗ H)) ≫ (α_ (𝟙_ C) H (H ⊗ H)).hom ≫
              (𝟙_ C ◁ (β_ H (H ⊗ H)).hom) ≫ (𝟙_ C ◁ (α_ H H H).hom) ≫
              (α_ (𝟙_ C) H (H ⊗ H)).inv := by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc, whisker_exchange_assoc,
          ← associator_naturality_left_assoc]
      have hW := congrArg (H ◁ ·) hinner
      simp only [whiskerLeft_comp] at hW
      rw [hW, ← Category.assoc _ (H ◁ ((ε[H] ▷ H) ▷ _)),
        ← associator_naturality_middle, Category.assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[H], ← whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% hεpull, ComonObj.counit_comul]
    have htail :
        (μ[H] ⊗ₘ (H ◁ 𝒮[H])) ≫ (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] =
          (α_ (H ⊗ H) H H).inv ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
      rw [tensorHom_def μ[H] (H ◁ 𝒮[H]), Category.assoc,
        associator_inv_naturality_right_assoc, ← whisker_exchange_assoc,
        ← associator_inv_naturality_left_assoc]
    rw [htail]
    have hcoh :
        ((H ◁ (λ_ H).inv) ▷ (H ⊗ H)) ≫ (α_ H (𝟙_ C ⊗ H) (H ⊗ H)).hom ≫
            (H ◁ (α_ (𝟙_ C) H (H ⊗ H)).hom) ≫ (H ◁ (𝟙_ C ◁ (β_ H (H ⊗ H)).hom)) ≫
            (H ◁ (𝟙_ C ◁ (α_ H H H).hom)) ≫ (H ◁ (α_ (𝟙_ C) H (H ⊗ H)).inv) ≫
            (H ◁ ((β_ (𝟙_ C) H).hom ▷ (H ⊗ H))) ≫ (α_ H (H ⊗ 𝟙_ C) (H ⊗ H)).inv ≫
            ((α_ H H (𝟙_ C)).inv ▷ (H ⊗ H)) ≫ ((ρ_ (H ⊗ H)).hom ▷ (H ⊗ H)) ≫
            (α_ (H ⊗ H) H H).inv =
          (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
            (α_ H (H ⊗ H) H).inv ≫ ((α_ H H H).inv ▷ H) := by
      simp only [braiding_tensorUnit_left]
      have hβ :
          𝟙_ C ◁ (β_ H (H ⊗ H)).hom =
            (λ_ (H ⊗ (H ⊗ H))).hom ≫ (β_ H (H ⊗ H)).hom ≫ (λ_ ((H ⊗ H) ⊗ H)).inv := by
        rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
      calc
        _ = 𝟙 _ ⊗≫ (H ◁ (𝟙_ C ◁ (β_ H (H ⊗ H)).hom)) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (H ◁ (β_ H (H ⊗ H)).hom) ⊗≫ 𝟙 _ := by
          rw [hβ, whiskerLeft_comp, whiskerLeft_comp]
          monoidal
        _ = _ := by monoidal
    rw [comp_whiskerRight_assoc, reassoc_of% hcoh]

@[reassoc]
theorem adjointAction_counit (H : C) [HopfObj H] :
    adjointAction H ≫ ε[H] = (ε[H] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom := by
  rw [adjointAction, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, Bimon.mul_counit, ← Category.assoc (μ[H] ⊗ₘ 𝒮[H]),
    tensorHom_comp_tensorHom, Bimon.mul_counit, HopfObj.antipode_counit]
  have h1 :
      (((ε[H] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ε[H]) =
        ((ε[H] ⊗ₘ ε[H]) ⊗ₘ ε[H]) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) := by
    rw [← Category.comp_id ε[H], ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
  have h3 :
      (H ◁ (β_ H H).hom) ≫ (ε[H] ⊗ₘ (ε[H] ⊗ₘ ε[H])) =
        (ε[H] ⊗ₘ (ε[H] ⊗ₘ ε[H])) ≫ (𝟙_ C ◁ (β_ (𝟙_ C) (𝟙_ C)).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      ← BraidedCategory.braiding_naturality, ← Category.comp_id ε[H], ← tensorHom_comp_tensorHom,
      Category.comp_id, id_tensorHom]
  have h5 :
      (Δ[H] ▷ H) ≫ ((ε[H] ⊗ₘ ε[H]) ⊗ₘ ε[H]) =
        (ε[H] ⊗ₘ ε[H]) ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ComonObj.counit_comul_hom,
      ← tensorHom_id (λ_ (𝟙_ C)).inv (𝟙_ C), tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  rw [h1, Category.assoc _ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C), ← associator_inv_naturality_assoc,
    reassoc_of% h3, ← associator_naturality_assoc, reassoc_of% h5]
  simp only [braiding_tensorUnit_left]
  monoidal

end BraidedAdjoint

end HopfObj

end CategoryTheory
