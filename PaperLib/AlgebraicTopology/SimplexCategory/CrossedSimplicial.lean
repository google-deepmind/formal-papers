/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplexCategory.NonCommutativeSets

/-!
# Symmetric and Hyperoctahedral Crossed Simplicial Categories

This module formalizes the symmetric and hyperoctahedral crossed simplicial categories
`SymmetricSimplicialCategory` (`ΔS`) and `HyperoctahedralCategory` (`ΔH`), constructs their
canonical equivalences `symmetricEquivFas : ΔS ≌ F(as)` and
`hyperoctahedralEquivIFas : ΔH ≌ IF(as)`, and establishes the unique category factorizations
`ΔS = Δ ∘ S` and `ΔH = Δ ∘ H`.

## Main declarations

* `CategoryTheory.SymmetricSimplicialCategory`: the symmetric crossed simplicial category `ΔS`,
  with equivalence `symmetricEquivFas : ΔS ≌ NonCommSetCat` and factorization
  `symmetricFactorization : ΔS = Δ ∘ S`.
* `CategoryTheory.HyperoctahedralCategory`: the hyperoctahedral crossed simplicial category `ΔH`,
  with equivalence `hyperoctahedralEquivIFas : ΔH ≌ InvolutiveNonCommSetCat` and factorization
  `hyperoctahedralFactorization : ΔH = Δ ∘ H`.

## References

* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Simplicial PaperLib

/-! ### 1. The Symmetric Crossed Simplicial Category `ΔS` -/

/-- The symmetric crossed simplicial category `ΔS`: skeletal objects `mk n` with morphisms
`(σ, φ)` representing `σ ≫ φ`. -/
@[ext] structure SymmetricSimplicialCategory : Type where
  /-- Constructor `ℕ → SymmetricSimplicialCategory`. -/
  mk ::
  /-- Combinatorial dimension `n` (representing `[n]`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace SymmetricSimplicialCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : SymmetricSimplicialCategory) : mk x.len = x := rfl

/-- Morphisms `X ⟶ Y` in `ΔS`: a permutation `perm : Equiv.Perm (Fin (X.len + 1))` together with
a simplex map `simplex : ⦋X.len⦌ ⟶ ⦋Y.len⦌`. -/
@[ext] structure Hom (X Y : SymmetricSimplicialCategory) : Type where
  /-- Symmetric group component in `Σ_{X.len + 1}`. -/
  perm : Equiv.Perm (Fin (X.len + 1))
  /-- Simplicial component `⦋X.len⦌ ⟶ ⦋Y.len⦌`. -/
  simplex : ⦋X.len⦌ ⟶ ⦋Y.len⦌

/-- Equivalence between morphisms `X ⟶ Y` in `ΔS` and `NonCommSetCat.mk X.len ⟶
NonCommSetCat.mk Y.len`. -/
@[expose] noncomputable def toFasHomEquiv (X Y : SymmetricSimplicialCategory) :
    Hom X Y ≃ (NonCommSetCat.mk X.len ⟶ NonCommSetCat.mk Y.len) where
  toFun f := NonCommSetCat.ofPermHom f.perm ≫ NonCommSetCat.ofSimplexHom f.simplex
  invFun u := ⟨NonCommSetCat.fasPerm u, NonCommSetCat.fasSimplex u⟩
  left_inv f := Hom.ext (NonCommSetCat.fasPerm_of_factor f.perm f.simplex)
    (NonCommSetCat.fasSimplex_of_factor f.perm f.simplex)
  right_inv u := (NonCommSetCat.fas_eq_factor u).symm

theorem toFasHomEquiv_apply {X Y : SymmetricSimplicialCategory} (f : Hom X Y) :
    toFasHomEquiv X Y f =
      NonCommSetCat.ofPermHom f.perm ≫ NonCommSetCat.ofSimplexHom f.simplex := rfl

theorem toFasHomEquiv_id (X : SymmetricSimplicialCategory) :
    toFasHomEquiv X X ⟨1, 𝟙 ⦋X.len⦌⟩ = 𝟙 (NonCommSetCat.mk X.len) := by
  rw [toFasHomEquiv_apply, NonCommSetCat.ofPermHom_id, NonCommSetCat.ofSimplexHom_id,
    Category.id_comp]

noncomputable instance smallCategory : SmallCategory.{0} SymmetricSimplicialCategory where
  Hom X Y := Hom X Y
  id X := ⟨1, 𝟙 ⦋X.len⦌⟩
  comp {X Y Z} f g := (toFasHomEquiv X Z).symm (toFasHomEquiv X Y f ≫ toFasHomEquiv Y Z g)
  id_comp {X Y} f := (toFasHomEquiv X Y).injective (by
    rw [Equiv.apply_symm_apply, toFasHomEquiv_id, Category.id_comp])
  comp_id {X Y} f := (toFasHomEquiv X Y).injective (by
    rw [Equiv.apply_symm_apply, toFasHomEquiv_id, Category.comp_id])
  assoc {W X Y Z} f g h := (toFasHomEquiv W Z).injective (by
    simp only [Equiv.apply_symm_apply, Category.assoc])

@[simp] theorem id_perm (X : SymmetricSimplicialCategory) :
    (𝟙 X : X ⟶ X).perm = 1 := rfl

@[simp] theorem id_simplex (X : SymmetricSimplicialCategory) :
    (𝟙 X : X ⟶ X).simplex = 𝟙 ⦋X.len⦌ := rfl

@[simp] theorem toFasHomEquiv_comp {X Y Z : SymmetricSimplicialCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFasHomEquiv X Z (f ≫ g) = toFasHomEquiv X Y f ≫ toFasHomEquiv Y Z g :=
  (toFasHomEquiv X Z).apply_symm_apply _

/-- Equivalence of categories `ΔS ≌ F(as)`. -/
@[expose] noncomputable def symmetricEquivFas : SymmetricSimplicialCategory ≌ NonCommSetCat where
  functor :=
    { obj := fun X => NonCommSetCat.mk X.len
      map := fun f => toFasHomEquiv _ _ f
      map_id := fun X => toFasHomEquiv_id X
      map_comp := fun f g => toFasHomEquiv_comp f g }
  inverse :=
    { obj := fun X => mk X.len
      map := fun u => (toFasHomEquiv _ _).symm u
      map_id := fun X => (toFasHomEquiv _ _).injective (by
        rw [Equiv.apply_symm_apply]; exact (toFasHomEquiv_id (mk X.len)).symm)
      map_comp := fun {X Y Z} u v => (toFasHomEquiv (mk X.len) (mk Z.len)).injective (by
        rw [toFasHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change f ≫ 𝟙 Y = 𝟙 X ≫ (toFasHomEquiv X Y).symm (toFasHomEquiv X Y f)
    rw [Category.comp_id, Category.id_comp, Equiv.symm_apply_apply]
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change toFasHomEquiv (mk X.len) (mk Y.len) ((toFasHomEquiv (mk X.len) (mk Y.len)).symm f) ≫
      𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp, Equiv.apply_symm_apply]
  functor_unitIso_comp X := by
    change toFasHomEquiv X X (𝟙 X) ≫ 𝟙 (NonCommSetCat.mk X.len) = 𝟙 (NonCommSetCat.mk X.len)
    rw [Category.comp_id]; exact toFasHomEquiv_id X

@[simp] theorem symmetricEquivFas_functor_obj (X : SymmetricSimplicialCategory) :
    symmetricEquivFas.functor.obj X = NonCommSetCat.mk X.len := rfl

@[simp] theorem symmetricEquivFas_inverse_obj (X : NonCommSetCat) :
    symmetricEquivFas.inverse.obj X = mk X.len := rfl

/-- Canonical embedding `Δ ⥤ ΔS`. -/
@[expose] def toSymmetricSimplicial : SimplexCategory ⥤ SymmetricSimplicialCategory where
  obj a := mk a.len
  map φ := ⟨1, φ⟩
  map_id _ := rfl
  map_comp {a b c} f g := (toFasHomEquiv (mk a.len) (mk c.len)).injective (by
    rw [toFasHomEquiv_comp, toFasHomEquiv_apply, toFasHomEquiv_apply, toFasHomEquiv_apply]
    dsimp only
    simp only [NonCommSetCat.ofPermHom_id, NonCommSetCat.ofSimplexHom_comp, Category.id_comp])

@[simp] theorem toSymmetricSimplicial_obj (a : SimplexCategory) :
    toSymmetricSimplicial.obj a = mk a.len := rfl

/-- Canonical embedding `S ⥤ ΔS`. -/
@[expose] def symmToSymmetricSimplicial : SymmetricGroupoid ⥤ SymmetricSimplicialCategory where
  obj X := mk X.len
  map {X Y} b := ⟨b.val, eqToHom (by rw [b.eqLen])⟩
  map_id _ := rfl
  map_comp {X Y Z} b₁ b₂ := by
    cases b₁ with | mk hb₁ σ₁ => cases b₂ with | mk hb₂ σ₂ =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hb₁ hb₂; subst hb₁; subst hb₂
    refine (toFasHomEquiv (mk x) (mk x)).injective ?_
    rw [toFasHomEquiv_comp]
    change toFasHomEquiv (mk x) (mk x) ⟨σ₂ * σ₁, 𝟙 _⟩ =
      toFasHomEquiv (mk x) (mk x) ⟨σ₁, 𝟙 _⟩ ≫ toFasHomEquiv (mk x) (mk x) ⟨σ₂, 𝟙 _⟩
    rw [toFasHomEquiv_apply, toFasHomEquiv_apply, toFasHomEquiv_apply,
      NonCommSetCat.ofSimplexHom_id, Category.comp_id, Category.comp_id, Category.comp_id,
      NonCommSetCat.ofPermHom_comp]

@[simp] theorem symmToSymmetricSimplicial_obj (X : SymmetricGroupoid) :
    symmToSymmetricSimplicial.obj X = mk X.len := rfl

private lemma eqToHom_symmToSymmetricSimplicial_map {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h1 : mk n = symmToSymmetricSimplicial.obj (SymmetricGroupoid.mk n))
    (h2 : symmToSymmetricSimplicial.obj (SymmetricGroupoid.mk n) = mk n) :
    eqToHom h1 ≫ symmToSymmetricSimplicial.map (SymmetricGroupoid.mkHom σ) ≫ eqToHom h2 =
      ⟨σ, 𝟙 ⦋n⦌⟩ := by
  change eqToHom (rfl : mk n = mk n) ≫ (⟨σ, 𝟙 ⦋n⦌⟩ : mk n ⟶ mk n) ≫
    eqToHom (rfl : mk n = mk n) = ⟨σ, 𝟙 ⦋n⦌⟩
  simp

private lemma eqToHom_toSymmetricSimplicial_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = toSymmetricSimplicial.obj ⦋n⦌) (h2 : toSymmetricSimplicial.obj ⦋m⦌ = mk m) :
    eqToHom h1 ≫ toSymmetricSimplicial.map φ ≫ eqToHom h2 = ⟨1, φ⟩ := by
  change eqToHom (rfl : mk n = mk n) ≫ (⟨1, φ⟩ : mk n ⟶ mk m) ≫
    eqToHom (rfl : mk m = mk m) = ⟨1, φ⟩
  simp

private lemma symmetric_invFun_eq {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = symmToSymmetricSimplicial.obj (SymmetricGroupoid.mk n))
    (h2 : symmToSymmetricSimplicial.obj (SymmetricGroupoid.mk n) = mk n)
    (h3 : mk n = toSymmetricSimplicial.obj ⦋n⦌) (h4 : toSymmetricSimplicial.obj ⦋m⦌ = mk m) :
    (eqToHom h1 ≫ symmToSymmetricSimplicial.map (SymmetricGroupoid.mkHom σ) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ toSymmetricSimplicial.map φ ≫ eqToHom h4) = ⟨σ, φ⟩ := by
  rw [eqToHom_symmToSymmetricSimplicial_map σ h1 h2, eqToHom_toSymmetricSimplicial_map φ h3 h4]
  refine (toFasHomEquiv (mk n) (mk m)).injective ?_
  rw [toFasHomEquiv_comp, toFasHomEquiv_apply, toFasHomEquiv_apply, toFasHomEquiv_apply,
    NonCommSetCat.ofPermHom_id, NonCommSetCat.ofSimplexHom_id, Category.comp_id, Category.id_comp]

private noncomputable def symmetricFactorHomEquiv (X Y : SymmetricSimplicialCategory) :
    (X ⟶ Y) ≃ Σ Z : SymmetricSimplicialCategory,
      (SymmetricGroupoid.mk X.len ⟶ SymmetricGroupoid.mk Z.len) × (⦋Z.len⦌ ⟶ ⦋Y.len⦌) where
  toFun f := ⟨X, (SymmetricGroupoid.mkHom f.perm, f.simplex)⟩
  invFun p :=
    (eqToHom (symmToSymmetricSimplicial_obj (SymmetricGroupoid.mk X.len)).symm ≫
        symmToSymmetricSimplicial.map p.2.1 ≫
        eqToHom (symmToSymmetricSimplicial_obj (SymmetricGroupoid.mk p.1.len))) ≫
      (eqToHom (toSymmetricSimplicial_obj ⦋p.1.len⦌).symm ≫ toSymmetricSimplicial.map p.2.2 ≫
        eqToHom (toSymmetricSimplicial_obj ⦋Y.len⦌))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m =>
    exact symmetric_invFun_eq f.perm f.simplex _ _ _ _
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, σ⟩; dsimp only at hb; subst hb
    have hbeq : ({ eqLen := rfl, val := σ } :
        SymmetricGroupoid.mk n ⟶ SymmetricGroupoid.mk n) =
        SymmetricGroupoid.mkHom σ := rfl
    have hcomp := symmetric_invFun_eq σ a
      (symmToSymmetricSimplicial_obj (SymmetricGroupoid.mk n)).symm
      (symmToSymmetricSimplicial_obj (SymmetricGroupoid.mk n))
      (toSymmetricSimplicial_obj ⦋n⦌).symm (toSymmetricSimplicial_obj ⦋m⦌)
    dsimp only
    rw [hbeq, hcomp]

/-- Unique category factorization `ΔS = Δ ∘ S`. -/
noncomputable def symmetricFactorization :
    FunctorHomology.CategoryFactorization toSymmetricSimplicial symmToSymmetricSimplicial where
  toA := ⟨fun X => ⦋X.len⦌, fun a => mk a.len, fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => SymmetricGroupoid.mk X.len, fun B => mk B.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := symmetricFactorHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

end SymmetricSimplicialCategory

/-! ### 2. The Hyperoctahedral Crossed Simplicial Category `ΔH` -/

/-- The hyperoctahedral crossed simplicial category `ΔH`: skeletal objects `mk n` with morphisms
`(g, φ)` representing `g ≫ φ`. -/
@[ext] structure HyperoctahedralCategory : Type where
  /-- Constructor `ℕ → HyperoctahedralCategory`. -/
  mk ::
  /-- Combinatorial dimension `n` (representing `[n]`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace HyperoctahedralCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : HyperoctahedralCategory) : mk x.len = x := rfl

/-- Morphisms `X ⟶ Y` in `ΔH`: a hyperoctahedral element `hyp : Hyperoctahedral (X.len + 1)`
together with a simplex map `simplex : ⦋X.len⦌ ⟶ ⦋Y.len⦌`. -/
@[ext] structure Hom (X Y : HyperoctahedralCategory) : Type where
  /-- Hyperoctahedral group component in `H_{X.len + 1}`. -/
  hyp : Hyperoctahedral (X.len + 1)
  /-- Simplicial component `⦋X.len⦌ ⟶ ⦋Y.len⦌`. -/
  simplex : ⦋X.len⦌ ⟶ ⦋Y.len⦌

/-- Equivalence between morphisms `X ⟶ Y` in `ΔH` and `InvolutiveNonCommSetCat.mk X.len ⟶
InvolutiveNonCommSetCat.mk Y.len`. -/
@[expose] noncomputable def toIFasHomEquiv (X Y : HyperoctahedralCategory) :
    Hom X Y ≃ (InvolutiveNonCommSetCat.mk X.len ⟶ InvolutiveNonCommSetCat.mk Y.len) where
  toFun f := InvolutiveNonCommSetCat.ofHypHom f.hyp ≫ InvolutiveNonCommSetCat.ofSimplexHom f.simplex
  invFun u := ⟨InvolutiveNonCommSetCat.ifasHyp u, InvolutiveNonCommSetCat.ifasSimplex u⟩
  left_inv f := Hom.ext (InvolutiveNonCommSetCat.ifasHyp_of_factor f.hyp f.simplex)
    (InvolutiveNonCommSetCat.ifasSimplex_of_factor f.hyp f.simplex)
  right_inv u := (InvolutiveNonCommSetCat.ifas_eq_factor u).symm

theorem toIFasHomEquiv_apply {X Y : HyperoctahedralCategory} (f : Hom X Y) :
    toIFasHomEquiv X Y f =
      InvolutiveNonCommSetCat.ofHypHom f.hyp ≫
        InvolutiveNonCommSetCat.ofSimplexHom f.simplex := rfl

theorem toIFasHomEquiv_id (X : HyperoctahedralCategory) :
    toIFasHomEquiv X X ⟨1, 𝟙 ⦋X.len⦌⟩ = 𝟙 (InvolutiveNonCommSetCat.mk X.len) := by
  rw [toIFasHomEquiv_apply, InvolutiveNonCommSetCat.ofHypHom_id,
    InvolutiveNonCommSetCat.ofSimplexHom_id, Category.id_comp]

noncomputable instance smallCategory : SmallCategory.{0} HyperoctahedralCategory where
  Hom X Y := Hom X Y
  id X := ⟨1, 𝟙 ⦋X.len⦌⟩
  comp {X Y Z} f g := (toIFasHomEquiv X Z).symm (toIFasHomEquiv X Y f ≫ toIFasHomEquiv Y Z g)
  id_comp {X Y} f := (toIFasHomEquiv X Y).injective (by
    rw [Equiv.apply_symm_apply, toIFasHomEquiv_id, Category.id_comp])
  comp_id {X Y} f := (toIFasHomEquiv X Y).injective (by
    rw [Equiv.apply_symm_apply, toIFasHomEquiv_id, Category.comp_id])
  assoc {W X Y Z} f g h := (toIFasHomEquiv W Z).injective (by
    simp only [Equiv.apply_symm_apply, Category.assoc])

@[simp] theorem id_hyp (X : HyperoctahedralCategory) :
    (𝟙 X : X ⟶ X).hyp = 1 := rfl

@[simp] theorem id_simplex (X : HyperoctahedralCategory) :
    (𝟙 X : X ⟶ X).simplex = 𝟙 ⦋X.len⦌ := rfl

@[simp] theorem toIFasHomEquiv_comp {X Y Z : HyperoctahedralCategory} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toIFasHomEquiv X Z (f ≫ g) = toIFasHomEquiv X Y f ≫ toIFasHomEquiv Y Z g :=
  (toIFasHomEquiv X Z).apply_symm_apply _

/-- Equivalence of categories `ΔH ≌ IF(as)`. -/
@[expose] noncomputable def hyperoctahedralEquivIFas :
    HyperoctahedralCategory ≌ InvolutiveNonCommSetCat where
  functor :=
    { obj := fun X => InvolutiveNonCommSetCat.mk X.len
      map := fun f => toIFasHomEquiv _ _ f
      map_id := fun X => toIFasHomEquiv_id X
      map_comp := fun f g => toIFasHomEquiv_comp f g }
  inverse :=
    { obj := fun X => mk X.len
      map := fun u => (toIFasHomEquiv _ _).symm u
      map_id := fun X => (toIFasHomEquiv _ _).injective (by
        rw [Equiv.apply_symm_apply]; exact (toIFasHomEquiv_id (mk X.len)).symm)
      map_comp := fun {X Y Z} u v => (toIFasHomEquiv (mk X.len) (mk Z.len)).injective (by
        rw [toIFasHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change f ≫ 𝟙 Y = 𝟙 X ≫ (toIFasHomEquiv X Y).symm (toIFasHomEquiv X Y f)
    rw [Category.comp_id, Category.id_comp, Equiv.symm_apply_apply]
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change toIFasHomEquiv (mk X.len) (mk Y.len) ((toIFasHomEquiv (mk X.len) (mk Y.len)).symm f) ≫
      𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp, Equiv.apply_symm_apply]
  functor_unitIso_comp X := by
    change toIFasHomEquiv X X (𝟙 X) ≫ 𝟙 (InvolutiveNonCommSetCat.mk X.len) =
      𝟙 (InvolutiveNonCommSetCat.mk X.len)
    rw [Category.comp_id]; exact toIFasHomEquiv_id X

@[simp] theorem hyperoctahedralEquivIFas_functor_obj (X : HyperoctahedralCategory) :
    hyperoctahedralEquivIFas.functor.obj X = InvolutiveNonCommSetCat.mk X.len := rfl

@[simp] theorem hyperoctahedralEquivIFas_inverse_obj (X : InvolutiveNonCommSetCat) :
    hyperoctahedralEquivIFas.inverse.obj X = mk X.len := rfl

@[simp] theorem hyperoctahedralEquivIFas_map_toFun {X Y : HyperoctahedralCategory} (f : X ⟶ Y)
    (j : Fin (X.len + 1)) :
    (hyperoctahedralEquivIFas.functor.map f).toFun j =
      f.simplex.toOrderHom ((Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).perm j) := rfl

@[simp] theorem hyperoctahedralEquivIFas_map_sign {X Y : HyperoctahedralCategory} (f : X ⟶ Y)
    (j : Fin (X.len + 1)) :
    (hyperoctahedralEquivIFas.functor.map f).sign j =
      (Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).sign j := by
  change xor false ((Hyperoctahedral.equivSignedPerm _ f.hyp).sign j) = _; simp

@[simp] theorem hyperoctahedralEquivIFas_map_lt {X Y : HyperoctahedralCategory} (f : X ⟶ Y)
    (j₁ j₂ : Fin (X.len + 1)) :
    (hyperoctahedralEquivIFas.functor.map f).lt j₁ j₂ ↔
      f.simplex.toOrderHom ((Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).perm j₁) =
        f.simplex.toOrderHom ((Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).perm j₂) ∧
      (Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).perm j₁ <
        (Hyperoctahedral.equivSignedPerm (X.len + 1) f.hyp).perm j₂ := by
  change (InvolutiveNonCommSetCat.ofHypHom f.hyp ≫
    InvolutiveNonCommSetCat.ofSimplexHom f.simplex).lt j₁ j₂ ↔ _
  simp

/-- Canonical embedding `Δ ⥤ ΔH`. -/
@[expose] def toHyperoctahedral : SimplexCategory ⥤ HyperoctahedralCategory where
  obj a := mk a.len
  map φ := ⟨1, φ⟩
  map_id _ := rfl
  map_comp {a b c} f g := (toIFasHomEquiv (mk a.len) (mk c.len)).injective (by
    rw [toIFasHomEquiv_comp, toIFasHomEquiv_apply, toIFasHomEquiv_apply, toIFasHomEquiv_apply]
    dsimp only
    simp only [InvolutiveNonCommSetCat.ofHypHom_id, InvolutiveNonCommSetCat.ofSimplexHom_comp,
      Category.id_comp])

@[simp] theorem toHyperoctahedral_obj (a : SimplexCategory) :
    toHyperoctahedral.obj a = mk a.len := rfl

/-- Canonical embedding `H ⥤ ΔH`. -/
@[expose] def hypToHyperoctahedral : HyperoctahedralGroupoid ⥤ HyperoctahedralCategory where
  obj X := mk X.len
  map {X Y} b := ⟨b.val, eqToHom (by rw [b.eqLen])⟩
  map_id _ := rfl
  map_comp {X Y Z} b₁ b₂ := by
    cases b₁ with | mk hb₁ g₁ => cases b₂ with | mk hb₂ g₂ =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hb₁ hb₂; subst hb₁; subst hb₂
    refine (toIFasHomEquiv (mk x) (mk x)).injective ?_
    rw [toIFasHomEquiv_comp]
    change toIFasHomEquiv (mk x) (mk x) ⟨g₂ * g₁, 𝟙 _⟩ =
      toIFasHomEquiv (mk x) (mk x) ⟨g₁, 𝟙 _⟩ ≫ toIFasHomEquiv (mk x) (mk x) ⟨g₂, 𝟙 _⟩
    rw [toIFasHomEquiv_apply, toIFasHomEquiv_apply, toIFasHomEquiv_apply,
      InvolutiveNonCommSetCat.ofSimplexHom_id, Category.comp_id, Category.comp_id,
      Category.comp_id, InvolutiveNonCommSetCat.ofHypHom_comp]

@[simp] theorem hypToHyperoctahedral_obj (X : HyperoctahedralGroupoid) :
    hypToHyperoctahedral.obj X = mk X.len := rfl

private lemma eqToHom_hypToHyperoctahedral_map {n : ℕ} (g : Hyperoctahedral (n + 1))
    (h1 : mk n = hypToHyperoctahedral.obj (HyperoctahedralGroupoid.mk n))
    (h2 : hypToHyperoctahedral.obj (HyperoctahedralGroupoid.mk n) = mk n) :
    eqToHom h1 ≫ hypToHyperoctahedral.map (HyperoctahedralGroupoid.mkHom g) ≫ eqToHom h2 =
      ⟨g, 𝟙 ⦋n⦌⟩ := by
  change eqToHom (rfl : mk n = mk n) ≫ (⟨g, 𝟙 ⦋n⦌⟩ : mk n ⟶ mk n) ≫
    eqToHom (rfl : mk n = mk n) = ⟨g, 𝟙 ⦋n⦌⟩
  simp

private lemma eqToHom_toHyperoctahedral_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = toHyperoctahedral.obj ⦋n⦌) (h2 : toHyperoctahedral.obj ⦋m⦌ = mk m) :
    eqToHom h1 ≫ toHyperoctahedral.map φ ≫ eqToHom h2 = ⟨1, φ⟩ := by
  change eqToHom (rfl : mk n = mk n) ≫ (⟨1, φ⟩ : mk n ⟶ mk m) ≫
    eqToHom (rfl : mk m = mk m) = ⟨1, φ⟩
  simp

private lemma hyperoctahedral_invFun_eq {n m : ℕ} (g : Hyperoctahedral (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = hypToHyperoctahedral.obj (HyperoctahedralGroupoid.mk n))
    (h2 : hypToHyperoctahedral.obj (HyperoctahedralGroupoid.mk n) = mk n)
    (h3 : mk n = toHyperoctahedral.obj ⦋n⦌) (h4 : toHyperoctahedral.obj ⦋m⦌ = mk m) :
    (eqToHom h1 ≫ hypToHyperoctahedral.map (HyperoctahedralGroupoid.mkHom g) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ toHyperoctahedral.map φ ≫ eqToHom h4) = ⟨g, φ⟩ := by
  rw [eqToHom_hypToHyperoctahedral_map g h1 h2, eqToHom_toHyperoctahedral_map φ h3 h4]
  refine (toIFasHomEquiv (mk n) (mk m)).injective ?_
  rw [toIFasHomEquiv_comp, toIFasHomEquiv_apply, toIFasHomEquiv_apply, toIFasHomEquiv_apply]
  dsimp only
  simp only [InvolutiveNonCommSetCat.ofHypHom_id, InvolutiveNonCommSetCat.ofSimplexHom_id,
    Category.comp_id, Category.id_comp]

private noncomputable def hyperoctahedralFactorHomEquiv (X Y : HyperoctahedralCategory) :
    (X ⟶ Y) ≃ Σ Z : HyperoctahedralCategory,
      (HyperoctahedralGroupoid.mk X.len ⟶ HyperoctahedralGroupoid.mk Z.len) ×
        (⦋Z.len⦌ ⟶ ⦋Y.len⦌) where
  toFun f := ⟨X, (HyperoctahedralGroupoid.mkHom f.hyp, f.simplex)⟩
  invFun p :=
    (eqToHom (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk X.len)).symm ≫
        hypToHyperoctahedral.map p.2.1 ≫
        eqToHom (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk p.1.len))) ≫
      (eqToHom (toHyperoctahedral_obj ⦋p.1.len⦌).symm ≫ toHyperoctahedral.map p.2.2 ≫
        eqToHom (toHyperoctahedral_obj ⦋Y.len⦌))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m => cases f with | mk g φ =>
    have hcomp := hyperoctahedral_invFun_eq g φ
      (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk n)).symm
      (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk n))
      (toHyperoctahedral_obj ⦋n⦌).symm (toHyperoctahedral_obj ⦋m⦌)
    dsimp only
    rw [hcomp]
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, g⟩; dsimp only at hb; subst hb
    have hbeq : ({ eqLen := rfl, val := g } :
        HyperoctahedralGroupoid.mk n ⟶ HyperoctahedralGroupoid.mk n) =
        HyperoctahedralGroupoid.mkHom g := rfl
    have hcomp := hyperoctahedral_invFun_eq g a
      (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk n)).symm
      (hypToHyperoctahedral_obj (HyperoctahedralGroupoid.mk n))
      (toHyperoctahedral_obj ⦋n⦌).symm (toHyperoctahedral_obj ⦋m⦌)
    dsimp only
    rw [hbeq, hcomp]

/-- Unique category factorization `ΔH = Δ ∘ H`. -/
noncomputable def hyperoctahedralFactorization :
    FunctorHomology.CategoryFactorization toHyperoctahedral hypToHyperoctahedral where
  toA := ⟨fun X => ⦋X.len⦌, fun a => mk a.len, fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => HyperoctahedralGroupoid.mk X.len, fun B => mk B.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := hyperoctahedralFactorHomEquiv X Y
  homEquiv_symm_eq p := by
    rcases p with ⟨Z, b, a⟩
    dsimp only [hyperoctahedralFactorHomEquiv, Equiv.coe_fn_symm_mk]

end HyperoctahedralCategory

end CategoryTheory
