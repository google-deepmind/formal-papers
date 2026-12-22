/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Algebra.Homology.CategoryFactorization
public import PaperLib.AlgebraicTopology.SimplexCategory.CyclicDihedral
public import PaperLib.RepresentationTheory.WreathProduct.Hyperoctahedral.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Categories of Non-Commutative Sets and Skeletal Groupoids

This module formalizes the skeletal symmetric and hyperoctahedral groupoids (`SymmetricGroupoid`,
`SymmetricPosGroupoid`, `HyperoctahedralGroupoid`, `HyperoctahedralPosGroupoid`), the categories
of non-commutative sets `NonCommSetCat` (`F(as)`), based non-commutative sets
`BasedNonCommSetCat` (`Γ(as)`), and involutive non-commutative sets `InvolutiveNonCommSetCat`
(`IF(as)`), ordered fiber lists `fiberList`, and unique factorizations `F(as) = Δ ∘ S` and
`IF(as) = Δ ∘ H`.

## Main declarations

* `CategoryTheory.SymmetricPosSubgroup`, `CategoryTheory.HyperoctahedralPosSubgroup`:
  basepoint-fixing subgroups `Σ⁺_{n+1}` and `H⁺_{n+1}`.
* `CategoryTheory.NatGroupoidHom`, `CategoryTheory.SymmetricGroupoid`,
  `CategoryTheory.SymmetricPosGroupoid`, `CategoryTheory.HyperoctahedralGroupoid`,
  `CategoryTheory.HyperoctahedralPosGroupoid`: skeletal groupoids with `f ≫ g` corresponding to
  `g * f`.
* `CategoryTheory.NonCommSetCat`, `CategoryTheory.BasedNonCommSetCat`,
  `CategoryTheory.InvolutiveNonCommSetCat`: categories `F(as)`, `Γ(as)`, and `IF(as)` with
  ordered fiber lists `InvolutiveNonCommSetCat.fiberList` and unique factorizations
  `fasFactorization : F(as) = Δ ∘ S` and `ifasFactorization : IF(as) = Δ ∘ H`.
## References
* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral
  homology theories*, arXiv:2401.12884 (2024) (CC BY 4.0). -/

public section

namespace CategoryTheory
open Opposite Simplicial PaperLib

/-! ### 1. Basepoint-Fixing Subgroups and Skeletal Groupoids -/

section Groupoids
/-- The subgroup `Σ⁺_{n+1} ≤ Equiv.Perm (Fin (n + 1))` of permutations fixing `0`. -/
def SymmetricPosSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1))) where
  carrier := { σ | σ 0 = 0 }
  mul_mem' {a b} ha hb := by change a (b 0) = 0; rw [hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by change a⁻¹ 0 = 0; exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

@[simp] theorem mem_symmetricPosSubgroup_iff {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} :
    σ ∈ SymmetricPosSubgroup n ↔ σ 0 = 0 := Iff.rfl

/-- The subgroup `H⁺_{n+1} ≤ Hyperoctahedral (n + 1)` of elements fixing `0` with trivial `0`-th
sign flip (`g.right 0 = 0` and `g.left 0 = 1`). -/
def HyperoctahedralPosSubgroup (n : ℕ) : Subgroup (Hyperoctahedral (n + 1)) where
  carrier := { g | g.right 0 = 0 ∧ g.left 0 = 1 }
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp [SemidirectProduct.mul_right, Equiv.Perm.mul_apply, ha.1, hb.1]
    · have hinv : a.right⁻¹ • (0 : Fin (n + 1)) = 0 :=
        Equiv.Perm.inv_eq_iff_eq.mpr ha.1.symm
      rw [TauCeti.PermutationWreathProduct.mul_left, hinv, ha.2, hb.2, one_mul]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {g} hg := by
    have hr : (g⁻¹).right 0 = 0 := by
      change g.right⁻¹ 0 = 0; exact Equiv.Perm.inv_eq_iff_eq.mpr hg.1.symm
    refine ⟨hr, ?_⟩
    have hmul := congrArg (fun x : Hyperoctahedral (n + 1) => x.left 0) (inv_mul_cancel g)
    have hinv : (g⁻¹).right⁻¹ • (0 : Fin (n + 1)) = 0 := by
      change g.right 0 = 0; exact hg.1
    rw [TauCeti.PermutationWreathProduct.mul_left, hinv, hg.2, mul_one] at hmul
    exact hmul

@[simp] theorem mem_hyperoctahedralPosSubgroup_iff {n : ℕ} {g : Hyperoctahedral (n + 1)} :
    g ∈ HyperoctahedralPosSubgroup n ↔ g.right 0 = 0 ∧ g.left 0 = 1 := Iff.rfl

theorem mem_hyperoctahedralPosSubgroup_iff_signedPerm {n : ℕ} {g : Hyperoctahedral (n + 1)} :
    g ∈ HyperoctahedralPosSubgroup n ↔
      (Hyperoctahedral.equivSignedPerm (n + 1) g).perm 0 = 0 ∧
        (Hyperoctahedral.equivSignedPerm (n + 1) g).sign 0 = false := by
  rw [mem_hyperoctahedralPosSubgroup_iff, Hyperoctahedral.equivSignedPerm_perm,
    Hyperoctahedral.equivSignedPerm_sign]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1, h2]; rfl
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1] at h2
    have hcases : g.left 0 = 1 ∨ g.left 0 = Equiv.swap false true := by
      have : ∀ e : Equiv.Perm Bool, e = 1 ∨ e = Equiv.swap false true := by decide
      exact this (g.left 0)
    rcases hcases with hl | hl
    · exact hl
    · simp [hl] at h2

/-- Morphisms in a skeletal groupoid indexed by `G : ℕ → Type*`. -/
@[ext] structure NatGroupoidHom (G : ℕ → Type*) (n m : ℕ) : Type _ where
  /-- Proof that source and target dimensions agree. -/
  eqLen : n = m
  /-- Group element in `G n`. -/
  val : G n

namespace NatGroupoidHom

/-- Identity morphism in a skeletal groupoid indexed by `G : ℕ → Type*`. -/
@[expose] def id {G : ℕ → Type*} [∀ n, Group (G n)] (n : ℕ) : NatGroupoidHom G n n :=
  ⟨rfl, 1⟩

/-- Composition in a skeletal groupoid (`f ≫ g` corresponds to `g * f`). -/
@[expose] def comp {G : ℕ → Type*} [∀ n, Group (G n)] {n m k : ℕ}
    (f : NatGroupoidHom G n m) (g : NatGroupoidHom G m k) : NatGroupoidHom G n k :=
  ⟨f.eqLen.trans g.eqLen, (f.eqLen.symm ▸ g.val) * f.val⟩

/-- Inverse morphism in a skeletal groupoid indexed by `G : ℕ → Type*`. -/
@[expose] def inv {G : ℕ → Type*} [∀ n, Group (G n)] {n m : ℕ}
    (f : NatGroupoidHom G n m) : NatGroupoidHom G m n :=
  ⟨f.eqLen.symm, f.eqLen ▸ f.val⁻¹⟩

theorem id_comp {G : ℕ → Type*} [∀ n, Group (G n)] {n m : ℕ}
    (f : NatGroupoidHom G n m) : comp (id n) f = f := by
  rcases f with ⟨rfl, a⟩; simp [comp, id]

theorem comp_id {G : ℕ → Type*} [∀ n, Group (G n)] {n m : ℕ}
    (f : NatGroupoidHom G n m) : comp f (id m) = f := by
  rcases f with ⟨rfl, a⟩; simp [comp, id]

theorem assoc {G : ℕ → Type*} [∀ n, Group (G n)] {n m k l : ℕ}
    (f : NatGroupoidHom G n m) (g : NatGroupoidHom G m k) (h : NatGroupoidHom G k l) :
    comp (comp f g) h = comp f (comp g h) := by
  rcases f with ⟨rfl, a⟩; rcases g with ⟨rfl, b⟩; rcases h with ⟨rfl, c⟩
  simp [comp, mul_assoc]

theorem inv_comp {G : ℕ → Type*} [∀ n, Group (G n)] {n m : ℕ}
    (f : NatGroupoidHom G n m) : comp (inv f) f = id m := by
  rcases f with ⟨rfl, a⟩; simp [comp, inv, id]

theorem comp_inv {G : ℕ → Type*} [∀ n, Group (G n)] {n m : ℕ}
    (f : NatGroupoidHom G n m) : comp f (inv f) = id n := by
  rcases f with ⟨rfl, a⟩; simp [comp, inv, id]

end NatGroupoidHom

/-- Skeletal groupoid `S` of symmetric groups `Σ_{n+1}`. -/
@[ext] structure SymmetricGroupoid : Type where
  /-- Constructor `ℕ → SymmetricGroupoid`. -/
  mk ::
  /-- Dimension `n` (acting on `Fin (n + 1)`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace SymmetricGroupoid

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : SymmetricGroupoid) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} SymmetricGroupoid where
  Hom X Y := NatGroupoidHom (fun n => Equiv.Perm (Fin (n + 1))) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from a permutation `σ : Equiv.Perm (Fin (n + 1))`. -/
@[expose] def mkHom {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : mk n ⟶ mk n := ⟨rfl, σ⟩

@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : Equiv.Perm (Fin (n + 1))) = 𝟙 (mk n) := rfl

@[simp] theorem mkHom_comp {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) :
    mkHom σ ≫ mkHom τ = mkHom (τ * σ) := rfl

@[simp] theorem mkHom_inv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    CategoryTheory.inv (mkHom σ) = mkHom σ⁻¹ := by
  apply IsIso.inv_eq_of_hom_inv_id; simp

@[simp] theorem comp_val_self {n : ℕ} (f g : mk n ⟶ mk n) :
    (f ≫ g).val = g.val * f.val := by
  cases f with | mk hf a =>
  have h : hf = rfl := rfl
  change (NatGroupoidHom.comp ⟨hf, a⟩ g).val = g.val * a
  rw [h]; rfl

end SymmetricGroupoid

/-- Skeletal groupoid `S⁺` of basepoint-fixing symmetric groups `Σ⁺_{n+1}`. -/
@[ext] structure SymmetricPosGroupoid : Type where
  /-- Constructor `ℕ → SymmetricPosGroupoid`. -/
  mk ::
  /-- Dimension `n` (acting on `Fin (n + 1)` fixing `0`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace SymmetricPosGroupoid

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : SymmetricPosGroupoid) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} SymmetricPosGroupoid where
  Hom X Y := NatGroupoidHom (fun n => SymmetricPosSubgroup n) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from `σ ∈ SymmetricPosSubgroup n`. -/
@[expose] def mkHom {n : ℕ} (σ : SymmetricPosSubgroup n) : mk n ⟶ mk n := ⟨rfl, σ⟩

@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : SymmetricPosSubgroup n) = 𝟙 (mk n) := rfl

@[simp] theorem mkHom_comp {n : ℕ} (σ τ : SymmetricPosSubgroup n) :
    mkHom σ ≫ mkHom τ = mkHom (τ * σ) := rfl

@[simp] theorem mkHom_inv {n : ℕ} (σ : SymmetricPosSubgroup n) :
    CategoryTheory.inv (mkHom σ) = mkHom σ⁻¹ := by
  apply IsIso.inv_eq_of_hom_inv_id; simp

end SymmetricPosGroupoid

/-- Faithful embedding `S⁺ ⥤ S`. -/
@[expose] def symmetricPosToSymmetric : SymmetricPosGroupoid ⥤ SymmetricGroupoid where
  obj X := SymmetricGroupoid.mk X.len
  map f := ⟨f.eqLen, (f.val : Equiv.Perm (Fin (_ + 1)))⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hf hg; cases hf; cases hg; rfl

/-- Skeletal groupoid `H` of hyperoctahedral groups `H_{n+1}`. -/
@[ext] structure HyperoctahedralGroupoid : Type where
  /-- Constructor `ℕ → HyperoctahedralGroupoid`. -/
  mk ::
  /-- Dimension `n` (indexing `Hyperoctahedral (n + 1)`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace HyperoctahedralGroupoid

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : HyperoctahedralGroupoid) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} HyperoctahedralGroupoid where
  Hom X Y := NatGroupoidHom (fun n => Hyperoctahedral (n + 1)) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from `g : Hyperoctahedral (n + 1)`. -/
@[expose] def mkHom {n : ℕ} (g : Hyperoctahedral (n + 1)) : mk n ⟶ mk n := ⟨rfl, g⟩

@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : Hyperoctahedral (n + 1)) = 𝟙 (mk n) := rfl

@[simp] theorem mkHom_comp {n : ℕ} (g h : Hyperoctahedral (n + 1)) :
    mkHom g ≫ mkHom h = mkHom (h * g) := rfl

@[simp] theorem mkHom_inv {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    CategoryTheory.inv (mkHom g) = mkHom g⁻¹ := by
  apply IsIso.inv_eq_of_hom_inv_id; simp

@[simp] theorem comp_val_self {n : ℕ} (f g : mk n ⟶ mk n) :
    (f ≫ g).val = g.val * f.val := by
  cases f with | mk hf a =>
  have h : hf = rfl := rfl
  change (NatGroupoidHom.comp ⟨hf, a⟩ g).val = g.val * a
  rw [h]; rfl

end HyperoctahedralGroupoid

/-- Skeletal groupoid `H⁺` of basepoint-preserving hyperoctahedral subgroups `H⁺_{n+1}`. -/
@[ext] structure HyperoctahedralPosGroupoid : Type where
  /-- Constructor `ℕ → HyperoctahedralPosGroupoid`. -/
  mk ::
  /-- Dimension `n` (indexing `HyperoctahedralPosSubgroup n`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace HyperoctahedralPosGroupoid

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : HyperoctahedralPosGroupoid) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} HyperoctahedralPosGroupoid where
  Hom X Y := NatGroupoidHom (fun n => HyperoctahedralPosSubgroup n) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from `g ∈ HyperoctahedralPosSubgroup n`. -/
@[expose] def mkHom {n : ℕ} (g : HyperoctahedralPosSubgroup n) : mk n ⟶ mk n := ⟨rfl, g⟩

@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : HyperoctahedralPosSubgroup n) = 𝟙 (mk n) := rfl

@[simp] theorem mkHom_comp {n : ℕ} (g h : HyperoctahedralPosSubgroup n) :
    mkHom g ≫ mkHom h = mkHom (h * g) := rfl

@[simp] theorem mkHom_inv {n : ℕ} (g : HyperoctahedralPosSubgroup n) :
    CategoryTheory.inv (mkHom g) = mkHom g⁻¹ := by
  apply IsIso.inv_eq_of_hom_inv_id; simp

end HyperoctahedralPosGroupoid

/-- Faithful embedding `H⁺ ⥤ H`. -/
@[expose] def hyperoctahedralPosToHyperoctahedral :
    HyperoctahedralPosGroupoid ⥤ HyperoctahedralGroupoid where
  obj X := HyperoctahedralGroupoid.mk X.len
  map f := ⟨f.eqLen, (f.val : Hyperoctahedral (_ + 1))⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hf hg; cases hf; cases hg; rfl

end Groupoids

/-! ### 2. Strict Total Order Rank Bijection and Ordered Fiber Lists -/

section OrderPerm

private noncomputable def rankFilter {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun k => r k j) (fun _ => Classical.propDecidable _) Finset.univ

private lemma mem_rankFilter {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (j k : Fin (n + 1)) : k ∈ rankFilter r j ↔ r k j := by
  simp [rankFilter]

private noncomputable def orderRank {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (j : Fin (n + 1)) : ℕ :=
  (rankFilter r j).card

private lemma orderRank_lt {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hirr : ∀ i, ¬ r i i) (htr : ∀ {i j k}, r i j → r j k → r i k)
    {i j : Fin (n + 1)} (hij : r i j) : orderRank r i < orderRank r j := by
  refine Finset.card_lt_card ⟨fun k hk => ?_, ?_⟩
  · rw [mem_rankFilter] at hk ⊢; exact htr hk hij
  · intro hsub
    have hmem := hsub ((mem_rankFilter r j i).mpr hij)
    rw [mem_rankFilter] at hmem; exact hirr i hmem

private lemma orderRank_lt_succ {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hirr : ∀ i, ¬ r i i) (j : Fin (n + 1)) : orderRank r j < n + 1 := by
  have hsub : rankFilter r j ⊆ Finset.univ.erase j := fun k hk => by
    rw [mem_rankFilter] at hk
    exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact hirr k hk, Finset.mem_univ k⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hc
  change orderRank r j ≤ (n + 1) - 1 at hc; omega

private noncomputable def strictTotalOrderPerm {n : ℕ}
    (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hirr : ∀ i, ¬ r i i) (htr : ∀ {i j k}, r i j → r j k → r i k)
    (htot : ∀ i j, i ≠ j → r i j ∨ r j i) : Equiv.Perm (Fin (n + 1)) :=
  let toFun : Fin (n + 1) → Fin (n + 1) := fun j => ⟨orderRank r j, orderRank_lt_succ r hirr j⟩
  have hinj : Function.Injective toFun := fun i j hij => by
    by_contra hne
    rcases htot i j hne with h | h
    · have hlt := orderRank_lt r hirr htr h
      have hv := congrArg Fin.val hij; simp only [toFun] at hv; omega
    · have hlt := orderRank_lt r hirr htr h
      have hv := congrArg Fin.val hij; simp only [toFun] at hv; omega
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)

private lemma strictTotalOrderPerm_lt_iff {n : ℕ}
    (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hirr : ∀ i, ¬ r i i) (htr : ∀ {i j k}, r i j → r j k → r i k)
    (htot : ∀ i j, i ≠ j → r i j ∨ r j i) (i j : Fin (n + 1)) :
    strictTotalOrderPerm r hirr htr htot i < strictTotalOrderPerm r hirr htr htot j ↔ r i j := by
  constructor
  · intro hlt
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hlt
    rcases htot i j hne with h | h
    · exact h
    · have hord := orderRank_lt r hirr htr h
      change orderRank r i < orderRank r j at hlt; omega
  · intro hij; exact orderRank_lt r hirr htr hij

private lemma strictTotalOrderPerm_eq_of_iff {n : ℕ}
    (r : Fin (n + 1) → Fin (n + 1) → Prop)
    (hirr : ∀ i, ¬ r i i) (htr : ∀ {i j k}, r i j → r j k → r i k)
    (htot : ∀ i j, i ≠ j → r i j ∨ r j i) {σ : Equiv.Perm (Fin (n + 1))}
    (hiff : ∀ i j, r i j ↔ σ i < σ j) : σ = strictTotalOrderPerm r hirr htr htot := by
  ext j
  have h1 : rankFilter r j = Finset.univ.filter fun k => σ k < σ j := by
    ext k; simp only [mem_rankFilter, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  have h2 : (Finset.univ.filter fun k => σ k < σ j).card = (σ j).val := by
    have heq : (Finset.univ.filter fun k => σ k < σ j) =
        (Finset.univ.filter fun x : Fin (n + 1) => x < σ j).map σ.symm.toEmbedding := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hk; exact ⟨σ k, hk, σ.symm_apply_apply k⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [heq, Finset.card_map]
    have hfin : (Finset.univ.filter fun x : Fin (n + 1) => x < σ j) =
        (Finset.range (σ j).val).attachFin (fun _ hm =>
          Nat.lt_trans (Finset.mem_range.mp hm) (σ j).isLt) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range, Fin.lt_def]
    rw [hfin, Finset.card_attachFin, Finset.card_range]
  change (σ j).val = orderRank r j
  have hc := congrArg Finset.card h1
  rw [h2] at hc; exact hc.symm

private lemma list_eq_of_nodup_pairwise {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hn₁ : l₁.Nodup) (hn₂ : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (hp₁ : l₁.Pairwise R) (hp₂ : l₂.Pairwise R)
    (hasym : ∀ x ∈ l₁, ∀ y ∈ l₁, R x y → R y x → False) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (List.not_mem_nil)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (List.not_mem_nil)
    | cons b t₂ =>
      have hab : a = b := by
        by_contra hne
        have hb1 : b ∈ t₁ := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb
          · exact absurd rfl hne
          · exact hb
        have ha2 : a ∈ t₂ := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha
          · exact absurd rfl hne
          · exact ha
        exact hasym a List.mem_cons_self b ((hmem b).mpr List.mem_cons_self)
          ((List.pairwise_cons.mp hp₁).1 b hb1) ((List.pairwise_cons.mp hp₂).1 a ha2)
      subst hab; congr 1
      have hmem' : ∀ x, x ∈ t₁ ↔ x ∈ t₂ := fun x => by
        by_cases hxa : x = a
        · subst hxa; exact ⟨fun h => absurd h (List.nodup_cons.mp hn₁).1,
            fun h => absurd h (List.nodup_cons.mp hn₂).1⟩
        · have hx := hmem x; simp only [List.mem_cons, hxa, false_or] at hx; exact hx
      exact ih (List.nodup_cons.mp hn₁).2 (List.nodup_cons.mp hn₂).2 hmem'
        (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
        (fun x hx y hy => hasym x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

private lemma lex_irr {n m : ℕ} (toFun : Fin (n + 1) → Fin (m + 1))
    (lt : Fin (n + 1) → Fin (n + 1) → Prop) (lt_irr : ∀ j, ¬ lt j j) (j : Fin (n + 1)) :
    ¬ (toFun j < toFun j ∨ (toFun j = toFun j ∧ lt j j)) := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irr j h

private lemma lex_trans {n m : ℕ} (toFun : Fin (n + 1) → Fin (m + 1))
    (lt : Fin (n + 1) → Fin (n + 1) → Prop)
    (lt_tr : ∀ {a b c}, lt a b → lt b c → lt a c) {a b c : Fin (n + 1)} :
    (toFun a < toFun b ∨ (toFun a = toFun b ∧ lt a b)) →
      (toFun b < toFun c ∨ (toFun b = toFun c ∧ lt b c)) →
      (toFun a < toFun c ∨ (toFun a = toFun c ∧ lt a c)) := by
  rintro (h1 | ⟨h1e, h1⟩) (h2 | ⟨h2e, h2⟩)
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h1e.symm ▸ h2)
  · exact Or.inr ⟨h1e.trans h2e, lt_tr h1 h2⟩

private lemma lex_total {n m : ℕ} (toFun : Fin (n + 1) → Fin (m + 1))
    (lt : Fin (n + 1) → Fin (n + 1) → Prop)
    (lt_tot : ∀ {a b}, toFun a = toFun b → a ≠ b → lt a b ∨ lt b a) (a b : Fin (n + 1))
    (hne : a ≠ b) :
    (toFun a < toFun b ∨ (toFun a = toFun b ∧ lt a b)) ∨
      (toFun b < toFun a ∨ (toFun b = toFun a ∧ lt b a)) := by
  rcases lt_trichotomy (toFun a) (toFun b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_tot h hne with h1 | h1
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h1⟩)
  · exact Or.inr (Or.inl h)

end OrderPerm

/-! ### 3. Categories of Non-Commutative Sets `F(as)` and `Γ(as)` -/

/-- The category `F(as)` of non-commutative sets: skeletal objects `mk n` (`n : ℕ`), with
morphisms consisting of maps `Fin (n + 1) → Fin (m + 1)` equipped with strict total orders on all
fibers. -/
@[ext] structure NonCommSetCat : Type where
  /-- Constructor `ℕ → NonCommSetCat`. -/
  mk ::
  /-- Dimension `n` (representing the finite set `[n] = Fin (n + 1)`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace NonCommSetCat

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : NonCommSetCat) : mk x.len = x := rfl

/-- A morphism `X ⟶ Y` in `NonCommSetCat` (`F(as)`): a map `toFun : Fin (X.len + 1) →
Fin (Y.len + 1)` with a strict total order `lt` on each fiber `toFun⁻¹(i)`. -/
structure Hom (X Y : NonCommSetCat) : Type where
  /-- Underlying map of finite sets. -/
  toFun : Fin (X.len + 1) → Fin (Y.len + 1)
  /-- Bundled strict total order relation on each fiber `toFun⁻¹(i)` with its axioms. -/
  fiberOrder :
    { lt : Fin (X.len + 1) → Fin (X.len + 1) → Prop //
      (∀ {j₁ j₂}, lt j₁ j₂ → toFun j₁ = toFun j₂) ∧ (∀ j, ¬ lt j j) ∧
      (∀ {j₁ j₂ j₃}, lt j₁ j₂ → lt j₂ j₃ → lt j₁ j₃) ∧
      (∀ {j₁ j₂}, toFun j₁ = toFun j₂ → j₁ ≠ j₂ → lt j₁ j₂ ∨ lt j₂ j₁) }

/-- Strict total order relation within each fiber. -/
abbrev Hom.lt {X Y : NonCommSetCat} (f : Hom X Y) :
    Fin (X.len + 1) → Fin (X.len + 1) → Prop := f.fiberOrder.val

theorem Hom.lt_same {X Y : NonCommSetCat} (f : Hom X Y) {j₁ j₂} (h : f.lt j₁ j₂) :
    f.toFun j₁ = f.toFun j₂ := f.fiberOrder.property.1 h

theorem Hom.lt_irrefl {X Y : NonCommSetCat} (f : Hom X Y) (j) : ¬ f.lt j j :=
    f.fiberOrder.property.2.1 j

theorem Hom.lt_trans {X Y : NonCommSetCat} (f : Hom X Y) {j₁ j₂ j₃}
    (h₁ : f.lt j₁ j₂) (h₂ : f.lt j₂ j₃) : f.lt j₁ j₃ := f.fiberOrder.property.2.2.1 h₁ h₂

theorem Hom.lt_total {X Y : NonCommSetCat} (f : Hom X Y) {j₁ j₂}
    (h : f.toFun j₁ = f.toFun j₂) (hne : j₁ ≠ j₂) : f.lt j₁ j₂ ∨ f.lt j₂ j₁ :=
  f.fiberOrder.property.2.2.2 h hne

@[ext] theorem hom_ext {X Y : NonCommSetCat} {f g : Hom X Y}
    (hf : f.toFun = g.toFun) (hlt : ∀ j₁ j₂, f.lt j₁ j₂ ↔ g.lt j₁ j₂) : f = g := by
  cases f with | mk ff fo => cases g with | mk gf go =>
  dsimp at hf; subst hf
  cases fo with | mk flt hp1 => cases go with | mk glt hp2 =>
  dsimp [Hom.lt] at hlt
  have hlt' : flt = glt := funext fun a => funext fun b => propext (hlt a b)
  subst hlt'; rfl

instance smallCategory : SmallCategory.{0} NonCommSetCat where
  Hom X Y := Hom X Y
  id X :=
    ⟨id, ⟨fun _ _ => False, False.elim, fun _ => id, False.elim, fun h hne => absurd h hne⟩⟩
  comp {X Y Z} f g := ⟨g.toFun ∘ f.toFun,
    ⟨fun j₁ j₂ => (f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨ g.lt (f.toFun j₁) (f.toFun j₂),
      (by
        rintro j₁ j₂ (⟨h, _⟩ | h)
        · exact congrArg g.toFun h
        · exact g.lt_same h),
      (fun j h => by
        rcases h with ⟨_, h⟩ | h
        · exact f.lt_irrefl j h
        · exact g.lt_irrefl _ h),
      (by
        rintro j₁ j₂ j₃ (⟨h12, hf12⟩ | hg12) (⟨h23, hf23⟩ | hg23)
        · exact Or.inl ⟨h12.trans h23, f.lt_trans hf12 hf23⟩
        · rw [h12]; exact Or.inr hg23
        · rw [← h23]; exact Or.inr hg12
        · exact Or.inr (g.lt_trans hg12 hg23)),
      (fun {j₁ j₂} h hne => by
        by_cases hf : f.toFun j₁ = f.toFun j₂
        · rcases f.lt_total hf hne with h1 | h2
          · exact Or.inl (Or.inl ⟨hf, h1⟩)
          · exact Or.inr (Or.inl ⟨hf.symm, h2⟩)
        · rcases g.lt_total h hf with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2))⟩⟩
  id_comp f := hom_ext rfl fun _ _ => by simp [Hom.lt]
  comp_id f := hom_ext rfl fun j₁ j₂ => by
    change (f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨ False ↔ f.lt j₁ j₂
    exact ⟨fun h => h.elim (fun ⟨_, h⟩ => h) False.elim, fun h => Or.inl ⟨f.lt_same h, h⟩⟩
  assoc f g h := hom_ext rfl fun j₁ j₂ => by
    change (g.toFun (f.toFun j₁) = g.toFun (f.toFun j₂) ∧
        ((f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨ g.lt (f.toFun j₁) (f.toFun j₂))) ∨
        h.lt (g.toFun (f.toFun j₁)) (g.toFun (f.toFun j₂)) ↔
      (f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨
        (g.toFun (f.toFun j₁) = g.toFun (f.toFun j₂) ∧ g.lt (f.toFun j₁) (f.toFun j₂)) ∨
        h.lt (g.toFun (f.toFun j₁)) (g.toFun (f.toFun j₂))
    exact ⟨fun
      | .inl ⟨_, .inl ⟨hff, hf⟩⟩ => .inl ⟨hff, hf⟩
      | .inl ⟨_, .inr hg⟩ => .inr (.inl ⟨g.lt_same hg, hg⟩)
      | .inr hh => .inr (.inr hh), fun
      | .inl ⟨hff, hf⟩ => .inl ⟨congrArg g.toFun hff, .inl ⟨hff, hf⟩⟩
      | .inr (.inl ⟨_, hg⟩) => .inl ⟨g.lt_same hg, .inr hg⟩
      | .inr (.inr hh) => .inr hh⟩

@[simp] theorem id_toFun (X : NonCommSetCat) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp] theorem id_lt (X : NonCommSetCat) (j₁ j₂ : Fin (X.len + 1)) :
    (𝟙 X : X ⟶ X).lt j₁ j₂ ↔ False := Iff.rfl

@[simp] theorem comp_toFun {X Y Z : NonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

@[simp] theorem comp_lt {X Y Z : NonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (j₁ j₂ : Fin (X.len + 1)) :
    (f ≫ g).lt j₁ j₂ ↔
      (f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨ g.lt (f.toFun j₁) (f.toFun j₂) := Iff.rfl

/-- Lift of a simplex morphism `φ : a ⟶ b` into `NonCommSetCat`. -/
@[expose] def ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) : mk a.len ⟶ mk b.len :=
  ⟨φ.toOrderHom, ⟨fun j₁ j₂ => φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂,
    (fun h => h.1), (fun _ h => lt_irrefl _ h.2),
    (fun h1 h2 => ⟨h1.1.trans h2.1, lt_trans h1.2 h2.2⟩),
    (fun {j₁ j₂} h hne => by
      rcases lt_trichotomy j₁ j₂ with h1 | h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact absurd h1 hne
      · exact Or.inr ⟨h.symm, h1⟩)⟩⟩

@[simp] theorem ofSimplexHom_toFun {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).toFun = φ.toOrderHom := rfl

@[simp] theorem ofSimplexHom_lt {a b : SimplexCategory} (φ : a ⟶ b)
    (j₁ j₂ : Fin (a.len + 1)) :
    (ofSimplexHom φ).lt j₁ j₂ ↔ φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂ := Iff.rfl

@[simp] theorem ofSimplexHom_id (a : SimplexCategory) :
    ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) :=
  hom_ext rfl fun _ _ =>
    ⟨fun ⟨h, hlt⟩ => by
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq] at h
      subst h; exact absurd hlt (lt_irrefl _), False.elim⟩

@[simp] theorem ofSimplexHom_comp {a b c : SimplexCategory} (x : a ⟶ b) (y : b ⟶ c) :
    ofSimplexHom (x ≫ y) = ofSimplexHom x ≫ ofSimplexHom y :=
  hom_ext rfl fun j₁ j₂ => by
    simp only [ofSimplexHom_lt, comp_lt, ofSimplexHom_toFun, SimplexCategory.comp_toOrderHom,
      OrderHom.comp_coe]
    constructor
    · rintro ⟨h12, hlt⟩
      by_cases h : x.toOrderHom j₁ = x.toOrderHom j₂
      · exact Or.inl ⟨h, h, hlt⟩
      · exact Or.inr ⟨h12, lt_of_le_of_ne (x.toOrderHom.monotone hlt.le) h⟩
    · rintro (⟨_, _, hlt⟩ | ⟨h12, hlt⟩)
      · exact ⟨congrArg y.toOrderHom ‹_›, hlt⟩
      · exact ⟨h12, by
          by_contra hge; rw [not_lt] at hge
          have hle := x.toOrderHom.monotone hge; exact absurd hlt (not_lt_of_ge hle)⟩

/-- Canonical embedding `SimplexCategory ⥤ NonCommSetCat` giving each fiber its natural order. -/
@[expose] def toNonComm : SimplexCategory ⥤ NonCommSetCat where
  obj a := mk a.len
  map φ := ofSimplexHom φ
  map_id := ofSimplexHom_id
  map_comp := ofSimplexHom_comp

@[simp] theorem toNonComm_obj (a : SimplexCategory) : toNonComm.obj a = mk a.len := rfl

theorem toNonComm_map_def {a b : SimplexCategory} (φ : a ⟶ b) :
    (toNonComm.map φ : mk a.len ⟶ mk b.len) = ofSimplexHom φ := rfl

@[simp] theorem toNonComm_map_toFun {a b : SimplexCategory} (φ : a ⟶ b) :
    (toNonComm.map φ).toFun = φ.toOrderHom := rfl

@[simp] theorem toNonComm_map_lt {a b : SimplexCategory} (φ : a ⟶ b)
    (j₁ j₂ : Fin (a.len + 1)) :
    (toNonComm.map φ).lt j₁ j₂ ↔ φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂ := Iff.rfl

instance instFaithfulToNonComm : toNonComm.Faithful where
  map_injective h := by
    ext1; exact OrderHom.ext _ _ (congrArg Hom.toFun h)

/-- Lift of a permutation `σ : Equiv.Perm (Fin (n + 1))` into `NonCommSetCat`. -/
@[expose] def ofPermHom {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : mk n ⟶ mk n :=
  ⟨σ, ⟨fun _ _ => False, False.elim, fun _ => id, False.elim,
    fun h hne => absurd (σ.injective h) hne⟩⟩

@[simp] theorem ofPermHom_toFun {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (ofPermHom σ).toFun = σ := rfl

@[simp] theorem ofPermHom_lt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j₁ j₂ : Fin (n + 1)) :
    (ofPermHom σ).lt j₁ j₂ ↔ False := Iff.rfl

@[simp] theorem ofPermHom_id (n : ℕ) : ofPermHom (1 : Equiv.Perm (Fin (n + 1))) = 𝟙 (mk n) :=
  hom_ext rfl fun _ _ => Iff.rfl

@[simp] theorem ofPermHom_comp {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) :
    ofPermHom (τ * σ) = ofPermHom σ ≫ ofPermHom τ :=
  hom_ext rfl fun _ _ => by simp

/-- Canonical embedding `SymmetricGroupoid ⥤ NonCommSetCat`. -/
@[expose] def symmToNonComm : SymmetricGroupoid ⥤ NonCommSetCat where
  obj X := mk X.len
  map {X Y} f := ⟨fun j => Fin.cast (congrArg Nat.succ f.eqLen) (f.val j),
    ⟨fun _ _ => False, False.elim, fun _ => id, False.elim,
      fun {j₁ j₂} h hne => by
        have hv := congrArg (Fin.val : Fin (Y.len + 1) → ℕ) h
        simp only [Fin.val_cast] at hv
        exact absurd (f.val.injective (Fin.ext hv)) hne⟩⟩
  map_id _ := hom_ext rfl fun _ _ => Iff.rfl
  map_comp {X Y Z} f g := by
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    cases f with | mk hf a => cases g with | mk hg b =>
    dsimp only at hf hg; cases hf; cases hg
    apply hom_ext
    · ext j
      simp only [comp_toFun, Function.comp_apply, Fin.val_cast]
      have hcomp : ({ eqLen := rfl, val := a } ≫ { eqLen := rfl, val := b } :
          SymmetricGroupoid.mk x ⟶ SymmetricGroupoid.mk x).val = b * a :=
        SymmetricGroupoid.comp_val_self _ _
      rw [hcomp]; rfl
    · intro _ _; simp [Hom.lt]

@[simp] theorem symmToNonComm_obj (X : SymmetricGroupoid) : symmToNonComm.obj X = mk X.len := rfl

theorem symmToNonComm_map_def {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (symmToNonComm.map (SymmetricGroupoid.mkHom σ) : mk n ⟶ mk n) = ofPermHom σ :=
  hom_ext rfl fun _ _ => Iff.rfl

@[simp] theorem symmToNonComm_map_toFun {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (symmToNonComm.map (SymmetricGroupoid.mkHom σ)).toFun = σ := rfl

@[simp] theorem symmToNonComm_map_lt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (j₁ j₂ : Fin (n + 1)) : (symmToNonComm.map (SymmetricGroupoid.mkHom σ)).lt j₁ j₂ ↔ False :=
  Iff.rfl

/-- Canonical permutation component `Σ_{n+1}` in the factorization of `f : X ⟶ Y` in `F(as)`. -/
noncomputable def fasPerm {X Y : NonCommSetCat} (f : X ⟶ Y) :
    Equiv.Perm (Fin (X.len + 1)) :=
  strictTotalOrderPerm (fun a b => f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b))
    (lex_irr f.toFun f.lt f.lt_irrefl) (lex_trans f.toFun f.lt f.lt_trans)
    (lex_total f.toFun f.lt f.lt_total)

private lemma fasPerm_lt_iff {X Y : NonCommSetCat} (f : X ⟶ Y) (a b : Fin (X.len + 1)) :
    fasPerm f a < fasPerm f b ↔ (f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b)) := by
  dsimp only [fasPerm]
  exact strictTotalOrderPerm_lt_iff
    (fun a b => f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b))
    (lex_irr f.toFun f.lt f.lt_irrefl) (lex_trans f.toFun f.lt f.lt_trans)
    (lex_total f.toFun f.lt f.lt_total) a b

/-- Canonical simplicial component `⦋n⦌ ⟶ ⦋m⦌` in the factorization of `f : X ⟶ Y` in `F(as)`. -/
noncomputable def fasSimplex {X Y : NonCommSetCat} (f : X ⟶ Y) : ⦋X.len⦌ ⟶ ⦋Y.len⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => f.toFun ((fasPerm f).symm i)
      monotone' := fun i₁ i₂ hle => by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · have hlex : (fasPerm f ((fasPerm f).symm i₁)) < (fasPerm f ((fasPerm f).symm i₂)) := by
            simpa using hlt
          rw [fasPerm_lt_iff] at hlex
          rcases hlex with h | ⟨he, _⟩
          · exact h.le
          · exact he.le }

@[simp] theorem eqToHom_toFun {X Y : NonCommSetCat} (h : X = Y) (j : Fin (X.len + 1)) :
    (eqToHom h).toFun j = Fin.cast (by rw [h]) j := by subst h; rfl

@[simp] theorem eqToHom_lt {X Y : NonCommSetCat} (h : X = Y) (j₁ j₂ : Fin (X.len + 1)) :
    (eqToHom h).lt j₁ j₂ ↔ False := by subst h; rfl

@[simp] private lemma fasSimplex_apply {X Y : NonCommSetCat} (f : X ⟶ Y) (i : Fin (X.len + 1)) :
    (fasSimplex f).toOrderHom i = f.toFun ((fasPerm f).symm i) := rfl

theorem fas_eq_factor {X Y : NonCommSetCat} (f : X ⟶ Y) :
    f = ofPermHom (fasPerm f) ≫ ofSimplexHom (fasSimplex f) := by
  apply hom_ext
  · ext j
    rw [comp_toFun, Function.comp_apply, ofPermHom_toFun, ofSimplexHom_toFun,
      fasSimplex_apply, (fasPerm f).symm_apply_apply]
  · intro j₁ j₂; simp only [comp_lt, ofPermHom_toFun, ofPermHom_lt, and_false, false_or,
      ofSimplexHom_lt]
    change f.lt j₁ j₂ ↔
      (fasSimplex f).toOrderHom (fasPerm f j₁) = (fasSimplex f).toOrderHom (fasPerm f j₂) ∧
        fasPerm f j₁ < fasPerm f j₂
    rw [fasSimplex_apply, fasSimplex_apply, (fasPerm f).symm_apply_apply,
      (fasPerm f).symm_apply_apply, fasPerm_lt_iff]
    constructor
    · intro h; exact ⟨f.lt_same h, Or.inr ⟨f.lt_same h, h⟩⟩
    · rintro ⟨he, h | ⟨_, h⟩⟩
      · exact absurd he (ne_of_lt h)
      · exact h

theorem fasPerm_of_factor {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    fasPerm (ofPermHom σ ≫ ofSimplexHom φ) = σ := by
  dsimp only [fasPerm]
  let u := ofPermHom σ ≫ ofSimplexHom φ
  refine (strictTotalOrderPerm_eq_of_iff
    (fun a b => u.toFun a < u.toFun b ∨ (u.toFun a = u.toFun b ∧ u.lt a b))
    (lex_irr u.toFun u.lt u.lt_irrefl) (lex_trans u.toFun u.lt u.lt_trans)
    (lex_total u.toFun u.lt u.lt_total) fun a b => ?_).symm
  dsimp only [u]
  simp only [comp_toFun, ofPermHom_toFun, ofSimplexHom_toFun, Function.comp_apply,
    comp_lt, ofPermHom_lt, and_false, false_or, ofSimplexHom_lt]
  constructor
  · rintro (hlt | ⟨_, _, h⟩)
    · by_contra hge; rw [not_lt] at hge
      exact absurd hlt (not_lt_of_ge (φ.toOrderHom.monotone hge))
    · exact h
  · intro hlt
    rcases lt_or_eq_of_le (φ.toOrderHom.monotone hlt.le) with h | he
    · exact Or.inl h
    · exact Or.inr ⟨he, he, hlt⟩

theorem fasSimplex_of_factor {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    fasSimplex (ofPermHom σ ≫ ofSimplexHom φ) = φ := by
  ext1; refine OrderHom.ext _ _ (funext fun i => ?_)
  change φ.toOrderHom (σ ((fasPerm (ofPermHom σ ≫ ofSimplexHom φ)).symm i)) = φ.toOrderHom i
  rw [fasPerm_of_factor, σ.apply_symm_apply]

private lemma eqToHom_symmToNonComm_map {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h1 : mk n = symmToNonComm.obj (SymmetricGroupoid.mk n))
    (h2 : symmToNonComm.obj (SymmetricGroupoid.mk n) = mk n) :
    eqToHom h1 ≫ symmToNonComm.map (SymmetricGroupoid.mkHom σ) ≫ eqToHom h2 = ofPermHom σ := by
  change eqToHom (rfl : mk n = mk n) ≫ ofPermHom σ ≫ eqToHom (rfl : mk n = mk n) = ofPermHom σ
  simp

private lemma eqToHom_toNonComm_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = toNonComm.obj ⦋n⦌) (h2 : toNonComm.obj ⦋m⦌ = mk m) :
    eqToHom h1 ≫ toNonComm.map φ ≫ eqToHom h2 = ofSimplexHom φ := by
  change eqToHom (rfl : mk n = mk n) ≫ ofSimplexHom φ ≫ eqToHom (rfl : mk m = mk m) =
    ofSimplexHom φ
  simp

private lemma fas_invFun_eq {n m : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = symmToNonComm.obj (SymmetricGroupoid.mk n))
    (h2 : symmToNonComm.obj (SymmetricGroupoid.mk n) = mk n)
    (h3 : mk n = toNonComm.obj ⦋n⦌)
    (h4 : toNonComm.obj ⦋m⦌ = mk m) :
    (eqToHom h1 ≫ symmToNonComm.map (SymmetricGroupoid.mkHom σ) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ toNonComm.map φ ≫ eqToHom h4) =
      ofPermHom σ ≫ ofSimplexHom φ := by
  rw [eqToHom_symmToNonComm_map σ h1 h2, eqToHom_toNonComm_map φ h3 h4]

/-- Morphism factorization equivalence for `F(as) = Δ ∘ S`. -/
@[expose] noncomputable def fasFactorHomEquiv (X Y : NonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : NonCommSetCat,
      (SymmetricGroupoid.mk X.len ⟶ SymmetricGroupoid.mk Z.len) × (⦋Z.len⦌ ⟶ ⦋Y.len⦌) where
  toFun f := ⟨X, (SymmetricGroupoid.mkHom (fasPerm f), fasSimplex f)⟩
  invFun p :=
    (eqToHom (symmToNonComm_obj (SymmetricGroupoid.mk X.len)).symm ≫
        symmToNonComm.map p.2.1 ≫
        eqToHom (symmToNonComm_obj (SymmetricGroupoid.mk p.1.len))) ≫
      (eqToHom (toNonComm_obj ⦋p.1.len⦌).symm ≫ toNonComm.map p.2.2 ≫
        eqToHom (toNonComm_obj ⦋Y.len⦌))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m =>
    dsimp only
    rw [fas_invFun_eq (fasPerm f) (fasSimplex f)]
    exact (fas_eq_factor f).symm
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, σ⟩; dsimp only at hb; subst hb
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact congrArg SymmetricGroupoid.mkHom
        ((congrArg fasPerm (fas_invFun_eq σ a _ _ _ _)).trans (fasPerm_of_factor σ a))
    · exact (congrArg fasSimplex (fas_invFun_eq σ a _ _ _ _)).trans (fasSimplex_of_factor σ a)

/-- Unique category factorization `F(as) = Δ ∘ S`. -/
@[expose] noncomputable def fasFactorization :
    FunctorHomology.CategoryFactorization toNonComm symmToNonComm where
  toA := ⟨fun X => ⦋X.len⦌, fun a => mk a.len, fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => SymmetricGroupoid.mk X.len, fun B => mk B.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := fasFactorHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

end NonCommSetCat

/-- The category `Γ(as)` of based non-commutative sets: morphisms in `F(as)` preserving `0`. -/
@[ext] structure BasedNonCommSetCat : Type where
  /-- Constructor `ℕ → BasedNonCommSetCat`. -/
  mk ::
  /-- Dimension `n` (representing the pointed finite set `[n]` with basepoint `0`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace BasedNonCommSetCat

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : BasedNonCommSetCat) : mk x.len = x := rfl

/-- A morphism `X ⟶ Y` in `Γ(as)` is a morphism `val : NonCommSetCat.mk X.len ⟶
NonCommSetCat.mk Y.len` satisfying `val.toFun 0 = 0`. -/
@[ext] structure Hom (X Y : BasedNonCommSetCat) : Type where
  /-- Underlying morphism in `NonCommSetCat`. -/
  val : NonCommSetCat.mk X.len ⟶ NonCommSetCat.mk Y.len
  /-- Basepoint preservation `val.toFun 0 = 0`. -/
  zero_eq : val.toFun 0 = 0

instance smallCategory : SmallCategory.{0} BasedNonCommSetCat where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 (NonCommSetCat.mk X.len), rfl⟩
  comp f g := ⟨f.val ≫ g.val, by simp [f.zero_eq, g.zero_eq]⟩
  id_comp f := Hom.ext (Category.id_comp f.val)
  comp_id f := Hom.ext (Category.comp_id f.val)
  assoc f g h := Hom.ext (Category.assoc f.val g.val h.val)

@[simp] theorem id_val (X : BasedNonCommSetCat) :
    (𝟙 X : X ⟶ X).val = 𝟙 (NonCommSetCat.mk X.len) := rfl

@[simp] theorem comp_val {X Y Z : BasedNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := rfl

/-- Faithful inclusion `Γ(as) ⥤ F(as)`. -/
@[expose] def basedToNonComm : BasedNonCommSetCat ⥤ NonCommSetCat where
  obj X := NonCommSetCat.mk X.len
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem basedToNonComm_obj (X : BasedNonCommSetCat) :
    basedToNonComm.obj X = NonCommSetCat.mk X.len := rfl

@[simp] theorem basedToNonComm_map {X Y : BasedNonCommSetCat} (f : X ⟶ Y) :
    basedToNonComm.map f = f.val := rfl

instance instFaithfulBasedToNonComm : basedToNonComm.Faithful where
  map_injective h := Hom.ext h

/-- Canonical inclusion `S⁺ ⥤ Γ(as)`. -/
@[expose] def symmPosToBasedNonComm : SymmetricPosGroupoid ⥤ BasedNonCommSetCat where
  obj X := mk X.len
  map {X Y} f :=
    { val := NonCommSetCat.symmToNonComm.map (symmetricPosToSymmetric.map f)
      zero_eq := by
        cases f with | mk hf σ => cases X with | mk x => cases Y with | mk y =>
        dsimp only at hf; cases hf; exact σ.prop }
  map_id _ := Hom.ext rfl
  map_comp {X Y Z} f g := by
    apply Hom.ext
    change NonCommSetCat.symmToNonComm.map (symmetricPosToSymmetric.map (f ≫ g)) =
      NonCommSetCat.symmToNonComm.map (symmetricPosToSymmetric.map f) ≫
        NonCommSetCat.symmToNonComm.map (symmetricPosToSymmetric.map g)
    rw [Functor.map_comp, Functor.map_comp]

@[simp] theorem symmPosToBasedNonComm_obj (X : SymmetricPosGroupoid) :
    symmPosToBasedNonComm.obj X = mk X.len := rfl

end BasedNonCommSetCat

/-! ### 4. The Category of Involutive Non-Commutative Sets `IF(as)` -/

/-- The category `IF(as)` of involutive non-commutative sets: skeletal objects `mk n` with maps
`Fin (n + 1) → Fin (m + 1)`, `C₂`-labels `Fin (n + 1) → Bool`, and strict total orders on fibers. -/
@[ext] structure InvolutiveNonCommSetCat : Type where
  /-- Constructor `ℕ → InvolutiveNonCommSetCat`. -/
  mk ::
  /-- Dimension `n` (representing the finite set `[n] = Fin (n + 1)`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace InvolutiveNonCommSetCat

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl

@[simp] theorem mk_len (x : InvolutiveNonCommSetCat) : mk x.len = x := rfl

/-- A morphism `X ⟶ Y` in `IF(as)`: underlying map `toFun`, `C₂`-labels `sign`, and strict total
order `lt` within each fiber. -/
structure Hom (X Y : InvolutiveNonCommSetCat) : Type where
  /-- Underlying map of finite sets. -/
  toFun : Fin (X.len + 1) → Fin (Y.len + 1)
  /-- `C₂`-label (`false` = `1`, `true` = `t₂`) attached to each input element. -/
  sign : Fin (X.len + 1) → Bool
  /-- Bundled strict total order relation on each fiber `toFun⁻¹(i)` with its axioms. -/
  fiberOrder :
    { lt : Fin (X.len + 1) → Fin (X.len + 1) → Prop //
      (∀ {j₁ j₂}, lt j₁ j₂ → toFun j₁ = toFun j₂) ∧ (∀ j, ¬ lt j j) ∧
      (∀ {j₁ j₂ j₃}, lt j₁ j₂ → lt j₂ j₃ → lt j₁ j₃) ∧
      (∀ {j₁ j₂}, toFun j₁ = toFun j₂ → j₁ ≠ j₂ → lt j₁ j₂ ∨ lt j₂ j₁) }

/-- Strict total order relation within each fiber. -/
abbrev Hom.lt {X Y : InvolutiveNonCommSetCat} (f : Hom X Y) :
    Fin (X.len + 1) → Fin (X.len + 1) → Prop := f.fiberOrder.val

theorem Hom.lt_same {X Y : InvolutiveNonCommSetCat} (f : Hom X Y) {j₁ j₂} (h : f.lt j₁ j₂) :
    f.toFun j₁ = f.toFun j₂ := f.fiberOrder.property.1 h

theorem Hom.lt_irrefl {X Y : InvolutiveNonCommSetCat} (f : Hom X Y) (j) : ¬ f.lt j j :=
  f.fiberOrder.property.2.1 j

theorem Hom.lt_trans {X Y : InvolutiveNonCommSetCat} (f : Hom X Y) {j₁ j₂ j₃}
    (h₁ : f.lt j₁ j₂) (h₂ : f.lt j₂ j₃) : f.lt j₁ j₃ := f.fiberOrder.property.2.2.1 h₁ h₂

theorem Hom.lt_total {X Y : InvolutiveNonCommSetCat} (f : Hom X Y) {j₁ j₂}
    (h : f.toFun j₁ = f.toFun j₂) (hne : j₁ ≠ j₂) : f.lt j₁ j₂ ∨ f.lt j₂ j₁ :=
  f.fiberOrder.property.2.2.2 h hne

@[ext] theorem hom_ext {X Y : InvolutiveNonCommSetCat} {f g : Hom X Y}
    (hf : f.toFun = g.toFun) (hs : f.sign = g.sign)
    (hlt : ∀ j₁ j₂, f.lt j₁ j₂ ↔ g.lt j₁ j₂) : f = g := by
  cases f with | mk ff fs fo => cases g with | mk gf gs go =>
  dsimp at hf hs; subst hf; subst hs
  cases fo with | mk flt hp1 => cases go with | mk glt hp2 =>
  dsimp [Hom.lt] at hlt
  have hlt' : flt = glt := funext fun a => funext fun b => propext (hlt a b)
  subst hlt'; rfl

instance smallCategory : SmallCategory.{0} InvolutiveNonCommSetCat where
  Hom X Y := Hom X Y
  id X :=
    ⟨id, fun _ => false, ⟨fun _ _ => False, False.elim, fun _ => id, False.elim,
      fun h hne => absurd h hne⟩⟩
  comp {X Y Z} f g := ⟨g.toFun ∘ f.toFun, fun j => xor (g.sign (f.toFun j)) (f.sign j),
    ⟨fun j₁ j₂ =>
        (f.toFun j₁ = f.toFun j₂ ∧
          if g.sign (f.toFun j₁) then f.lt j₂ j₁ else f.lt j₁ j₂) ∨
          g.lt (f.toFun j₁) (f.toFun j₂),
      (by
        rintro j₁ j₂ (⟨h, _⟩ | h)
        · exact congrArg g.toFun h
        · exact g.lt_same h),
      (fun j h => by
        rcases h with ⟨_, h⟩ | h
        · split_ifs at h <;> exact f.lt_irrefl j h
        · exact g.lt_irrefl _ h),
      (by
        rintro j₁ j₂ j₃ (⟨h12, hf12⟩ | hg12) (⟨h23, hf23⟩ | hg23)
        · rw [h12] at hf12
          cases hs : g.sign (f.toFun j₂)
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hf12 hf23
            exact Or.inl ⟨h12.trans h23, by rw [h12, hs]; exact f.lt_trans hf12 hf23⟩
          · simp only [hs, ↓reduceIte] at hf12 hf23
            exact Or.inl ⟨h12.trans h23, by rw [h12, hs]; exact f.lt_trans hf23 hf12⟩
        · rw [h12]; exact Or.inr hg23
        · rw [← h23]; exact Or.inr hg12
        · exact Or.inr (g.lt_trans hg12 hg23)),
      (fun {j₁ j₂} h hne => by
        by_cases hf : f.toFun j₁ = f.toFun j₂
        · rcases f.lt_total hf hne with h1 | h2
          · cases hs : g.sign (f.toFun j₁)
            · exact Or.inl (Or.inl ⟨hf, by simp [hs, h1]⟩)
            · exact Or.inr (Or.inl ⟨hf.symm, by rw [← hf, hs]; exact h1⟩)
          · cases hs : g.sign (f.toFun j₁)
            · exact Or.inr (Or.inl ⟨hf.symm, by rw [← hf, hs]; exact h2⟩)
            · exact Or.inl (Or.inl ⟨hf, by simp [hs, h2]⟩)
        · rcases g.lt_total h hf with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2))⟩⟩
  id_comp f := hom_ext rfl (funext fun j => by simp) fun _ _ => by simp [Hom.lt]
  comp_id f := hom_ext rfl (funext fun j => by simp) fun j₁ j₂ => by
    change (f.toFun j₁ = f.toFun j₂ ∧ f.lt j₁ j₂) ∨ False ↔ f.lt j₁ j₂
    exact ⟨fun h => h.elim (fun ⟨_, h⟩ => h) False.elim, fun h => Or.inl ⟨f.lt_same h, h⟩⟩
  assoc f g h := hom_ext rfl (funext fun j => by simp) fun j₁ j₂ => by
    change (g.toFun (f.toFun j₁) = g.toFun (f.toFun j₂) ∧
        if h.sign (g.toFun (f.toFun j₁)) then
          (f.toFun j₂ = f.toFun j₁ ∧
            if g.sign (f.toFun j₂) then f.lt j₁ j₂ else f.lt j₂ j₁) ∨
            g.lt (f.toFun j₂) (f.toFun j₁)
        else
          (f.toFun j₁ = f.toFun j₂ ∧
            if g.sign (f.toFun j₁) then f.lt j₂ j₁ else f.lt j₁ j₂) ∨
            g.lt (f.toFun j₁) (f.toFun j₂)) ∨
        h.lt (g.toFun (f.toFun j₁)) (g.toFun (f.toFun j₂)) ↔
      (f.toFun j₁ = f.toFun j₂ ∧
        if xor (h.sign (g.toFun (f.toFun j₁))) (g.sign (f.toFun j₁)) then f.lt j₂ j₁
        else f.lt j₁ j₂) ∨
        (g.toFun (f.toFun j₁) = g.toFun (f.toFun j₂) ∧
          if h.sign (g.toFun (f.toFun j₁)) then g.lt (f.toFun j₂) (f.toFun j₁)
          else g.lt (f.toFun j₁) (f.toFun j₂)) ∨
        h.lt (g.toFun (f.toFun j₁)) (g.toFun (f.toFun j₂))
    cases hs : h.sign (g.toFun (f.toFun j₁))
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      exact ⟨fun
        | .inl ⟨_, .inl ⟨hff, hf⟩⟩ => .inl ⟨hff, hf⟩
        | .inl ⟨hgg, .inr hg⟩ => .inr (.inl ⟨hgg, hg⟩)
        | .inr hh => .inr (.inr hh), fun
        | .inl ⟨hff, hf⟩ => .inl ⟨congrArg g.toFun hff, .inl ⟨hff, hf⟩⟩
        | .inr (.inl ⟨_, hg⟩) => .inl ⟨g.lt_same hg, .inr hg⟩
        | .inr (.inr hh) => .inr hh⟩
    · simp only [↓reduceIte, Bool.true_xor]
      constructor
      · rintro (⟨hgg, (⟨hff, hf⟩ | hg)⟩ | hh)
        · refine Or.inl ⟨hff.symm, ?_⟩; rw [← hff]
          cases hgs : g.sign (f.toFun j₂) <;> simp only [hgs, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.not_true] at hf ⊢ <;> exact hf
        · exact Or.inr (Or.inl ⟨hgg, hg⟩)
        · exact Or.inr (Or.inr hh)
      · rintro (⟨hff, hf⟩ | ⟨_, hg⟩ | hh)
        · refine Or.inl ⟨congrArg g.toFun hff, Or.inl ⟨hff.symm, ?_⟩⟩; rw [← hff]
          cases hgs : g.sign (f.toFun j₁) <;> simp only [hgs, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.not_true] at hf ⊢ <;> exact hf
        · exact Or.inl ⟨(g.lt_same hg).symm, Or.inr hg⟩
        · exact Or.inr hh

@[simp] theorem id_toFun (X : InvolutiveNonCommSetCat) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp] theorem id_sign (X : InvolutiveNonCommSetCat) : (𝟙 X : X ⟶ X).sign = fun _ => false := rfl

@[simp] theorem id_lt (X : InvolutiveNonCommSetCat) (j₁ j₂ : Fin (X.len + 1)) :
    (𝟙 X : X ⟶ X).lt j₁ j₂ ↔ False := Iff.rfl

@[simp] theorem comp_toFun {X Y Z : InvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

@[simp] theorem comp_sign {X Y Z : InvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).sign = fun j => xor (g.sign (f.toFun j)) (f.sign j) := rfl

@[simp] theorem comp_lt {X Y Z : InvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (j₁ j₂ : Fin (X.len + 1)) :
    (f ≫ g).lt j₁ j₂ ↔
      (f.toFun j₁ = f.toFun j₂ ∧
        if g.sign (f.toFun j₁) then f.lt j₂ j₁ else f.lt j₁ j₂) ∨
        g.lt (f.toFun j₁) (f.toFun j₂) := Iff.rfl

/-- Faithful inclusion `F(as) ⥤ IF(as)` assigning identity `C₂`-labels. -/
@[expose] def nonCommToInvolutive : NonCommSetCat ⥤ InvolutiveNonCommSetCat where
  obj X := mk X.len
  map f := ⟨f.toFun, fun _ => false, ⟨f.lt, f.lt_same, f.lt_irrefl, f.lt_trans, f.lt_total⟩⟩
  map_id _ := hom_ext rfl rfl fun _ _ => Iff.rfl
  map_comp _ _ := hom_ext rfl (funext fun _ => rfl) fun _ _ => by simp [Hom.lt]

@[simp] theorem nonCommToInvolutive_obj (X : NonCommSetCat) :
    nonCommToInvolutive.obj X = mk X.len := rfl

@[simp] theorem nonCommToInvolutive_map_toFun {X Y : NonCommSetCat} (f : X ⟶ Y) :
    (nonCommToInvolutive.map f).toFun = f.toFun := rfl

@[simp] theorem nonCommToInvolutive_map_sign {X Y : NonCommSetCat} (f : X ⟶ Y) :
    (nonCommToInvolutive.map f).sign = fun _ => false := rfl

@[simp] theorem nonCommToInvolutive_map_lt {X Y : NonCommSetCat} (f : X ⟶ Y)
    (j₁ j₂ : Fin (X.len + 1)) : (nonCommToInvolutive.map f).lt j₁ j₂ ↔ f.lt j₁ j₂ := Iff.rfl

instance instFaithfulNonCommToInvolutive : nonCommToInvolutive.Faithful where
  map_injective h := NonCommSetCat.hom_ext (congrArg Hom.toFun h) fun a b => by
    have := congrArg (fun u : Hom _ _ => u.lt a b) h; exact this.to_iff

/-- Lift of a simplex morphism `φ : a ⟶ b` into `InvolutiveNonCommSetCat`. -/
@[expose] def ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) : mk a.len ⟶ mk b.len :=
  nonCommToInvolutive.map (NonCommSetCat.ofSimplexHom φ)

@[simp] theorem ofSimplexHom_toFun {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).toFun = φ.toOrderHom := rfl

@[simp] theorem ofSimplexHom_sign {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).sign = fun _ => false := rfl

@[simp] theorem ofSimplexHom_lt {a b : SimplexCategory} (φ : a ⟶ b)
    (j₁ j₂ : Fin (a.len + 1)) :
    (ofSimplexHom φ).lt j₁ j₂ ↔ φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂ := Iff.rfl

@[simp] theorem ofSimplexHom_id (a : SimplexCategory) :
    ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) := by
  simp [ofSimplexHom]

@[simp] theorem ofSimplexHom_comp {a b c : SimplexCategory} (x : a ⟶ b) (y : b ⟶ c) :
    ofSimplexHom (x ≫ y) = ofSimplexHom x ≫ ofSimplexHom y := by
  simp only [ofSimplexHom, NonCommSetCat.ofSimplexHom_comp, Functor.map_comp]; rfl

/-- Canonical embedding `SimplexCategory ⥤ IF(as)`. -/
@[expose] def toInvolutiveNonComm : SimplexCategory ⥤ InvolutiveNonCommSetCat :=
  NonCommSetCat.toNonComm ⋙ nonCommToInvolutive

@[simp] theorem toInvolutiveNonComm_obj (a : SimplexCategory) :
    toInvolutiveNonComm.obj a = mk a.len := rfl

theorem toInvolutiveNonComm_map_def {a b : SimplexCategory} (φ : a ⟶ b) :
    (toInvolutiveNonComm.map φ : mk a.len ⟶ mk b.len) = ofSimplexHom φ := rfl

@[simp] theorem toInvolutiveNonComm_map_toFun {a b : SimplexCategory} (φ : a ⟶ b) :
    (toInvolutiveNonComm.map φ).toFun = φ.toOrderHom := rfl

@[simp] theorem toInvolutiveNonComm_map_sign {a b : SimplexCategory} (φ : a ⟶ b) :
    (toInvolutiveNonComm.map φ).sign = fun _ => false := rfl

@[simp] theorem toInvolutiveNonComm_map_lt {a b : SimplexCategory} (φ : a ⟶ b)
    (j₁ j₂ : Fin (a.len + 1)) :
    (toInvolutiveNonComm.map φ).lt j₁ j₂ ↔ φ.toOrderHom j₁ = φ.toOrderHom j₂ ∧ j₁ < j₂ := Iff.rfl

/-- Lift of a hyperoctahedral group element `g : Hyperoctahedral (n + 1)` into `IF(as)`. -/
@[expose] def ofHypHom {n : ℕ} (g : Hyperoctahedral (n + 1)) : mk n ⟶ mk n :=
  ⟨(Hyperoctahedral.equivSignedPerm (n + 1) g).perm,
    (Hyperoctahedral.equivSignedPerm (n + 1) g).sign,
    ⟨fun _ _ => False, False.elim, fun _ => id, False.elim, fun h hne =>
      absurd ((Hyperoctahedral.equivSignedPerm (n + 1) g).perm.injective h) hne⟩⟩

@[simp] theorem ofHypHom_toFun {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (ofHypHom g).toFun = (Hyperoctahedral.equivSignedPerm (n + 1) g).perm := rfl

@[simp] theorem ofHypHom_sign {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (ofHypHom g).sign = (Hyperoctahedral.equivSignedPerm (n + 1) g).sign := rfl

@[simp] theorem ofHypHom_lt {n : ℕ} (g : Hyperoctahedral (n + 1)) (j₁ j₂ : Fin (n + 1)) :
    (ofHypHom g).lt j₁ j₂ ↔ False := Iff.rfl

@[simp] theorem ofHypHom_id (n : ℕ) : ofHypHom (1 : Hyperoctahedral (n + 1)) = 𝟙 (mk n) :=
  hom_ext (by ext j; simp) (funext fun k => by simp) fun _ _ => Iff.rfl

@[simp] theorem ofHypHom_comp {n : ℕ} (g h : Hyperoctahedral (n + 1)) :
    ofHypHom (h * g) = ofHypHom g ≫ ofHypHom h := by
  apply hom_ext
  · ext j; simp
  · ext j; simp [SignedPerm.mul_sign]
  · intro _ _; simp

/-- Canonical embedding `HyperoctahedralGroupoid ⥤ IF(as)`. -/
@[expose] def hypToInvolutiveNonComm : HyperoctahedralGroupoid ⥤ InvolutiveNonCommSetCat where
  obj X := mk X.len
  map {X Y} f :=
    ⟨fun j => Fin.cast (congrArg Nat.succ f.eqLen)
        ((Hyperoctahedral.equivSignedPerm _ f.val).perm j),
      (Hyperoctahedral.equivSignedPerm _ f.val).sign,
      ⟨fun _ _ => False, False.elim, fun _ => id, False.elim, fun {j₁ j₂} h hne => by
        have hv := congrArg (Fin.val : Fin (Y.len + 1) → ℕ) h
        simp only [Fin.val_cast] at hv
        exact absurd ((Hyperoctahedral.equivSignedPerm _ f.val).perm.injective (Fin.ext hv)) hne⟩⟩
  map_id X := hom_ext
    (by ext j; change ((Hyperoctahedral.equivSignedPerm (X.len + 1) 1).perm j).val = j.val; simp)
    (funext fun k => by change (Hyperoctahedral.equivSignedPerm (X.len + 1) 1).sign k = false; simp)
    fun _ _ => Iff.rfl
  map_comp {X Y Z} f g := by
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    cases f with | mk hf a => cases g with | mk hg b =>
    dsimp only at hf hg; cases hf; cases hg
    have hcomp : ({ eqLen := rfl, val := a } ≫ { eqLen := rfl, val := b } :
        HyperoctahedralGroupoid.mk x ⟶ HyperoctahedralGroupoid.mk x).val = b * a :=
      HyperoctahedralGroupoid.comp_val_self _ _
    refine hom_ext (by ext j; simp only [comp_toFun, Function.comp_apply]; rw [hcomp]; simp)
      (by ext j; simp only [comp_sign]; rw [hcomp]; simp [SignedPerm.mul_sign])
      (fun _ _ => by simp [Hom.lt])

@[simp] theorem hypToInvolutiveNonComm_obj (X : HyperoctahedralGroupoid) :
    hypToInvolutiveNonComm.obj X = mk X.len := rfl

theorem hypToInvolutiveNonComm_map_def {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g) : mk n ⟶ mk n) =
      ofHypHom g :=
  hom_ext rfl rfl fun _ _ => Iff.rfl

@[simp] theorem hypToInvolutiveNonComm_map_toFun {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g)).toFun =
      (Hyperoctahedral.equivSignedPerm (n + 1) g).perm := rfl

@[simp] theorem hypToInvolutiveNonComm_map_sign {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g)).sign =
      (Hyperoctahedral.equivSignedPerm (n + 1) g).sign := rfl

@[simp] theorem hypToInvolutiveNonComm_map_lt {n : ℕ} (g : Hyperoctahedral (n + 1))
    (j₁ j₂ : Fin (n + 1)) :
    (hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g)).lt j₁ j₂ ↔ False := Iff.rfl

@[simp] theorem eqToHom_toFun {X Y : InvolutiveNonCommSetCat} (h : X = Y) (j : Fin (X.len + 1)) :
    (eqToHom h).toFun j = Fin.cast (by rw [h]) j := by subst h; rfl

@[simp] theorem eqToHom_sign {X Y : InvolutiveNonCommSetCat} (h : X = Y) (j : Fin (X.len + 1)) :
    (eqToHom h).sign j = false := by subst h; rfl

@[simp] theorem eqToHom_lt {X Y : InvolutiveNonCommSetCat} (h : X = Y)
    (j₁ j₂ : Fin (X.len + 1)) : (eqToHom h).lt j₁ j₂ ↔ False := by subst h; rfl

private noncomputable def ifasPerm {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) :
    Equiv.Perm (Fin (X.len + 1)) :=
  strictTotalOrderPerm
    (fun a b => f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b))
    (lex_irr f.toFun f.lt f.lt_irrefl) (lex_trans f.toFun f.lt f.lt_trans)
    (lex_total f.toFun f.lt f.lt_total)

private lemma ifasPerm_lt_iff {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (a b : Fin (X.len + 1)) :
    ifasPerm f a < ifasPerm f b ↔ (f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b)) := by
  dsimp only [ifasPerm]
  exact strictTotalOrderPerm_lt_iff
    (fun a b => f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b))
    (lex_irr f.toFun f.lt f.lt_irrefl) (lex_trans f.toFun f.lt f.lt_trans)
    (lex_total f.toFun f.lt f.lt_total) a b

/-- Canonical hyperoctahedral group component in the factorization `IF(as) = Δ ∘ H`. -/
noncomputable def ifasHyp {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) :
    Hyperoctahedral (X.len + 1) :=
  (Hyperoctahedral.equivSignedPerm (X.len + 1)).symm ⟨ifasPerm f, f.sign⟩

/-- Canonical simplicial component in the factorization `IF(as) = Δ ∘ H`. -/
noncomputable def ifasSimplex {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) :
    ⦋X.len⦌ ⟶ ⦋Y.len⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i => f.toFun ((ifasPerm f).symm i)
      monotone' := fun i₁ i₂ hle => by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · have hlex : ifasPerm f ((ifasPerm f).symm i₁) < ifasPerm f ((ifasPerm f).symm i₂) := by
            simpa using hlt
          rw [ifasPerm_lt_iff] at hlex
          rcases hlex with h | ⟨he, _⟩
          · exact h.le
          · exact he.le }

@[simp] private lemma ifasSimplex_apply {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (X.len + 1)) :
    (ifasSimplex f).toOrderHom i = f.toFun ((ifasPerm f).symm i) := rfl

theorem ifas_eq_factor {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) :
    f = ofHypHom (ifasHyp f) ≫ ofSimplexHom (ifasSimplex f) := by
  apply hom_ext
  · funext j
    rw [comp_toFun, Function.comp_apply, ofHypHom_toFun, ofSimplexHom_toFun, ifasHyp,
      MulEquiv.apply_symm_apply]
    exact ((ifasSimplex_apply f (ifasPerm f j)).trans
      (congrArg f.toFun ((ifasPerm f).symm_apply_apply j))).symm
  · ext j
    rw [comp_sign, ofHypHom_sign, ofSimplexHom_sign]
    simp [ifasHyp]
  · intro j₁ j₂; simp only [comp_lt, ofHypHom_toFun, ifasHyp,
      MulEquiv.apply_symm_apply, ofHypHom_lt, ofSimplexHom_lt, ofSimplexHom_sign,
      Bool.false_eq_true, ↓reduceIte, and_false, false_or]
    change f.lt j₁ j₂ ↔
      (ifasSimplex f).toOrderHom (ifasPerm f j₁) = (ifasSimplex f).toOrderHom (ifasPerm f j₂) ∧
        ifasPerm f j₁ < ifasPerm f j₂
    rw [ifasSimplex_apply, ifasSimplex_apply, (ifasPerm f).symm_apply_apply,
      (ifasPerm f).symm_apply_apply, ifasPerm_lt_iff]
    constructor
    · intro h; exact ⟨f.lt_same h, Or.inr ⟨f.lt_same h, h⟩⟩
    · rintro ⟨he, h | ⟨_, h⟩⟩
      · exact absurd he (ne_of_lt h)
      · exact h

theorem ifasHyp_of_factor {n m : ℕ} (g : Hyperoctahedral (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    ifasHyp (ofHypHom g ≫ ofSimplexHom φ) = g := by
  apply (Hyperoctahedral.equivSignedPerm (n + 1)).injective
  rw [ifasHyp, MulEquiv.apply_symm_apply]
  apply SignedPerm.ext
  · dsimp only [ifasPerm]
    let u := ofHypHom g ≫ ofSimplexHom φ
    refine (strictTotalOrderPerm_eq_of_iff
      (fun a b => u.toFun a < u.toFun b ∨ (u.toFun a = u.toFun b ∧ u.lt a b))
      (lex_irr u.toFun u.lt u.lt_irrefl) (lex_trans u.toFun u.lt u.lt_trans)
      (lex_total u.toFun u.lt u.lt_total) fun a b => ?_).symm
    dsimp only [u]
    simp only [comp_toFun, ofHypHom_toFun, ofSimplexHom_toFun,
      Function.comp_apply, comp_lt, ofHypHom_lt, and_false, false_or,
      ofSimplexHom_lt, ofSimplexHom_sign, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (hlt | ⟨_, _, h⟩)
      · by_contra hge; rw [not_lt] at hge
        exact absurd hlt (not_lt_of_ge (φ.toOrderHom.monotone hge))
      · exact h
    · intro hlt
      rcases lt_or_eq_of_le (φ.toOrderHom.monotone hlt.le) with h | he
      · exact Or.inl h
      · exact Or.inr ⟨he, he, hlt⟩
  · ext j; simp

theorem ifasSimplex_of_factor {n m : ℕ} (g : Hyperoctahedral (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    ifasSimplex (ofHypHom g ≫ ofSimplexHom φ) = φ := by
  ext1; refine OrderHom.ext _ _ (funext fun i => ?_)
  let u := ofHypHom g ≫ ofSimplexHom φ
  have hhyp : ifasPerm u = (Hyperoctahedral.equivSignedPerm (n + 1) g).perm := by
    have h := congrArg (fun x => (Hyperoctahedral.equivSignedPerm (n + 1) x).perm)
      (ifasHyp_of_factor g φ)
    simpa only [u, ifasHyp, MulEquiv.apply_symm_apply] using h
  change φ.toOrderHom ((Hyperoctahedral.equivSignedPerm (n + 1) g).perm ((ifasPerm u).symm i)) =
    φ.toOrderHom i
  rw [hhyp, Equiv.apply_symm_apply]

private lemma eqToHom_hypToInvolutiveNonComm_map {n : ℕ} (g : Hyperoctahedral (n + 1))
    (h1 : mk n = hypToInvolutiveNonComm.obj (HyperoctahedralGroupoid.mk n))
    (h2 : hypToInvolutiveNonComm.obj (HyperoctahedralGroupoid.mk n) = mk n) :
    eqToHom h1 ≫ hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g) ≫ eqToHom h2 =
      ofHypHom g := by
  change eqToHom (rfl : mk n = mk n) ≫ ofHypHom g ≫ eqToHom (rfl : mk n = mk n) = ofHypHom g
  simp

private lemma eqToHom_toInvolutiveNonComm_map {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = toInvolutiveNonComm.obj ⦋n⦌) (h2 : toInvolutiveNonComm.obj ⦋m⦌ = mk m) :
    eqToHom h1 ≫ toInvolutiveNonComm.map φ ≫ eqToHom h2 = ofSimplexHom φ := by
  change eqToHom (rfl : mk n = mk n) ≫ ofSimplexHom φ ≫ eqToHom (rfl : mk m = mk m) =
    ofSimplexHom φ
  simp

private lemma ifas_invFun_eq {n m : ℕ} (g : Hyperoctahedral (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌)
    (h1 : mk n = hypToInvolutiveNonComm.obj (HyperoctahedralGroupoid.mk n))
    (h2 : hypToInvolutiveNonComm.obj (HyperoctahedralGroupoid.mk n) = mk n)
    (h3 : mk n = toInvolutiveNonComm.obj ⦋n⦌)
    (h4 : toInvolutiveNonComm.obj ⦋m⦌ = mk m) :
    (eqToHom h1 ≫ hypToInvolutiveNonComm.map (HyperoctahedralGroupoid.mkHom g) ≫ eqToHom h2) ≫
      (eqToHom h3 ≫ toInvolutiveNonComm.map φ ≫ eqToHom h4) =
      ofHypHom g ≫ ofSimplexHom φ := by
  rw [eqToHom_hypToInvolutiveNonComm_map g h1 h2, eqToHom_toInvolutiveNonComm_map φ h3 h4]

/-- Morphism factorization equivalence for `IF(as) = Δ ∘ H`. -/
@[expose] noncomputable def ifasFactorHomEquiv (X Y : InvolutiveNonCommSetCat) :
    (X ⟶ Y) ≃ Σ Z : InvolutiveNonCommSetCat,
      (HyperoctahedralGroupoid.mk X.len ⟶ HyperoctahedralGroupoid.mk Z.len) ×
        (⦋Z.len⦌ ⟶ ⦋Y.len⦌) where
  toFun f := ⟨X, (HyperoctahedralGroupoid.mkHom (ifasHyp f), ifasSimplex f)⟩
  invFun p :=
    (eqToHom (hypToInvolutiveNonComm_obj (HyperoctahedralGroupoid.mk X.len)).symm ≫
        hypToInvolutiveNonComm.map p.2.1 ≫
        eqToHom (hypToInvolutiveNonComm_obj (HyperoctahedralGroupoid.mk p.1.len))) ≫
      (eqToHom (toInvolutiveNonComm_obj ⦋p.1.len⦌).symm ≫ toInvolutiveNonComm.map p.2.2 ≫
        eqToHom (toInvolutiveNonComm_obj ⦋Y.len⦌))
  left_inv f := by
    cases X with | mk n => cases Y with | mk m =>
    dsimp only
    rw [ifas_invFun_eq (ifasHyp f) (ifasSimplex f)]
    exact (ifas_eq_factor f).symm
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk n => cases Y with | mk m => cases Z with | mk l =>
    rcases b with ⟨hb, g⟩; dsimp only at hb; subst hb
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact congrArg HyperoctahedralGroupoid.mkHom
        ((congrArg ifasHyp (ifas_invFun_eq g a _ _ _ _)).trans (ifasHyp_of_factor g a))
    · exact (congrArg ifasSimplex (ifas_invFun_eq g a _ _ _ _)).trans (ifasSimplex_of_factor g a)

/-- Unique category factorization `IF(as) = Δ ∘ H`. -/
@[expose] noncomputable def ifasFactorization :
    FunctorHomology.CategoryFactorization toInvolutiveNonComm hypToInvolutiveNonComm where
  toA := ⟨fun X => ⦋X.len⦌, fun a => mk a.len, fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => HyperoctahedralGroupoid.mk X.len, fun B => mk B.len, fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := ifasFactorHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

/-- Ordered list of elements in the fiber `f⁻¹(i)` for `f : X ⟶ Y` in `IF(as)`. -/
noncomputable def fiberList {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) : List (Fin (X.len + 1)) :=
  ((List.finRange (X.len + 1)).map (ifasPerm f).symm).filter (fun j => f.toFun j = i)

theorem mem_fiberList_iff {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) (i : Fin (Y.len + 1))
    (j : Fin (X.len + 1)) : j ∈ fiberList f i ↔ f.toFun j = i := by
  rw [fiberList, List.mem_filter, List.mem_map]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨ifasPerm f j, (ifasPerm f).symm_apply_apply j⟩, h⟩⟩

theorem nodup_fiberList {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) (i : Fin (Y.len + 1)) :
    (fiberList f i).Nodup :=
  ((List.nodup_finRange _).map (ifasPerm f).symm.injective).filter _

theorem pairwise_fiberList {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y) (i : Fin (Y.len + 1)) :
    (fiberList f i).Pairwise f.lt := by
  have hfin : (List.finRange (X.len + 1)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa [Fin.lt_def] using h
  have hlex : (fiberList f i).Pairwise
      (fun a b => f.toFun a < f.toFun b ∨ (f.toFun a = f.toFun b ∧ f.lt a b)) := by
    refine List.Pairwise.filter _ (List.pairwise_map.mpr (hfin.imp fun {a b} hab => ?_))
    have h1 : ifasPerm f ((ifasPerm f).symm a) < ifasPerm f ((ifasPerm f).symm b) := by
      simpa using hab
    exact (ifasPerm_lt_iff f _ _).mp h1
  refine hlex.imp_of_mem fun {a b} ha hb h => ?_
  rw [mem_fiberList_iff] at ha hb
  rcases h with hlt | ⟨_, h⟩
  · rw [ha, hb] at hlt; exact absurd hlt (lt_irrefl _)
  · exact h

theorem fiberList_comp {X Y Z : InvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin (Z.len + 1)) :
    fiberList (f ≫ g) i =
      (fiberList g i).flatMap fun x =>
        if g.sign x then (fiberList f x).reverse else fiberList f x := by
  let blk : Fin (Y.len + 1) → List (Fin (X.len + 1)) := fun x =>
    if g.sign x then (fiberList f x).reverse else fiberList f x
  have hblk_mem : ∀ x j, j ∈ blk x ↔ f.toFun j = x := fun x j => by
    dsimp only [blk]; cases g.sign x <;> simp [mem_fiberList_iff]
  have hn2 : ((fiberList g i).flatMap blk).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · dsimp only [blk]; cases g.sign x <;> simp [nodup_fiberList]
    · refine (nodup_fiberList g i).imp fun {x₁ x₂} hne j h1 h2 => ?_
      rw [hblk_mem] at h1 h2; exact hne (h1.symm.trans h2)
  have hmem : ∀ j, j ∈ fiberList (f ≫ g) i ↔ j ∈ (fiberList g i).flatMap blk := fun j => by
    rw [mem_fiberList_iff, List.mem_flatMap]
    constructor
    · intro hj; exact ⟨f.toFun j, (mem_fiberList_iff g i (f.toFun j)).mpr hj,
        (hblk_mem (f.toFun j) j).mpr rfl⟩
    · rintro ⟨x, hx, hj⟩; rw [hblk_mem] at hj; rw [mem_fiberList_iff] at hx
      change g.toFun (f.toFun j) = i; rw [hj, hx]
  have hp2 : ((fiberList g i).flatMap blk).Pairwise (f ≫ g).lt := by
    refine List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
    · dsimp only [blk]
      cases hs : g.sign x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (pairwise_fiberList f x).imp_of_mem fun {j₁ j₂} h1 h2 hj => ?_
        rw [mem_fiberList_iff] at h1 h2
        exact Or.inl ⟨h1.trans h2.symm, by simp [h1, hs, hj]⟩
      · simp only [↓reduceIte]
        refine (List.pairwise_reverse.mpr (pairwise_fiberList f x)).imp_of_mem
          fun {j₁ j₂} h1 h2 hj => ?_
        rw [List.mem_reverse, mem_fiberList_iff] at h1 h2
        exact Or.inl ⟨h1.trans h2.symm, by simp [h1, hs, hj]⟩
    · refine (pairwise_fiberList g i).imp fun {x₁ x₂} hx j₁ hj₁ j₂ hj₂ => ?_
      rw [hblk_mem] at hj₁ hj₂
      exact Or.inr (by rw [hj₁, hj₂]; exact hx)
  exact list_eq_of_nodup_pairwise (nodup_fiberList (f ≫ g) i) hn2 hmem
    (pairwise_fiberList (f ≫ g) i) hp2
    (fun x _ y _ hxy hyx => (f ≫ g).lt_irrefl x ((f ≫ g).lt_trans hxy hyx))

end InvolutiveNonCommSetCat

end CategoryTheory
