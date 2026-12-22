/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Heyting.DeMorganHeyting.Basic
public import Mathlib.Data.Fintype.Order

/-!
# Finite Separating Models of Complete De Morgan Heyting Algebras

This module equips the four-element De Morgan diamond `DeMorganDiamond` ($\mathcal{L}_2^2$) and
the three-element Kleene chain `KleeneThreeChain` ($\mathcal{L}_3$) with canonical
`PaperLib.CompleteDeMorganHeytingAlgebra` instances, and establishes the separation theorems
contrasting De Morgan implication (`PaperLib.InvolutionLattice.deMorganImp`, $a \to b := a' \vee b$)
with Heyting implication (`⇨`):

1. **Four-element De Morgan diamond (`DeMorganDiamond`)**: computable `Fintype`, `HeytingAlgebra`,
   and noncomputable `PaperLib.CompleteDeMorganHeytingAlgebra` instances, along with canonical
   incomparable atoms `PaperLib.DeMorganDiamond.atomA` and `PaperLib.DeMorganDiamond.atomB`, proving
   that `deMorganImp` fails to form a residuated lattice with meet
   (`PaperLib.DeMorganDiamond.not_residuated_deMorganImp`).
2. **Three-element Kleene chain (`KleeneThreeChain`)**: `PaperLib.CompleteDeMorganHeytingAlgebra`
   instance with computable linear-order Heyting implication, witnessing that `deMorganImp` and `⇨`
   are pointwise incomparable (`PaperLib.KleeneThreeChain.deMorganImp_mid_lt_himp_mid` and
   `PaperLib.KleeneThreeChain.himp_mid_bot_lt_deMorganImp_mid_bot`).
3. **Non-vacuity and separation witnesses**: existence of nontrivial non-Boolean complete De Morgan
   Heyting algebras (`PaperLib.CompleteDeMorganHeytingAlgebra.exists_nonBoolean`), non-residuated
   De Morgan implication witnesses
   (`PaperLib.DeMorganHeytingAlgebra.exists_not_residuated_deMorganImp`), and
   implication-incomparability witnesses
   (`PaperLib.DeMorganHeytingAlgebra.exists_himp_incomparable_deMorganImp`).

## Main declarations

- `PaperLib.DeMorganDiamond.instFintype`, `PaperLib.DeMorganDiamond.instHeytingAlgebra`,
  `PaperLib.DeMorganDiamond.instCompleteDeMorganHeytingAlgebra`, `PaperLib.DeMorganDiamond.atomA`,
  `PaperLib.DeMorganDiamond.atomB`: finite complete De Morgan Heyting algebra structure on
  $\mathcal{L}_2^2$.
- `PaperLib.KleeneThreeChain.instCompleteDeMorganHeytingAlgebra`: finite complete De Morgan Heyting
  algebra structure on $\mathcal{L}_3$.
- `PaperLib.DeMorganDiamond.not_residuated_deMorganImp`,
  `PaperLib.KleeneThreeChain.deMorganImp_mid_lt_himp_mid`,
  `PaperLib.KleeneThreeChain.himp_mid_bot_lt_deMorganImp_mid_bot`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.exists_nonBoolean`,
  `PaperLib.DeMorganHeytingAlgebra.exists_not_residuated_deMorganImp`,
  `PaperLib.DeMorganHeytingAlgebra.exists_himp_incomparable_deMorganImp`: separating theorems for
  non-Boolean complete De Morgan Heyting algebras and De Morgan implication.

## References

* Jouni Järvinen, Michiro Kondo, *Relational correspondences for L-fuzzy rough approximations
  defined on De Morgan Heyting algebras*, arXiv:2307.16055 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

namespace DeMorganDiamond

/-- Finite enumeration of the four elements of `DeMorganDiamond`. -/
instance instFintype : Fintype _root_.DeMorganDiamond where
  elems := {⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩}
  complete x := by cases x with | mk a b => cases a <;> cases b <;> simp

/-- Computable Heyting algebra structure on `DeMorganDiamond` with componentwise Boolean
implication and complementation. -/
instance instHeytingAlgebra : HeytingAlgebra _root_.DeMorganDiamond where
  himp x y := ⟨!x.fst || y.fst, !x.snd || y.snd⟩
  compl x := ⟨!x.fst, !x.snd⟩
  le_himp_iff := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide
  himp_bot := by
    rintro ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> rfl

/-- Evaluation of Heyting implication on `DeMorganDiamond`. -/
@[simp, grind =]
lemma himp_mk (x₁ x₂ y₁ y₂ : Bool) :
    (⟨x₁, x₂⟩ : _root_.DeMorganDiamond) ⇨ ⟨y₁, y₂⟩ = ⟨!x₁ || y₁, !x₂ || y₂⟩ :=
  rfl

/-- Evaluation of Heyting pseudocomplement on `DeMorganDiamond`. -/
@[simp, grind =]
lemma compl_mk (x₁ x₂ : Bool) :
    (⟨x₁, x₂⟩ : _root_.DeMorganDiamond)ᶜ = ⟨!x₁, !x₂⟩ :=
  rfl

/-- Canonical complete De Morgan Heyting algebra structure on `DeMorganDiamond` ($\mathcal{L}_2^2$),
preserving its underlying `InvolutionLattice.DeMorganAlgebra` and `HeytingAlgebra` instances. -/
noncomputable instance instCompleteDeMorganHeytingAlgebra :
    CompleteDeMorganHeytingAlgebra _root_.DeMorganDiamond where
  __ := Fintype.toCompleteLattice _root_.DeMorganDiamond
  __ := instHeytingAlgebra
  __ := _root_.DeMorganDiamond.instDeMorganAlgebra

/-- The first incomparable atom $a = (\mathrm{true}, \mathrm{false})$ of `DeMorganDiamond`. -/
@[expose]
def atomA : _root_.DeMorganDiamond := ⟨true, false⟩

/-- The second incomparable atom $b = (\mathrm{false}, \mathrm{true})$ of `DeMorganDiamond`. -/
@[expose]
def atomB : _root_.DeMorganDiamond := ⟨false, true⟩

/-- Definitional unfolding of `PaperLib.DeMorganDiamond.atomA`. -/
lemma atomA_def : atomA = ⟨true, false⟩ := rfl

/-- Definitional unfolding of `PaperLib.DeMorganDiamond.atomB`. -/
lemma atomB_def : atomB = ⟨false, true⟩ := rfl

/-- The involution fixes `PaperLib.DeMorganDiamond.atomA`. -/
@[simp, grind =]
lemma inv_atomA : _root_.InvolutionLattice.inv atomA = atomA := rfl

/-- The involution fixes `PaperLib.DeMorganDiamond.atomB`. -/
@[simp, grind =]
lemma inv_atomB : _root_.InvolutionLattice.inv atomB = atomB := rfl

/-- The atoms `atomA` and `atomB` are distinct. -/
lemma atomA_ne_atomB : atomA ≠ atomB := by decide

/-- The meet of `atomA` and `atomB` is `⊥`. -/
@[simp, grind =]
lemma atomA_inf_atomB : atomA ⊓ atomB = ⊥ := rfl

/-- The join of `atomA` and `atomB` is `⊤`. -/
@[simp, grind =]
lemma atomA_sup_atomB : atomA ⊔ atomB = ⊤ := rfl

/-- `atomA` is not below `atomB` in `DeMorganDiamond`. -/
lemma not_le_atomA_atomB : ¬ (atomA ≤ atomB) := by decide

/-- `atomB` is not below `atomA` in `DeMorganDiamond`. -/
lemma not_le_atomB_atomA : ¬ (atomB ≤ atomA) := by decide

/-- Heyting implication from `atomA` to `atomB` evaluates to `atomB`. -/
@[simp, grind =]
lemma himp_atomA_atomB : atomA ⇨ atomB = atomB := rfl

/-- Heyting implication from `atomB` to `atomA` evaluates to `atomA`. -/
@[simp, grind =]
lemma himp_atomB_atomA : atomB ⇨ atomA = atomA := rfl

/-- On `DeMorganDiamond`, the De Morgan implication `PaperLib.InvolutionLattice.deMorganImp` fails
the residuation law with `⊓`: $a \wedge b = 0 \le 0$ holds whereas $a \not\le b \to 0 = b$. -/
theorem not_residuated_deMorganImp :
    ¬ (∀ x y z : _root_.DeMorganDiamond,
      x ⊓ y ≤ z ↔ x ≤ InvolutionLattice.deMorganImp y z) := by
  intro h
  have hle : atomA ≤ InvolutionLattice.deMorganImp atomB ⊥ :=
    (h atomA atomB ⊥).mp (by simp)
  rw [InvolutionLattice.deMorganImp_bot_right, inv_atomB] at hle
  exact not_le_atomA_atomB hle

end DeMorganDiamond

namespace KleeneThreeChain

/-- Canonical complete De Morgan Heyting algebra structure on the three-element Kleene chain
`KleeneThreeChain` ($\mathcal{L}_3$), preserving its `KleeneLattice` involution and linear-order
Heyting implication. -/
noncomputable instance instCompleteDeMorganHeytingAlgebra :
    CompleteDeMorganHeytingAlgebra _root_.KleeneThreeChain where
  __ := Fintype.toCompleteLattice _root_.KleeneThreeChain
  __ := LinearOrder.toBiheytingAlgebra _root_.KleeneThreeChain
  __ := _root_.KleeneThreeChain.instKleeneLattice.toDeMorganAlgebra

/-- On `KleeneThreeChain`, the middle element $u$ satisfies
$(u \to u) = u < 1 = (u \Rightarrow u)$. -/
theorem deMorganImp_mid_lt_himp_mid :
    InvolutionLattice.deMorganImp _root_.KleeneThreeChain.mid _root_.KleeneThreeChain.mid <
      _root_.KleeneThreeChain.mid ⇨ _root_.KleeneThreeChain.mid := by
  rw [InvolutionLattice.deMorganImp_def, himp_self]
  decide

/-- On `KleeneThreeChain`, the middle element $u$ satisfies
$(u \Rightarrow 0) = 0 < u = (u \to 0)$. -/
theorem himp_mid_bot_lt_deMorganImp_mid_bot :
    _root_.KleeneThreeChain.mid ⇨ ⊥ <
      InvolutionLattice.deMorganImp _root_.KleeneThreeChain.mid ⊥ := by
  rw [InvolutionLattice.deMorganImp_bot_right]
  decide

end KleeneThreeChain

/-- Non-vacuity witness: there exists a nontrivial complete De Morgan Heyting algebra
(`KleeneThreeChain`) that admits no `BooleanAlgebra` structure. -/
theorem CompleteDeMorganHeytingAlgebra.exists_nonBoolean :
    ∃ (L : Type) (_ : Nontrivial L) (_ : CompleteDeMorganHeytingAlgebra L),
      IsEmpty (BooleanAlgebra L) :=
  ⟨_root_.KleeneThreeChain, inferInstance, inferInstance,
    _root_.KleeneThreeChain.isEmpty_booleanAlgebra⟩

/-- Separation witness: there exists a nontrivial complete De Morgan Heyting algebra whose De Morgan
implication fails to be a residuum of meet. -/
theorem DeMorganHeytingAlgebra.exists_not_residuated_deMorganImp :
    ∃ (L : Type) (_ : Nontrivial L) (_ : CompleteDeMorganHeytingAlgebra L),
      ¬ (∀ x y z : L, x ⊓ y ≤ z ↔ x ≤ InvolutionLattice.deMorganImp y z) :=
  ⟨_root_.DeMorganDiamond, inferInstance, inferInstance,
    DeMorganDiamond.not_residuated_deMorganImp⟩

/-- Separation witness: there exists a nontrivial complete De Morgan Heyting algebra on which
De Morgan implication and Heyting implication are pointwise incomparable. -/
theorem DeMorganHeytingAlgebra.exists_himp_incomparable_deMorganImp :
    ∃ (L : Type) (_ : Nontrivial L) (_ : CompleteDeMorganHeytingAlgebra L) (x y : L),
      InvolutionLattice.deMorganImp x x < x ⇨ x ∧ y ⇨ ⊥ < InvolutionLattice.deMorganImp y ⊥ :=
  ⟨_root_.KleeneThreeChain, inferInstance, inferInstance, .mid, .mid,
    KleeneThreeChain.deMorganImp_mid_lt_himp_mid,
    KleeneThreeChain.himp_mid_bot_lt_deMorganImp_mid_bot⟩

end PaperLib
