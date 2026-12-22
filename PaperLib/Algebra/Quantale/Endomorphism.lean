/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quantale.Coquantale
public import PaperLib.Order.Frame.Subframe
public import PaperLib.Order.Hom.CompleteLattice
public import Mathlib.Order.Hom.Order

/-!
# Endomorphism Quantales, Co-quantales, Cayley Embedding, and Paseka's Simplicity Theorem

This module develops the canonical quantale and co-quantale structures on bundled supremum and
infimum endomorphisms of complete lattices, proves that ordinary composition on `L →o L` fails to
form a quantale or co-quantale whenever `L` is nontrivial, establishes the faithful Cayley embedding
of any quantale into the unital endomorphism quantale of a complete lattice, and proves Paseka's
theorem that `sSupHom L L` is a simple quantale for every complete lattice `L`. All results are
proved under standard Lean axioms.

## Main declarations

- `PaperLib.sSupHom.instMul`, `PaperLib.sSupHom.instOne`, `PaperLib.sSupHom.instMonoid`,
  `PaperLib.sSupHom.instIsQuantale`: composition monoid and unital quantale structure on
  `sSupHom L L`, with evaluation lemmas `PaperLib.sSupHom.mul_def`, `PaperLib.sSupHom.mul_apply`,
  `PaperLib.sSupHom.one_def`, `PaperLib.sSupHom.one_apply`, and
  `PaperLib.sSupHom.isTwoSidedUnit_one`.
- `PaperLib.sInfHom.instMul`, `PaperLib.sInfHom.instOne`, `PaperLib.sInfHom.instMonoid`,
  `PaperLib.sInfHom.instIsCoquantale`: composition monoid and unital co-quantale structure on
  `sInfHom L L`, with evaluation lemmas `PaperLib.sInfHom.mul_def`, `PaperLib.sInfHom.mul_apply`,
  `PaperLib.sInfHom.one_def`, `PaperLib.sInfHom.one_apply`, and
  `PaperLib.sInfHom.isTwoSidedUnit_one`.
- `PaperLib.sSupHom.dualCoquantaleIso`, `PaperLib.sInfHom.dualQuantaleIso`: order-dual isomorphisms
  identifying `(sSupHom L L)ᵒᵈ` with `sInfHom Lᵒᵈ Lᵒᵈ` as co-quantales and `(sInfHom L L)ᵒᵈ` with
  `sSupHom Lᵒᵈ Lᵒᵈ` as quantales.
- `PaperLib.OrderHom.exists_comp_sSup_ne`, `PaperLib.OrderHom.exists_comp_sInf_ne`: on any
  nontrivial complete lattice `L`, ordinary composition `OrderHom.comp` on `L →o L` fails left
  join-distributivity (`⊤ ∘ sSup ∅ = ⊤ ≠ ⊥`) and left meet-distributivity
  (`⊥ ∘ sInf ∅ = ⊥ ≠ ⊤`).
- `PaperLib.Quantale.Unitization`, `PaperLib.Quantale.unitizationCayleyHom`,
  `PaperLib.Quantale.unitizationCayleyHom_injective`,
  `PaperLib.Quantale.exists_injective_quantaleHom_unital`: faithful Cayley embedding of any
  quantale `Q` into the unital endomorphism quantale
  `sSupHom (PaperLib.Quantale.Unitization Q) (PaperLib.Quantale.Unitization Q)`.
- `PaperLib.sSupHom.pointHom`, `PaperLib.sSupHom.thresholdHom`,
  `PaperLib.sSupHom.thresholdHom_mul_mul_pointHom_eq_ite`,
  `PaperLib.sSupHom.thresholdHom_mul_eq_thresholdHom_rightAdjoint`, `PaperLib.sSupHom.isSimple`:
  rank-one step endomorphisms on `sSupHom L L` and Paseka's theorem that `sSupHom L L` is a simple
  unital quantale for every complete lattice `L`.

## References

- K. I. Rosenthal, *Quantales and Their Applications*, Pitman Research Notes in Mathematics Series,
  vol. 234, Longman Scientific & Technical, Harlow, 1990.
- C. Brown and D. Gurr, *A representation theorem for quantales*, Journal of Pure and Applied
  Algebra 85 (1993), 27–42, DOI: 10.1016/0022-4049(93)90169-t.
- J. Paseka, *Simple quantales*, in: Proceedings of the Eighth Prague Topological Symposium (1996),
  314–328.
- J. Wick Pelletier and J. Rosický, *Simple Involutive Quantales*, Journal of Algebra 195 (1997),
  367–386, DOI: 10.1006/jabr.1997.7051.
- J. Paseka and D. Kruml, *Embeddings of quantales into simple quantales*, Journal of Pure and
  Applied Algebra 148 (2000), 209–216, DOI: 10.1016/s0022-4049(98)00154-6.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Elsevier, Amsterdam, 2007, DOI: 10.1016/s0049-237x(07)x8002-9.
- J. Picado and A. Pultr, *Frames and Locales*, Springer, Basel, 2011,
  DOI: 10.1007/978-3-0348-0154-6.
* Hongwei Wu, *The quantale of order-preserving maps*, arXiv:2202.08018 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Function OrderDual Set
open scoped PaperLib.sSupHom PaperLib.sInfHom

/-! ### Unital quantale structure on `sSupHom L L` -/

namespace PaperLib.sSupHom

section SupSet

variable {L : Type*} [SupSet L]

/-- Multiplication on `sSupHom L L` given by map composition `g * f = g.comp f`. -/
scoped instance instMul : Mul (sSupHom L L) where
  mul g f := g.comp f

/-- Identity element `1` on `sSupHom L L` given by `sSupHom.id L`. -/
scoped instance instOne : One (sSupHom L L) where
  one := _root_.sSupHom.id L

/-- Definitional formula for multiplication in `sSupHom L L`. -/
theorem mul_def (g f : sSupHom L L) : g * f = g.comp f := rfl

/-- Pointwise evaluation of multiplication in `sSupHom L L`. -/
@[scoped simp, scoped grind =]
theorem mul_apply (g f : sSupHom L L) (x : L) : (g * f) x = g (f x) := rfl

/-- Definitional formula for `1 : sSupHom L L`. -/
theorem one_def : (1 : sSupHom L L) = _root_.sSupHom.id L := rfl

/-- Pointwise evaluation of `1 : sSupHom L L`. -/
@[scoped simp, scoped grind =]
theorem one_apply (x : L) : (1 : sSupHom L L) x = x := rfl

/-- Composition monoid structure on `sSupHom L L`. -/
scoped instance instMonoid : Monoid (sSupHom L L) where
  mul_assoc _ _ _ := rfl
  one_mul _ := _root_.sSupHom.ext fun _ ↦ rfl
  mul_one _ := _root_.sSupHom.ext fun _ ↦ rfl

/-- The identity morphism `1 = sSupHom.id L` is a two-sided unit of `sSupHom L L`. -/
theorem isTwoSidedUnit_one : _root_.Quantale.IsTwoSidedUnit (1 : sSupHom L L) :=
  _root_.Quantale.isTwoSidedUnit_one

end SupSet

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- For every complete lattice `L`, `(sSupHom L L, ∘)` is a quantale. -/
scoped instance instIsQuantale : IsQuantale (sSupHom L L) where
  mul_sSup_distrib g S := _root_.sSupHom.ext fun x ↦ by
    rw [mul_apply, sSup_apply, map_iSup₂, iSup_apply]
    simp_rw [iSup_apply, mul_apply]
  sSup_mul_distrib S f := _root_.sSupHom.ext fun x ↦ by
    rw [mul_apply, sSup_apply, iSup_apply]
    simp_rw [iSup_apply, mul_apply]

end CompleteLattice

end PaperLib.sSupHom

/-! ### Unital co-quantale structure on `sInfHom L L` -/

namespace PaperLib.sInfHom

section InfSet

variable {L : Type*} [InfSet L]

/-- Multiplication on `sInfHom L L` given by map composition `g * f = g.comp f`. -/
scoped instance instMul : Mul (sInfHom L L) where
  mul g f := g.comp f

/-- Identity element `1` on `sInfHom L L` given by `sInfHom.id L`. -/
scoped instance instOne : One (sInfHom L L) where
  one := _root_.sInfHom.id L

/-- Definitional formula for multiplication in `sInfHom L L`. -/
theorem mul_def (g f : sInfHom L L) : g * f = g.comp f := rfl

/-- Pointwise evaluation of multiplication in `sInfHom L L`. -/
@[scoped simp, scoped grind =]
theorem mul_apply (g f : sInfHom L L) (x : L) : (g * f) x = g (f x) := rfl

/-- Definitional formula for `1 : sInfHom L L`. -/
theorem one_def : (1 : sInfHom L L) = _root_.sInfHom.id L := rfl

/-- Pointwise evaluation of `1 : sInfHom L L`. -/
@[scoped simp, scoped grind =]
theorem one_apply (x : L) : (1 : sInfHom L L) x = x := rfl

/-- Composition monoid structure on `sInfHom L L`. -/
scoped instance instMonoid : Monoid (sInfHom L L) where
  mul_assoc _ _ _ := rfl
  one_mul _ := _root_.sInfHom.ext fun _ ↦ rfl
  mul_one _ := _root_.sInfHom.ext fun _ ↦ rfl

/-- The identity morphism `1 = sInfHom.id L` is a two-sided unit of `sInfHom L L`. -/
theorem isTwoSidedUnit_one : _root_.Quantale.IsTwoSidedUnit (1 : sInfHom L L) :=
  _root_.Quantale.isTwoSidedUnit_one

end InfSet

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- For every complete lattice `L`, `(sInfHom L L, ∘)` is a co-quantale. -/
scoped instance instIsCoquantale : _root_.Quantale.IsCoquantale (sInfHom L L) where
  mul_sInf_distrib g S := _root_.sInfHom.ext fun x ↦ by
    rw [mul_apply, sInf_apply, map_iInf₂, iInf_apply]
    simp_rw [iInf_apply, mul_apply]
  sInf_mul_distrib S f := _root_.sInfHom.ext fun x ↦ by
    rw [mul_apply, sInf_apply, iInf_apply]
    simp_rw [iInf_apply, mul_apply]

end CompleteLattice

end PaperLib.sInfHom

/-! ### Order-dual isomorphism between endomorphism quantales and co-quantales -/

namespace PaperLib

section Duality

variable {L : Type*} [CompleteLattice L]

/-- Order-duality co-quantale isomorphism `(sSupHom L L)ᵒᵈ ≃ sInfHom Lᵒᵈ Lᵒᵈ`. -/
@[expose]
def sSupHom.dualCoquantaleIso :
    _root_.Quantale.Coquantale.Iso (sSupHom L L)ᵒᵈ (sInfHom Lᵒᵈ Lᵒᵈ) where
  toEquiv := OrderDual.ofDual.trans _root_.sSupHom.dual
  map_rel_iff' {f g} := by
    change _root_.sSupHom.dual (ofDual f) ≤ _root_.sSupHom.dual (ofDual g) ↔ f ≤ g
    rw [← ofDual_le_ofDual]
    exact ⟨fun h a ↦ h (toDual a), fun h a ↦ h (ofDual a)⟩
  map_mul' f g := by
    ext x
    rfl

/-- Evaluation formula for `PaperLib.sSupHom.dualCoquantaleIso`. -/
@[simp, grind =]
theorem sSupHom.dualCoquantaleIso_apply (f : (sSupHom L L)ᵒᵈ) :
    PaperLib.sSupHom.dualCoquantaleIso f = _root_.sSupHom.dual (ofDual f) := rfl

/-- Evaluation formula for `PaperLib.sSupHom.dualCoquantaleIso.symm`. -/
@[simp, grind =]
theorem sSupHom.dualCoquantaleIso_symm_apply (g : sInfHom Lᵒᵈ Lᵒᵈ) :
    PaperLib.sSupHom.dualCoquantaleIso.symm g = toDual (_root_.sSupHom.dual.symm g) := rfl

/-- Order-duality quantale isomorphism `(sInfHom L L)ᵒᵈ ≃ sSupHom Lᵒᵈ Lᵒᵈ`. -/
@[expose]
def sInfHom.dualQuantaleIso :
    _root_.Quantale.Iso (sInfHom L L)ᵒᵈ (sSupHom Lᵒᵈ Lᵒᵈ) where
  toEquiv := OrderDual.ofDual.trans _root_.sInfHom.dual
  map_rel_iff' {f g} := by
    change _root_.sInfHom.dual (ofDual f) ≤ _root_.sInfHom.dual (ofDual g) ↔ f ≤ g
    rw [← ofDual_le_ofDual]
    exact ⟨fun h a ↦ h (toDual a), fun h a ↦ h (ofDual a)⟩
  map_mul' f g := by
    ext x
    rfl

/-- Evaluation formula for `PaperLib.sInfHom.dualQuantaleIso`. -/
@[simp, grind =]
theorem sInfHom.dualQuantaleIso_apply (f : (sInfHom L L)ᵒᵈ) :
    PaperLib.sInfHom.dualQuantaleIso f = _root_.sInfHom.dual (ofDual f) := rfl

/-- Evaluation formula for `PaperLib.sInfHom.dualQuantaleIso.symm`. -/
@[simp, grind =]
theorem sInfHom.dualQuantaleIso_symm_apply (g : sSupHom Lᵒᵈ Lᵒᵈ) :
    PaperLib.sInfHom.dualQuantaleIso.symm g = toDual (_root_.sInfHom.dual.symm g) := rfl

end Duality

end PaperLib

/-! ### Failure of `(L →o L, OrderHom.comp)` to form a quantale or co-quantale -/

namespace PaperLib.OrderHom

section NonDistributivity

variable {L : Type*} [CompleteLattice L] [Nontrivial L]

/-- On any nontrivial complete lattice `L`, ordinary composition `OrderHom.comp` on `L →o L` fails
left distributivity over `sSup`: `(⊤ : L →o L).comp (sSup ∅) = ⊤ ≠ ⊥ = ⨆ f ∈ ∅, ⊤.comp f`. -/
theorem comp_sSup_empty_ne :
    (⊤ : L →o L).comp (sSup (∅ : Set (L →o L))) ≠
      ⨆ f ∈ (∅ : Set (L →o L)), (⊤ : L →o L).comp f := by
  intro h
  have hval : ((⊤ : L →o L).comp (sSup (∅ : Set (L →o L)))) (⊥ : L) =
      (⨆ f ∈ (∅ : Set (L →o L)), (⊤ : L →o L).comp f) (⊥ : L) := DFunLike.congr_fun h ⊥
  have hlhs : ((⊤ : L →o L).comp (sSup (∅ : Set (L →o L)))) (⊥ : L) = ⊤ := rfl
  have hrhs : (⨆ f ∈ (∅ : Set (L →o L)), (⊤ : L →o L).comp f) (⊥ : L) = ⊥ := by
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
    rfl
  exact top_ne_bot (hlhs.symm.trans (hval.trans hrhs))

/-- On any nontrivial complete lattice `L`, there exist `g : L →o L` and `S : Set (L →o L)` such
that `g.comp (sSup S) ≠ ⨆ f ∈ S, g.comp f` (showing `(L →o L, ∘)` is not a quantale). -/
theorem exists_comp_sSup_ne :
    ∃ (g : L →o L) (S : Set (L →o L)), g.comp (sSup S) ≠ ⨆ f ∈ S, g.comp f :=
  ⟨⊤, ∅, comp_sSup_empty_ne⟩

/-- On any nontrivial complete lattice `L`, ordinary composition `OrderHom.comp` on `L →o L` fails
left distributivity over `sInf`: `(⊥ : L →o L).comp (sInf ∅) = ⊥ ≠ ⊤ = ⨅ f ∈ ∅, ⊥.comp f`. -/
theorem comp_sInf_empty_ne :
    (⊥ : L →o L).comp (sInf (∅ : Set (L →o L))) ≠
      ⨅ f ∈ (∅ : Set (L →o L)), (⊥ : L →o L).comp f := by
  intro h
  have hval : ((⊥ : L →o L).comp (sInf (∅ : Set (L →o L)))) (⊥ : L) =
      (⨅ f ∈ (∅ : Set (L →o L)), (⊥ : L →o L).comp f) (⊥ : L) := DFunLike.congr_fun h ⊥
  have hlhs : ((⊥ : L →o L).comp (sInf (∅ : Set (L →o L)))) (⊥ : L) = ⊥ := rfl
  have hrhs : (⨅ f ∈ (∅ : Set (L →o L)), (⊥ : L →o L).comp f) (⊥ : L) = ⊤ := by
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top]
    rfl
  exact bot_ne_top (hlhs.symm.trans (hval.trans hrhs))

/-- On any nontrivial complete lattice `L`, there exist `g : L →o L` and `S : Set (L →o L)` such
that `g.comp (sInf S) ≠ ⨅ f ∈ S, g.comp f` (showing `(L →o L, ∘)` is not a co-quantale). -/
theorem exists_comp_sInf_ne :
    ∃ (g : L →o L) (S : Set (L →o L)), g.comp (sInf S) ≠ ⨅ f ∈ S, g.comp f :=
  ⟨⊥, ∅, comp_sInf_empty_ne⟩

end NonDistributivity

end PaperLib.OrderHom

/-! ### Unitalization and Cayley embedding of quantales into `sSupHom L L` -/

namespace PaperLib.Quantale

section CayleyEmbedding

universe u

/-- Formal unitization carrier `Q × Bool` used to embed an arbitrary (possibly non-unital)
quantale `Q` into a unital endomorphism quantale `sSupHom L L`: elements `(q, b)` represent
`q + b · e` in the free join-semilattice `Q ⊕ 𝟐` with `e` adjoined as an independent unit. -/
@[ext]
structure Unitization (Q : Type u) where
  /-- Component in the underlying quantale `Q`. -/
  fst : Q
  /-- Boolean flag recording whether the formal unit generator `(⊥, true)` is present. -/
  unitFlag : Bool

namespace Unitization

variable {Q : Type u}

/-- Equivalence identifying `PaperLib.Quantale.Unitization Q` with `Q × Bool`. -/
@[expose]
def equivProd (Q : Type u) : Unitization Q ≃ Q × Bool where
  toFun x := (x.fst, x.unitFlag)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section CompleteLattice

variable [CompleteLattice Q]

/-- Pointwise partial order on `PaperLib.Quantale.Unitization Q`. -/
instance instPartialOrder : PartialOrder (Unitization Q) :=
  PartialOrder.lift (equivProd Q) (equivProd Q).injective

/-- Pointwise arbitrary supremum on `PaperLib.Quantale.Unitization Q`. -/
noncomputable instance instSupSet : SupSet (Unitization Q) where
  sSup S := ⟨⨆ x ∈ S, x.fst, ⨆ x ∈ S, x.unitFlag⟩

/-- Pointwise arbitrary infimum on `PaperLib.Quantale.Unitization Q`. -/
noncomputable instance instInfSet : InfSet (Unitization Q) where
  sInf S := ⟨⨅ x ∈ S, x.fst, ⨅ x ∈ S, x.unitFlag⟩

/-- Pointwise binary join on `PaperLib.Quantale.Unitization Q`. -/
instance instMax : Max (Unitization Q) where
  max x y := ⟨x.fst ⊔ y.fst, x.unitFlag ⊔ y.unitFlag⟩

/-- Pointwise binary meet on `PaperLib.Quantale.Unitization Q`. -/
instance instMin : Min (Unitization Q) where
  min x y := ⟨x.fst ⊓ y.fst, x.unitFlag ⊓ y.unitFlag⟩

/-- Top element `(⊤, true)` of `PaperLib.Quantale.Unitization Q`. -/
instance instTop : Top (Unitization Q) where
  top := ⟨⊤, true⟩

/-- Bottom element `(⊥, false)` of `PaperLib.Quantale.Unitization Q`. -/
instance instBot : Bot (Unitization Q) where
  bot := ⟨⊥, false⟩

/-- First projection of `sSup S` in `PaperLib.Quantale.Unitization Q`. -/
@[simp, grind =]
theorem fst_sSup (S : Set (Unitization Q)) :
    (sSup S).fst = ⨆ x ∈ S, x.fst := rfl

/-- Boolean flag projection of `sSup S` in `PaperLib.Quantale.Unitization Q`. -/
@[simp, grind =]
theorem unitFlag_sSup (S : Set (Unitization Q)) :
    (sSup S).unitFlag = ⨆ x ∈ S, x.unitFlag := rfl

/-- First projection of an indexed supremum in `PaperLib.Quantale.Unitization Q`. -/
@[simp, grind =]
theorem fst_iSup {ι : Sort*} (f : ι → Unitization Q) :
    (⨆ i, f i).fst = ⨆ i, (f i).fst := by
  rw [iSup, fst_sSup, iSup_range]

/-- Boolean flag projection of an indexed supremum in `PaperLib.Quantale.Unitization Q`. -/
@[simp, grind =]
theorem unitFlag_iSup {ι : Sort*} (f : ι → Unitization Q) :
    (⨆ i, f i).unitFlag = ⨆ i, (f i).unitFlag := by
  rw [iSup, unitFlag_sSup, iSup_range]

/-- Coordinatewise `CompleteLattice` structure on `PaperLib.Quantale.Unitization Q`. -/
noncomputable instance instCompleteLattice : CompleteLattice (Unitization Q) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := Prod.mk_le_mk.mpr ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := Prod.mk_le_mk.mpr ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ :=
    Prod.mk_le_mk.mpr ⟨sup_le (Prod.mk_le_mk.mp h₁).1 (Prod.mk_le_mk.mp h₂).1,
      sup_le (Prod.mk_le_mk.mp h₁).2 (Prod.mk_le_mk.mp h₂).2⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ := Prod.mk_le_mk.mpr ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := Prod.mk_le_mk.mpr ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ :=
    Prod.mk_le_mk.mpr ⟨le_inf (Prod.mk_le_mk.mp h₁).1 (Prod.mk_le_mk.mp h₂).1,
      le_inf (Prod.mk_le_mk.mp h₁).2 (Prod.mk_le_mk.mp h₂).2⟩
  top := ⊤
  le_top _ := Prod.mk_le_mk.mpr ⟨le_top, Bool.le_true _⟩
  bot := ⊥
  bot_le _ := Prod.mk_le_mk.mpr ⟨bot_le, Bool.false_le _⟩
  sSup := sSup
  isLUB_sSup _ :=
    ⟨fun _ hx ↦ Prod.mk_le_mk.mpr
        ⟨le_biSup Unitization.fst hx, le_biSup Unitization.unitFlag hx⟩,
      fun _ hb ↦ Prod.mk_le_mk.mpr
        ⟨iSup₂_le fun _ hx ↦ (Prod.mk_le_mk.mp (hb hx)).1,
          iSup₂_le fun _ hx ↦ (Prod.mk_le_mk.mp (hb hx)).2⟩⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hx ↦ Prod.mk_le_mk.mpr
        ⟨biInf_le Unitization.fst hx, biInf_le Unitization.unitFlag hx⟩,
      fun _ hb ↦ Prod.mk_le_mk.mpr
        ⟨le_iInf₂ fun _ hx ↦ (Prod.mk_le_mk.mp (hb hx)).1,
          le_iInf₂ fun _ hx ↦ (Prod.mk_le_mk.mp (hb hx)).2⟩⟩

end CompleteLattice

private lemma mul_biSup_fst [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (a : Q)
    (S : Set (Unitization Q)) :
    a * (⨆ x ∈ S, x.fst) = ⨆ x ∈ S, a * x.fst := by
  rw [← sSup_image, mul_sSup_distrib, iSup_image]

/-- Left action of `a : Q` on `PaperLib.Quantale.Unitization Q`, sending
`(q, false) ↦ (a * q, false)` and `(q, true) ↦ (a * q ⊔ a, false)`. -/
@[expose]
def act [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (a : Q) :
    sSupHom (Unitization Q) (Unitization Q) where
  toFun x := ⟨if x.unitFlag then a * x.fst ⊔ a else a * x.fst, false⟩
  map_sSup' S := by
    ext
    · dsimp only
      rw [fst_sSup, sSup_image, fst_iSup]
      simp_rw [fst_iSup]
      rw [unitFlag_sSup]
      by_cases hflag : (⨆ x ∈ S, x.unitFlag) = true
      · rw [ite_eq_left hflag, mul_biSup_fst]
        have hex : ∃ x₀ ∈ S, x₀.unitFlag = true := by
          by_contra! hall
          have hle : (⨆ x ∈ S, x.unitFlag) ≤ false :=
            iSup₂_le fun x hx ↦ by
              cases hbx : x.unitFlag
              · exact le_rfl
              · exact absurd hbx (hall x hx)
          exact Bool.false_ne_true (le_bot_iff.mp (hflag ▸ hle)).symm
        refine le_antisymm (sup_le (iSup₂_le fun x hx ↦ ?_) ?_) (iSup₂_le fun x hx ↦ ?_)
        · refine le_iSup₂_of_le x hx ?_
          split_ifs
          · exact le_sup_left
          · exact le_rfl
        · obtain ⟨x₀, hx₀, hfx₀⟩ := hex
          refine le_iSup₂_of_le x₀ hx₀ ?_
          rw [ite_eq_left hfx₀]
          exact le_sup_right
        · split_ifs
          · exact sup_le ((le_iSup₂ (f := fun y (_ : y ∈ S) ↦ a * y.fst) x hx).trans le_sup_left)
              le_sup_right
          · exact (le_iSup₂ (f := fun y (_ : y ∈ S) ↦ a * y.fst) x hx).trans le_sup_left
      · have hff : (⨆ x ∈ S, x.unitFlag) = false := Bool.eq_false_iff.mpr hflag
        rw [hff]
        have hall : ∀ x ∈ S, x.unitFlag = false := fun x hx ↦ by
          have hle : x.unitFlag ≤ false :=
            (le_iSup₂ (f := fun y (_ : y ∈ S) ↦ y.unitFlag) x hx).trans_eq hff
          cases hbx : x.unitFlag
          · rfl
          · exact absurd (hbx ▸ hle) (by decide)
        change a * (⨆ x ∈ S, x.fst) = ⨆ x ∈ S, (if x.unitFlag then a * x.fst ⊔ a else a * x.fst)
        rw [mul_biSup_fst]
        exact biSup_congr fun x hx ↦ by rw [hall x hx]; rfl
    · rw [sSup_image, unitFlag_iSup]
      simp_rw [unitFlag_iSup]
      exact (le_bot_iff.mp (iSup₂_le fun _ _ ↦ le_rfl)).symm

/-- First component of `PaperLib.Quantale.Unitization.act a x`. -/
@[simp, grind =]
theorem act_fst [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (a : Q) (x : Unitization Q) :
    (act a x).fst = if x.unitFlag then a * x.fst ⊔ a else a * x.fst := rfl

/-- Boolean flag of `PaperLib.Quantale.Unitization.act a x` is always `false`. -/
@[simp, grind =]
theorem act_unitFlag [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (a : Q)
    (x : Unitization Q) :
    (act a x).unitFlag = false := rfl

/-- Evaluation of `PaperLib.Quantale.Unitization.act` on `(⊥, true)` recovers `(a, false)`. -/
@[simp, grind =]
theorem act_bot_true [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (a : Q) :
    act a ⟨⊥, true⟩ = ⟨a, false⟩ := by
  ext
  · simp
  · rfl

end Unitization

/-- **Cayley Embedding Homomorphism**: every quantale `Q` embeds into the unital endomorphism
quantale `sSupHom (Unitization Q) (Unitization Q)` via left action `Unitization.act`. -/
@[expose]
def unitizationCayleyHom (Q : Type u) [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] : _root_.Quantale.Hom Q (sSupHom (Unitization Q) (Unitization Q)) where
  toFun := Unitization.act
  map_sSup' S := _root_.sSupHom.ext fun x ↦ by
    rw [sSup_image, PaperLib.sSupHom.iSup_apply]
    simp_rw [PaperLib.sSupHom.iSup_apply]
    ext
    · rw [Unitization.fst_iSup, Unitization.act_fst]
      simp_rw [Unitization.fst_iSup, Unitization.act_fst]
      cases hflag : x.unitFlag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sSup_mul_distrib
      · simp only [↓reduceIte]
        by_cases hS : S.Nonempty
        · rw [sSup_mul_distrib, sSup_eq_iSup]
          refine le_antisymm (sup_le (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun a ha ↦ ?_))
            (iSup₂_le fun a ha ↦ sup_le ?_ ?_)
          · exact (le_sup_left : a * x.fst ≤ a * x.fst ⊔ a).trans
              (le_iSup₂ (f := fun b (_ : b ∈ S) ↦ b * x.fst ⊔ b) a ha)
          · exact (le_sup_right : a ≤ a * x.fst ⊔ a).trans
              (le_iSup₂ (f := fun b (_ : b ∈ S) ↦ b * x.fst ⊔ b) a ha)
          · exact (le_iSup₂ (f := fun b (_ : b ∈ S) ↦ b * x.fst) a ha).trans le_sup_left
          · exact (le_iSup₂ (f := fun b (_ : b ∈ S) ↦ b) a ha).trans le_sup_right
        · rw [Set.not_nonempty_iff_eq_empty.mp hS]
          simp
    · rw [Unitization.unitFlag_iSup]
      simp_rw [Unitization.unitFlag_iSup]
      exact (le_bot_iff.mp (iSup₂_le fun _ _ ↦ le_rfl)).symm
  map_mul' a b := _root_.sSupHom.ext fun x ↦ by
    ext
    · rw [PaperLib.sSupHom.mul_apply, Unitization.act_fst, Unitization.act_fst,
        Unitization.act_unitFlag, Unitization.act_fst]
      cases hflag : x.unitFlag
      · simp [mul_assoc]
      · simp [_root_.Quantale.mul_sup_distrib, mul_assoc]
    · rfl

/-- Evaluation formula for `PaperLib.Quantale.unitizationCayleyHom`. -/
@[simp, grind =]
theorem unitizationCayleyHom_apply {Q : Type u} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (a : Q) :
    unitizationCayleyHom Q a = Unitization.act a := rfl

/-- The Cayley homomorphism `PaperLib.Quantale.unitizationCayleyHom Q` is injective. -/
theorem unitizationCayleyHom_injective (Q : Type u) [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] : Function.Injective (unitizationCayleyHom Q) := by
  intro a b hab
  have hval := DFunLike.congr_fun hab ⟨⊥, true⟩
  rw [unitizationCayleyHom_apply, unitizationCayleyHom_apply, Unitization.act_bot_true,
    Unitization.act_bot_true] at hval
  exact congrArg Unitization.fst hval

/-- Every quantale `Q` admits an injective `Quantale.Hom` into a unital endomorphism quantale
`sSupHom L L` for a complete lattice `L` in the same universe. -/
theorem exists_injective_quantaleHom_unital (Q : Type u) [Semigroup Q] [CompleteLattice Q]
    [IsQuantale Q] :
    ∃ (L : Type u) (_ : CompleteLattice L) (ι : _root_.Quantale.Hom Q (sSupHom L L)),
      Function.Injective ι :=
  ⟨Unitization Q, inferInstance, unitizationCayleyHom Q, unitizationCayleyHom_injective Q⟩

end CayleyEmbedding

end PaperLib.Quantale

/-! ### Step endomorphisms and Paseka's simplicity theorem for `sSupHom L L` -/

namespace PaperLib.sSupHom

section Simplicity

universe u

variable {L : Type u} [CompleteLattice L]

/-- Lower-threshold supremum endomorphism `d_c : sSupHom L L`, sending `x ↦ ⊥` if `x ≤ c` and
`x ↦ ⊤` otherwise. -/
@[expose]
noncomputable def thresholdHom (c : L) : sSupHom L L where
  toFun x := by classical exact if x ≤ c then ⊥ else ⊤
  map_sSup' S := by
    classical
    by_cases hS : sSup S ≤ c
    · rw [ite_eq_left hS]
      symm
      rw [eq_bot_iff, sSup_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hxc : x ≤ c := (le_sSup hx).trans hS
      dsimp only
      rw [ite_eq_left hxc]
    · rw [ite_eq_right hS]
      obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, ¬ x ≤ c := by
        by_contra! hall
        exact hS (sSup_le hall)
      symm
      exact top_unique (le_sSup ⟨x, hx, ite_eq_right hxc⟩)

/-- Evaluation of `PaperLib.sSupHom.thresholdHom c` as an `if`-`then`-`else` expression. -/
theorem thresholdHom_apply_eq_ite (c x : L) [Decidable (x ≤ c)] :
    thresholdHom c x = if x ≤ c then ⊥ else ⊤ := by
  change @ite L (x ≤ c) (Classical.propDecidable _) ⊥ ⊤ = if x ≤ c then ⊥ else ⊤
  congr

/-- `PaperLib.sSupHom.thresholdHom c x = ⊥` when `x ≤ c`. -/
@[simp, grind =]
theorem thresholdHom_apply_of_le {c x : L} (h : x ≤ c) : thresholdHom c x = ⊥ := by
  classical
  rw [thresholdHom_apply_eq_ite, ite_eq_left h]

/-- `PaperLib.sSupHom.thresholdHom c x = ⊤` when `¬ x ≤ c`. -/
@[simp, grind =]
theorem thresholdHom_apply_of_not_le {c x : L} (h : ¬ x ≤ c) : thresholdHom c x = ⊤ := by
  classical
  rw [thresholdHom_apply_eq_ite, ite_eq_right h]

/-- Atom-like step endomorphism `p_b : sSupHom L L`, sending `⊥ ↦ ⊥` and every `x ≠ ⊥` to `b`. -/
@[expose]
noncomputable def pointHom (b : L) : sSupHom L L where
  toFun x := by classical exact if x = ⊥ then ⊥ else b
  map_sSup' S := by
    classical
    by_cases hS : sSup S = ⊥
    · rw [ite_eq_left hS]
      symm
      rw [eq_bot_iff, sSup_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : x = ⊥ := le_bot_iff.mp ((le_sSup hx).trans hS.le)
      dsimp only
      rw [ite_eq_left hx0]
    · rw [ite_eq_right hS]
      obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x₀ ∈ S, x₀ ≠ ⊥ := by
        by_contra! hall
        exact hS (sSup_eq_bot.mpr hall)
      symm
      refine le_antisymm (sSup_le ?_) (le_sSup ⟨x₀, hx₀, ite_eq_right hx₀_ne⟩)
      rintro _ ⟨x, _, rfl⟩
      dsimp only
      split_ifs
      · exact bot_le
      · exact le_rfl

/-- Evaluation of `PaperLib.sSupHom.pointHom b` as an `if`-`then`-`else` expression. -/
theorem pointHom_apply_eq_ite (b x : L) [Decidable (x = ⊥)] :
    pointHom b x = if x = ⊥ then ⊥ else b := by
  change @ite L (x = ⊥) (Classical.propDecidable _) ⊥ b = if x = ⊥ then ⊥ else b
  congr

/-- `PaperLib.sSupHom.pointHom b ⊥ = ⊥`. -/
@[grind =]
theorem pointHom_apply_bot (b : L) : pointHom b ⊥ = ⊥ := map_bot _

/-- `PaperLib.sSupHom.pointHom b x = b` whenever `x ≠ ⊥`. -/
@[simp, grind =]
theorem pointHom_apply_of_ne_bot (b : L) {x : L} (hx : x ≠ ⊥) : pointHom b x = b := by
  classical
  rw [pointHom_apply_eq_ite, ite_eq_right hx]

/-- `PaperLib.sSupHom.pointHom ⊤` coincides with `⊤ : sSupHom L L`. -/
@[simp]
theorem pointHom_top : pointHom (⊤ : L) = ⊤ := by
  ext x
  rcases eq_or_ne x ⊥ with rfl | hx
  · rw [pointHom_apply_bot, top_apply_bot]
  · rw [pointHom_apply_of_ne_bot ⊤ hx, top_apply_of_ne_bot hx]

/-- Composing `pointHom b` with `thresholdHom c` yields the step map sending `x ≤ c` to `⊥` and
`¬ x ≤ c` to `b`. -/
theorem pointHom_mul_thresholdHom_apply (b c x : L) [Decidable (x ≤ c)] :
    (pointHom b * thresholdHom c) x = if x ≤ c then ⊥ else b := by
  by_cases h : x ≤ c
  · rw [ite_eq_left h, mul_apply, thresholdHom_apply_of_le h, pointHom_apply_bot]
  · rw [ite_eq_right h, mul_apply, thresholdHom_apply_of_not_le h]
    by_cases htb : (⊤ : L) = ⊥
    · exfalso
      exact h ((le_top.trans_eq htb).trans bot_le)
    · exact pointHom_apply_of_ne_bot b htb

/-- Algebraic matrix-unit law: for `f : sSupHom L L`, if `f a ≤ c` then
`thresholdHom c * f * pointHom a = ⊥`, whereas if `¬ f a ≤ c` then
`thresholdHom c * f * pointHom a = ⊤`. -/
theorem thresholdHom_mul_mul_pointHom_eq_ite (f : sSupHom L L) (a c : L)
    [Decidable (f a ≤ c)] :
    thresholdHom c * f * pointHom a = if f a ≤ c then ⊥ else ⊤ := by
  by_cases hfa : f a ≤ c
  · rw [ite_eq_left hfa]
    ext x
    rw [mul_apply, mul_apply, _root_.sSupHom.bot_apply]
    rcases eq_or_ne x ⊥ with rfl | hx
    · rw [pointHom_apply_bot, map_bot, thresholdHom_apply_of_le bot_le]
    · rw [pointHom_apply_of_ne_bot a hx, thresholdHom_apply_of_le hfa]
  · rw [ite_eq_right hfa]
    ext x
    rw [mul_apply, mul_apply]
    rcases eq_or_ne x ⊥ with rfl | hx
    · rw [pointHom_apply_bot, map_bot, thresholdHom_apply_of_le bot_le, top_apply_bot]
    · rw [pointHom_apply_of_ne_bot a hx, thresholdHom_apply_of_not_le hfa, top_apply_of_ne_bot hx]

/-- Composing `thresholdHom c` with `f : sSupHom L L` produces `thresholdHom (f.rightAdjoint c)`. -/
theorem thresholdHom_mul_eq_thresholdHom_rightAdjoint (f : sSupHom L L) (c : L) :
    thresholdHom c * f = thresholdHom (f.rightAdjoint c) := by
  ext x
  classical
  rw [mul_apply, thresholdHom_apply_eq_ite, thresholdHom_apply_eq_ite]
  exact if_congr (f.gc x c) rfl rfl

/-- Two supremum endomorphisms `f, g : sSupHom L L` satisfy `f ≤ g` if and only if
`thresholdHom c * f * pointHom a ≤ thresholdHom c * g * pointHom a` for all `a, c : L`. -/
theorem le_iff_forall_thresholdHom_mul_mul_pointHom_le {f g : sSupHom L L} :
    f ≤ g ↔ ∀ a c : L, thresholdHom c * f * pointHom a ≤ thresholdHom c * g * pointHom a := by
  refine ⟨fun hfg a c ↦ mul_le_mul_left (mul_le_mul_right hfg (thresholdHom c)) (pointHom a),
    fun h a ↦ ?_⟩
  by_contra hnot
  have hfg : ¬ f a ≤ g a := hnot
  have hle := h a (g a)
  classical
  rw [thresholdHom_mul_mul_pointHom_eq_ite, thresholdHom_mul_mul_pointHom_eq_ite,
    ite_eq_right hfg, ite_eq_left le_rfl] at hle
  have ha_ne : a ≠ ⊥ := fun ha0 ↦ hfg (by rw [ha0, map_bot]; exact bot_le)
  have hval : (⊤ : sSupHom L L) a ≤ (⊥ : sSupHom L L) a := hle a
  rw [top_apply_of_ne_bot ha_ne, _root_.sSupHom.bot_apply] at hval
  exact hfg (le_top.trans (hval.trans bot_le))

/-- **Paseka's Simplicity Theorem** (1996): for every complete lattice `L`, the endomorphism
quantale `(sSupHom L L, ∘)` is a simple quantale. -/
theorem isSimple : _root_.Quantale.IsSimple (sSupHom L L) := by
  intro M _ _ _ φ hφ
  by_cases hbt : φ ⊥ = φ ⊤
  · refine Or.inr ⟨φ ⊥, fun f ↦ ?_⟩
    have hf_le : φ ⊥ ≤ φ f ∧ φ f ≤ φ ⊤ :=
      ⟨OrderHomClass.mono φ bot_le, OrderHomClass.mono φ le_top⟩
    exact le_antisymm (hf_le.2.trans_eq hbt.symm) hf_le.1
  · refine Or.inl ⟨(_root_.Quantale.Hom.injective_iff_forall_le_iff φ).mpr fun f g ↦
      ⟨fun hφfg ↦ le_iff_forall_thresholdHom_mul_mul_pointHom_le.mpr fun a c ↦ ?_,
        fun hfg ↦ OrderHomClass.mono φ hfg⟩, hφ⟩
    classical
    by_cases hfa : f a ≤ c
    · rw [thresholdHom_mul_mul_pointHom_eq_ite, ite_eq_left hfa]
      exact bot_le
    · have hga : ¬ g a ≤ c := by
        intro hga_le
        have hmono :
            φ (thresholdHom c * f * pointHom a) ≤ φ (thresholdHom c * g * pointHom a) := by
          rw [map_mul, map_mul, map_mul, map_mul]
          exact mul_le_mul_left (mul_le_mul_right hφfg (φ (thresholdHom c))) (φ (pointHom a))
        rw [thresholdHom_mul_mul_pointHom_eq_ite, thresholdHom_mul_mul_pointHom_eq_ite,
          ite_eq_right hfa, ite_eq_left hga_le] at hmono
        exact hbt (le_antisymm (OrderHomClass.mono φ bot_le) hmono)
      rw [thresholdHom_mul_mul_pointHom_eq_ite, thresholdHom_mul_mul_pointHom_eq_ite,
        ite_eq_right hfa, ite_eq_right hga]

end Simplicity

end PaperLib.sSupHom
