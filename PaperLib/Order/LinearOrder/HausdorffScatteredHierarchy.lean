module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import PaperLib.Order.LinearOrder.Scattered.Basic
public import PaperLib.Order.LinearOrder.Scattered.VeryDiscrete

import PaperLib.Order.Hom.LexicographicFiber
import PaperLib.Order.Hom.SigmaLex
import PaperLib.Order.LinearOrder.CantorIsomorphism
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Hausdorff's Transfinite Hierarchy `VD_α`, Scattered Linear Orders, and Condensation

This module formalizes Hausdorff's transfinite hierarchy `VD_α` of linear order types indexed by
all ordinals, proves Hausdorff's structural characterization equating scattered linear orders with
the hierarchy `VD`, and establishes the Bonnet–Pouzet finite-sum closure and Szpilrajn well-founded
linear extension theorems under standard Lean axioms.

## Main definitions

- `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.HausdorffVDAt`,
  `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.HausdorffVD`,
  `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.IsHausdorffVDAt`,
  `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.IsHausdorffVD`,
  `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.hausdorffRank`:
  Hausdorff's ordinal-indexed transfinite hierarchy `VD_α`, linear-order lift, and rank.
- `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.vdCondensation`:
  Hausdorff's condensation quotient `L / ~_VD`.

## Main results

All results below live in `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy`:

- `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.isScatteredLinearOrder_iff_notEmbedsRat`,
  `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.isScattered_iff_isEmpty_ratEmbedding`,
  `isScattered_iff_not_denseNontrivial_suborder`:
  characterizations of `PaperLib.Order.IsScattered`.
- `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.isVeryDiscrete_implies_isHausdorffVD`,
  `omega1_isHausdorffVD_and_not_isVeryDiscrete`:
  inclusion of countable very discrete orders in `VD` and separation on `ω₁`.
- `PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.hausdorffTheorem_scatteredEq_vdHierarchy`:
  Hausdorff's structure theorem `PaperLib.Order.IsScattered L ↔ IsHausdorffVD L`.
- `bonnetPouzet_scatteredClosure_lexSumFinite`,
  `szpilrajn_wellFounded_scatteredLinearExtension`:
  Bonnet–Pouzet finite lexicographic sum closure and Szpilrajn well-founded scattered linear
  extension.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. **65** (1908),
  doi:10.1007/bf01451165.
- E. Szpilrajn, *Sur l'extension de l'ordre partiel*, Fund. Math. **16** (1930), 386–389,
  doi:10.4064/fm-16-1-386-389.
- R. Bonnet and M. Pouzet, *Linear Extensions of Ordered Sets*, in *Ordered Sets*, Reidel,
  Dordrecht, 1982, doi:10.1007/978-94-009-7798-3_4.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics **98**, Academic Press, 1982,
  doi:10.1016/s0079-8169(08)x6040-4.
- R. Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics **118**,
  North-Holland, 1986.
-/

public section

universe u v w

open Cardinal
open scoped Ordinal PaperLib.OrderType

namespace PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy

/-! ### Private Helpers -/

section PrivateHelpers

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} :
    (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ := by
  rw [Sigma.Lex.le_def]
  refine ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) ?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro ⟨_, hle⟩
  exact hle

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private def dualDualOrderIso (α : Type*) [Preorder α] : (αᵒᵈ)ᵒᵈ ≃o α where
  toFun x := OrderDual.ofDual (OrderDual.ofDual x)
  invFun x := OrderDual.toDual (OrderDual.toDual x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def fiberSigmaOrderIsoOfEmb {M : Type u} [LinearOrder M] {ι : Type v} [LinearOrder ι]
    {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) :
    M ≃o Σₗ i : ι, {m : M // (ofLex (φ m)).1 = i} where
  toFun m := toLex ⟨(ofLex (φ m)).1, ⟨m, rfl⟩⟩
  invFun p := (ofLex p).2.val
  left_inv _ := rfl
  right_inv p := by induction p using Lex.rec with | h p => obtain ⟨_, ⟨_, rfl⟩⟩ := p; rfl
  map_rel_iff' {m₁ m₂} := by
    change (toLex ⟨(ofLex (φ m₁)).1, ⟨m₁, rfl⟩⟩ :
        Σₗ i : ι, {m : M // (ofLex (φ m)).1 = i}) ≤
      toLex ⟨(ofLex (φ m₂)).1, ⟨m₂, rfl⟩⟩ ↔ m₁ ≤ m₂
    by_cases h : (ofLex (φ m₁)).1 = (ofLex (φ m₂)).1
    · have hp : ∀ {i : ι}, (ofLex (φ m₁)).1 = i → ∀ (h₂ : (ofLex (φ m₂)).1 = i),
          (toLex ⟨(ofLex (φ m₁)).1, ⟨m₁, rfl⟩⟩ : Σₗ j, {m : M // (ofLex (φ m)).1 = j}) ≤
            toLex ⟨i, ⟨m₂, h₂⟩⟩ ↔ m₁ ≤ m₂ := by
        intro i h₁ _; subst h₁; rw [sigmaLex_mk_le_mk_iff]; rfl
      exact hp h rfl
    · rw [sigmaLex_mk_le_mk_iff_of_ne h, ← φ.le_iff_le]
      exact (sigmaLex_mk_le_mk_iff_of_ne h).symm

private def fiberEmbOfEmb {M : Type u} [LinearOrder M] {ι : Type v} [LinearOrder ι]
    {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) (i : ι) :
    {m : M // (ofLex (φ m)).1 = i} ↪o L i :=
  OrderEmbedding.ofStrictMono (fun m ↦ m.property ▸ (ofLex
      (φ m.val)).2) fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ hm ↦ by
    have h12 : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) = φ m₁ := by cases h₁; simp
    have h22 : (toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ : Σₗ j, L j) = φ m₂ := by cases h₂; simp
    have hlt : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) <
        toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ := by rw [h12, h22]; exact φ.lt_iff_lt.mpr hm
    rcases Sigma.Lex.lt_def.mp hlt with hne | ⟨_, hres⟩
    · exact (lt_irrefl _ hne).elim
    · exact hres

private lemma sum_const_one {ι : Type u} [LinearOrder ι] :
    OrderType.sum (fun _ : ι ↦ (1 : OrderType.{u})) = OrderType.type ι := by
  rw [OrderType.sum_def]
  have e : (1 : OrderType.{u}).ToType ≃o PUnit.{u + 1} :=
    (OrderType.type_eq_type.mp (by
      rw [OrderType.type_toType, OrderType.type_of_unique (α := PUnit.{u + 1})])).some
  exact ((OrderIso.sigmaLexCongr (OrderIso.refl ι) fun _ ↦ e).trans
    (OrderIso.sigmaLexUnique ι fun _ ↦ PUnit.{u + 1})).type_congr

private lemma sum_ulift {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    OrderType.sum (fun x : ULift.{w} ι ↦ f x.down) = OrderType.lift.{w} (OrderType.sum f) := by
  rw [OrderType.sum_def, OrderType.sum_def, ← OrderType.type_ulift]
  refine OrderType.type_congr
    { toFun := fun p ↦ ULift.up (toLex ⟨(ofLex p).1.down, (ofLex p).2⟩)
      invFun := fun q ↦ toLex ⟨ULift.up (ofLex q.down).1, (ofLex q.down).2⟩
      left_inv := fun p ↦ by
        induction p using Lex.rec with | h p => obtain ⟨⟨_⟩, _⟩ := p; rfl
      right_inv := fun q ↦ by
        obtain ⟨p⟩ := q; induction p using Lex.rec with | h p => obtain ⟨_, _⟩ := p; rfl
      map_rel_iff' := fun {p₁ p₂} ↦ by
        induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨⟨i₁⟩, x₁⟩ := p₁; obtain ⟨⟨i₂⟩, x₂⟩ := p₂
        change (toLex ⟨i₁, x₁⟩ : Σₗ i, (f i).ToType) ≤ toLex ⟨i₂, x₂⟩ ↔
          (toLex ⟨ULift.up i₁, x₁⟩ : Σₗ x : ULift.{w} ι, (f x.down).ToType) ≤
            toLex ⟨ULift.up i₂, x₂⟩
        by_cases h : i₁ = i₂
        · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
        · have hu : ULift.up.{w} i₁ ≠ ULift.up.{w} i₂ := fun he ↦ h (congrArg ULift.down he)
          rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne hu]; rfl }

private lemma one_toType_unique : Nonempty ((1 : Ordinal.{u}).ToType ≃o PUnit.{u + 1}) := by
  have htype : typeLT (1 : Ordinal.{u}).ToType = typeLT PUnit.{u + 1} := by
    rw [Ordinal.type_toType, Ordinal.type_fintype]; simp
  exact ⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype).some⟩

private lemma two_toType_orderIso_fin_two :
    Nonempty ((2 : Ordinal.{u}).ToType ≃o ULift.{u} (Fin 2)) := by
  have htype : typeLT (2 : Ordinal.{u}).ToType = typeLT (ULift.{u} (Fin 2)) := by
    rw [Ordinal.type_toType, Ordinal.type_fintype]; simp
  exact ⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.mp htype).some⟩

private lemma wellOrder_orderIso_toType (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] :
    Nonempty ((typeLT ι).ToType ≃o ι) :=
  ⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (Ordinal.type_toType _)).some⟩

private def intOrderIsoNatDualSumLexNat : ℤ ≃o ℕᵒᵈ ⊕ₗ ℕ where
  toFun z := if 0 ≤ z then toLex (Sum.inr z.toNat)
    else toLex (Sum.inl (OrderDual.toDual (-z - 1).toNat))
  invFun s := match ofLex s with
    | Sum.inl n => -((OrderDual.ofDual n : ℕ) : ℤ) - 1
    | Sum.inr n => (n : ℤ)
  left_inv z := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, ofLex_toLex, Int.toNat_of_nonneg hz]
    · simp only [hz, ↓reduceIte, ofLex_toLex, OrderDual.ofDual_toDual]
      have : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
      omega
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with n | n
    · have hk : ¬ (0 ≤ -((OrderDual.ofDual n : ℕ) : ℤ) - 1) := by omega
      dsimp only [ofLex_toLex]; simp only [hk, ↓reduceIte]
      congr 2; apply OrderDual.ext; rw [OrderDual.ofDual_toDual]; omega
    · dsimp only [ofLex_toLex]; simp [Nat.cast_nonneg n]
  map_rel_iff' {z₁ z₂} := by
    change (if 0 ≤ z₁ then toLex (Sum.inr z₁.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₁ - 1).toNat))) ≤
      (if 0 ≤ z₂ then toLex (Sum.inr z₂.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₂ - 1).toNat))) ↔ z₁ ≤ z₂
    by_cases h₁ : 0 ≤ z₁ <;> by_cases h₂ : 0 ≤ z₂
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inr_le_inr_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.not_inr_le_inl, false_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inr, true_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual]; omega

private def splitLtGeOrderIso {L : Type u} [LinearOrder L] (x₀ : L) :
    L ≃o {y : L // y < x₀} ⊕ₗ {y : L // x₀ ≤ y} where
  toFun y := if hy : y < x₀ then toLex (Sum.inl ⟨y, hy⟩) else toLex (Sum.inr ⟨y, not_lt.mp hy⟩)
  invFun s := match ofLex s with | Sum.inl y => y.val | Sum.inr y => y.val
  left_inv y := by by_cases hy : y < x₀ <;> simp [hy]
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy, not_lt.mpr]
  map_rel_iff' {y₁ y₂} := by
    by_cases h₁ : y₁ < x₀ <;> by_cases h₂ : y₂ < x₀
    · simp [h₁, h₂, Subtype.mk_le_mk]
    · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, h₂, Sum.Lex.inl_le_inr, true_iff]
      exact (h₁.trans_le (not_lt.mp h₂)).le
    · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, h₂, Sum.Lex.not_inr_le_inl, false_iff]
      exact not_le_of_gt (h₂.trans_le (not_lt.mp h₁))
    · simp [h₁, h₂, Subtype.mk_le_mk]

private def sumElimToSum {α : Type v} {β : Type w}
    (g₁ : α → OrderType.{u}) (g₂ : β → OrderType.{u}) :
    (Σ s : α ⊕ β, (Sum.elim g₁ g₂ s).ToType) →
      (Σₗ a : α, (g₁ a).ToType) ⊕ₗ (Σₗ b : β, (g₂ b).ToType)
  | ⟨Sum.inl a, x⟩ => toLex (Sum.inl (toLex ⟨a, x⟩))
  | ⟨Sum.inr b, x⟩ => toLex (Sum.inr (toLex ⟨b, x⟩))

private def sumLexSigmaLexOrderIso {α : Type v} {β : Type w} [LinearOrder α] [LinearOrder β]
    (g₁ : α → OrderType.{u}) (g₂ : β → OrderType.{u}) :
    (Σₗ s : α ⊕ₗ β, (Sum.elim g₁ g₂ (ofLex s)).ToType) ≃o
      (Σₗ a : α, (g₁ a).ToType) ⊕ₗ (Σₗ b : β, (g₂ b).ToType) where
  toFun p := sumElimToSum g₁ g₂ ⟨ofLex (ofLex p).1, (ofLex p).2⟩
  invFun s := match ofLex s with
    | Sum.inl q => toLex ⟨toLex (Sum.inl (ofLex q).1), (ofLex q).2⟩
    | Sum.inr q => toLex ⟨toLex (Sum.inr (ofLex q).1), (ofLex q).2⟩
  left_inv p := by
    induction p using Lex.rec with | h p =>
    obtain ⟨s, _⟩ := p; induction s using Lex.rec with | h s => rcases s with a | b <;> rfl
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with q | q
    · induction q using Lex.rec with | h q => obtain ⟨_, _⟩ := q; rfl
    · induction q using Lex.rec with | h q => obtain ⟨_, _⟩ := q; rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, x₁⟩ := p₁; obtain ⟨s₂, x₂⟩ := p₂
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
    · by_cases h : a₁ = a₂
      · subst h
        exact Sum.Lex.inl_le_inl_iff.trans (sigmaLex_mk_le_mk_iff.trans
          (@sigmaLex_mk_le_mk_iff _ (fun s : α ⊕ₗ β ↦ (Sum.elim g₁ g₂ (ofLex s)).ToType)
            _ _ (toLex (Sum.inl a₁)) _ _).symm)
      · have hne : (toLex (Sum.inl a₁) : α ⊕ₗ β) ≠ toLex (Sum.inl a₂) :=
          fun he ↦ h (Sum.inl.inj (congrArg (ofLex : α ⊕ₗ β → α ⊕ β) he))
        exact Sum.Lex.inl_le_inl_iff.trans ((sigmaLex_mk_le_mk_iff_of_ne h).trans
          (Sum.Lex.inl_lt_inl_iff.symm.trans (sigmaLex_mk_le_mk_iff_of_ne hne).symm))
    · have hne : (toLex (Sum.inl a₁) : α ⊕ₗ β) ≠ toLex (Sum.inr b₂) :=
        fun he ↦ by cases congrArg (ofLex : α ⊕ₗ β → α ⊕ β) he
      exact (iff_true_intro (Sum.Lex.inl_le_inr _ _)).trans
        ((iff_true_intro (Sum.Lex.inl_lt_inr a₁ b₂)).symm.trans
          (sigmaLex_mk_le_mk_iff_of_ne hne).symm)
    · have hne : (toLex (Sum.inr b₁) : α ⊕ₗ β) ≠ toLex (Sum.inl a₂) :=
        fun he ↦ by cases congrArg (ofLex : α ⊕ₗ β → α ⊕ β) he
      have hfalse : False ↔ (toLex (Sum.inr b₁) : α ⊕ₗ β) < toLex (Sum.inl a₂) :=
        ⟨False.elim, fun hlt ↦ by cases hlt⟩
      exact (iff_false_intro Sum.Lex.not_inr_le_inl).trans
        (hfalse.trans (sigmaLex_mk_le_mk_iff_of_ne hne).symm)
    · by_cases h : b₁ = b₂
      · subst h
        exact Sum.Lex.inr_le_inr_iff.trans (sigmaLex_mk_le_mk_iff.trans
          (@sigmaLex_mk_le_mk_iff _ (fun s : α ⊕ₗ β ↦ (Sum.elim g₁ g₂ (ofLex s)).ToType)
            _ _ (toLex (Sum.inr b₁)) _ _).symm)
      · have hne : (toLex (Sum.inr b₁) : α ⊕ₗ β) ≠ toLex (Sum.inr b₂) :=
          fun he ↦ h (Sum.inr.inj (congrArg (ofLex : α ⊕ₗ β → α ⊕ β) he))
        exact Sum.Lex.inr_le_inr_iff.trans ((sigmaLex_mk_le_mk_iff_of_ne h).trans
          (Sum.Lex.inr_lt_inr_iff.symm.trans (sigmaLex_mk_le_mk_iff_of_ne hne).symm))

end PrivateHelpers

/-! ### 1. Scattered Linear Orders (Bridging to `PaperLib.Order.IsScattered`) -/

section ScatteredBridge

/-- A linear order `L` is scattered if and only if `ℚ` does not order-embed into `L`. -/
theorem isScatteredLinearOrder_iff_notEmbedsRat (L : Type*) [LinearOrder L] :
    Order.IsScattered L ↔ ¬ Nonempty (ℚ ↪o L) := by
  rw [Order.isScattered_iff, not_nonempty_iff]

/-- A linear order `L` is scattered if and only if `ℚ ↪o L` is empty. -/
theorem isScattered_iff_isEmpty_ratEmbedding (L : Type*) [LinearOrder L] :
    Order.IsScattered L ↔ IsEmpty (ℚ ↪o L) :=
  Order.isScattered_iff

/-- A linear order `L` is scattered if and only if no subset with at least two elements is
densely ordered. -/
theorem isScattered_iff_not_denseNontrivial_suborder (L : Type*) [LinearOrder L] :
    Order.IsScattered L ↔ ∀ s : Set L, s.Nontrivial → ¬ DenselyOrdered ↥s :=
  Order.isScattered_iff_forall_nontrivial_not_denselyOrdered

/-- A linear order `L` is scattered if and only if no subset is order-isomorphic to `ℚ`. -/
theorem isScattered_iff_forall_set_isEmpty_orderIso (L : Type*) [LinearOrder L] :
    Order.IsScattered L ↔ ∀ s : Set L, IsEmpty (↥s ≃o ℚ) :=
  Order.isScattered_iff_forall_set_isEmpty_orderIso

end ScatteredBridge

/-! ### 2. Hausdorff's Transfinite Hierarchy `HausdorffVDAt` (All Ordinals) -/

section HausdorffHierarchyDefs

private inductive HausdorffVDAtAux : Ordinal.{u} → OrderType.{u} → Prop where
  | zero : HausdorffVDAtAux 0 0
  | one : HausdorffVDAtAux 0 1
  | sum_ordinal {α γ : Ordinal.{u}} (hα : 0 < α) (f : γ.ToType → OrderType.{u})
      (β : γ.ToType → Ordinal.{u}) (hβ : ∀ i, β i < α)
      (hf : ∀ i, HausdorffVDAtAux (β i) (f i)) :
      HausdorffVDAtAux α (OrderType.sum f)
  | sum_ordinal_dual {α γ : Ordinal.{u}} (hα : 0 < α) (f : (γ.ToType)ᵒᵈ → OrderType.{u})
      (β : (γ.ToType)ᵒᵈ → Ordinal.{u}) (hβ : ∀ i, β i < α)
      (hf : ∀ i, HausdorffVDAtAux (β i) (f i)) :
      HausdorffVDAtAux α (OrderType.sum f)

/-- Stage `α` of Hausdorff's transfinite hierarchy `VD_α` for linear order types in `Type u`,
closing `{0, 1}` under ordinal-indexed (`γ.ToType`) and co-ordinal-indexed (`(γ.ToType)ᵒᵈ`)
lexicographic sums for all ordinals `γ : Ordinal.{u}`. -/
def HausdorffVDAt (α : Ordinal.{u}) (o : OrderType.{u}) : Prop :=
  HausdorffVDAtAux α o

/-- `0` lies in `HausdorffVDAt 0`. -/
theorem hausdorffVDAt_zero : HausdorffVDAt (0 : Ordinal.{u}) 0 :=
  HausdorffVDAtAux.zero

/-- `1` lies in `HausdorffVDAt 0`. -/
theorem hausdorffVDAt_one : HausdorffVDAt (0 : Ordinal.{u}) 1 :=
  HausdorffVDAtAux.one

/-- Base-stage characterization: `HausdorffVDAt 0 o` holds if and only if `o = 0` or `o = 1`. -/
@[simp, grind =]
theorem hausdorffVDAt_zero_iff {o : OrderType.{u}} :
    HausdorffVDAt (0 : Ordinal.{u}) o ↔ o = 0 ∨ o = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | zero => exact Or.inl rfl
    | one => exact Or.inr rfl
    | sum_ordinal hα => exact (not_lt_zero hα).elim
    | sum_ordinal_dual hα => exact (not_lt_zero hα).elim
  · rcases h with rfl | rfl
    · exact hausdorffVDAt_zero
    · exact hausdorffVDAt_one

/-- Positive-stage characterization: for `0 < α`, `HausdorffVDAt α o` holds if and only if `o` is
an ordinal-indexed or co-ordinal-indexed lexicographic sum of order types from stages `β < α`. -/
theorem hausdorffVDAt_pos_iff {α : Ordinal.{u}} (hα : 0 < α) {o : OrderType.{u}} :
    HausdorffVDAt α o ↔
      (∃ (γ : Ordinal.{u}) (f : γ.ToType → OrderType.{u}),
        (∀ i, ∃ β < α, HausdorffVDAt β (f i)) ∧ o = OrderType.sum f) ∨
      (∃ (γ : Ordinal.{u}) (f : (γ.ToType)ᵒᵈ → OrderType.{u}),
        (∀ i, ∃ β < α, HausdorffVDAt β (f i)) ∧ o = OrderType.sum f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | zero => exact (not_lt_zero hα).elim
    | one => exact (not_lt_zero hα).elim
    | @sum_ordinal _ γ _ f β hβ hf =>
      exact Or.inl ⟨γ, f, fun i ↦ ⟨β i, hβ i, hf i⟩, rfl⟩
    | @sum_ordinal_dual _ γ _ f β hβ hf =>
      exact Or.inr ⟨γ, f, fun i ↦ ⟨β i, hβ i, hf i⟩, rfl⟩
  · rcases h with ⟨γ, f, hf, rfl⟩ | ⟨γ, f, hf, rfl⟩
    · choose β hβ hfa using hf
      exact HausdorffVDAtAux.sum_ordinal hα f β hβ hfa
    · choose β hβ hfa using hf
      exact HausdorffVDAtAux.sum_ordinal_dual hα f β hβ hfa

/-- Closure of `HausdorffVDAt α` under `γ`-indexed lexicographic sums from strictly smaller stages
`β < α`. -/
theorem HausdorffVDAt.sum_ordinal {α γ : Ordinal.{u}} {f : γ.ToType → OrderType.{u}}
    (hf : ∀ i, ∃ β < α, HausdorffVDAt β (f i)) :
    HausdorffVDAt α (OrderType.sum f) := by
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · have : IsEmpty γ.ToType := ⟨fun i ↦ let ⟨β, hβ, _⟩ := hf i; not_lt_zero hβ⟩
    rw [OrderType.sum_of_isEmpty]
    exact hausdorffVDAt_zero
  · exact (hausdorffVDAt_pos_iff hα).mpr (Or.inl ⟨γ, f, hf, rfl⟩)

/-- Closure of `HausdorffVDAt α` under `γ*`-indexed lexicographic sums from strictly smaller stages
`β < α`. -/
theorem HausdorffVDAt.sum_ordinal_dual {α γ : Ordinal.{u}} {f : (γ.ToType)ᵒᵈ → OrderType.{u}}
    (hf : ∀ i, ∃ β < α, HausdorffVDAt β (f i)) :
    HausdorffVDAt α (OrderType.sum f) := by
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · have : IsEmpty (γ.ToType)ᵒᵈ := ⟨fun i ↦ let ⟨β, hβ, _⟩ := hf i; not_lt_zero hβ⟩
    rw [OrderType.sum_of_isEmpty]
    exact hausdorffVDAt_zero
  · exact (hausdorffVDAt_pos_iff hα).mpr (Or.inr ⟨γ, f, hf, rfl⟩)

/-- Cumulativity of Hausdorff's hierarchy: `VD_β ⊆ VD_α` whenever `β ≤ α`. -/
theorem HausdorffVDAt.mono {β α : Ordinal.{u}} (hβα : β ≤ α) {o : OrderType.{u}}
    (ho : HausdorffVDAt β o) : HausdorffVDAt α o := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact ho
  · obtain ⟨e⟩ := one_toType_unique.{u}
    have : Unique (1 : Ordinal.{u}).ToType := e.toEquiv.unique
    have hsum : o = OrderType.sum (fun _ : (1 : Ordinal.{u}).ToType ↦ o) := by
      rw [OrderType.sum_unique, OrderType.lift_id]
    rw [hsum]
    exact HausdorffVDAt.sum_ordinal fun _ ↦ ⟨β, hlt, ho⟩

/-- `0` lies in `HausdorffVDAt α` for every ordinal `α`. -/
theorem hausdorffVDAt_zero_stage (α : Ordinal.{u}) : HausdorffVDAt α 0 :=
  hausdorffVDAt_zero.mono zero_le

/-- `1` lies in `HausdorffVDAt α` for every ordinal `α`. -/
theorem hausdorffVDAt_one_stage (α : Ordinal.{u}) : HausdorffVDAt α 1 :=
  hausdorffVDAt_one.mono zero_le

/-- Order-type reversal preserves every stage `HausdorffVDAt α`. -/
theorem HausdorffVDAt.dual {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : HausdorffVDAt α o) : HausdorffVDAt α (PaperLib.OrderType.dual o) := by
  change HausdorffVDAtAux α o at ho
  change HausdorffVDAtAux α (PaperLib.OrderType.dual o)
  induction ho with
  | zero => rw [OrderType.dual_zero]; exact HausdorffVDAtAux.zero
  | one => rw [OrderType.dual_one]; exact HausdorffVDAtAux.one
  | @sum_ordinal α γ hα f β hβ _ ih =>
    rw [OrderType.dual_sum]
    exact HausdorffVDAtAux.sum_ordinal_dual hα
      (fun i : (γ.ToType)ᵒᵈ ↦ PaperLib.OrderType.dual (f (OrderDual.ofDual i)))
      (fun i ↦ β (OrderDual.ofDual i)) (fun i ↦ hβ (OrderDual.ofDual i))
      (fun i ↦ ih (OrderDual.ofDual i))
  | @sum_ordinal_dual α γ hα f β hβ _ ih =>
    rw [OrderType.dual_sum]
    have hcongr :
        OrderType.sum (fun i : ((γ.ToType)ᵒᵈ)ᵒᵈ ↦
          PaperLib.OrderType.dual (f (OrderDual.ofDual i))) =
        OrderType.sum (fun i : γ.ToType ↦ PaperLib.OrderType.dual (f (OrderDual.toDual i))) :=
      OrderType.sum_congr (dualDualOrderIso γ.ToType) fun _ ↦ rfl
    rw [hcongr]
    exact HausdorffVDAtAux.sum_ordinal hα
      (fun i : γ.ToType ↦ PaperLib.OrderType.dual (f (OrderDual.toDual i)))
      (fun i ↦ β (OrderDual.toDual i)) (fun i ↦ hβ (OrderDual.toDual i))
      (fun i ↦ ih (OrderDual.toDual i))

/-- `HausdorffVDAt α (PaperLib.OrderType.dual o)` holds if and only if `HausdorffVDAt α o`. -/
@[simp, grind =]
theorem hausdorffVDAt_dual_iff {α : Ordinal.{u}} {o : OrderType.{u}} :
    HausdorffVDAt α (PaperLib.OrderType.dual o) ↔ HausdorffVDAt α o :=
  ⟨fun h ↦ OrderType.dual_dual o ▸ h.dual, HausdorffVDAt.dual⟩

private lemma hausdorffVDAt_of_le_sum {α : Ordinal.{u}} {o₁ : OrderType.{u}}
    {ι : Type u} [LinearOrder ι] {f : ι → OrderType.{u}}
    (hle : o₁ ≤ OrderType.sum f) (hf : ∀ i, ∃ β < α, HausdorffVDAt β (f i))
    (ih : ∀ β < α, ∀ {a b : OrderType.{u}}, HausdorffVDAt β b → a ≤ b → HausdorffVDAt β a)
    (hsum_ctor : ∀ g : ι → OrderType.{u},
      (∀ i, ∃ β < α, HausdorffVDAt β (g i)) → HausdorffVDAt α (OrderType.sum g)) :
    HausdorffVDAt α o₁ := by
  induction o₁ using OrderType.inductionOn with | H M =>
  rw [OrderType.sum_def, OrderType.type_le_type_iff] at hle
  obtain ⟨φ⟩ := hle
  let e := fiberSigmaOrderIsoOfEmb φ
  let g : ι → OrderType.{u} := fun i ↦ OrderType.type {m : M // (ofLex (φ m)).1 = i}
  rw [show OrderType.type M = OrderType.sum g from by rw [e.type_congr, OrderType.sum_type]]
  refine hsum_ctor g fun i ↦ ?_
  obtain ⟨β, hβα, hβ⟩ := hf i
  refine ⟨β, hβα, ih β hβα hβ ?_⟩
  rw [← OrderType.type_toType (f i)]
  exact (fiberEmbOfEmb φ i).type_le_type

/-- Every stage `HausdorffVDAt α` is downward closed under order-type embeddability `≤`. -/
theorem HausdorffVDAt.of_le {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₂ : HausdorffVDAt α o₂) (hle : o₁ ≤ o₂) : HausdorffVDAt α o₁ := by
  induction α using WellFoundedLT.induction generalizing o₁ o₂ with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rw [hausdorffVDAt_zero_iff] at ho₂ ⊢
    induction o₁ using OrderType.inductionOn with | H M =>
    rcases ho₂ with rfl | rfl
    · rw [← OrderType.type_of_isEmpty (α := PEmpty.{u + 1}), OrderType.type_le_type_iff] at hle
      obtain ⟨f⟩ := hle
      have : IsEmpty M := ⟨fun m ↦ isEmptyElim (f m)⟩
      exact Or.inl OrderType.type_of_isEmpty
    · rw [← OrderType.type_of_unique (α := PUnit.{u + 1}), OrderType.type_le_type_iff] at hle
      obtain ⟨f⟩ := hle
      have : Subsingleton M := f.injective.subsingleton
      by_cases hne : Nonempty M
      · exact Or.inr OrderType.type_of_unique
      · have : IsEmpty M := not_nonempty_iff.mp hne
        exact Or.inl OrderType.type_of_isEmpty
  · rcases (hausdorffVDAt_pos_iff hα).mp ho₂ with ⟨γ, f, hf, rfl⟩ | ⟨γ, f, hf, rfl⟩
    · exact hausdorffVDAt_of_le_sum hle hf ih fun _ ↦ HausdorffVDAt.sum_ordinal
    · exact hausdorffVDAt_of_le_sum hle hf ih fun _ ↦ HausdorffVDAt.sum_ordinal_dual

/-- Downward closure of `HausdorffVDAt α` under `≤` with the inequality argument first. -/
theorem hausdorffVDAt_of_le {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (hle : o₁ ≤ o₂) (ho₂ : HausdorffVDAt α o₂) : HausdorffVDAt α o₁ :=
  ho₂.of_le hle

/-- Binary addition at a positive stage `α` from strictly smaller stages `β₁, β₂ < α`. -/
theorem HausdorffVDAt.add_of_lt {α : Ordinal.{u}} (hα : 0 < α) {o₁ o₂ : OrderType.{u}}
    {β₁ β₂ : Ordinal.{u}} (hβ₁ : β₁ < α) (ho₁ : HausdorffVDAt β₁ o₁)
    (hβ₂ : β₂ < α) (ho₂ : HausdorffVDAt β₂ o₂) :
    HausdorffVDAt α (o₁ + o₂) := by
  let f₂ : Fin 2 → OrderType.{u} := fun i ↦ if i = 0 then o₁ else o₂
  have hsum₂ : o₁ + o₂ = OrderType.sum f₂ := by
    rw [OrderType.sum_fin_two f₂]
    simp [f₂]
  obtain ⟨e⟩ := two_toType_orderIso_fin_two.{u}
  let g : (2 : Ordinal.{u}).ToType → OrderType.{u} := fun i ↦ f₂ (e i).down
  have hsum_ord : OrderType.sum f₂ = OrderType.sum g := by
    rw [← OrderType.lift_id (OrderType.sum f₂), ← sum_ulift.{u}]
    exact OrderType.sum_congr e.symm fun x ↦ by simp [g]
  rw [hsum₂, hsum_ord]
  refine (hausdorffVDAt_pos_iff hα).mpr (Or.inl ⟨2, g, fun i ↦ ?_, rfl⟩)
  have hzero : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun ⟨v, hv⟩ ↦ by
    rcases v with _ | _ | v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  rcases hzero (e i).down with h0 | h1
  · exact ⟨β₁, hβ₁, by simpa [g, f₂, h0] using ho₁⟩
  · exact ⟨β₂, hβ₂, by simpa [g, f₂, h1] using ho₂⟩

/-- Binary addition maps `HausdorffVDAt α × HausdorffVDAt α` into `HausdorffVDAt (α + 1)`. -/
theorem HausdorffVDAt.add {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₁ : HausdorffVDAt α o₁) (ho₂ : HausdorffVDAt α o₂) :
    HausdorffVDAt (α + 1) (o₁ + o₂) :=
  HausdorffVDAt.add_of_lt (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
    (Order.lt_succ α) ho₁ (Order.lt_succ α) ho₂

/-- Hausdorff's transfinite hierarchy `VD = ⋃_{α} VD_α` over all ordinals `α : Ordinal.{u}`. -/
@[expose] def HausdorffVD (o : OrderType.{u}) : Prop := ∃ α : Ordinal.{u}, HausdorffVDAt α o

/-- Definitional expansion of `HausdorffVD`. -/
theorem hausdorffVD_def (o : OrderType.{u}) :
    HausdorffVD o ↔ ∃ α : Ordinal.{u}, HausdorffVDAt α o := Iff.rfl

/-- Characterization of `HausdorffVD`. -/
theorem hausdorffVD_iff {o : OrderType.{u}} :
    HausdorffVD o ↔ ∃ α : Ordinal.{u}, HausdorffVDAt α o := Iff.rfl

/-- `0` belongs to `HausdorffVD`. -/
theorem hausdorffVD_zero : HausdorffVD (0 : OrderType.{u}) := ⟨0, hausdorffVDAt_zero⟩

/-- `1` belongs to `HausdorffVD`. -/
theorem hausdorffVD_one : HausdorffVD (1 : OrderType.{u}) := ⟨0, hausdorffVDAt_one⟩

/-- Order-type reversal preserves `HausdorffVD`. -/
@[simp, grind =]
theorem hausdorffVD_dual_iff {o : OrderType.{u}} :
    HausdorffVD (PaperLib.OrderType.dual o) ↔ HausdorffVD o := by
  simp only [hausdorffVD_iff, hausdorffVDAt_dual_iff]

/-- `HausdorffVD` is downward closed under order-type embeddability `≤`. -/
theorem HausdorffVD.of_le {o₁ o₂ : OrderType.{u}} (ho₂ : HausdorffVD o₂) (hle : o₁ ≤ o₂) :
    HausdorffVD o₁ := let ⟨α, hα⟩ := ho₂; ⟨α, hα.of_le hle⟩

/-- Binary addition preserves `HausdorffVD`. -/
theorem hausdorffVD_add {o₁ o₂ : OrderType.{u}}
    (h₁ : HausdorffVD o₁) (h₂ : HausdorffVD o₂) : HausdorffVD (o₁ + o₂) := by
  obtain ⟨α₁, hα₁⟩ := h₁; obtain ⟨α₂, hα₂⟩ := h₂
  exact ⟨max α₁ α₂ + 1,
    (hα₁.mono (le_max_left α₁ α₂)).add (hα₂.mono (le_max_right α₁ α₂))⟩

/-- `HausdorffVD` is closed under arbitrary `γ`-indexed lexicographic sums using `Ordinal.iSup`. -/
theorem hausdorffVD_sum_ordinal {γ : Ordinal.{u}} {f : γ.ToType → OrderType.{u}}
    (hf : ∀ i, HausdorffVD (f i)) : HausdorffVD (OrderType.sum f) := by
  choose β hβ using hf
  exact ⟨⨆ i : γ.ToType, β i + 1, HausdorffVDAt.sum_ordinal fun i ↦
    ⟨β i, Ordinal.lt_iSup_add_one β i, hβ i⟩⟩

/-- `HausdorffVD` is closed under arbitrary `γ*`-indexed lexicographic sums using `Ordinal.iSup`. -/
theorem hausdorffVD_sum_ordinal_dual {γ : Ordinal.{u}} {f : (γ.ToType)ᵒᵈ → OrderType.{u}}
    (hf : ∀ i, HausdorffVD (f i)) : HausdorffVD (OrderType.sum f) := by
  choose β hβ using hf
  exact ⟨⨆ i : (γ.ToType)ᵒᵈ, β i + 1, HausdorffVDAt.sum_ordinal_dual fun i ↦
    ⟨β i, Ordinal.lt_iSup_add_one β i, hβ i⟩⟩

/-- `HausdorffVD` is closed under arbitrary well-ordered lexicographic sums. -/
theorem hausdorffVD_sum_wellOrder {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {f : ι → OrderType.{u}} (hf : ∀ i, HausdorffVD (f i)) :
    HausdorffVD (OrderType.sum f) := by
  obtain ⟨e⟩ := wellOrder_orderIso_toType ι
  rw [OrderType.sum_congr e.symm (f₂ := fun j ↦ f (e j)) fun i ↦ by rw [e.apply_symm_apply]]
  exact hausdorffVD_sum_ordinal fun i ↦ hf (e i)

/-- `HausdorffVD` is closed under arbitrary conversely well-ordered lexicographic sums. -/
theorem hausdorffVD_sum_wellOrder_dual {ι : Type u} [LinearOrder ι] [WellFoundedGT ι]
    {f : ι → OrderType.{u}} (hf : ∀ i, HausdorffVD (f i)) :
    HausdorffVD (OrderType.sum f) := by
  have : WellFoundedLT ιᵒᵈ := inferInstance
  obtain ⟨e⟩ := wellOrder_orderIso_toType ιᵒᵈ
  let e' : (typeLT ιᵒᵈ).ToTypeᵒᵈ ≃o ι :=
    { toFun := fun i ↦ OrderDual.ofDual (e (OrderDual.ofDual i))
      invFun := fun i ↦ OrderDual.toDual (e.symm (OrderDual.toDual i))
      left_inv := fun i ↦ by simp
      right_inv := fun i ↦ by simp
      map_rel_iff' := fun {a b} ↦ by
        change OrderDual.ofDual (e (OrderDual.ofDual a)) ≤
          OrderDual.ofDual (e (OrderDual.ofDual b)) ↔ a ≤ b
        simp }
  rw [OrderType.sum_congr e'.symm (f₂ := fun j ↦ f (e' j)) fun i ↦ by rw [e'.apply_symm_apply]]
  exact hausdorffVD_sum_ordinal_dual fun i ↦ hf (e' i)

/-- `HausdorffVD` is closed under finite lexicographic sums. -/
theorem hausdorffVD_sum_fin {k : ℕ} {f : Fin k → OrderType.{u}}
    (hf : ∀ i, HausdorffVD (f i)) :
    HausdorffVD (OrderType.sum f) := by
  rw [← OrderType.lift_id (OrderType.sum f), ← sum_ulift.{u}]
  exact hausdorffVD_sum_wellOrder fun i ↦ hf i.down

/-- `HausdorffVD` is closed under `ℕ`-indexed lexicographic sums. -/
theorem hausdorffVD_sum_nat {f : ℕ → OrderType.{u}}
    (hf : ∀ n, HausdorffVD (f n)) :
    HausdorffVD (OrderType.sum f) := by
  rw [← OrderType.lift_id (OrderType.sum f), ← sum_ulift.{u}]
  exact hausdorffVD_sum_wellOrder fun i ↦ hf i.down

/-- `HausdorffVD` is closed under `ℤ`-indexed lexicographic sums. -/
theorem hausdorffVD_sum_int {f : ℤ → OrderType.{u}}
    (hf : ∀ z, HausdorffVD (f z)) :
    HausdorffVD (OrderType.sum f) := by
  let g₁ : ℕᵒᵈ → OrderType.{u} := fun n ↦ f (-((OrderDual.ofDual n : ℕ) : ℤ) - 1)
  let g₂ : ℕ → OrderType.{u} := fun n ↦ f (n : ℤ)
  have hg₁ : HausdorffVD (OrderType.sum g₁) := by
    rw [← OrderType.lift_id (OrderType.sum g₁), ← sum_ulift.{u}]
    exact hausdorffVD_sum_wellOrder_dual fun i ↦ hf _
  have hg₂ : HausdorffVD (OrderType.sum g₂) := hausdorffVD_sum_nat fun n ↦ hf _
  have hsum : OrderType.sum f = OrderType.sum g₁ + OrderType.sum g₂ := by
    let h : ℕᵒᵈ ⊕ₗ ℕ → OrderType.{u} := fun s ↦ Sum.elim g₁ g₂ (ofLex s)
    have h1 : OrderType.sum f = OrderType.sum h := by
      refine OrderType.sum_congr intOrderIsoNatDualSumLexNat fun z ↦ ?_
      change f z = Sum.elim g₁ g₂ (ofLex (if 0 ≤ z then toLex (Sum.inr z.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z - 1).toNat))))
      by_cases hz : 0 ≤ z
      · simp [hz, g₂, Int.toNat_of_nonneg hz]
      · simp only [hz, ↓reduceIte, ofLex_toLex, Sum.elim_inl, OrderDual.ofDual_toDual, g₁]
        have hcast : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg (by omega)
        rw [hcast]
        exact congrArg f (by omega)
    have h2 : OrderType.sum h = OrderType.sum g₁ + OrderType.sum g₂ := by
      rw [OrderType.sum_def, OrderType.sum_def, OrderType.sum_def, ← OrderType.type_lex_sum]
      exact (sumLexSigmaLexOrderIso g₁ g₂).type_congr
    exact h1.trans h2
  rw [hsum]
  exact hausdorffVD_add hg₁ hg₂

/-- Every stage `HausdorffVDAt α` consists solely of scattered order types. -/
theorem hausdorffVDAt_isScattered {α : Ordinal.{u}} {o : OrderType.{u}}
    (h : HausdorffVDAt α o) : PaperLib.OrderType.IsScattered o := by
  change HausdorffVDAtAux α o at h
  induction h with
  | zero => exact OrderType.isScattered_zero
  | one => exact OrderType.isScattered_one
  | @sum_ordinal _ γ _ f _ _ _ ih =>
    have : Order.IsScattered γ.ToType := inferInstance
    exact OrderType.IsScattered.sum ih
  | @sum_ordinal_dual _ γ _ f _ _ _ ih =>
    have : Order.IsScattered (γ.ToType)ᵒᵈ := inferInstance
    exact OrderType.IsScattered.sum ih

/-- Every order type in `HausdorffVD` is scattered. -/
theorem hausdorffVD_isScattered {o : OrderType.{u}} (h : HausdorffVD o) :
    PaperLib.OrderType.IsScattered o :=
  let ⟨_, hα⟩ := h
  hausdorffVDAt_isScattered hα

end HausdorffHierarchyDefs

/-! ### 3. Linear-Order `IsHausdorffVDAt`, `IsHausdorffVD`, `hausdorffRank`,
  and Very Discreteness -/

section LinearOrderVD

/-- A linear order `L : Type u` lies at stage `α` of Hausdorff's hierarchy when `OrderType.type L`
lies in `HausdorffVDAt α`. -/
@[expose] def IsHausdorffVDAt (α : Ordinal.{u}) (L : Type u) [LinearOrder L] : Prop :=
  HausdorffVDAt α (OrderType.type L)

/-- Definitional expansion of `IsHausdorffVDAt`. -/
theorem isHausdorffVDAt_def (α : Ordinal.{u}) (L : Type u) [LinearOrder L] :
    IsHausdorffVDAt α L ↔ HausdorffVDAt α (OrderType.type L) := Iff.rfl

/-- Characterization of `IsHausdorffVDAt` via `OrderType.type`. -/
theorem isHausdorffVDAt_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L] :
    IsHausdorffVDAt α L ↔ HausdorffVDAt α (OrderType.type L) := Iff.rfl

/-- A linear order `L : Type u` lies in Hausdorff's hierarchy `VD` when `OrderType.type L`
satisfies `HausdorffVD`. -/
@[expose] def IsHausdorffVD (L : Type u) [LinearOrder L] : Prop :=
  HausdorffVD (OrderType.type L)

/-- Definitional expansion of `IsHausdorffVD`. -/
theorem isHausdorffVD_def (L : Type u) [LinearOrder L] :
    IsHausdorffVD L ↔ HausdorffVD (OrderType.type L) := Iff.rfl

/-- Characterization of `IsHausdorffVD` via `OrderType.type`. -/
theorem isHausdorffVD_iff {L : Type u} [LinearOrder L] :
    IsHausdorffVD L ↔ HausdorffVD (OrderType.type L) := Iff.rfl

/-- The Hausdorff rank of a linear order `L : Type u`, defined as
`sInf {α | IsHausdorffVDAt α L}`. -/
@[expose] noncomputable def hausdorffRank (L : Type u) [LinearOrder L] : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | IsHausdorffVDAt α L}

/-- Definitional expansion of `hausdorffRank`. -/
theorem hausdorffRank_def (L : Type u) [LinearOrder L] :
    hausdorffRank L = sInf {α : Ordinal.{u} | IsHausdorffVDAt α L} := rfl

/-- Characterization of `hausdorffRank` via `sInf`. -/
theorem hausdorffRank_eq (L : Type u) [LinearOrder L] :
    hausdorffRank L = sInf {α : Ordinal.{u} | IsHausdorffVDAt α L} := rfl

/-- Any witness `IsHausdorffVDAt α L` bounds `hausdorffRank L` above by `α`. -/
theorem hausdorffRank_le_of_isHausdorffVDAt {α : Ordinal.{u}} {L : Type u} [LinearOrder L]
    (h : IsHausdorffVDAt α L) : hausdorffRank L ≤ α :=
  csInf_le' h

/-- Any `IsHausdorffVD` linear order belongs to the stage given by its `hausdorffRank`. -/
theorem isHausdorffVDAt_hausdorffRank {L : Type u} [LinearOrder L] (h : IsHausdorffVD L) :
    IsHausdorffVDAt (hausdorffRank L) L :=
  let ⟨α, hα⟩ := h
  csInf_mem (⟨α, hα⟩ : {γ : Ordinal.{u} | IsHausdorffVDAt γ L}.Nonempty)

/-- Minimality characterization of `hausdorffRank L` when `IsHausdorffVD L`. -/
theorem hausdorffRank_eq_iff_of_isHausdorffVD {L : Type u} [LinearOrder L] (h : IsHausdorffVD L)
    {α : Ordinal.{u}} :
    hausdorffRank L = α ↔ IsHausdorffVDAt α L ∧ ∀ β < α, ¬ IsHausdorffVDAt β L := by
  rw [le_antisymm_iff]
  refine ⟨fun ⟨hle, hge⟩ ↦ ?_, fun ⟨hα, hmin⟩ ↦ ?_⟩
  · refine ⟨(isHausdorffVDAt_hausdorffRank h).mono hle, fun β hβ hcontra ↦ ?_⟩
    exact not_lt_of_ge (hausdorffRank_le_of_isHausdorffVDAt hcontra) (hβ.trans_le hge)
  · refine ⟨hausdorffRank_le_of_isHausdorffVDAt hα, ?_⟩
    by_contra! hlt
    exact hmin (hausdorffRank L) hlt (isHausdorffVDAt_hausdorffRank h)

/-- Order isomorphisms preserve `IsHausdorffVDAt`. -/
theorem isHausdorffVDAt_of_orderIso {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsHausdorffVDAt α L₁ ↔ IsHausdorffVDAt α L₂ := by
  rw [isHausdorffVDAt_def, isHausdorffVDAt_def, e.type_congr]

/-- Order isomorphisms preserve `IsHausdorffVD`. -/
theorem isHausdorffVD_of_orderIso {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) : IsHausdorffVD L₁ ↔ IsHausdorffVD L₂ := by
  rw [isHausdorffVD_def, isHausdorffVD_def, e.type_congr]

/-- Order isomorphisms preserve `hausdorffRank`. -/
theorem hausdorffRank_eq_of_orderIso {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) : hausdorffRank L₁ = hausdorffRank L₂ := by
  simp only [hausdorffRank_def, isHausdorffVDAt_def, e.type_congr]

/-- `IsHausdorffVDAt` pulls back along order embeddings within `Type u`. -/
theorem isHausdorffVDAt_of_orderEmbedding {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (hL₂ : IsHausdorffVDAt α L₂) (f : L₁ ↪o L₂) :
    IsHausdorffVDAt α L₁ :=
  (isHausdorffVDAt_iff.mp hL₂).of_le f.type_le_type

/-- `IsHausdorffVD` pulls back along order embeddings within `Type u`. -/
theorem isHausdorffVD_of_orderEmbedding {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (hL₂ : IsHausdorffVD L₂) (f : L₁ ↪o L₂) : IsHausdorffVD L₁ :=
  (isHausdorffVD_iff.mp hL₂).of_le f.type_le_type

/-- `IsHausdorffVD` holds on empty linear orders. -/
theorem isHausdorffVD_of_isEmpty (L : Type u) [LinearOrder L] [IsEmpty L] :
    IsHausdorffVD L := by
  rw [isHausdorffVD_def, OrderType.type_of_isEmpty]; exact hausdorffVD_zero

/-- `IsHausdorffVD` holds on subsingleton linear orders. -/
theorem isHausdorffVD_of_subsingleton (L : Type u) [LinearOrder L] [Subsingleton L] :
    IsHausdorffVD L := by
  by_cases hne : Nonempty L
  · have : Unique L := ⟨⟨Classical.arbitrary L⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [isHausdorffVD_def, OrderType.type_of_unique]; exact hausdorffVD_one
  · have : IsEmpty L := not_nonempty_iff.mp hne; exact isHausdorffVD_of_isEmpty L

/-- `IsHausdorffVD` holds on well-ordered linear orders (`WellFoundedLT`). -/
theorem isHausdorffVD_of_wellFoundedLT (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    IsHausdorffVD L := by
  rw [isHausdorffVD_def, ← sum_const_one]; exact hausdorffVD_sum_wellOrder fun _ ↦ hausdorffVD_one

/-- `IsHausdorffVD` holds on conversely well-ordered linear orders (`WellFoundedGT`). -/
theorem isHausdorffVD_of_wellFoundedGT (L : Type u) [LinearOrder L] [WellFoundedGT L] :
    IsHausdorffVD L := by
  rw [isHausdorffVD_def, ← sum_const_one]
  exact hausdorffVD_sum_wellOrder_dual fun _ ↦ hausdorffVD_one

/-- `IsHausdorffVD` holds on finite linear orders. -/
theorem isHausdorffVD_of_finite (L : Type u) [LinearOrder L] [Finite L] :
    IsHausdorffVD L :=
  isHausdorffVD_of_wellFoundedLT L

/-- Order reversal preserves `IsHausdorffVD`. -/
@[simp]
theorem isHausdorffVD_dual_iff (L : Type u) [LinearOrder L] :
    IsHausdorffVD Lᵒᵈ ↔ IsHausdorffVD L := by
  rw [isHausdorffVD_def, isHausdorffVD_def, ← OrderType.dual_type, hausdorffVD_dual_iff]

/-- Order reversal preserves `hausdorffRank`. -/
@[simp]
theorem hausdorffRank_dual (L : Type u) [LinearOrder L] :
    hausdorffRank Lᵒᵈ = hausdorffRank L := by
  simp only [hausdorffRank_def, isHausdorffVDAt_def, ← OrderType.dual_type, hausdorffVDAt_dual_iff]

/-- Binary lexicographic sums preserve `IsHausdorffVD`. -/
theorem isHausdorffVD_sumLex {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (h₁ : IsHausdorffVD L₁) (h₂ : IsHausdorffVD L₂) :
    IsHausdorffVD (L₁ ⊕ₗ L₂) := by
  rw [isHausdorffVD_def, OrderType.type_lex_sum]; exact hausdorffVD_add h₁ h₂

/-- Binary lexicographic sum characterization for `IsHausdorffVD`. -/
theorem isHausdorffVD_sumLex_iff (L₁ L₂ : Type u) [LinearOrder L₁] [LinearOrder L₂] :
    IsHausdorffVD (L₁ ⊕ₗ L₂) ↔ IsHausdorffVD L₁ ∧ IsHausdorffVD L₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ isHausdorffVD_sumLex h₁ h₂⟩
  · exact isHausdorffVD_of_orderEmbedding h
      (OrderEmbedding.ofStrictMono (fun x ↦ toLex (Sum.inl x))
        fun _ _ hlt ↦ Sum.Lex.inl_lt_inl_iff.mpr hlt)
  · exact isHausdorffVD_of_orderEmbedding h
      (OrderEmbedding.ofStrictMono (fun y ↦ toLex (Sum.inr y))
        fun _ _ hlt ↦ Sum.Lex.inr_lt_inr_iff.mpr hlt)

/-- Every stage of the countable very discrete hierarchy `PaperLib.OrderType.IsVeryDiscreteAt`
embeds into `HausdorffVD`. -/
theorem isVeryDiscreteAt_implies_hausdorffVD {α : Ordinal.{u}} {o : OrderType.{u}}
    (h : PaperLib.OrderType.IsVeryDiscreteAt α o) : HausdorffVD o := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rw [OrderType.isVeryDiscreteAt_zero_iff] at h
    rcases h with rfl | rfl
    · exact hausdorffVD_zero
    · exact hausdorffVD_one
  · obtain ⟨ι, inst, hι, f, hf, rfl⟩ := (OrderType.isVeryDiscreteAt_pos_iff hα).mp h
    let _inst := inst
    have hfib : ∀ i : ι, HausdorffVD (f i) := fun i ↦ by
      obtain ⟨β, hβα, hβ⟩ := hf i
      exact ih β hβα hβ
    have hwf_of : ∀ {β : Type 0} [LinearOrder β] [WellFoundedLT β],
        OrderType.type ι = OrderType.lift.{u} (OrderType.type β) →
          HausdorffVD (OrderType.sum f) := by
      intro β _ _ hty
      rw [← OrderType.type_ulift] at hty
      obtain ⟨e⟩ := OrderType.type_eq_type.mp hty
      let φ : ((· < ·) : ι → ι → Prop) ↪r ((· < ·) : β → β → Prop) :=
        ⟨⟨fun x ↦ (e x).down, fun _ _ h ↦ e.injective (ULift.ext h)⟩, fun {_ _} ↦ e.lt_iff_lt⟩
      let wf : WellFoundedLT ι := φ.wellFounded wellFounded_lt
      exact @hausdorffVD_sum_wellOrder ι inst wf f hfib
    rcases OrderType.isBasicIndex_iff.mp hι with ⟨k, hk⟩ | hω | hωs | hζ
    · have hcard_nat : ∀ n : ℕ, (n : OrderType.{u}).card = n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ]
          have hadd : ∀ a b : OrderType.{u}, (a + b).card = a.card + b.card := fun a b ↦ by
            induction a, b using OrderType.inductionOn₂ with | H A B =>
            rw [← OrderType.type_lex_sum, OrderType.card_type, OrderType.card_type,
              OrderType.card_type, Cardinal.mk_congr ofLex, Cardinal.mk_sum,
              Cardinal.lift_id, Cardinal.lift_id]
          rw [hadd, ih, OrderType.card_one, Nat.cast_add, Nat.cast_one]
      have hfin : Finite ι := by
        rw [← mk_lt_aleph0_iff, ← OrderType.card_type, hk, hcard_nat]
        exact Cardinal.natCast_lt_aleph0
      exact @hausdorffVD_sum_wellOrder ι inst inferInstance f hfib
    · exact hwf_of (β := ℕ) (by rw [hω, OrderType.type_nat, OrderType.lift_omega0])
    · have htype : OrderType.type ι = OrderType.type (ULift.{u} ℕᵒᵈ) := by
        rw [OrderType.type_ulift, hωs, OrderType.type_nat_dual, OrderType.lift_omegaStar]
      obtain ⟨e⟩ := OrderType.type_eq_type.mp htype
      let φ : ((· < ·) : ιᵒᵈ → ιᵒᵈ → Prop) ↪r ((· < ·) : ℕ → ℕ → Prop) :=
        ⟨⟨fun x ↦ OrderDual.ofDual (e (OrderDual.ofDual x)).down,
          fun _ _ h ↦ OrderDual.ofDual_inj.mp (e.injective
            (ULift.ext (OrderDual.ofDual_inj.mp h)))⟩,
          fun {a b} ↦ by
            change (e (OrderDual.ofDual b)).down < (e (OrderDual.ofDual a)).down ↔
                OrderDual.ofDual b < OrderDual.ofDual a
            exact e.lt_iff_lt⟩
      let wf : WellFoundedGT ι := φ.wellFounded wellFounded_lt
      exact @hausdorffVD_sum_wellOrder_dual ι inst wf f hfib
    · have htype : OrderType.type ι = OrderType.type (ULift.{u} ℤ) := by
        rw [OrderType.type_ulift, hζ, OrderType.type_int, OrderType.lift_zeta]
      obtain ⟨e⟩ := OrderType.type_eq_type.mp htype
      rw [@OrderType.sum_congr ι (ULift.{u} ℤ) inst _ f (fun z ↦ f (e.symm z)) e
        fun i ↦ by rw [e.symm_apply_apply]]
      have hzip : OrderType.sum (fun z : ULift.{u} ℤ ↦ f (e.symm z)) =
          OrderType.sum (fun z : ℤ ↦ f (e.symm (ULift.up z))) := by
        rw [sum_ulift.{u} (fun z : ℤ ↦ f (e.symm (ULift.up z))), OrderType.lift_id]
      rw [hzip]
      exact hausdorffVD_sum_int fun z ↦ hfib _

/-- Every countable very discrete linear order lies in Hausdorff's hierarchy `IsHausdorffVD`. -/
theorem isVeryDiscrete_implies_isHausdorffVD (L : Type u) [LinearOrder L]
    (h : Order.IsVeryDiscrete L) : IsHausdorffVD L := by
  obtain ⟨α, _, hα⟩ := h.isVeryDiscrete_type
  exact isVeryDiscreteAt_implies_hausdorffVD hα

/-- Concrete separation witness: `(Ordinal.omega 1 : Ordinal.{0}).ToType` lies at stage `1` of
Hausdorff's hierarchy (and is scattered), yet is not very discrete. -/
theorem omega1_isHausdorffVD_and_not_isVeryDiscrete :
    IsHausdorffVDAt 1 (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      IsHausdorffVD (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      Order.IsScattered (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      ¬ Order.IsVeryDiscrete (Ordinal.omega 1 : Ordinal.{0}).ToType := by
  have h1 : IsHausdorffVDAt 1 (Ordinal.omega 1 : Ordinal.{0}).ToType := by
    let u1 : OrderType.{0} := @OfNat.ofNat OrderType.{0} 1 (@One.toOfNat1 _ _)
    have heq : (Ordinal.omega 1 : Ordinal.{0}).ToType ≃o
        (typeLT (Ordinal.omega 1 : Ordinal.{0}).ToType).ToType :=
      (wellOrder_orderIso_toType _).some.symm
    have hsum : OrderType.type (Ordinal.omega 1 : Ordinal.{0}).ToType =
        OrderType.sum (fun _ : (typeLT (Ordinal.omega 1 : Ordinal.{0}).ToType).ToType ↦ u1) := by
      rw [← sum_const_one.{0}]
      exact OrderType.sum_congr heq fun _ ↦ rfl
    rw [isHausdorffVDAt_def, hsum]
    exact HausdorffVDAt.sum_ordinal fun _ ↦ ⟨0, zero_lt_one, hausdorffVDAt_one.{0}⟩
  exact ⟨h1, ⟨1, h1⟩, inferInstance, Order.not_isVeryDiscrete_omega1⟩

end LinearOrderVD

/-! ### 4. Hausdorff's Structure Theorem via Condensation Quotient `L / ~_VD` -/

section StructureTheorem

/-- Hausdorff's `VD`-interval condensation on a linear order `L : Type u`, identifying `x` and `y`
when the closed interval `Set.uIcc x y` lies in `IsHausdorffVD`. -/
@[expose] def vdCondensation (L : Type u) [LinearOrder L] : PaperLib.Order.Condensation L :=
  let htrans : ∀ {x y z : L}, IsHausdorffVD ↥(Set.uIcc x y) →
      IsHausdorffVD ↥(Set.uIcc y z) → IsHausdorffVD ↥(Set.uIcc x z) := by
    intro x y z hxy hyz
    let A : Set L := {w : L | w ∈ Set.uIcc x z ∧ w ≤ y}
    let B : Set L := {w : L | w ∈ Set.uIcc x z ∧ y < w}
    have hiso : ↥(Set.uIcc x z) ≃o ↥A ⊕ₗ ↥B :=
      { toFun := fun w ↦ if hw : w.val ≤ y then toLex (Sum.inl ⟨w.val, w.property, hw⟩)
          else toLex (Sum.inr ⟨w.val, w.property, lt_of_not_ge hw⟩)
        invFun := fun s ↦ match ofLex s with
          | Sum.inl w => ⟨w.val, w.property.1⟩
          | Sum.inr w => ⟨w.val, w.property.1⟩
        left_inv := fun w ↦ by by_cases hw : w.val ≤ y <;> simp [hw]
        right_inv := fun s ↦ by
          induction s using Lex.rec with | h s =>
          rcases s with ⟨w, _, hw2⟩ | ⟨w, _, hw2⟩ <;> simp [hw2, not_le_of_gt]
        map_rel_iff' := fun {w₁ w₂} ↦ by
          by_cases h₁ : w₁.val ≤ y <;> by_cases h₂ : w₂.val ≤ y
          · simp [h₁, h₂, Subtype.mk_le_mk]
          · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, h₂, Sum.Lex.inl_le_inr, true_iff]
            exact h₁.trans (lt_of_not_ge h₂).le
          · simp only [Equiv.coe_fn_mk, h₁, ↓reduceDIte, h₂, Sum.Lex.not_inr_le_inl, false_iff]
            exact not_le_of_gt (h₂.trans_lt (lt_of_not_ge h₁))
          · simp [h₁, h₂, Subtype.mk_le_mk] }
    have hsub_of : ∀ {S : Set L}, (S ⊆ Set.uIcc x y ∨ S ⊆ Set.uIcc y z) → IsHausdorffVD ↥S := by
      rintro S (hsub | hsub)
      · exact isHausdorffVD_of_orderEmbedding hxy
          (OrderEmbedding.ofStrictMono (Set.inclusion hsub) fun _ _ h ↦ h)
      · exact isHausdorffVD_of_orderEmbedding hyz
          (OrderEmbedding.ofStrictMono (Set.inclusion hsub) fun _ _ h ↦ h)
    have hA : IsHausdorffVD ↥A := hsub_of <| by
      rcases le_total x z with hxz | hzx
      · refine Or.inl fun w ⟨hw1, hw2⟩ ↦ Set.mem_uIcc.mpr ?_
        rw [Set.uIcc_of_le hxz] at hw1; exact Or.inl ⟨hw1.1, hw2⟩
      · refine Or.inr fun w ⟨hw1, hw2⟩ ↦ Set.mem_uIcc.mpr ?_
        rw [Set.uIcc_comm, Set.uIcc_of_le hzx] at hw1; exact Or.inr ⟨hw1.1, hw2⟩
    have hB : IsHausdorffVD ↥B := hsub_of <| by
      rcases le_total x z with hxz | hzx
      · refine Or.inr fun w ⟨hw1, hw2⟩ ↦ Set.mem_uIcc.mpr ?_
        rw [Set.uIcc_of_le hxz] at hw1; exact Or.inl ⟨hw2.le, hw1.2⟩
      · refine Or.inl fun w ⟨hw1, hw2⟩ ↦ Set.mem_uIcc.mpr ?_
        rw [Set.uIcc_comm, Set.uIcc_of_le hzx] at hw1; exact Or.inr ⟨hw2.le, hw1.2⟩
    exact (isHausdorffVD_of_orderIso hiso).mpr (isHausdorffVD_sumLex hA hB)
  { r := fun x y ↦ IsHausdorffVD ↥(Set.uIcc x y)
    iseqv :=
      ⟨fun x ↦ by
          have hsub : Subsingleton ↥(Set.uIcc x x) := ⟨fun a b ↦ Subtype.ext
            ((by simpa [Set.uIcc_self] using a.property : a.val = x).trans
              (by simpa [Set.uIcc_self] using b.property : b.val = x).symm)⟩
          exact isHausdorffVD_of_subsingleton _,
        fun {x y} h ↦ by rwa [Set.uIcc_comm],
        fun hxy hyz ↦ htrans hxy hyz⟩
    ordConnected_class' := fun x ↦ ⟨fun a ha b hb z hz ↦ by
      have hab : IsHausdorffVD ↥(Set.uIcc a b) := htrans (by rwa [Set.uIcc_comm]) hb
      have haz : IsHausdorffVD ↥(Set.uIcc a z) := by
        rw [Set.uIcc_of_le hz.1]
        rw [Set.uIcc_of_le (hz.1.trans hz.2)] at hab
        exact isHausdorffVD_of_orderEmbedding hab
          (OrderEmbedding.ofStrictMono (Set.inclusion (Set.Icc_subset_Icc_right hz.2))
            fun _ _ h ↦ h)
      exact htrans ha haz⟩ }

/-- Definitional expansion of `vdCondensation`. -/
theorem vdCondensation_def (L : Type u) [LinearOrder L] :
    (vdCondensation L).r = fun x y : L ↦ IsHausdorffVD ↥(Set.uIcc x y) := rfl

/-- Equivalence relation characterization for `vdCondensation`. -/
@[simp, grind =]
theorem vdCondensation_rel_iff {L : Type u} [LinearOrder L] {x y : L} :
    (vdCondensation L).r x y ↔ IsHausdorffVD ↥(Set.uIcc x y) := Iff.rfl

private lemma isHausdorffVD_of_forall_Icc_isHausdorffVD {M : Type u} [LinearOrder M]
    (m₀ : M) (hm₀ : ∀ x : M, m₀ ≤ x) (hIcc : ∀ y : M, IsHausdorffVD ↥(Set.Icc m₀ y)) :
    IsHausdorffVD M := by
  obtain ⟨f, hf⟩ := PaperLib.Order.exists_strictMono_isCofinal_range M
  let κ : Ordinal.{u} := (Order.cof M).ord
  have hne : ∀ x : M, {i : κ.ToType | x ≤ f i}.Nonempty := fun x ↦ by
    obtain ⟨y, ⟨i, rfl⟩, hxy⟩ := hf x; exact ⟨i, hxy⟩
  let gFun : M → κ.ToType := fun x ↦ WellFounded.min wellFounded_lt _ (hne x)
  have hg_le : ∀ x : M, x ≤ f (gFun x) := fun x ↦
    WellFounded.min_mem wellFounded_lt {i : κ.ToType | x ≤ f i} (hne x)
  have hg_mono : Monotone gFun := fun x y hxy ↦
    not_lt.mp fun hlt ↦
      WellFounded.not_lt_min wellFounded_lt {i : κ.ToType | x ≤ f i} (hxy.trans (hg_le y)) hlt
  let g : M →o κ.ToType := ⟨gFun, hg_mono⟩
  have hfib_vd : ∀ i : κ.ToType, IsHausdorffVD (g.fiber i) := fun i ↦ by
    refine isHausdorffVD_of_orderEmbedding (hIcc (f i)) ?_
    refine OrderEmbedding.ofStrictMono
      (fun x ↦ ⟨x.val, hm₀ x.val, (hg_le x.val).trans_eq (congrArg f x.property)⟩) fun _ _ h ↦ h
  rw [isHausdorffVD_def, g.fiberSigmaOrderIso.type_congr, ← OrderType.sum_type]
  exact hausdorffVD_sum_ordinal fun i ↦ hfib_vd i

/-- Every equivalence class `(vdCondensation L).classOf x₀` lies in `IsHausdorffVD`. -/
theorem isHausdorffVD_classOf_vdCondensation (L : Type u) [LinearOrder L] (x₀ : L) :
    IsHausdorffVD ↥((vdCondensation L).classOf x₀) := by
  let C := (vdCondensation L).classOf x₀
  let C_lt := {y : ↥C // y.val < x₀}
  let C_ge := {y : ↥C // x₀ ≤ y.val}
  let C_le := {y : ↥C // y.val ≤ x₀}
  let xC : ↥C := ⟨x₀, (vdCondensation L).mem_classOf_self x₀⟩
  have hiso : ↥C ≃o C_lt ⊕ₗ C_ge := splitLtGeOrderIso xC
  have hC_ge : IsHausdorffVD C_ge := by
    let m₀ : C_ge := ⟨xC, le_rfl⟩
    refine isHausdorffVD_of_forall_Icc_isHausdorffVD m₀ (fun y ↦ y.property) fun y ↦ ?_
    have hy : IsHausdorffVD ↥(Set.Icc x₀ y.val.val) := by
      rw [← Set.uIcc_of_le y.property]; exact vdCondensation_rel_iff.mp y.val.property
    exact isHausdorffVD_of_orderEmbedding hy
      (OrderEmbedding.ofStrictMono
          (fun z ↦ ⟨z.val.val.val, z.property.1, z.property.2⟩) fun _ _ h ↦ h)
  have hC_le_dual : IsHausdorffVD C_leᵒᵈ := by
    let m₀ : C_leᵒᵈ := OrderDual.toDual ⟨xC, le_rfl⟩
    refine isHausdorffVD_of_forall_Icc_isHausdorffVD m₀ (fun y ↦
        (OrderDual.ofDual y).property) fun y ↦ ?_
    let y₀ : L := (OrderDual.ofDual y).val.val
    have hy₀ : y₀ ≤ x₀ := (OrderDual.ofDual y).property
    have hy : IsHausdorffVD ↥(Set.Icc y₀ x₀) := by
      rw [← Set.uIcc_of_le hy₀, Set.uIcc_comm]
      exact vdCondensation_rel_iff.mp (OrderDual.ofDual y).val.property
    exact isHausdorffVD_of_orderEmbedding ((isHausdorffVD_dual_iff _).mpr hy)
      (OrderEmbedding.ofStrictMono
        (fun z ↦ OrderDual.toDual ⟨(OrderDual.ofDual z.val).val.val, z.property.2, z.property.1⟩)
        fun _ _ h ↦ h)
  have hC_le : IsHausdorffVD C_le := (isHausdorffVD_dual_iff C_le).mp hC_le_dual
  have hC_lt : IsHausdorffVD C_lt :=
    isHausdorffVD_of_orderEmbedding hC_le
      (OrderEmbedding.ofStrictMono (fun y ↦ ⟨y.val, y.property.le⟩) fun _ _ h ↦ h)
  exact (isHausdorffVD_of_orderIso hiso).mpr (isHausdorffVD_sumLex hC_lt hC_ge)

/-- The `vdCondensation L` quotient linear order is densely ordered. -/
theorem vdCondensation_quotient_denselyOrdered (L : Type u) [LinearOrder L] :
    DenselyOrdered (vdCondensation L).Quotient := by
  classical
  refine ⟨fun c₁ c₂ ↦ (vdCondensation L).ind₂ (fun x y hlt ↦ ?_) c₁ c₂⟩
  obtain ⟨hxy, hn⟩ := (vdCondensation L).mk_lt_mk_iff.mp hlt
  by_contra! hno
  let C₁ := (vdCondensation L).classOf x
  let C₂ := (vdCondensation L).classOf y
  have hC₁ := isHausdorffVD_classOf_vdCondensation L x
  have hC₂ := isHausdorffVD_classOf_vdCondensation L y
  have hmem : ∀ z : ↥(Set.Icc x y), z.val ∈ C₁ ∨ z.val ∈ C₂ := fun z ↦ by
    have hxz : (vdCondensation L).mk x ≤ (vdCondensation L).mk z.val :=
      (vdCondensation L).mk_le_mk_iff.mpr (Or.inl z.property.1)
    have hzy : (vdCondensation L).mk z.val ≤ (vdCondensation L).mk y :=
      (vdCondensation L).mk_le_mk_iff.mpr (Or.inl z.property.2)
    rcases eq_or_lt_of_le hxz with heq | hltz
    · exact Or.inl ((vdCondensation L).mem_classOf_iff.mpr
        ((vdCondensation L).mk_eq_mk_iff.mp heq))
    · exact Or.inr ((vdCondensation L).mem_classOf_iff.mpr
        ((vdCondensation L).mk_eq_mk_iff.mp (le_antisymm hzy (hno _ hltz)).symm))
  let φ : ↥(Set.Icc x y) → ↥C₁ ⊕ₗ ↥C₂ := fun z ↦
    if hz : z.val ∈ C₁ then toLex (Sum.inl ⟨z.val, hz⟩)
    else toLex (Sum.inr ⟨z.val, (hmem z).resolve_left hz⟩)
  have hφ : StrictMono φ := fun z₁ z₂ hltz ↦ by
    by_cases h₁ : z₁.val ∈ C₁ <;> by_cases h₂ : z₂.val ∈ C₁
    · simp only [φ, h₁, h₂, ↓reduceDIte, Sum.Lex.inl_lt_inl_iff, Subtype.mk_lt_mk]; exact hltz
    · simp only [φ, h₁, h₂, ↓reduceDIte, Sum.Lex.inl_lt_inr]
    · exfalso
      have hz₁y : z₁.val ∈ C₂ := (hmem z₁).resolve_left h₁
      have hord : z₂.val < z₁.val :=
        (vdCondensation L).lt_of_mem_classOf_of_lt_of_not_rel hxy hn h₂ hz₁y
      exact lt_asymm hltz hord
    · simp only [φ, h₁, h₂, ↓reduceDIte, Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk]; exact hltz
  have hIcc : IsHausdorffVD ↥(Set.Icc x y) :=
    isHausdorffVD_of_orderEmbedding (isHausdorffVD_sumLex hC₁ hC₂)
      (OrderEmbedding.ofStrictMono φ hφ)
  exact hn (by rwa [vdCondensation_rel_iff, Set.uIcc_of_le hxy.le])

/-- `(vdCondensation L).Quotient` is subsingleton if and only if `L` satisfies `IsHausdorffVD`. -/
theorem subsingleton_vdCondensation_iff (L : Type u) [LinearOrder L] :
    Subsingleton (vdCondensation L).Quotient ↔ IsHausdorffVD L := by
  refine ⟨fun hsub ↦ ?_, fun hvd ↦ ?_⟩
  · by_cases hne : Nonempty L
    · obtain ⟨x₀⟩ := hne
      have hiso : L ≃o ↥((vdCondensation L).classOf x₀) :=
        { toFun := fun y ↦ ⟨y, (vdCondensation L).mem_classOf_iff.mpr
            ((vdCondensation L).mk_eq_mk_iff.mp (Subsingleton.elim _ _))⟩
          invFun := Subtype.val, left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact (isHausdorffVD_of_orderIso hiso).mpr (isHausdorffVD_classOf_vdCondensation L x₀)
    · have : IsEmpty L := not_nonempty_iff.mp hne; exact isHausdorffVD_of_isEmpty L
  · rw [(vdCondensation L).subsingleton_quotient_iff]; intro x y
    rw [vdCondensation_rel_iff]
    exact isHausdorffVD_of_orderEmbedding hvd (OrderEmbedding.subtype _)

/-- **Hausdorff's Structure Theorem for Scattered Linear Orders**: a linear order `L : Type u` is
scattered if and only if it belongs to Hausdorff's transfinite hierarchy `IsHausdorffVD L`. -/
theorem hausdorffTheorem_scatteredEq_vdHierarchy (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ IsHausdorffVD L := by
  refine ⟨fun hscat ↦ ?_, fun hvd ↦ ?_⟩
  · let c := vdCondensation L
    have : Order.IsScattered c.Quotient := Order.IsScattered.of_orderEmbedding c.outEmbedding
    have : DenselyOrdered c.Quotient := vdCondensation_quotient_denselyOrdered L
    have huniv : ¬ (Set.univ : Set c.Quotient).Nontrivial := by
      intro hnt
      have : DenselyOrdered ↥(Set.univ : Set c.Quotient) :=
        ⟨fun a b hab ↦ let ⟨z, haz, hzb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
          ⟨⟨z, trivial⟩, haz, hzb⟩⟩
      exact (Order.isScattered_iff_forall_nontrivial_not_denselyOrdered.mp ‹_›) Set.univ hnt ‹_›
    have hsub : Subsingleton c.Quotient :=
      ⟨fun a b ↦ by_contra fun hab ↦ huniv ⟨a, trivial, b, trivial, hab⟩⟩
    exact (subsingleton_vdCondensation_iff L).mp hsub
  · exact OrderType.isScattered_type.mp (hausdorffVD_isScattered hvd)

/-- Alias for `hausdorffTheorem_scatteredEq_vdHierarchy`. -/
theorem isScattered_iff_hausdorffVD (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ IsHausdorffVD L := hausdorffTheorem_scatteredEq_vdHierarchy L

/-- A linear order `L` is scattered if and only if `(vdCondensation L).Quotient` is subsingleton. -/
theorem isScattered_iff_subsingleton_vdCondensation (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ Subsingleton (vdCondensation L).Quotient := by
  rw [hausdorffTheorem_scatteredEq_vdHierarchy, subsingleton_vdCondensation_iff]

/-- A linear order `L` is scattered if and only if `PaperLib.Order.ScatteredCondensation L` is
subsingleton. -/
theorem isScattered_iff_subsingleton_scatteredCondensation (L : Type u) [LinearOrder L] :
    Order.IsScattered L ↔ Subsingleton (Order.ScatteredCondensation L) := by
  rw [← PaperLib.Order.LinearOrder.CantorIsomorphism.isScatteredLinearOrder_iff,
    PaperLib.Order.LinearOrder.CantorIsomorphism.subsingleton_scatteredCondensation_iff]

/-- The `vdCondensation` equivalence relation coincides with
`PaperLib.Order.ScatteredIntervalRel`. -/
theorem vdCondensation_rel_iff_scatteredIntervalRel (L : Type u) [LinearOrder L] {x y : L} :
    (vdCondensation L).r x y ↔ Order.ScatteredIntervalRel L x y := by
  rw [vdCondensation_rel_iff, Order.scatteredIntervalRel_iff,
    hausdorffTheorem_scatteredEq_vdHierarchy]

/-- Canonical order isomorphism identifying `(vdCondensation L).Quotient` with
`PaperLib.Order.ScatteredCondensation L`. -/
noncomputable def vdCondensationQuotientOrderIsoScatteredCondensation
    (L : Type u) [LinearOrder L] :
    (vdCondensation L).Quotient ≃o Order.ScatteredCondensation L :=
  (vdCondensation L).quotientOrderIsoOfSurjective
    ⟨Order.ScatteredCondensation.mk,
      fun _ _ h ↦ Order.ScatteredCondensation.mk_le_mk_iff.mpr (Or.inl h)⟩
    Quotient.mk_surjective
    fun _ _ ↦ (vdCondensation_rel_iff_scatteredIntervalRel L).trans
      Order.ScatteredCondensation.mk_eq_mk_iff.symm

/-- `HausdorffVD` is closed under arbitrary scattered-indexed lexicographic sums. -/
theorem hausdorffVD_sum_scattered {ι : Type v} [LinearOrder ι] (hι : Order.IsScattered ι)
    {f : ι → OrderType.{u}} (hf : ∀ i, HausdorffVD (f i)) :
    HausdorffVD (OrderType.sum f) := by
  have hf' : ∀ i, PaperLib.OrderType.IsScattered (f i) := fun i ↦ hausdorffVD_isScattered (hf i)
  have hsum : PaperLib.OrderType.IsScattered (OrderType.sum f) :=
    @OrderType.IsScattered.sum ι _ hι f hf'
  exact (hausdorffTheorem_scatteredEq_vdHierarchy _).mp (OrderType.isScattered_type.mp hsum)

/-- `IsHausdorffVD` is closed under scattered-indexed lexicographic dependent sums. -/
theorem hausdorffVD_sum_sigmaLex {ι : Type v} [LinearOrder ι] (hι : Order.IsScattered ι)
    {L : ι → Type u} [∀ i, LinearOrder (L i)] (hL : ∀ i, IsHausdorffVD (L i)) :
    IsHausdorffVD (Σₗ i : ι, L i) := by
  rw [isHausdorffVD_def, ← OrderType.sum_type]; exact hausdorffVD_sum_scattered hι hL

end StructureTheorem

/-! ### 5. Bonnet–Pouzet Closure, Szpilrajn Well-Founded Extension, and Concrete Witnesses -/

section BonnetPouzetSzpilrajnWitnesses

/-- **Bonnet–Pouzet finite lexicographic sum closure**: any lexicographic sum of scattered linear
orders over a finite index linear order is scattered. -/
theorem bonnetPouzet_scatteredClosure_lexSumFinite {ι : Type u} [LinearOrder ι] [Finite ι]
    {L : ι → Type v} [∀ i, LinearOrder (L i)] (hL : ∀ i, Order.IsScattered (L i)) :
    Order.IsScattered (Σₗ i : ι, L i) := by
  have : Order.IsScattered ι := inferInstance; exact Order.instIsScatteredSigmaLex

/-- Order duality preserves `PaperLib.Order.IsScattered`. -/
theorem scattered_orderDual_iff (L : Type*) [LinearOrder L] :
    Order.IsScattered Lᵒᵈ ↔ Order.IsScattered L :=
  ⟨fun _ ↦ Order.instIsScatteredOrderDual (α := Lᵒᵈ), fun _ ↦ Order.instIsScatteredOrderDual⟩

/-- `PaperLib.Order.IsScattered` pulls back along any order embedding. -/
theorem scattered_of_orderEmbedding {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (hL₂ : Order.IsScattered L₂) (f : L₁ ↪o L₂) : Order.IsScattered L₁ :=
  Order.IsScattered.of_orderEmbedding (hβ := hL₂) f

/-- Characterization of `PaperLib.Order.IsScattered` for binary lexicographic sums `L₁ ⊕ₗ L₂`. -/
theorem scattered_sumLex_iff (L₁ L₂ : Type*) [LinearOrder L₁] [LinearOrder L₂] :
    Order.IsScattered (L₁ ⊕ₗ L₂) ↔ Order.IsScattered L₁ ∧ Order.IsScattered L₂ := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ Order.instIsScatteredSumLex⟩
  · exact Order.IsScattered.of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun x : L₁ ↦ (toLex (Sum.inl x) : L₁ ⊕ₗ L₂))
        fun _ _ hlt ↦ Sum.Lex.inl_lt_inl_iff.mpr hlt)
  · exact Order.IsScattered.of_orderEmbedding
      (OrderEmbedding.ofStrictMono (fun y : L₂ ↦ (toLex (Sum.inr y) : L₁ ⊕ₗ L₂))
        fun _ _ hlt ↦ Sum.Lex.inr_lt_inr_iff.mpr hlt)

/-- Closure of `PaperLib.Order.IsScattered` under arbitrary scattered-indexed lexicographic
sums. -/
theorem scattered_sigmaLex_of_scattered {ι : Type*} {L : ι → Type*}
    [LinearOrder ι] [∀ i, LinearOrder (L i)]
    (hι : Order.IsScattered ι) (hL : ∀ i, Order.IsScattered (L i)) :
    Order.IsScattered (Σₗ i : ι, L i) :=
  Order.instIsScatteredSigmaLex (hι := hι) (hα := hL)

/-- Closure of `PaperLib.Order.IsScattered` under arbitrary finite unions of subsets. -/
theorem scattered_finiteUnion {L : Type*} [LinearOrder L] {ι : Type*} [Finite ι]
    (S : ι → Set L) (hS : ∀ i, Order.IsScattered ↥(S i)) :
    Order.IsScattered ↥(⋃ i, S i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, Order.IsScattered ↥(⋃ i ∈ s, S i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), S i) := ⟨fun ⟨x, hx⟩ ↦ by simp at hx⟩
      exact inferInstance
    | @insert a s _ ih =>
      have heq : (⋃ i ∈ insert a s, S i) = S a ∪ (⋃ i ∈ s, S i) := by ext x; simp
      rw [heq]; exact Order.isScattered_union (hS a) ih
  rw [show (⋃ i, S i) = (⋃ i ∈ (Finset.univ : Finset ι), S i) by ext x; simp]
  exact hfin Finset.univ

private structure WellOrderCopy (P : Type u) : Type (u + 1) where
  val : ULift.{u + 1, u} P

/-- **Szpilrajn well-founded linear extension theorem (well-ordered strengthening)**: every
well-founded partial order `(P, ≤)` admits a well-ordered linear extension extending `(· ≤ ·)`. -/
theorem szpilrajn_wellFounded_wellOrderLinearExtension (P : Type u) [PartialOrder P]
    [WellFoundedLT P] :
    ∃ L : LinearOrder P,
      (∀ x y : P, x ≤ y → @LE.le P L.toLE x y) ∧ @WellFoundedLT P L.toLT := by
  let wo0 : LinearOrder P := IsWellOrder.linearOrder (WellOrderingRel : P → P → Prop)
  let toCopy : P → WellOrderCopy P := fun x ↦ ⟨ULift.up x⟩
  let fromCopy : WellOrderCopy P → P := fun x ↦ x.val.down
  have hfrom_inj : Function.Injective fromCopy := fun x y h ↦ by
    cases x; cases y; congr; exact ULift.down_injective h
  let woU : LinearOrder (WellOrderCopy P) :=
    @LinearOrder.lift' (WellOrderCopy P) P wo0 fromCopy hfrom_inj
  let wfU : WellFounded fun a b : WellOrderCopy P ↦ @LT.lt (WellOrderCopy P) woU.toLT a b :=
    InvImage.wf fromCopy (inferInstance : IsWellOrder P WellOrderingRel).wf
  let lexOrd : LinearOrder (Ordinal.{u} ×ₗ WellOrderCopy P) := by let _ := woU; exact inferInstance
  let ψ : P → Ordinal.{u} ×ₗ WellOrderCopy P := fun x ↦
    toLex (WellFounded.rank (α := P) (· < ·) x, toCopy x)
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ congrArg (fun p ↦ fromCopy (ofLex p).2) h
  let L : LinearOrder P := @LinearOrder.lift' P (Ordinal.{u} ×ₗ WellOrderCopy P) lexOrd ψ hψ_inj
  refine ⟨L, fun x y hxy ↦ ?_, ?_⟩
  · have hle : @LE.le (Ordinal.{u} ×ₗ WellOrderCopy P) lexOrd.toLE (ψ x) (ψ y) := by
      let _ := woU
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact @le_refl (Ordinal.{u} ×ₗ WellOrderCopy P) lexOrd.toPreorder (ψ x)
      · exact Prod.Lex.le_iff.mpr (Or.inl (WellFounded.rank_lt_of_rel hlt))
    exact hle
  · have hwf_prod : WellFounded (@Prod.Lex Ordinal.{u} (WellOrderCopy P) (· < ·) woU.lt) :=
      WellFounded.prod_lex wellFounded_lt wfU
    have hwf_lex : WellFounded lexOrd.lt := by
      let _ := woU
      refine Subrelation.wf (r := fun a b ↦ Prod.Lex (· < ·) woU.lt (ofLex a) (ofLex b))
        (fun {a b} h ↦ ?_) (InvImage.wf ofLex hwf_prod)
      rcases Prod.Lex.lt_iff.mp h with h₁ | ⟨h₁, h₂⟩
      · exact Prod.Lex.left _ _ h₁
      · change Prod.Lex (· < ·) woU.lt ((ofLex a).1, (ofLex a).2) ((ofLex b).1, (ofLex b).2)
        rw [h₁]; exact Prod.Lex.right _ h₂
    let emb : @RelEmbedding P (Ordinal.{u} ×ₗ WellOrderCopy P) L.lt lexOrd.lt :=
      ⟨⟨ψ, hψ_inj⟩, fun {_ _} ↦ Iff.rfl⟩
    exact emb.wellFounded hwf_lex

/-- **Szpilrajn well-founded scattered linear extension theorem**: every well-founded partial
order `(P, ≤)` admits a scattered linear extension extending `(· ≤ ·)`. -/
theorem szpilrajn_wellFounded_scatteredLinearExtension (P : Type u) [PartialOrder P]
    [WellFoundedLT P] :
    ∃ L : LinearOrder P,
      (∀ x y : P, x ≤ y → @LE.le P L.toLE x y) ∧ @Order.IsScattered P L := by
  obtain ⟨L, hext, hwf⟩ := szpilrajn_wellFounded_wellOrderLinearExtension P
  exact ⟨L, hext, @Order.instIsScatteredOfWellFoundedLT P L hwf⟩

/-- Concrete witness: `(Ordinal.omega 1 : Ordinal.{0}).ToType` belongs to `IsHausdorffVD`. -/
theorem isHausdorffVD_omega1 : IsHausdorffVD (Ordinal.omega 1 : Ordinal.{0}).ToType :=
  omega1_isHausdorffVD_and_not_isVeryDiscrete.2.1

/-- Concrete rank witness: `hausdorffRank ℕ = 1`. -/
theorem hausdorffRank_nat : hausdorffRank ℕ = 1 := by
  have hvd : IsHausdorffVD ℕ := isHausdorffVD_of_wellFoundedLT ℕ
  refine (hausdorffRank_eq_iff_of_isHausdorffVD hvd).mpr ⟨?_, fun β hβ ↦ ?_⟩
  · let u1 : OrderType.{0} := @OfNat.ofNat OrderType.{0} 1 (@One.toOfNat1 _ _)
    rw [isHausdorffVDAt_def, OrderType.type_nat]
    have hsum : (OrderType.omega0 : OrderType.{0}) =
        OrderType.sum (fun _ : (Ordinal.omega0 : Ordinal.{0}).ToType ↦ u1) := by
      rw [sum_const_one.{0}]
      have hord : typeLT (Ordinal.omega0 : Ordinal.{0}).ToType = typeLT ℕ := by
        rw [Ordinal.type_toType, Ordinal.type_nat_lt]
      obtain ⟨e_rel⟩ := Ordinal.type_eq.mp hord
      rw [(OrderIso.ofRelIsoLT e_rel).type_congr, OrderType.type_nat]
    rw [hsum]; exact HausdorffVDAt.sum_ordinal fun _ ↦ ⟨0, zero_lt_one, hausdorffVDAt_one.{0}⟩
  · rw [Order.lt_one_iff] at hβ; subst hβ
    rw [isHausdorffVDAt_def, hausdorffVDAt_zero_iff, OrderType.type_nat]
    rintro (h0 | h1) <;>
      [have hc := congrArg OrderType.card h0; have hc := congrArg OrderType.card h1] <;>
      simp [OrderType.card_omega0] at hc

/-- Concrete rank witness: `hausdorffRank ℤ = 2`. -/
theorem hausdorffRank_int : hausdorffRank ℤ = 2 := by
  have hvd : IsHausdorffVD ℤ := by
    rw [isHausdorffVD_def, OrderType.type_int, OrderType.zeta_def,
      ← OrderType.type_nat_dual, ← OrderType.type_nat]
    exact hausdorffVD_add (isHausdorffVD_of_wellFoundedGT ℕᵒᵈ) (isHausdorffVD_of_wellFoundedLT ℕ)
  refine (hausdorffRank_eq_iff_of_isHausdorffVD hvd).mpr ⟨?_, fun β hβ ↦ ?_⟩
  · have hnat : IsHausdorffVDAt 1 ℕ :=
      hausdorffRank_nat ▸ isHausdorffVDAt_hausdorffRank (isHausdorffVD_of_wellFoundedLT ℕ)
    have hnat_dual : IsHausdorffVDAt 1 ℕᵒᵈ := by
      rwa [isHausdorffVDAt_def, ← OrderType.dual_type, hausdorffVDAt_dual_iff]
    rw [isHausdorffVDAt_def, OrderType.type_int, OrderType.zeta_def,
      ← OrderType.type_nat, ← OrderType.type_nat_dual]
    exact HausdorffVDAt.add_of_lt (by norm_num) (by norm_num) hnat_dual (by norm_num) hnat
  · intro hcontra
    have hβ' : β ≤ 1 := Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one, one_add_one_eq_two])
    have h1 : IsHausdorffVDAt 1 ℤ := hcontra.mono hβ'
    rw [isHausdorffVDAt_def] at h1
    let z0 : OrderType.{0} := @OfNat.ofNat OrderType.{0} 0 (@Zero.toOfNat0 _ _)
    let u1 : OrderType.{0} := @OfNat.ofNat OrderType.{0} 1 (@One.toOfNat1 _ _)
    have hsub : ∀ {ι : Type 0} [LinearOrder ι] (f : ι → OrderType.{0}),
        (∀ i, ∃ δ < (1 : Ordinal.{0}), HausdorffVDAt δ (f i)) →
        OrderType.type ℤ = OrderType.sum f → OrderType.type ℤ ≤ OrderType.type ι := by
      intro ι _ f hf hsum
      have hf01 : ∀ i : ι, f i = z0 ∨ f i = u1 := fun i ↦
        let ⟨δ, hδ, hδf⟩ := hf i; hausdorffVDAt_zero_iff.mp ((Order.lt_one_iff.mp hδ) ▸ hδf)
      rw [hsum, OrderType.sum_def, OrderType.type_le_type_iff]
      refine ⟨OrderEmbedding.ofStrictMono (fun p ↦ (ofLex p).1) fun p₁ p₂ hp ↦ ?_⟩
      rcases Sigma.Lex.lt_def.mp hp with hlt | ⟨heq, hlt₂⟩
      · exact hlt
      · exfalso
        have hsub_fib : Subsingleton (f (ofLex p₂).1).ToType := by
          rcases hf01 (ofLex p₂).1 with h0 | h1i
          · have he0 : IsEmpty (f (ofLex p₂).1).ToType := by
              rw [← OrderType.type_eq_zero, OrderType.type_toType]; exact h0
            exact (he0.false (ofLex p₂).2).elim
          · have hty : OrderType.type (f (ofLex p₂).1).ToType = OrderType.type PUnit.{1} := by
              rw [OrderType.type_toType, h1i, OrderType.type_of_unique]
            exact (OrderType.type_eq_type.mp hty).some.toEquiv.injective.subsingleton
        exact lt_irrefl _ ((@Subsingleton.elim _ hsub_fib (heq ▸ (ofLex p₁).2) (ofLex p₂).2) ▸
          hlt₂)
    rcases (hausdorffVDAt_pos_iff zero_lt_one).mp h1 with
      ⟨γ, f, hf, hsum⟩ | ⟨γ, f, hf, hsum⟩
    · obtain ⟨e⟩ := OrderType.type_le_type_iff.mp (hsub f hf hsum)
      let hwf : WellFounded ((· < ·) : ℤ → ℤ → Prop) := e.ltEmbedding.wellFounded wellFounded_lt
      let S : Set ℤ := Set.range (fun n : ℕ ↦ -(n : ℤ))
      have hS : S.Nonempty := ⟨0, 0, by simp⟩
      obtain ⟨n, hn⟩ := WellFounded.min_mem hwf S hS; dsimp only at hn
      have hlt : -((n + 1 : ℕ) : ℤ) < -(n : ℤ) := by omega
      rw [hn] at hlt; exact WellFounded.not_lt_min hwf S ⟨n + 1, rfl⟩ hlt
    · obtain ⟨e⟩ := OrderType.type_le_type_iff.mp (hsub f hf hsum)
      let φ : ((· < ·) : ℤᵒᵈ → ℤᵒᵈ → Prop) ↪r ((· < ·) : γ.ToType → γ.ToType → Prop) :=
        ⟨⟨fun z ↦ OrderDual.ofDual (e (OrderDual.ofDual z)),
          fun _ _ h ↦ OrderDual.ofDual_inj.mp (e.injective (OrderDual.ofDual_inj.mp h))⟩,
          fun {a b} ↦ by
            change e (OrderDual.ofDual b) < e (OrderDual.ofDual a) ↔
                OrderDual.ofDual b < OrderDual.ofDual a
            exact e.lt_iff_lt⟩
      let hwf : WellFounded ((· < ·) : ℤᵒᵈ → ℤᵒᵈ → Prop) := φ.wellFounded wellFounded_lt
      let S : Set ℤᵒᵈ := Set.range (fun n : ℕ ↦ OrderDual.toDual (n : ℤ))
      have hS : S.Nonempty := ⟨OrderDual.toDual 0, 0, rfl⟩
      obtain ⟨n, hn⟩ := WellFounded.min_mem hwf S hS; dsimp only at hn
      have hlt : OrderDual.toDual ((n + 1 : ℕ) : ℤ) < OrderDual.toDual (n : ℤ) := by
        change (n : ℤ) < ((n + 1 : ℕ) : ℤ); omega
      rw [hn] at hlt; exact WellFounded.not_lt_min hwf S ⟨n + 1, rfl⟩ hlt

/-- Concrete rank witness: `hausdorffRank PEmpty = 0`. -/
theorem hausdorffRank_empty : hausdorffRank PEmpty.{u + 1} = 0 := by
  have h0 : IsHausdorffVDAt 0 PEmpty.{u + 1} := by
    rw [isHausdorffVDAt_def, OrderType.type_of_isEmpty]; exact hausdorffVDAt_zero
  exact le_antisymm (hausdorffRank_le_of_isHausdorffVDAt h0) zero_le

/-- Concrete rank witness: `hausdorffRank PUnit = 0`. -/
theorem hausdorffRank_punit : hausdorffRank PUnit.{u + 1} = 0 := by
  have h0 : IsHausdorffVDAt 0 PUnit.{u + 1} := by
    rw [isHausdorffVDAt_def, OrderType.type_of_unique]; exact hausdorffVDAt_one
  exact le_antisymm (hausdorffRank_le_of_isHausdorffVDAt h0) zero_le

/-- Concrete rank witness: `hausdorffRank ℕᵒᵈ = 1`. -/
theorem hausdorffRank_nat_dual : hausdorffRank ℕᵒᵈ = 1 := by
  rw [hausdorffRank_dual, hausdorffRank_nat]

/-- Concrete negative witness: `ℚ` does not lie in `IsHausdorffVD`. -/
theorem not_isHausdorffVD_rat : ¬ IsHausdorffVD ℚ := fun h ↦
  Order.not_isScattered_rat ((hausdorffTheorem_scatteredEq_vdHierarchy ℚ).mpr h)

/-- Concrete negative witness: `ℝ` does not lie in `IsHausdorffVD`. -/
theorem not_isHausdorffVD_real : ¬ IsHausdorffVD ℝ := fun h ↦
  Order.not_isScattered_real ((hausdorffTheorem_scatteredEq_vdHierarchy ℝ).mpr h)

end BonnetPouzetSzpilrajnWitnesses

end PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy
