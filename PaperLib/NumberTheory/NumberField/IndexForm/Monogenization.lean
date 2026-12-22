/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Monogenic

import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Monogenizations of rings and number-field orders

A commutative ring `O` is *monogenic* (as a `ℤ`-algebra) if there exists `α : O` such that
`Algebra.adjoin ℤ {α} = ⊤`; such an `α` is called a *monogenizer* of `O`. Replacing `α` by
`±α + c` (`c : ℤ`) preserves the generated `ℤ`-algebra, so monogenizers partition into
equivalence classes called *monogenizations* of `O`.

For an order `O` in a number field `K`, any monogenizer `ξ` of `O` is an integral primitive
element of `K` whose index `[𝓞 K : ℤ[ξ]]` agrees with `O.index`, whose minimal polynomial over
`ℤ` has degree `[K : ℚ]` and discriminant `O.discr`, and whose powers `1, ξ, …, ξ ^ (n - 1)`
form a canonical `ℤ`-basis of `O`.

## Main declarations

* `PaperLib.NumberField.IsRingMonogenizer`: `α : O` generates `O` as a `ℤ`-algebra.
* `PaperLib.NumberField.IsMonogenicRing`: `O` admits a monogenizer as a `ℤ`-algebra.
* `PaperLib.NumberField.MonogenizerEquiv`: equivalence `β = ±α + c` (`c : ℤ`) on monogenizers.
* `PaperLib.NumberField.monogenizerSetoid`: the setoid of monogenizers under `MonogenizerEquiv`.
* `PaperLib.NumberField.Monogenization`: the quotient type of monogenizations of `O`.
* `PaperLib.NumberField.monogenizationCount`: the cardinality `Nat.card (Monogenization O)`.
* `PaperLib.NumberField.isMonogenic_iff_isMonogenicRing_ringOfIntegers` and
  `PaperLib.NumberField.isMonogenic_iff_isMonogenicRing_maximalOrder`: bridges to
  `TauCeti.NumberField.IsMonogenic`.
* `PaperLib.NumberFieldOrder.IsMonogenic`: monogenicity of a number-field order.
* `PaperLib.NumberFieldOrder.integralPrimitiveElementOfMonogenizer`: canonical
  integral primitive element attached to a monogenizer of `O`.
* `PaperLib.NumberFieldOrder.minpoly_monogenizer_discr_eq_discr`: the minimal
  polynomial discriminant of a monogenizer equals `O.discr`.
* `PaperLib.NumberFieldOrder.powerBasisOfMonogenizer`: the canonical `ℤ`-power
  basis `1, ξ, …, ξ ^ ([K : ℚ] - 1)` of `O`.
* `PaperLib.NumberFieldOrder.exists_quartic_powerBasis_of_isMonogenic`: quartic
  power-basis and monic polynomial extraction for a monogenic quartic order.
-/

public section

open scoped NumberField
open Polynomial

namespace PaperLib.NumberField

/-! ### General monogenizations of commutative rings -/

section CommRingDefs

/-- An element `α` of a commutative ring `O` is a **monogenizer** of `O` if `O = ℤ[α]` as a
`ℤ`-algebra. -/
def IsRingMonogenizer {O : Type*} [CommRing O] (α : O) : Prop :=
  Algebra.adjoin ℤ ({α} : Set O) = ⊤

/-- A commutative ring `O` is **monogenic** if it admits a monogenizer as a `ℤ`-algebra. -/
def IsMonogenicRing (O : Type*) [CommRing O] : Prop :=
  ∃ α : O, IsRingMonogenizer α

/-- Two monogenizers `α` and `β` of `O` are **equivalent** if `β = α + c` or `β = -α + c` for
some integer `c`. -/
def MonogenizerEquiv {O : Type*} [CommRing O]
    (α β : {x : O // IsRingMonogenizer x}) : Prop :=
  ∃ c : ℤ, β.val = α.val + (c : O) ∨ β.val = -α.val + (c : O)

end CommRingDefs

section CommRing

variable {O O' : Type*} [CommRing O] [CommRing O']

/-- The defining characterization of `IsRingMonogenizer`. -/
theorem isRingMonogenizer_def {α : O} :
    IsRingMonogenizer α ↔ Algebra.adjoin ℤ ({α} : Set O) = ⊤ :=
  Iff.rfl

private theorem adjoin_singleton_neg (α : O) :
    Algebra.adjoin ℤ ({-α} : Set O) = Algebra.adjoin ℤ ({α} : Set O) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact (Algebra.adjoin ℤ ({α} : Set O)).neg_mem
      (Algebra.subset_adjoin (Set.mem_singleton α))
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    simpa using (Algebra.adjoin ℤ ({-α} : Set O)).neg_mem
      (Algebra.subset_adjoin (Set.mem_singleton (-α)))

private theorem adjoin_singleton_add_intCast (α : O) (c : ℤ) :
    Algebra.adjoin ℤ ({α + (c : O)} : Set O) = Algebra.adjoin ℤ ({α} : Set O) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact (Algebra.adjoin ℤ ({α} : Set O)).add_mem
      (Algebra.subset_adjoin (Set.mem_singleton α))
      (Subalgebra.intCast_mem _ c)
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    simpa using (Algebra.adjoin ℤ ({α + (c : O)} : Set O)).sub_mem
      (Algebra.subset_adjoin (Set.mem_singleton (α + (c : O))))
      (Subalgebra.intCast_mem _ c)

/-- Negating a monogenizer yields another monogenizer of `O`. -/
theorem IsRingMonogenizer.neg {α : O} (hα : IsRingMonogenizer α) :
    IsRingMonogenizer (-α) := by
  rw [isRingMonogenizer_def, adjoin_singleton_neg]
  exact hα

/-- Translating a monogenizer by an integer yields another monogenizer of `O`. -/
theorem IsRingMonogenizer.add_intCast {α : O} (hα : IsRingMonogenizer α) (c : ℤ) :
    IsRingMonogenizer (α + (c : O)) := by
  rw [isRingMonogenizer_def, adjoin_singleton_add_intCast]
  exact hα

/-- Subtracting an integer from a monogenizer yields another monogenizer of `O`. -/
theorem IsRingMonogenizer.sub_intCast {α : O} (hα : IsRingMonogenizer α) (c : ℤ) :
    IsRingMonogenizer (α - (c : O)) := by
  simpa [sub_eq_add_neg] using hα.add_intCast (-c)

/-- A ring isomorphism preserves monogenizers. -/
theorem IsRingMonogenizer.map_ringEquiv {α : O} (hα : IsRingMonogenizer α) (e : O ≃+* O') :
    IsRingMonogenizer (e α) := by
  let eA : O ≃ₐ[ℤ] O' := AlgEquiv.ofCommutes (e := e) (fun n ↦ by simp)
  rw [isRingMonogenizer_def] at hα ⊢
  have hmap : (Algebra.adjoin ℤ ({α} : Set O)).map eA.toAlgHom =
      Algebra.adjoin ℤ ({e α} : Set O') := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  rw [← hmap, hα, Algebra.map_top, eq_top_iff]
  intro y _
  exact ⟨e.symm y, by simp [eA]⟩

/-- The defining characterization of `IsMonogenicRing`. -/
theorem isMonogenicRing_def : IsMonogenicRing O ↔ ∃ α : O, IsRingMonogenizer α :=
  Iff.rfl

/-- Ring-isomorphic commutative rings have the same monogenicity. -/
theorem isMonogenicRing_iff_of_ringEquiv (e : O ≃+* O') :
    IsMonogenicRing O ↔ IsMonogenicRing O' :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨e α, hα.map_ringEquiv e⟩,
   fun ⟨β, hβ⟩ ↦ ⟨e.symm β, hβ.map_ringEquiv e.symm⟩⟩

/-- The defining characterization of `MonogenizerEquiv`. -/
theorem monogenizerEquiv_def {α β : {x : O // IsRingMonogenizer x}} :
    MonogenizerEquiv α β ↔ ∃ c : ℤ, β.val = α.val + (c : O) ∨ β.val = -α.val + (c : O) :=
  Iff.rfl

/-- Reflexivity of `MonogenizerEquiv`. -/
theorem MonogenizerEquiv.refl (α : {x : O // IsRingMonogenizer x}) :
    MonogenizerEquiv α α :=
  ⟨0, Or.inl (by simp)⟩

/-- Symmetry of `MonogenizerEquiv`. -/
theorem MonogenizerEquiv.symm {α β : {x : O // IsRingMonogenizer x}}
    (h : MonogenizerEquiv α β) : MonogenizerEquiv β α := by
  rcases h with ⟨c, h | h⟩
  · refine ⟨-c, Or.inl ?_⟩
    rw [h]
    push_cast
    ring
  · refine ⟨c, Or.inr ?_⟩
    rw [h]
    ring

/-- Transitivity of `MonogenizerEquiv`. -/
theorem MonogenizerEquiv.trans {α β γ : {x : O // IsRingMonogenizer x}}
    (h₁ : MonogenizerEquiv α β) (h₂ : MonogenizerEquiv β γ) :
    MonogenizerEquiv α γ := by
  rcases h₁ with ⟨c₁, h₁ | h₁⟩ <;> rcases h₂ with ⟨c₂, h₂ | h₂⟩
  · refine ⟨c₁ + c₂, Or.inl ?_⟩
    rw [h₂, h₁]
    push_cast
    ring
  · refine ⟨c₂ - c₁, Or.inr ?_⟩
    rw [h₂, h₁]
    push_cast
    ring
  · refine ⟨c₁ + c₂, Or.inr ?_⟩
    rw [h₂, h₁]
    push_cast
    ring
  · refine ⟨c₂ - c₁, Or.inl ?_⟩
    rw [h₂, h₁]
    push_cast
    ring

end CommRing

section QuotientDefs

/-- The setoid on monogenizers of `O` induced by `MonogenizerEquiv`. -/
def monogenizerSetoid (O : Type*) [CommRing O] : Setoid {x : O // IsRingMonogenizer x} where
  r := MonogenizerEquiv
  iseqv := ⟨MonogenizerEquiv.refl, MonogenizerEquiv.symm, MonogenizerEquiv.trans⟩

/-- A **monogenization** of a commutative ring `O` is an equivalence class of monogenizers under
`α ~ ±α + c` (`c : ℤ`). -/
def Monogenization (O : Type*) [CommRing O] : Type _ :=
  Quotient (monogenizerSetoid O)

/-- The number of monogenizations of a commutative ring `O`, defined as `Nat.card` of
`Monogenization O` (returning `0` if `Monogenization O` is infinite or empty). -/
noncomputable def monogenizationCount (O : Type*) [CommRing O] : ℕ :=
  Nat.card (Monogenization O)

end QuotientDefs

section MonogenizationAPI

variable {O O' : Type*} [CommRing O] [CommRing O']

/-- The defining relation of `monogenizerSetoid`. -/
@[simp]
theorem monogenizerSetoid_r {α β : {x : O // IsRingMonogenizer x}} :
    (monogenizerSetoid O).r α β ↔ MonogenizerEquiv α β :=
  Iff.rfl

/-- The canonical quotient map sending a monogenizer of `O` to its monogenization class. -/
def Monogenization.mk (α : {x : O // IsRingMonogenizer x}) : Monogenization O :=
  Quotient.mk (monogenizerSetoid O) α

/-- Two monogenizers define the same monogenization if and only if they are equivalent. -/
@[simp]
theorem Monogenization.mk_eq_iff {α β : {x : O // IsRingMonogenizer x}} :
    Monogenization.mk α = Monogenization.mk β ↔ MonogenizerEquiv α β := by
  exact Quotient.eq (r := monogenizerSetoid O)

/-- Induction principle for `Monogenization O` via monogenizer representatives. -/
@[elab_as_elim]
theorem Monogenization.ind {motive : Monogenization O → Prop}
    (h : ∀ α : {x : O // IsRingMonogenizer x}, motive (Monogenization.mk α))
    (q : Monogenization O) : motive q :=
  Quotient.ind h q

/-- Every monogenization class is represented by some monogenizer. -/
theorem Monogenization.exists_mk (q : Monogenization O) :
    ∃ α : {x : O // IsRingMonogenizer x}, Monogenization.mk α = q :=
  Monogenization.ind (fun α ↦ ⟨α, rfl⟩) q

/-- Lift a function on monogenizers that respects `MonogenizerEquiv` to `Monogenization O`. -/
def Monogenization.lift {β : Sort*} (f : {x : O // IsRingMonogenizer x} → β)
    (hf : ∀ a b, MonogenizerEquiv a b → f a = f b) : Monogenization O → β :=
  Quotient.lift f hf

@[simp]
theorem Monogenization.lift_mk {β : Sort*} (f : {x : O // IsRingMonogenizer x} → β)
    (hf : ∀ a b, MonogenizerEquiv a b → f a = f b)
    (α : {x : O // IsRingMonogenizer x}) :
    Monogenization.lift f hf (Monogenization.mk α) = f α := by
  rfl

/-- If `O` is not monogenic, then `Monogenization O` is empty. -/
theorem isEmpty_monogenization_of_not_isMonogenicRing (h : ¬ IsMonogenicRing O) :
    IsEmpty (Monogenization O) :=
  ⟨fun q ↦ Monogenization.ind (fun α ↦ h ⟨α.val, α.property⟩) q⟩

/-- The defining characterization of `monogenizationCount`. -/
theorem monogenizationCount_def :
    monogenizationCount O = Nat.card (Monogenization O) := by
  rfl

private def monogenizationMapOfRingEquiv (e : O ≃+* O') :
    Monogenization O → Monogenization O' :=
  Quotient.lift (fun α ↦ Monogenization.mk ⟨e α.val, α.property.map_ringEquiv e⟩) fun α β h ↦ by
    rw [Monogenization.mk_eq_iff]
    rcases h with ⟨c, hc | hc⟩
    · exact ⟨c, Or.inl (by simp [hc])⟩
    · exact ⟨c, Or.inr (by simp [hc])⟩

/-- A ring isomorphism `e : O ≃+* O'` induces a bijection between the monogenizations of `O` and
those of `O'`. -/
def monogenizationEquivOfRingEquiv (e : O ≃+* O') :
    Monogenization O ≃ Monogenization O' where
  toFun := monogenizationMapOfRingEquiv e
  invFun := monogenizationMapOfRingEquiv e.symm
  left_inv q := Quotient.inductionOn q fun α ↦ by
    change Monogenization.mk ⟨e.symm (e α.val), _⟩ = Monogenization.mk α
    rw [Monogenization.mk_eq_iff]
    simpa using MonogenizerEquiv.refl α
  right_inv q := Quotient.inductionOn q fun β ↦ by
    change Monogenization.mk ⟨e (e.symm β.val), _⟩ = Monogenization.mk β
    rw [Monogenization.mk_eq_iff]
    simpa using MonogenizerEquiv.refl β

/-- Action of `monogenizationEquivOfRingEquiv` on a monogenization class. -/
@[simp]
theorem monogenizationEquivOfRingEquiv_mk (e : O ≃+* O') (α : {x : O // IsRingMonogenizer x}) :
    monogenizationEquivOfRingEquiv e (Monogenization.mk α) =
      Monogenization.mk ⟨e α.val, α.property.map_ringEquiv e⟩ := by
  rfl

/-- Action of the inverse of `monogenizationEquivOfRingEquiv` on a monogenization class. -/
@[simp]
theorem monogenizationEquivOfRingEquiv_symm_mk (e : O ≃+* O')
    (β : {x : O' // IsRingMonogenizer x}) :
    (monogenizationEquivOfRingEquiv e).symm (Monogenization.mk β) =
      Monogenization.mk ⟨e.symm β.val, β.property.map_ringEquiv e.symm⟩ := by
  rfl

/-- The identity ring isomorphism induces the identity equivalence on monogenizations. -/
@[simp]
theorem monogenizationEquivOfRingEquiv_refl :
    monogenizationEquivOfRingEquiv (RingEquiv.refl O) = Equiv.refl (Monogenization O) := by
  ext q
  exact Quotient.inductionOn q fun α ↦ by
    change Monogenization.mk ⟨α.val, _⟩ = Monogenization.mk α
    rw [Monogenization.mk_eq_iff]
    exact MonogenizerEquiv.refl α

/-- Composition of ring isomorphisms commutes with `monogenizationEquivOfRingEquiv`. -/
theorem monogenizationEquivOfRingEquiv_trans {O'' : Type*} [CommRing O'']
    (e₁ : O ≃+* O') (e₂ : O' ≃+* O'') :
    monogenizationEquivOfRingEquiv (e₁.trans e₂) =
      (monogenizationEquivOfRingEquiv e₁).trans (monogenizationEquivOfRingEquiv e₂) := by
  ext q
  exact Quotient.inductionOn q fun α ↦ by
    change Monogenization.mk ⟨e₂ (e₁ α.val), _⟩ = Monogenization.mk ⟨e₂ (e₁ α.val), _⟩
    rfl

/-- Ring-isomorphic commutative rings have the same number of monogenizations. -/
theorem monogenizationCount_eq_of_ringEquiv (e : O ≃+* O') :
    monogenizationCount O = monogenizationCount O' :=
  Nat.card_congr (monogenizationEquivOfRingEquiv e)

/-- A non-monogenic commutative ring has zero monogenizations. -/
theorem monogenizationCount_eq_zero_of_not_isMonogenicRing (h : ¬ IsMonogenicRing O) :
    monogenizationCount O = 0 := by
  have hempty : IsEmpty (Monogenization O) :=
    ⟨fun q ↦ Quotient.inductionOn q fun α ↦ h ⟨α.val, α.property⟩⟩
  rw [monogenizationCount_def]
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- A monogenic commutative ring with finitely many monogenizations has strictly positive
monogenization count. -/
theorem monogenizationCount_pos_of_isMonogenicRing_of_finite (h : IsMonogenicRing O)
    [Finite (Monogenization O)] : 0 < monogenizationCount O := by
  rcases h with ⟨α, hα⟩
  have : Nonempty (Monogenization O) := ⟨Monogenization.mk ⟨α, hα⟩⟩
  rw [monogenizationCount_def]
  exact Nat.card_pos

/-- Every integer is a monogenizer of `ℤ`. -/
@[simp]
theorem isRingMonogenizer_int (n : ℤ) : IsRingMonogenizer n := by
  rw [isRingMonogenizer_def, eq_top_iff]
  intro x _
  exact Subalgebra.intCast_mem _ x

/-- The ring `ℤ` has exactly one monogenization. -/
@[simp]
theorem monogenizationCount_int : monogenizationCount ℤ = 1 := by
  have : Subsingleton (Monogenization ℤ) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun α β ↦ by
      change Monogenization.mk α = Monogenization.mk β
      rw [Monogenization.mk_eq_iff]
      exact ⟨β.val - α.val, Or.inl (by simp)⟩⟩
  have : Inhabited (Monogenization ℤ) := ⟨Monogenization.mk ⟨0, isRingMonogenizer_int 0⟩⟩
  have : Unique (Monogenization ℤ) := Unique.mk' (Monogenization ℤ)
  rw [monogenizationCount_def]
  exact Nat.card_unique

end MonogenizationAPI

/-! ### Bridges to `TauCeti.NumberField.IsMonogenic` -/

section Bridges

variable {K : Type*} [Field K]

/-- A field `K` is monogenic in the sense of `TauCeti.NumberField.IsMonogenic` if and only if
its ring of integers `𝓞 K` is a monogenic ring. -/
theorem isMonogenic_iff_isMonogenicRing_ringOfIntegers :
    TauCeti.NumberField.IsMonogenic K ↔ IsMonogenicRing (𝓞 K) := by
  rw [TauCeti.NumberField.isMonogenic_def, isMonogenicRing_def]
  rfl

/-- A number field `K` is monogenic if and only if its maximal order `maximalNumberFieldOrder K`
is a monogenic ring. -/
theorem isMonogenic_iff_isMonogenicRing_maximalOrder [NumberField K] :
    TauCeti.NumberField.IsMonogenic K ↔
      IsMonogenicRing (TauCeti.GlobalNumberFields.maximalNumberFieldOrder K).toSubalgebra := by
  rw [isMonogenic_iff_isMonogenicRing_ringOfIntegers]
  exact isMonogenicRing_iff_of_ringEquiv
    (Subalgebra.equivOfEq _ _
      (TauCeti.GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra K).symm).toRingEquiv

end Bridges

/-! ### Negative witnesses for ring monogenicity -/

section NegativeWitnesses

private theorem mem_adjoin_int_iff {O : Type*} [CommRing O] {α x : O} :
    x ∈ Algebra.adjoin ℤ ({α} : Set O) ↔ ∃ f : ℤ[X], Polynomial.aeval α f = x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]

/-- The element `2` is not a monogenizer of `ℤ[X]`, demonstrating that not every element of a
monogenic ring is a monogenizer. -/
theorem not_isRingMonogenizer_two_int : ¬ IsRingMonogenizer (2 : ℤ[X]) := by
  intro h
  have hX : (X : ℤ[X]) ∈ Algebra.adjoin ℤ ({(2 : ℤ[X])} : Set ℤ[X]) := by
    have htop : Algebra.adjoin ℤ ({(2 : ℤ[X])} : Set ℤ[X]) = ⊤ := isRingMonogenizer_def.mp h
    exact htop ▸ Algebra.mem_top
  obtain ⟨f, hf⟩ := mem_adjoin_int_iff.mp hX
  have hconst : Polynomial.aeval (2 : ℤ[X]) f = C (f.eval 2) := by
    have hC := Polynomial.aeval_algHom_apply (Polynomial.CAlgHom (R := ℤ)) (2 : ℤ) f
    have h2 : Polynomial.CAlgHom (R := ℤ) (2 : ℤ) = (2 : ℤ[X]) := by simp
    have hev : Polynomial.aeval (2 : ℤ) f = f.eval 2 := by
      rw [Polynomial.aeval_def, Algebra.algebraMap_self]
      rfl
    rw [← h2, ← hev]
    exact hC
  have hdeg : (X : ℤ[X]).natDegree = 0 := by
    calc
      (X : ℤ[X]).natDegree = (Polynomial.aeval (2 : ℤ[X]) f).natDegree :=
        congrArg Polynomial.natDegree hf.symm
      _ = (C (f.eval 2)).natDegree := congrArg Polynomial.natDegree hconst
      _ = 0 := natDegree_C _
  rw [natDegree_X] at hdeg
  exact one_ne_zero hdeg

/-- The triple product `ℤ × ℤ × ℤ` is not a monogenic ring: any candidate generator
`(a, b, c)` would have pairwise differences `a - b`, `b - c`, `c - a` all dividing `1`, which is
impossible since their sum is `0`. -/
theorem not_isMonogenicRing_int_triple : ¬ IsMonogenicRing (ℤ × ℤ × ℤ) := by
  rintro ⟨⟨a, b, c⟩, h⟩
  have htop :
      Algebra.adjoin ℤ ({((a, b, c) : ℤ × ℤ × ℤ)} : Set (ℤ × ℤ × ℤ)) = ⊤ :=
    isRingMonogenizer_def.mp h
  have h1 : ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∈
      Algebra.adjoin ℤ ({((a, b, c) : ℤ × ℤ × ℤ)} : Set (ℤ × ℤ × ℤ)) :=
    htop ▸ Algebra.mem_top
  have h2 : ((0 : ℤ), (1 : ℤ), (0 : ℤ)) ∈
      Algebra.adjoin ℤ ({((a, b, c) : ℤ × ℤ × ℤ)} : Set (ℤ × ℤ × ℤ)) :=
    htop ▸ Algebra.mem_top
  have h3 : ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∈
      Algebra.adjoin ℤ ({((a, b, c) : ℤ × ℤ × ℤ)} : Set (ℤ × ℤ × ℤ)) :=
    htop ▸ Algebra.mem_top
  obtain ⟨f₁, hf₁⟩ := mem_adjoin_int_iff.mp h1
  obtain ⟨f₂, hf₂⟩ := mem_adjoin_int_iff.mp h2
  obtain ⟨f₃, hf₃⟩ := mem_adjoin_int_iff.mp h3
  have aeval_int (z : ℤ) (f : ℤ[X]) : Polynomial.aeval z f = f.eval z := by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have eval_fst (f : ℤ[X]) : (Polynomial.aeval (a, b, c) f).1 = f.eval a := by
    have hmap := Polynomial.aeval_algHom_apply (AlgHom.fst ℤ ℤ (ℤ × ℤ)) (a, b, c) f
    exact hmap.symm.trans (aeval_int a f)
  have eval_snd_fst (f : ℤ[X]) : (Polynomial.aeval (a, b, c) f).2.1 = f.eval b := by
    have hmap := Polynomial.aeval_algHom_apply
      ((AlgHom.fst ℤ ℤ ℤ).comp (AlgHom.snd ℤ ℤ (ℤ × ℤ))) (a, b, c) f
    exact hmap.symm.trans (aeval_int b f)
  have eval_snd_snd (f : ℤ[X]) : (Polynomial.aeval (a, b, c) f).2.2 = f.eval c := by
    have hmap := Polynomial.aeval_algHom_apply
      ((AlgHom.snd ℤ ℤ ℤ).comp (AlgHom.snd ℤ ℤ (ℤ × ℤ))) (a, b, c) f
    exact hmap.symm.trans (aeval_int c f)
  have hab : (a - b) ∣ 1 := by
    have hdvd := sub_dvd_eval_sub a b f₁
    have hfa : f₁.eval a = 1 := (eval_fst f₁).symm.trans (congrArg Prod.fst hf₁)
    have hfb : f₁.eval b = 0 :=
      (eval_snd_fst f₁).symm.trans (congrArg (fun p ↦ p.2.1) hf₁)
    rwa [hfa, hfb, sub_zero] at hdvd
  have hbc : (b - c) ∣ 1 := by
    have hdvd := sub_dvd_eval_sub b c f₂
    have hfb : f₂.eval b = 1 :=
      (eval_snd_fst f₂).symm.trans (congrArg (fun p ↦ p.2.1) hf₂)
    have hfc : f₂.eval c = 0 :=
      (eval_snd_snd f₂).symm.trans (congrArg (fun p ↦ p.2.2) hf₂)
    rwa [hfb, hfc, sub_zero] at hdvd
  have hca : (c - a) ∣ 1 := by
    have hdvd := sub_dvd_eval_sub c a f₃
    have hfc : f₃.eval c = 1 :=
      (eval_snd_snd f₃).symm.trans (congrArg (fun p ↦ p.2.2) hf₃)
    have hfa : f₃.eval a = 0 := (eval_fst f₃).symm.trans (congrArg Prod.fst hf₃)
    rwa [hfc, hfa, sub_zero] at hdvd
  have hab' : a - b = 1 ∨ a - b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hab)
  have hbc' : b - c = 1 ∨ b - c = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hbc)
  have hca' : c - a = 1 ∨ c - a = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hca)
  omega

end NegativeWitnesses

end PaperLib.NumberField

/-! ### Canonical power-basis and minimal-polynomial extraction for number-field orders -/

namespace PaperLib.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]

/-- An order `O` in a number field `K` is **monogenic** if it is generated by a single element
as a `ℤ`-algebra. -/
def IsMonogenic (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) : Prop :=
  PaperLib.NumberField.IsMonogenicRing O.toSubalgebra

/-- The defining characterization of `PaperLib.NumberFieldOrder.IsMonogenic`. -/
theorem isMonogenic_def (O : TauCeti.GlobalNumberFields.NumberFieldOrder K) :
    IsMonogenic O ↔ PaperLib.NumberField.IsMonogenicRing O.toSubalgebra :=
  Iff.rfl

section Monogenizer

variable (O : TauCeti.GlobalNumberFields.NumberFieldOrder K)

/-- Any monogenizer `ξ` of an order `O` in a number field `K` generates `K` as a `ℚ`-algebra. -/
theorem adjoin_rat_eq_top_of_isRingMonogenizer (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    Algebra.adjoin ℚ ({(ξ : K)} : Set K) = ⊤ := by
  rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ IsAlgebraic.of_finite ℚ x)]
  exact TauCeti.IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top
    (R := ℤ) (S := O.toSubalgebra) (K := ℚ) (L := K)
    (PaperLib.NumberField.isRingMonogenizer_def.mp hξ)

/-- The canonical `TauCeti.NumberField.IntegralPrimitiveElement K` attached to a monogenizer
`ξ` of an order `O`. -/
noncomputable def integralPrimitiveElementOfMonogenizer (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨⟨(ξ : K), O.le_ringOfIntegers ξ.property⟩, adjoin_rat_eq_top_of_isRingMonogenizer O ξ hξ⟩

/-- The underlying element of `K` of `integralPrimitiveElementOfMonogenizer` is `ξ`. -/
@[simp]
theorem coe_integralPrimitiveElementOfMonogenizer (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    ((integralPrimitiveElementOfMonogenizer O ξ hξ).val : K) = (ξ : K) := by
  rfl

/-- Inside `𝓞 K`, the subalgebra generated by `integralPrimitiveElementOfMonogenizer` equals
`O.toRingOfIntegers`. -/
theorem adjoin_integralPrimitiveElementOfMonogenizer_eq_toRingOfIntegers (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    (integralPrimitiveElementOfMonogenizer O ξ hξ).adjoin = O.toRingOfIntegers := by
  rw [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact O.mem_toRingOfIntegers.mpr ξ.property
  · intro x hx
    have htop : Algebra.adjoin ℤ ({ξ} : Set O.toSubalgebra) = ⊤ :=
      PaperLib.NumberField.isRingMonogenizer_def.mp hξ
    have hxmem : (x : K) ∈ O.toSubalgebra := O.mem_toRingOfIntegers.mp hx
    have hxO : (⟨(x : K), hxmem⟩ : O.toSubalgebra) ∈
        Algebra.adjoin ℤ ({ξ} : Set O.toSubalgebra) :=
      htop ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hxO
    obtain ⟨f, hf⟩ := hxO
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    refine ⟨f, ?_⟩
    apply Subtype.ext
    have h1 :
        (((Polynomial.aeval (integralPrimitiveElementOfMonogenizer O ξ hξ).val f : 𝓞 K) : K)) =
        Polynomial.aeval (ξ : K) f := by
      have hmap := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
        (integralPrimitiveElementOfMonogenizer O ξ hξ).val f
      exact hmap.symm
    have h2 : (((Polynomial.aeval ξ f : O.toSubalgebra) : K)) = Polynomial.aeval (ξ : K) f := by
      have hmap := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ O.toSubalgebra K) ξ f
      exact hmap.symm
    have h3 : (((Polynomial.aeval ξ f : O.toSubalgebra) : K)) = (x : K) :=
      congrArg Subtype.val hf
    exact h1.trans (h2.symm.trans h3)

/-- The index `[𝓞 K : O]` of a monogenic order equals the index of any of its monogenizers as an
integral primitive element. -/
theorem index_eq_integralPrimitiveElement_index (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    O.index = (integralPrimitiveElementOfMonogenizer O ξ hξ).index := by
  rw [TauCeti.GlobalNumberFields.NumberFieldOrder.index_def,
    TauCeti.NumberField.IntegralPrimitiveElement.index_def,
    adjoin_integralPrimitiveElementOfMonogenizer_eq_toRingOfIntegers O ξ hξ]

/-- The minimal polynomial over `ℤ` of a monogenizer of `O` has degree `[K : ℚ]`. -/
theorem minpoly_monogenizer_natDegree (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    (minpoly ℤ (integralPrimitiveElementOfMonogenizer O ξ hξ).val).natDegree =
      Module.finrank ℚ K := by
  let θ := integralPrimitiveElementOfMonogenizer O ξ hξ
  have hθ : IntermediateField.adjoin ℚ ({(θ.val : K)} : Set K) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr θ.property
  calc
    (minpoly ℤ θ.val).natDegree
        = (minpoly ℚ (θ.val : K)).natDegree := by
          rw [_root_.NumberField.RingOfIntegers.minpoly_rat_coe,
            (minpoly.monic θ.val.isIntegral).natDegree_map]
    _ = Module.finrank ℚ K :=
          (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ.val : K)).mp hθ

/-- The minimal polynomial over `ℤ` of a monogenizer of `O` has discriminant equal to
`O.discr`. -/
theorem minpoly_monogenizer_discr_eq_discr (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    (minpoly ℤ (integralPrimitiveElementOfMonogenizer O ξ hξ).val).discr = O.discr := by
  rw [TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr,
    ← index_eq_integralPrimitiveElement_index O ξ hξ, O.discr_eq_index_sq_mul]

/-- The minimal polynomial over `ℤ` of `ξ` inside `O.toSubalgebra` equals that of its image in
`𝓞 K`. -/
theorem minpoly_monogenizer_eq_minpoly (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    minpoly ℤ (integralPrimitiveElementOfMonogenizer O ξ hξ).val = minpoly ℤ ξ := by
  have h1 : minpoly ℤ (ξ : K) = minpoly ℤ (integralPrimitiveElementOfMonogenizer O ξ hξ).val :=
    minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K) Subtype.coe_injective
      (integralPrimitiveElementOfMonogenizer O ξ hξ).val
  have h2 : minpoly ℤ (ξ : K) = minpoly ℤ ξ :=
    minpoly.algebraMap_eq (A := ℤ) (B := O.toSubalgebra) (B' := K) Subtype.coe_injective ξ
  exact h1.symm.trans h2

/-- Evaluating the minimal polynomial of `integralPrimitiveElementOfMonogenizer` at `ξ` in
`O.toSubalgebra` gives `0`. -/
theorem aeval_minpoly_monogenizer_eq_zero (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    Polynomial.aeval ξ (minpoly ℤ (integralPrimitiveElementOfMonogenizer O ξ hξ).val) = 0 := by
  rw [minpoly_monogenizer_eq_minpoly O ξ hξ]
  exact minpoly.aeval ℤ ξ

/-- The canonical `ℤ`-power basis `1, ξ, …, ξ ^ ([K : ℚ] - 1)` of a monogenic order `O`. -/
noncomputable def powerBasisOfMonogenizer (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) :
    Module.Basis (Fin (Module.finrank ℚ K)) ℤ O.toSubalgebra :=
  (PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℤ ξ)
      (PaperLib.NumberField.isRingMonogenizer_def.mp hξ)).basis.reindex
    (finCongr <| by
      rw [PowerBasis.ofAdjoinEqTop'_dim, ← minpoly_monogenizer_eq_minpoly O ξ hξ,
        minpoly_monogenizer_natDegree O ξ hξ])

/-- The `k`-th element of `powerBasisOfMonogenizer` is `ξ ^ k`. -/
@[simp]
theorem powerBasisOfMonogenizer_apply (ξ : O.toSubalgebra)
    (hξ : PaperLib.NumberField.IsRingMonogenizer ξ) (k : Fin (Module.finrank ℚ K)) :
    powerBasisOfMonogenizer O ξ hξ k = ξ ^ (k : ℕ) := by
  rw [powerBasisOfMonogenizer, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    PowerBasis.ofAdjoinEqTop'_gen, finCongr_symm, finCongr_apply, Fin.val_cast]

end Monogenizer

/-! ### Quartic specialization -/

/-- A monogenic order `O` in a quartic number field `K` admits a `ℤ`-power basis
`1, ξ, ξ ^ 2, ξ ^ 3` where `ξ` satisfies a monic quartic integer relation whose polynomial
discriminant equals `O.discr`. -/
theorem exists_quartic_powerBasis_of_isMonogenic
    (O : TauCeti.GlobalNumberFields.NumberFieldOrder K)
    (hdeg : Module.finrank ℚ K = 4) (hmono : IsMonogenic O) :
    ∃ (b : Module.Basis (Fin 4) ℤ O.toSubalgebra) (ξ : O.toSubalgebra)
      (a₁ a₂ a₃ a₄ : ℤ),
      (∀ k : Fin 4, b k = ξ ^ (k : ℕ)) ∧
      ξ ^ 4 + a₁ • ξ ^ 3 + a₂ • ξ ^ 2 + a₃ • ξ + (a₄ : O.toSubalgebra) = 0 ∧
      (X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄ : ℤ[X]).discr = O.discr := by
  rcases hmono with ⟨ξ, hξ⟩
  let θ := integralPrimitiveElementOfMonogenizer O ξ hξ
  let p : ℤ[X] := minpoly ℤ θ.val
  have hp_monic : p.Monic := minpoly.monic θ.val.isIntegral
  have hp_deg : p.natDegree = 4 := (minpoly_monogenizer_natDegree O ξ hξ).trans hdeg
  have hp_eq : p = X ^ 4 + C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 1) * X + C (p.coeff 0) := by
    have hcoeff4 : p.coeff 4 = 1 := by
      rw [← hp_deg]
      exact hp_monic.leadingCoeff
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hp_deg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, hcoeff4, map_one, one_mul]
    ring
  refine ⟨(powerBasisOfMonogenizer O ξ hξ).reindex (finCongr hdeg), ξ,
    p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0, ?_, ?_, ?_⟩
  · intro k
    simp [powerBasisOfMonogenizer_apply]
  · have haeval : Polynomial.aeval ξ p = 0 := aeval_minpoly_monogenizer_eq_zero O ξ hξ
    rw [hp_eq] at haeval
    simpa [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.smul_def, mul_comm] using haeval
  · rw [← hp_eq]
    exact minpoly_monogenizer_discr_eq_discr O ξ hξ

/-! ### Positive witnesses -/

/-- The maximal order of `ℚ` is monogenic. -/
theorem isMonogenic_maximalNumberFieldOrder_rat :
    IsMonogenic (TauCeti.GlobalNumberFields.maximalNumberFieldOrder ℚ) :=
  (PaperLib.NumberField.isMonogenic_iff_isMonogenicRing_maximalOrder (K := ℚ)).mp
    TauCeti.NumberField.isMonogenic_rat

/-- The maximal order of any quadratic number field is monogenic. -/
theorem isMonogenic_maximalNumberFieldOrder_of_quadratic {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) :
    IsMonogenic (TauCeti.GlobalNumberFields.maximalNumberFieldOrder K) :=
  (PaperLib.NumberField.isMonogenic_iff_isMonogenicRing_maximalOrder (K := K)).mp
    (TauCeti.NumberField.isMonogenic_of_quadratic hmin hgen hsf)

end PaperLib.NumberFieldOrder
