/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import Mathlib.SetTheory.Cardinal.Defs

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Baer–Levi Semigroups

This module constructs the Baer–Levi semigroup $\mathcal{BL}(X)$ on a type $X$ as the subsemigroup
`Semigroup.baerLeviSubsemigroup X` of the right transformation monoid `Semigroup.EndRight X`
(`(Function.End X)ᵐᵒᵖ`, in diagram order `(a * b).unop x = b.unop (a.unop x)`) consisting of
injective self-maps $f : X \to X$ whose complement $X \setminus \mathrm{range}(f)$ has
cardinality $|X|$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Carrier and semigroup structure**: `Semigroup.baerLeviSubsemigroup X` and
   `Semigroup.BaerLevi X`, with unconditional closure under diagram-order composition for all $X$,
   plus `ext`, `apply_mul`, `injective`, and `mk_compl_range` API.
2. **Structure over infinite sets (`[Infinite X]`)**: nonemptiness, nontriviality, right simplicity
   (`Semigroup.BaerLevi.isRightSimple`), absence of idempotents
   (`Semigroup.BaerLevi.not_exists_isIdempotentElem`, requiring only `[Nonempty X]`), and failure
   of left simplicity (`Semigroup.BaerLevi.not_isLeftSimple`).
3. **Constructive witness on $\mathbb{N}$**: `Semigroup.BaerLevi.evenShift` and
   `Semigroup.BaerLevi.oddShift` on `Semigroup.BaerLevi ℕ`, witnessing `IsRightSimple`,
   absence of idempotents, and failure of `IsLeftSimple`.

## Main definitions

* `Semigroup.baerLeviSubsemigroup`: subsemigroup of `Semigroup.EndRight X` of injective self-maps
  with full-cardinality range complement.
* `Semigroup.BaerLevi`: type alias for `Semigroup.baerLeviSubsemigroup X`.
* `Semigroup.BaerLevi.mk'`: constructor from an injective map `f : X → X` with full-cardinality
  complement.
* `Semigroup.BaerLevi.evenShift`, `Semigroup.BaerLevi.oddShift`: explicit even and odd shift
  transformations in `Semigroup.BaerLevi ℕ`.

## Main results

* `Semigroup.baerLeviSubsemigroup_def`, `Semigroup.mem_baerLeviSubsemigroup_iff`: membership
  characterization for `Semigroup.baerLeviSubsemigroup X`.
* `Semigroup.BaerLevi.mk'_apply`, `Semigroup.BaerLevi.ext`, `Semigroup.BaerLevi.apply_mul`,
  `Semigroup.BaerLevi.injective`, `Semigroup.BaerLevi.mk_compl_range`: core API for
  `Semigroup.BaerLevi X`.
* `Semigroup.BaerLevi.instNonempty`, `Semigroup.BaerLevi.instNontrivial`: nonemptiness and
  nontriviality of `Semigroup.BaerLevi X` for `[Infinite X]`.
* `Semigroup.BaerLevi.isRightSimple`, `Semigroup.BaerLevi.not_isLeftSimple`: right simplicity and
  failure of left simplicity for `[Infinite X]`.
* `Semigroup.BaerLevi.not_exists_isIdempotentElem`: absence of idempotents for `[Nonempty X]`.
* `Semigroup.BaerLevi.evenShift_apply`, `Semigroup.BaerLevi.oddShift_apply`,
  `Semigroup.BaerLevi.evenShift_ne_oddShift`, `Semigroup.BaerLevi.witness_baerLevi_nat`:
  explicit concrete witness on `ℕ`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Oxford University Press, ISBN 0-19-851194-9.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. II (1967),
  Mathematical Surveys 7, American Mathematical Society, Ch. 8.
* Craig Miller, *The $\mathcal{R}$-height of semigroups and their bi-ideals*, arXiv:2204.03377
  (2022) (source licensed under CC BY 4.0).

## Tags

Baer-Levi semigroup, right simple semigroup, idempotent-free semigroup, transformation semigroup
-/

public section

namespace Semigroup

/-! ### 1. Carrier and Semigroup Structure -/

/-- The Baer–Levi subsemigroup $\mathcal{BL}(X) \le \mathrm{End}(X)^{\mathrm{op}}$ of injective
self-maps $f : X \to X$ satisfying $|X \setminus \mathrm{range}(f)| = |X|$. -/
@[expose] def baerLeviSubsemigroup (X : Type*) : Subsemigroup (EndRight X) where
  carrier :=
    {f : EndRight X |
      Function.Injective f.unop ∧ Cardinal.mk ↑(Set.range f.unop)ᶜ = Cardinal.mk X}
  mul_mem' {a b} ha hb := by
    refine ⟨hb.1.comp ha.1, le_antisymm (Cardinal.mk_subtype_le _) ?_⟩
    rw [← hb.2]
    exact Cardinal.mk_le_mk_of_subset fun y hy ⟨x, hx⟩ ↦ hy ⟨a.unop x, hx⟩

/-- Definitional unfolding of `Semigroup.baerLeviSubsemigroup`. -/
lemma baerLeviSubsemigroup_def (X : Type*) :
    (baerLeviSubsemigroup X : Set (EndRight X)) =
      {f : EndRight X |
        Function.Injective f.unop ∧ Cardinal.mk ↑(Set.range f.unop)ᶜ = Cardinal.mk X} := rfl

/-- Membership characterization for `Semigroup.baerLeviSubsemigroup`. -/
@[simp, grind =] theorem mem_baerLeviSubsemigroup_iff {X : Type*} {f : EndRight X} :
    f ∈ baerLeviSubsemigroup X ↔
      Function.Injective f.unop ∧ Cardinal.mk ↑(Set.range f.unop)ᶜ = Cardinal.mk X := Iff.rfl

/-- Type alias for the Baer–Levi semigroup $\mathcal{BL}(X)$. -/
abbrev BaerLevi (X : Type*) : Type _ := baerLeviSubsemigroup X

namespace BaerLevi

section BasicAPI

variable {X : Type*}

/-- Construct an element of `BaerLevi X` from an injective map with full-cardinality complement. -/
@[expose] def mk' (f : X → X) (hinj : Function.Injective f)
    (hcard : Cardinal.mk ↑(Set.range f)ᶜ = Cardinal.mk X) : BaerLevi X :=
  ⟨EndRight.of X f, hinj, hcard⟩

/-- Evaluation of `Semigroup.BaerLevi.mk'`. -/
@[simp, grind =] theorem mk'_apply (f : X → X) (hinj : Function.Injective f)
    (hcard : Cardinal.mk ↑(Set.range f)ᶜ = Cardinal.mk X) (x : X) :
    (mk' f hinj hcard).val.unop x = f x := rfl

/-- Extensionality for `Semigroup.BaerLevi X`: elements agreeing pointwise on `X` are equal. -/
@[ext] theorem ext {a b : BaerLevi X} (h : ∀ x : X, a.val.unop x = b.val.unop x) : a = b :=
  Subtype.ext (EndRight.ext h)

/-- Multiplication in `BaerLevi X` acts in diagram order:
`(a * b).1.unop x = b.1.unop (a.1.unop x)`. -/
@[simp, grind =] theorem apply_mul (a b : BaerLevi X) (x : X) :
    (a * b).val.unop x = b.val.unop (a.val.unop x) := rfl

/-- Underlying map injectivity for elements of `Semigroup.BaerLevi X`. -/
theorem injective (a : BaerLevi X) : Function.Injective a.val.unop := a.property.1

/-- Range-complement cardinality equality for elements of `Semigroup.BaerLevi X`. -/
theorem mk_compl_range (a : BaerLevi X) :
    Cardinal.mk ↑(Set.range a.val.unop)ᶜ = Cardinal.mk X := a.property.2

end BasicAPI

/-! ### 2. Right Simplicity, No Idempotents, and Infinite Witnesses -/

section InfiniteStructure

variable {X : Type*} [Infinite X]

private lemma nonempty_equiv_sum_self : Nonempty (X ≃ X ⊕ X) := by
  refine Cardinal.eq.mp ?_
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]

omit [Infinite X] in
private def equivBranch (e : X ≃ X ⊕ X) (ι₁ ι₂ : X → X ⊕ X)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : X, ι₁ x ≠ ι₂ y) : BaerLevi X :=
  mk' (fun x ↦ e.symm (ι₁ x)) (fun _ _ h ↦ h₁ (e.symm.injective h)) <|
    le_antisymm (Cardinal.mk_subtype_le _) <|
      Cardinal.mk_le_of_injective
        (f := fun x : X ↦ ⟨e.symm (ι₂ x), fun ⟨y, hy⟩ ↦ hdisj y x (e.symm.injective hy)⟩)
        fun _ _ h ↦ h₂ (e.symm.injective (congrArg Subtype.val h))

omit [Infinite X] in
private def equivInl (e : X ≃ X ⊕ X) : BaerLevi X :=
  equivBranch e Sum.inl Sum.inr (fun _ _ ↦ Sum.inl.inj) (fun _ _ ↦ Sum.inr.inj)
    (fun _ _ h ↦ by cases h)

omit [Infinite X] in
private def equivInr (e : X ≃ X ⊕ X) : BaerLevi X :=
  equivBranch e Sum.inr Sum.inl (fun _ _ ↦ Sum.inr.inj) (fun _ _ ↦ Sum.inl.inj)
    (fun _ _ h ↦ by cases h)

/-- Every Baer–Levi semigroup on an infinite set `X` is nonempty. -/
noncomputable instance instNonempty : Nonempty (BaerLevi X) :=
  ⟨equivInl (Classical.choice nonempty_equiv_sum_self)⟩

/-- Every Baer–Levi semigroup on an infinite set `X` is nontrivial. -/
noncomputable instance instNontrivial : Nontrivial (BaerLevi X) :=
  let e : X ≃ X ⊕ X := Classical.choice nonempty_equiv_sum_self
  ⟨⟨equivInl e, equivInr e, fun h ↦ by
    have x₀ : X := Classical.arbitrary X
    have h0 := congrArg (fun u : BaerLevi X ↦ u.val.unop x₀) h
    change e.symm (Sum.inl x₀) = e.symm (Sum.inr x₀) at h0
    cases e.symm.injective h0⟩⟩

/-- Every Baer–Levi semigroup on an infinite set `X` is right simple. -/
theorem isRightSimple : IsRightSimple (BaerLevi X) := by
  classical
  refine isRightSimple_iff_forall_exists_mul.mpr fun a b ↦ ?_
  -- Step 1: Choose bijections routing `(Set.range a.1.unop)ᶜ` into half of `(Set.range b.1.unop)ᶜ`.
  let e₂ : X ≃ X ⊕ X := Classical.choice nonempty_equiv_sum_self
  let eA : ↑(Set.range a.val.unop)ᶜ ≃ X := Classical.choice (Cardinal.eq.mp a.mk_compl_range)
  let eB : X ≃ ↑(Set.range b.val.unop)ᶜ :=
    (Classical.choice (Cardinal.eq.mp b.mk_compl_range)).symm
  let φ : ↑(Set.range a.val.unop)ᶜ → ↑(Set.range b.val.unop)ᶜ :=
    fun y ↦ eB (e₂.symm (Sum.inl (eA y)))
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦
    eA.injective (Sum.inl.inj (e₂.symm.injective (eB.injective h)))
  -- Step 2: Patch `b.1.unop ∘ a.1.unop⁻¹` on `Set.range a.1.unop` with `φ` off it, and prove
  -- injectivity.
  let γ : X → X := fun y ↦
    if hy : y ∈ Set.range a.val.unop then b.val.unop (Classical.choose hy) else (φ ⟨y, hy⟩).val
  have hγ_mem {z : X} : γ (a.val.unop z) = b.val.unop z := by
    have hz : a.val.unop z ∈ Set.range a.val.unop := ⟨z, rfl⟩
    change (if hy : a.val.unop z ∈ Set.range a.val.unop then b.val.unop (Classical.choose hy)
      else (φ ⟨a.val.unop z, hy⟩).val) = b.val.unop z
    rw [dite_eq_left hz]
    exact congrArg b.val.unop (a.injective (Classical.choose_spec hz))
  have hγ_not_mem {y : X} (hy : y ∉ Set.range a.val.unop) : γ y = (φ ⟨y, hy⟩).val :=
    dite_eq_right hy
  have hγ_inj : Function.Injective γ := fun y₁ y₂ heq ↦ by
    by_cases h₁ : y₁ ∈ Set.range a.val.unop <;> by_cases h₂ : y₂ ∈ Set.range a.val.unop
    · obtain ⟨z₁, rfl⟩ := h₁
      obtain ⟨z₂, rfl⟩ := h₂
      rw [hγ_mem, hγ_mem] at heq
      exact congrArg a.val.unop (b.injective heq)
    · rw [hγ_not_mem h₂] at heq
      exact False.elim ((φ ⟨y₂, h₂⟩).property ⟨Classical.choose h₁,
        (dite_eq_left h₁).symm.trans heq⟩)
    · rw [hγ_not_mem h₁] at heq
      exact False.elim ((φ ⟨y₁, h₁⟩).property ⟨Classical.choose h₂,
        ((dite_eq_left h₂).symm.trans heq.symm)⟩)
    · rw [hγ_not_mem h₁, hγ_not_mem h₂] at heq
      exact congrArg Subtype.val (hφ_inj (Subtype.ext heq))
  -- Step 3: Reserve the complementary `Sum.inr` branch of `e₂` inside `(Set.range γ)ᶜ` and verify
  -- `a * mk' γ = b`.
  have hγ_card : Cardinal.mk ↑(Set.range γ)ᶜ = Cardinal.mk X := by
    refine le_antisymm (Cardinal.mk_subtype_le _) ?_
    let ι : X → ↑(Set.range γ)ᶜ := fun x ↦ ⟨(eB (e₂.symm (Sum.inr x))).val, by
      rintro ⟨y, hy⟩
      by_cases hyr : y ∈ Set.range a.val.unop
      · exact (eB (e₂.symm (Sum.inr x))).property ⟨Classical.choose hyr,
          (dite_eq_left hyr).symm.trans hy⟩
      · rw [hγ_not_mem hyr] at hy
        cases e₂.symm.injective (eB.injective (Subtype.ext hy))⟩
    refine Cardinal.mk_le_of_injective (f := ι) fun x₁ x₂ h ↦ ?_
    have hsub : (ι x₁).val = (ι x₂).val := congrArg Subtype.val h
    exact Sum.inr.inj (e₂.symm.injective (eB.injective (Subtype.ext hsub)))
  exact ⟨mk' γ hγ_inj hγ_card, ext fun _ ↦ hγ_mem⟩

omit [Infinite X] in
/-- A Baer–Levi semigroup on a nonempty set `X` has no idempotent elements. -/
theorem not_exists_isIdempotentElem [Nonempty X] :
    ¬ ∃ e : BaerLevi X, IsIdempotentElem e := by
  rintro ⟨e, he⟩
  have hid : ∀ x : X, e.val.unop x = x := fun x ↦
    e.injective (congrArg (fun u : BaerLevi X ↦ u.val.unop x) he.eq)
  have hcompl : (Set.range e.val.unop)ᶜ = ∅ := by
    ext x
    exact ⟨fun hx ↦ hx ⟨x, hid x⟩, False.elim⟩
  have hzero : Cardinal.mk X = 0 := by
    rw [← e.mk_compl_range, hcompl, Cardinal.mk_eq_zero]
  exact Cardinal.mk_ne_zero X hzero

/-- No Baer–Levi semigroup on an infinite set `X` is left simple. -/
theorem not_isLeftSimple : ¬ IsLeftSimple (BaerLevi X) := by
  intro hL
  let e : X ≃ X ⊕ X := Classical.choice nonempty_equiv_sum_self
  obtain ⟨c, hc⟩ := isLeftSimple_iff_forall_exists_mul.mp hL (equivInl e) (equivInr e)
  have x₀ : X := Classical.arbitrary X
  have hx := congrArg (fun u : BaerLevi X ↦ u.val.unop x₀) hc
  change e.symm (Sum.inl (c.val.unop x₀)) = e.symm (Sum.inr x₀) at hx
  cases e.symm.injective hx

end InfiniteStructure

/-! ### 3. Constructive Witness on `ℕ` -/

section NatWitness

/-- The even-shift transformation $n \mapsto 2 n$ in `BaerLevi ℕ`. -/
@[expose] def evenShift : BaerLevi ℕ :=
  mk' (fun n ↦ 2 * n) (fun x y h ↦ by dsimp only at h; omega) <|
    Cardinal.mk_congr <| Equiv.symm
      { toFun := fun n ↦ ⟨2 * n + 1, fun ⟨k, hk⟩ ↦ by dsimp only at hk; omega⟩
        invFun := fun y ↦ (y.val - 1) / 2
        left_inv := fun n ↦ by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <| by
          have hnot : ¬ ∃ k : ℕ, 2 * k = m := hm
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · exact absurd ⟨m / 2, by omega⟩ hnot
          · dsimp only; omega }

/-- The odd-shift transformation $n \mapsto 2 n + 1$ in `BaerLevi ℕ`. -/
@[expose] def oddShift : BaerLevi ℕ :=
  mk' (fun n ↦ 2 * n + 1) (fun x y h ↦ by dsimp only at h; omega) <|
    Cardinal.mk_congr <| Equiv.symm
      { toFun := fun n ↦ ⟨2 * n, fun ⟨k, hk⟩ ↦ by dsimp only at hk; omega⟩
        invFun := fun y ↦ y.val / 2
        left_inv := fun n ↦ by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <| by
          have hnot : ¬ ∃ k : ℕ, 2 * k + 1 = m := hm
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · dsimp only; omega
          · exact absurd ⟨m / 2, by omega⟩ hnot }

/-- Evaluation of `Semigroup.BaerLevi.evenShift`. -/
@[simp, grind =] theorem evenShift_apply (n : ℕ) : evenShift.val.unop n = 2 * n := rfl

/-- Evaluation of `Semigroup.BaerLevi.oddShift`. -/
@[simp, grind =] theorem oddShift_apply (n : ℕ) : oddShift.val.unop n = 2 * n + 1 := rfl

/-- `evenShift` and `oddShift` are distinct elements of `BaerLevi ℕ`. -/
theorem evenShift_ne_oddShift : evenShift ≠ oddShift := fun h ↦ by
  have h0 := congrArg (fun u : BaerLevi ℕ ↦ u.val.unop 0) h
  rw [evenShift_apply, oddShift_apply] at h0
  omega

/-- `BaerLevi ℕ` is a concrete nontrivial, right simple semigroup with no idempotent elements. -/
theorem witness_baerLevi_nat :
    Nonempty (BaerLevi ℕ) ∧ Nontrivial (BaerLevi ℕ) ∧
      IsRightSimple (BaerLevi ℕ) ∧ (¬ ∃ e : BaerLevi ℕ, IsIdempotentElem e) ∧
      ¬ IsLeftSimple (BaerLevi ℕ) :=
  ⟨⟨evenShift⟩, ⟨⟨evenShift, oddShift, evenShift_ne_oddShift⟩⟩,
    isRightSimple, not_exists_isIdempotentElem, not_isLeftSimple⟩

end NatWitness

end BaerLevi

end Semigroup
