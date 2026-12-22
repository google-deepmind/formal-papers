/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Inseparable
public import TauCeti.Computability.Jump.Basic

import PaperLib.Computability.TuringDegree.PostHierarchy
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Arithmetical Inseparability, Relativized Diagonal Fibers, and Partial-Function Totalization

This module develops set separation, $\Delta^0_n(Z)$-inseparability in the relativized arithmetical
hierarchy, invariance under finite symmetric differences, Kleene's theorem on $\Delta^0_{n+1}(Z)$-
inseparable disjoint $\Sigma^0_{n+1}(Z)$ pairs via relativized diagonal fibers, and totalization
of partial oracle-recursive functions using the halting set or the Turing jump. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `Set.Separates`: set separation (`A ⊆ S` and `S ⊆ Bᶜ`).
- `Set.IsDeltaInseparable`: $\Delta^0_n(Z)$-inseparability of disjoint sets on a `Primcodable`
  type.
- `Computability.diagonalFiberIn`: the relativized diagonal output fiber
  $\{e \mid \varphi_e^W(e)\downarrow = b\}$.
- `RecursiveIn.totalize`: totalization of a partial function `f : α →. β` by a fallback value
  outside its halting domain.

## Main results

- `Set.IsDeltaInseparable.symm`, `Set.IsDeltaInseparable.mono`,
  `Set.IsDeltaInseparable.anti_level`, `Set.IsDeltaInseparable.anti_oracle`: symmetry,
  monotonicity, and level/oracle antitonicity of $\Delta^0_n(Z)$-inseparability.
- `Set.isDeltaInseparable_empty_one_iff_computablyInseparable`,
  `Set.isDeltaInseparable_succ_iff_iterate_jump`: bridge to `Set.ComputablyInseparable` and
  jump-iteration reduction via Post's theorem.
- `TuringDegree.ArithmeticalHierarchy.IsDelta.of_symmDiff_finite`,
  `Set.IsDeltaInseparable.of_symmDiff_finite`, `Set.IsDeltaInseparable.infinite_left`: invariance
  under finite symmetric differences and infinitude of inseparable sets.
- `Computability.isDeltaInseparable_diagonalFiberIn`,
  `Set.exists_isSigma_disjoint_isDeltaInseparable`,
  `Set.exists_isSigma_disjoint_isDeltaInseparable_separates_isPi`: relativized diagonal
  inseparability and Kleene's arithmetical inseparability theorem at every positive level `n + 1`.
- `RecursiveIn.isSigma_one_dom`, `RecursiveIn.totalize_computableIn_dom_oracle`,
  `RecursiveIn.totalize_computableIn_jump`,
  `RecursiveIn.exists_recursiveIn_totalize_not_computableIn`: $\Sigma^0_1(Z)$ halting domains
  and totalization complexity relative to the halting oracle or `Z.jump`.

## References

- S. C. Kleene, *A symmetric form of Gödel's theorem*, Indag. Math. 12 (1950), 244–246.
- S. C. Kleene, *Arithmetical predicates and function quantifiers*, Trans. Amer. Math. Soc. 79
  (1955), 312–340, doi:10.1090/S0002-9947-1955-0070594-4.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic,
  Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-662-02460-7.
- P. Odifreddi, *Classical Recursion Theory*, North-Holland, Amsterdam, 1989,
  ISBN 978-0-444-87295-1.
- S. B. Cooper, *Computability Theory*, Chapman & Hall/CRC, Boca Raton, FL, 2004,
  ISBN 1-58488-237-9.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single
open PaperLib.ArithmeticalHierarchy

/-! ### Set separation -/

namespace Set

section Separation

variable {α : Type*}

/-- A set `S : Set α` **separates** `A` from `B` if `A ⊆ S` and `S ⊆ Bᶜ` (equivalently, `S`
contains `A` and is disjoint from `B`). -/
@[expose]
def Separates (S A B : Set α) : Prop := A ⊆ S ∧ S ⊆ Bᶜ

/-- Definitional unfolding of `Set.Separates`. -/
theorem separates_def (S A B : Set α) : S.Separates A B = (A ⊆ S ∧ S ⊆ Bᶜ) := (rfl)

/-- `S` separates `A` from `B` if and only if `A ⊆ S` and `S ⊆ Bᶜ`. -/
@[simp, grind =]
theorem separates_iff {S A B : Set α} : S.Separates A B ↔ A ⊆ S ∧ S ⊆ Bᶜ := Iff.rfl

/-- Characterization of separation via disjointness (`A ⊆ S` and `Disjoint S B`). -/
theorem separates_iff_disjoint {S A B : Set α} : S.Separates A B ↔ A ⊆ S ∧ Disjoint S B := by
  simp only [separates_iff, Set.subset_compl_iff_disjoint_right]

/-- Any two sets separated by some set `S` are disjoint. -/
theorem Separates.disjoint {S A B : Set α} (h : S.Separates A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun _ ha hb ↦ h.2 (h.1 ha) hb

/-- If `S` separates `A` from `B`, then `S` also separates any subsets `A' ⊆ A` and `B' ⊆ B`. -/
theorem Separates.mono {S A A' B B' : Set α} (h : S.Separates A B) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : S.Separates A' B' :=
  ⟨hA.trans h.1, h.2.trans (Set.compl_subset_compl.mpr hB)⟩

/-- If `S` separates `A` from `B`, then `Sᶜ` separates `B` from `A`. -/
theorem Separates.compl_symm {S A B : Set α} (h : S.Separates A B) : Sᶜ.Separates B A :=
  ⟨Set.subset_compl_comm.mp h.2, Set.compl_subset_compl.mpr h.1⟩

/-- Complementation exchanges the roles of `A` and `B` in separation. -/
theorem separates_compl_iff {S A B : Set α} : Sᶜ.Separates B A ↔ S.Separates A B :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl_symm, Separates.compl_symm⟩

/-- Construct `S.Separates A B` from `A ⊆ S` and `Disjoint S B`. -/
theorem Separates.of_subset {S A B : Set α} (hA : A ⊆ S) (hB : Disjoint S B) :
    S.Separates A B :=
  ⟨hA, hB.subset_compl_right⟩

/-- A set `A` separates itself from any set `B` disjoint from `A`. -/
theorem Separates.self_left {A B : Set α} (h : Disjoint A B) : A.Separates A B :=
  Separates.of_subset Subset.rfl h

/-- The complement `Bᶜ` separates any set `A` disjoint from `B` from `B`. -/
theorem Separates.self_compl_right {A B : Set α} (h : Disjoint A B) : Bᶜ.Separates A B :=
  ⟨h.subset_compl_right, Subset.rfl⟩

/-- Non-degenerate separation witness on `ℕ`: the even numbers separate the even multiples from the
odd numbers. -/
theorem exists_separates_nonempty :
    ∃ S A B : Set ℕ, A.Nonempty ∧ B.Nonempty ∧ S.Separates A B := by
  refine ⟨{n | Even n}, {0}, {1}, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · rintro x rfl
    exact Even.zero
  · rintro x hx rfl
    exact (by decide : ¬ Even (1 : ℕ)) hx

end Separation

/-! ### $\Delta^0_n(Z)$-inseparability -/

section DeltaInseparable

/-- Two sets `A` and `B` on a `Primcodable` type are **$\Delta^0_n(Z)$-inseparable** when they are
disjoint and no $\Delta^0_n(Z)$ set separates `A` from `B`. -/
structure IsDeltaInseparable (Z : Set ℕ) (n : ℕ) {α : Type*} [Primcodable α] (A B : Set α) :
    Prop where
  /-- Inseparable sets are disjoint. -/
  disjoint : Disjoint A B
  /-- No $\Delta^0_n(Z)$ set separates `A` from `B`. -/
  not_separates : ∀ S : Set α, IsDelta Z n (· ∈ S) → ¬ S.Separates A B

/-- Characterization of `Set.IsDeltaInseparable` as disjointness together with non-existence of a
$\Delta^0_n(Z)$ separator. -/
@[simp, grind =]
theorem isDeltaInseparable_iff {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A B : Set α} :
    IsDeltaInseparable Z n A B ↔
      Disjoint A B ∧ ∀ S : Set α, IsDelta Z n (· ∈ S) → ¬ S.Separates A B :=
  ⟨fun h ↦ ⟨h.disjoint, h.not_separates⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Definitional expansion of `Set.IsDeltaInseparable` as a conjunction. -/
theorem isDeltaInseparable_def (Z : Set ℕ) (n : ℕ) {α : Type*} [Primcodable α] (A B : Set α) :
    IsDeltaInseparable Z n A B =
      (Disjoint A B ∧ ∀ S : Set α, IsDelta Z n (· ∈ S) → ¬ S.Separates A B) :=
  propext isDeltaInseparable_iff

/-- $\Delta^0_n(Z)$-inseparability is symmetric in the two sets. -/
theorem IsDeltaInseparable.symm {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A B : Set α}
    (h : IsDeltaInseparable Z n A B) : IsDeltaInseparable Z n B A := by
  refine ⟨h.disjoint.symm, fun S hS hsep ↦ ?_⟩
  have hSc : IsDelta Z n (· ∈ Sᶜ) :=
    (isDelta_not_iff.mpr hS).of_eq fun _ ↦ (Set.mem_compl_iff S _).symm
  exact h.not_separates Sᶜ hSc hsep.compl_symm

/-- $\Delta^0_n(Z)$-inseparability does not depend on the order of the two sets. -/
theorem isDeltaInseparable_comm {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A B : Set α} :
    IsDeltaInseparable Z n A B ↔ IsDeltaInseparable Z n B A :=
  ⟨IsDeltaInseparable.symm, IsDeltaInseparable.symm⟩

/-- Disjoint supersets of $\Delta^0_n(Z)$-inseparable sets are $\Delta^0_n(Z)$-inseparable. -/
theorem IsDeltaInseparable.mono {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A A' B B' : Set α} (h : IsDeltaInseparable Z n A B) (hA : A ⊆ A') (hB : B ⊆ B')
    (hd : Disjoint A' B') : IsDeltaInseparable Z n A' B' :=
  ⟨hd, fun S hS hsep ↦ h.not_separates S hS (hsep.mono hA hB)⟩

/-- $\Delta^0_n(Z)$-inseparability is antitone in the hierarchy level `n`. -/
theorem IsDeltaInseparable.anti_level {Z : Set ℕ} {m n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z n A B) (hmn : m ≤ n) :
    IsDeltaInseparable Z m A B :=
  ⟨h.disjoint, fun S hS ↦ h.not_separates S (hS.of_le hmn)⟩

/-- $\Delta^0_n(Z)$-inseparability is antitone in the Turing degree of the oracle `Z`. -/
theorem IsDeltaInseparable.anti_oracle {Z₁ Z₂ : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z₂ n A B) (hZ : TuringReducible Z₁.oracle Z₂.oracle) :
    IsDeltaInseparable Z₁ n A B :=
  ⟨h.disjoint, fun S hS ↦ h.not_separates S (hS.mono_oracle hZ)⟩

/-- Neither set of a $\Delta^0_n(Z)$-inseparable pair belongs to $\Delta^0_n(Z)$ (left set). -/
theorem IsDeltaInseparable.not_isDelta_left {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z n A B) : ¬ IsDelta Z n (· ∈ A) :=
  fun hA ↦ h.not_separates A hA (Separates.self_left h.disjoint)

/-- Neither set of a $\Delta^0_n(Z)$-inseparable pair belongs to $\Delta^0_n(Z)$ (right set). -/
theorem IsDeltaInseparable.not_isDelta_right {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z n A B) : ¬ IsDelta Z n (· ∈ B) :=
  h.symm.not_isDelta_left

/-- $\Delta^0_1(Z)$-inseparability coincides with $\Delta^0_0(Z)$-inseparability. -/
theorem isDeltaInseparable_one_iff_zero {Z : Set ℕ} {α : Type*} [Primcodable α] {A B : Set α} :
    IsDeltaInseparable Z 1 A B ↔ IsDeltaInseparable Z 0 A B := by
  simp only [isDeltaInseparable_iff, TauCeti.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero,
    isDelta_zero_iff]

/-- Unrelativized $\Delta^0_1$-inseparability coincides with `Set.ComputablyInseparable`. -/
theorem isDeltaInseparable_empty_one_iff_computablyInseparable {α : Type*} [Primcodable α]
    {A B : Set α} : IsDeltaInseparable ∅ 1 A B ↔ A.ComputablyInseparable B := by
  constructor
  · intro h
    refine ⟨h.disjoint, fun C hC hAC ↦ ?_⟩
    by_contra hCB
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hCB
    exact h.not_separates C
      (TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mpr hC)
      (Separates.of_subset hAC hCB)
  · intro h
    refine ⟨h.disjoint, fun S hS hsep ↦ ?_⟩
    obtain ⟨x, hxS, hxB⟩ := h.inter_nonempty S
      (TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.mp hS) hsep.1
    exact hsep.2 hxS hxB

/-- By Post's theorem, $\Delta^0_{n+1}(Z)$-inseparability reduces to $\Delta^0_1(Z^{(n)})$-
inseparability. -/
theorem isDeltaInseparable_succ_iff_iterate_jump {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} :
    IsDeltaInseparable Z (n + 1) A B ↔ IsDeltaInseparable (Set.jump^[n] Z) 1 A B := by
  simp only [isDeltaInseparable_iff, isDelta_succ_iff_isSigma_zero_iterate_jump,
    Function.iterate_zero_apply]

end DeltaInseparable

/-! ### Finite symmetric difference invariance and infinitude -/

private theorem isDelta_of_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {S : Set α}
    (hfin : S.Finite) : IsDelta Z n (· ∈ S) := by
  have hnat : ComputablePred (· ∈ Encodable.encode '' S) :=
    Set.computablePred_of_finite (hfin.image encode)
  have hcomp : ComputablePred (· ∈ S) :=
    hnat.computable_of_manyOneReducible
      ⟨encode, Computable.encode, fun _ ↦ encode_injective.mem_set_image.symm⟩
  obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.mp hcomp
  have h0 : IsDelta Z 0 (· ∈ S) :=
    isDelta_zero_iff.mpr (isSigma_zero_iff.mpr ⟨b, hb.computableIn, fun x ↦ by simp [heq]⟩)
  exact h0.of_le (Nat.zero_le n)

end Set

namespace TuringDegree.ArithmeticalHierarchy

/-- Membership in a subset of a `Primcodable` type is $\Delta^0_n(Z)$-invariant under finite
symmetric difference for every oracle `Z` and every hierarchy level `n`. -/
theorem IsDelta.of_symmDiff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {S T : Set α} (hfin : (symmDiff S T).Finite) (hS : IsDelta Z n (· ∈ S)) :
    IsDelta Z n (· ∈ T) := by
  have hST : (S \ T).Finite := hfin.subset (by rw [symmDiff_def]; exact Set.subset_union_left)
  have hTS : (T \ S).Finite := hfin.subset (by rw [symmDiff_def]; exact Set.subset_union_right)
  have h1 : IsDelta Z n (· ∈ S \ T) := Set.isDelta_of_finite hST
  have h2 : IsDelta Z n (· ∈ T \ S) := Set.isDelta_of_finite hTS
  have hnot1 : IsDelta Z n (fun x ↦ ¬ x ∈ S \ T) := isDelta_not_iff.mpr h1
  refine ((hS.or h2).and hnot1).of_eq fun x ↦ ?_
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

end TuringDegree.ArithmeticalHierarchy

namespace Set

section InseparableFinite

/-- $\Delta^0_n(Z)$-inseparability is preserved under finite symmetric-difference modifications of
both sets, provided the modified sets remain disjoint. -/
theorem IsDeltaInseparable.of_symmDiff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A A' B B' : Set α} (h : IsDeltaInseparable Z n A B) (hA : (symmDiff A A').Finite)
    (hB : (symmDiff B B').Finite) (hd : Disjoint A' B') : IsDeltaInseparable Z n A' B' := by
  refine ⟨hd, fun S hS hsep ↦ ?_⟩
  let S' : Set α := (S ∪ (A \ A')) \ (B \ B')
  have hSS' : (symmDiff S S').Finite := by
    have hsub : symmDiff S S' ⊆ (A \ A') ∪ (B \ B') := by
      intro x hx
      by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A \ A' <;> by_cases hxB : x ∈ B \ B' <;>
        simp [S', symmDiff_def, hxS, hxA, hxB] at hx ⊢
    have hAA' : (A \ A').Finite := hA.subset (by rw [symmDiff_def]; exact Set.subset_union_left)
    have hBB' : (B \ B').Finite := hB.subset (by rw [symmDiff_def]; exact Set.subset_union_left)
    exact (hAA'.union hBB').subset hsub
  have hS' : IsDelta Z n (· ∈ S') :=
    TuringDegree.ArithmeticalHierarchy.IsDelta.of_symmDiff_finite hSS' hS
  refine h.not_separates S' hS' ⟨fun x hxA ↦ ?_, fun x hxS' hxB ↦ ?_⟩
  · have hxnB : x ∉ B := Set.disjoint_left.mp h.disjoint hxA
    by_cases hxA' : x ∈ A'
    · exact ⟨Or.inl (hsep.1 hxA'), fun hmem ↦ hxnB hmem.1⟩
    · exact ⟨Or.inr ⟨hxA, hxA'⟩, fun hmem ↦ hxnB hmem.1⟩
  · have hmem : (x ∈ S ∨ x ∈ A \ A') ∧ x ∉ B \ B' := by simpa [S'] using hxS'
    rcases hmem.1 with hxS | hxAA'
    · exact hmem.2 ⟨hxB, fun hxB' ↦ hsep.2 hxS hxB'⟩
    · exact Set.disjoint_left.mp h.disjoint hxAA'.1 hxB

/-- $\Delta^0_n(Z)$-inseparability is invariant under finite symmetric differences preserving
disjointness. -/
theorem isDeltaInseparable_congr_symmDiff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A A' B B' : Set α} (hA : (symmDiff A A').Finite) (hB : (symmDiff B B').Finite)
    (hd : Disjoint A B) (hd' : Disjoint A' B') :
    IsDeltaInseparable Z n A B ↔ IsDeltaInseparable Z n A' B' :=
  ⟨fun h ↦ h.of_symmDiff_finite hA hB hd',
    fun h ↦ h.of_symmDiff_finite (symmDiff_comm A A' ▸ hA) (symmDiff_comm B B' ▸ hB) hd⟩

/-- The first set of a $\Delta^0_n(Z)$-inseparable pair is infinite. -/
theorem IsDeltaInseparable.infinite_left {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z n A B) : A.Infinite := by
  rw [← Set.not_finite]
  intro hfin
  exact h.not_isDelta_left (isDelta_of_finite hfin)

/-- The second set of a $\Delta^0_n(Z)$-inseparable pair is infinite. -/
theorem IsDeltaInseparable.infinite_right {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {A B : Set α} (h : IsDeltaInseparable Z n A B) : B.Infinite :=
  h.symm.infinite_left

end InseparableFinite

end Set

/-! ### Relativized diagonal fibers and Kleene's inseparability theorem -/

namespace Computability

/-- The diagonal fiber over output value `b` relative to oracle `W`: the set of indices `e` such
that single-oracle program `e` evaluated relative to `W.oracle` on input `e` halts with output
`b`. -/
@[expose]
def diagonalFiberIn (W : Set ℕ) (b : ℕ) : Set ℕ :=
  {e | b ∈ Code.eval W.oracle (ofNat Code e) e}

/-- Definitional unfolding of `Computability.diagonalFiberIn`. -/
theorem diagonalFiberIn_def (W : Set ℕ) (b : ℕ) :
    diagonalFiberIn W b = {e | b ∈ Code.eval W.oracle (ofNat Code e) e} := (rfl)

/-- Membership in `Computability.diagonalFiberIn W b` means `Code.eval W.oracle (ofNat Code e) e`
halts with output `b`. -/
@[simp, grind =]
theorem mem_diagonalFiberIn {W : Set ℕ} {b e : ℕ} :
    e ∈ diagonalFiberIn W b ↔ b ∈ Code.eval W.oracle (ofNat Code e) e := Iff.rfl

/-- Relativized diagonal fibers over distinct values are disjoint. -/
theorem disjoint_diagonalFiberIn (W : Set ℕ) {b b' : ℕ} (h : b ≠ b') :
    Disjoint (diagonalFiberIn W b) (diagonalFiberIn W b') :=
  Set.disjoint_left.mpr fun _ hb hb' ↦ h (Part.mem_unique hb hb')

/-- Every relativized diagonal fiber `diagonalFiberIn W b` is contained in `W.jump`. -/
theorem diagonalFiberIn_subset_jump (W : Set ℕ) (b : ℕ) : diagonalFiberIn W b ⊆ W.jump :=
  fun _ hb ↦ Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨b, hb⟩)

/-- Every relativized diagonal fiber `diagonalFiberIn W b` is $\Sigma^0_1(W)$. -/
theorem isSigma_one_diagonalFiberIn (W : Set ℕ) (b : ℕ) :
    IsSigma W 1 (· ∈ diagonalFiberIn W b) := by
  let filt : ℕ →. ℕ := fun y ↦ bif y == b then Part.some 0 else Part.none
  have hguard : ComputableIn {W.oracle} (fun y : ℕ ↦ y == b) :=
    (Primrec.beq.comp Primrec.id (Primrec.const b)).computableIn
  have hfilt : Nat.RecursiveIn {W.oracle} filt :=
    Nat.RecursiveIn.cond hguard (Nat.Primrec.const 0).recursiveIn
      (RecursiveIn.iff_nat.mp RecursiveIn.none)
  let f : ℕ →. ℕ := fun e ↦ Code.eval W.oracle (ofNat Code e) e >>= filt
  have hf : RecursiveIn {W.oracle} f :=
    RecursiveIn.iff_nat.mpr (hfilt.comp W.recursiveIn_eval_diag)
  refine isSigma_one_iff_exists_recursiveIn_domain.mpr ⟨f, hf, fun e ↦ ?_⟩
  rw [mem_diagonalFiberIn, Part.dom_iff_mem]
  constructor
  · intro hb
    refine ⟨0, Part.mem_bind_iff.mpr ⟨b, hb, ?_⟩⟩
    simp [filt]
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, hz'⟩ := Part.mem_bind_iff.mp hz
    dsimp only [filt] at hz'
    cases hyb : y == b with
    | false => simp [hyb] at hz'
    | true =>
      rw [beq_iff_eq] at hyb
      exact hyb ▸ hy

/-- For any `Z`, `n`, and `b`, the fiber `diagonalFiberIn (Set.jump^[n] Z) b` is
$\Sigma^0_{n+1}(Z)$. -/
theorem isSigma_succ_diagonalFiberIn_iterate_jump (Z : Set ℕ) (n b : ℕ) :
    IsSigma Z (n + 1) (· ∈ diagonalFiberIn (Set.jump^[n] Z) b) :=
  isSigma_succ_iff_isSigma_one_iterate_jump.mpr (isSigma_one_diagonalFiberIn (Set.jump^[n] Z) b)

/-- The complement of `diagonalFiberIn (Set.jump^[n] Z) b` is $\Pi^0_{n+1}(Z)$. -/
theorem isPi_succ_compl_diagonalFiberIn_iterate_jump (Z : Set ℕ) (n b : ℕ) :
    IsPi Z (n + 1) (· ∈ (diagonalFiberIn (Set.jump^[n] Z) b)ᶜ) :=
  (isPi_not_iff.mpr (isSigma_succ_diagonalFiberIn_iterate_jump Z n b)).of_eq
    fun _ ↦ (Set.mem_compl_iff _ _).symm

/-- **Relativized diagonal inseparability.** For distinct output values `b ≠ b'`, the diagonal
fibers `diagonalFiberIn W b` and `diagonalFiberIn W b'` are $\Delta^0_1(W)$-inseparable. -/
theorem isDeltaInseparable_diagonalFiberIn (W : Set ℕ) {b b' : ℕ} (h : b ≠ b') :
    Set.IsDeltaInseparable W 1 (diagonalFiberIn W b) (diagonalFiberIn W b') := by
  refine ⟨disjoint_diagonalFiberIn W h, fun S hS hsep ↦ ?_⟩
  obtain ⟨cB, hcB, heq⟩ :=
    isSigma_zero_iff.mp (TauCeti.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero.mp hS)
  have hg : ComputableIn {W.oracle} (fun e ↦ cond (cB e) b' b) :=
    (Primrec.cond Primrec.id (Primrec.const b') (Primrec.const b)).computableIn.comp hcB
  obtain ⟨c, hc⟩ := Code.exists_code_of_recursiveIn (RecursiveIn.iff_nat.mp hg)
  let e : ℕ := encode c
  have heval : Code.eval W.oracle (ofNat Code e) e = Part.some (cond (cB e) b' b) := by
    rw [ofNat_encode, hc]
  by_cases hmem : e ∈ S
  · have hcBt : cB e = true := (heq e).mpr hmem
    have hb' : e ∈ diagonalFiberIn W b' := by simp [mem_diagonalFiberIn, heval, hcBt]
    exact hsep.2 hmem hb'
  · have hcBf : cB e = false := Bool.eq_false_iff.mpr fun ht ↦ hmem ((heq e).mp ht)
    have hb : e ∈ diagonalFiberIn W b := by simp [mem_diagonalFiberIn, heval, hcBf]
    exact hmem (hsep.1 hb)

/-- At the empty oracle, distinct relativized diagonal fibers are `ComputablyInseparable`. -/
theorem computablyInseparable_diagonalFiberIn_empty {b b' : ℕ} (h : b ≠ b') :
    (diagonalFiberIn ∅ b).ComputablyInseparable (diagonalFiberIn ∅ b') :=
  Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mp
    (isDeltaInseparable_diagonalFiberIn ∅ h)

/-- Every relativized diagonal fiber `diagonalFiberIn W b` is infinite. -/
theorem infinite_diagonalFiberIn (W : Set ℕ) (b : ℕ) : (diagonalFiberIn W b).Infinite :=
  (isDeltaInseparable_diagonalFiberIn W (Nat.ne_of_lt (Nat.lt_succ_self b))).infinite_left

/-- No relativized diagonal fiber `diagonalFiberIn W b` belongs to $\Delta^0_1(W)$. -/
theorem not_isDelta_one_diagonalFiberIn (W : Set ℕ) (b : ℕ) :
    ¬ IsDelta W 1 (· ∈ diagonalFiberIn W b) :=
  (isDeltaInseparable_diagonalFiberIn W (Nat.ne_of_lt (Nat.lt_succ_self b))).not_isDelta_left

end Computability

namespace Set

section KleeneTheorem

open Computability

/-- **Kleene's Arithmetical Inseparability Theorem.** For every oracle `Z : Set ℕ` and every `n`,
there exist disjoint $\Sigma^0_{n+1}(Z)$ sets `A, B : Set ℕ` that are
$\Delta^0_{n+1}(Z)$-inseparable. -/
theorem exists_isSigma_disjoint_isDeltaInseparable (Z : Set ℕ) (n : ℕ) :
    ∃ A B : Set ℕ,
      IsSigma Z (n + 1) (· ∈ A) ∧ IsSigma Z (n + 1) (· ∈ B) ∧
      Disjoint A B ∧ IsDeltaInseparable Z (n + 1) A B := by
  let W := Set.jump^[n] Z
  refine ⟨diagonalFiberIn W 0, diagonalFiberIn W 1,
    isSigma_succ_diagonalFiberIn_iterate_jump Z n 0,
    isSigma_succ_diagonalFiberIn_iterate_jump Z n 1,
    disjoint_diagonalFiberIn W zero_ne_one, ?_⟩
  exact isDeltaInseparable_succ_iff_iterate_jump.mpr
    (isDeltaInseparable_diagonalFiberIn W zero_ne_one)

/-- **Kleene's Inseparability and $\Pi^0_{n+1}(Z)$-Separation Contrast.** The disjoint
$\Sigma^0_{n+1}(Z)$ sets `A` and `B` cannot be separated by any $\Delta^0_{n+1}(Z)$ set, yet `Bᶜ`
is a $\Pi^0_{n+1}(Z)$ set separating `A` from `B`. -/
theorem exists_isSigma_disjoint_isDeltaInseparable_separates_isPi (Z : Set ℕ) (n : ℕ) :
    ∃ A B : Set ℕ,
      IsSigma Z (n + 1) (· ∈ A) ∧ IsSigma Z (n + 1) (· ∈ B) ∧
      IsPi Z (n + 1) (· ∈ Bᶜ) ∧ Bᶜ.Separates A B ∧ IsDeltaInseparable Z (n + 1) A B := by
  let W := Set.jump^[n] Z
  refine ⟨diagonalFiberIn W 0, diagonalFiberIn W 1,
    isSigma_succ_diagonalFiberIn_iterate_jump Z n 0,
    isSigma_succ_diagonalFiberIn_iterate_jump Z n 1,
    isPi_succ_compl_diagonalFiberIn_iterate_jump Z n 1,
    Separates.self_compl_right (disjoint_diagonalFiberIn W zero_ne_one),
    isDeltaInseparable_succ_iff_iterate_jump.mpr
      (isDeltaInseparable_diagonalFiberIn W zero_ne_one)⟩

/-- Base case `n = 0`: existence of disjoint $\Sigma^0_1(Z)$ sets that are
$\Delta^0_1(Z)$-inseparable. -/
theorem exists_isSigma_one_disjoint_isDeltaInseparable (Z : Set ℕ) :
    ∃ A B : Set ℕ,
      IsSigma Z 1 (· ∈ A) ∧ IsSigma Z 1 (· ∈ B) ∧ Disjoint A B ∧ IsDeltaInseparable Z 1 A B :=
  exists_isSigma_disjoint_isDeltaInseparable Z 0

/-- Base case `n = 1`: existence of disjoint $\Sigma^0_2(Z)$ sets that are
$\Delta^0_2(Z)$-inseparable. -/
theorem exists_isSigma_two_disjoint_isDeltaInseparable (Z : Set ℕ) :
    ∃ A B : Set ℕ,
      IsSigma Z 2 (· ∈ A) ∧ IsSigma Z 2 (· ∈ B) ∧ Disjoint A B ∧ IsDeltaInseparable Z 2 A B :=
  exists_isSigma_disjoint_isDeltaInseparable Z 1

end KleeneTheorem

end Set

/-! ### Halting domains and totalization of partial recursive functions -/

namespace RecursiveIn

section Totalize

private theorem recursiveIn_iff_nat_encoded {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f : α →. β} :
    RecursiveIn O f ↔
      Nat.RecursiveIn O fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (f a).map encode :=
  Iff.rfl

private theorem computableIn_iff_recursiveIn {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f : α → β} :
    ComputableIn O f ↔ RecursiveIn O (fun a ↦ Part.some (f a)) :=
  Iff.rfl

/-- The halting domain `{a | (f a).Dom}` of any partial function `f : α →. β` recursive in `Z` is
$\Sigma^0_1(Z)$. -/
theorem isSigma_one_dom {Z : Set ℕ} {α β : Type*} [Primcodable α] [Primcodable β] {f : α →. β}
    (hf : RecursiveIn {Z.oracle} f) : IsSigma Z 1 (fun a ↦ (f a).Dom) := by
  let g : α →. ℕ := fun a ↦ (f a).map fun _ ↦ 0
  have hg_nat : Nat.RecursiveIn {Z.oracle}
      fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (g a).map encode := by
    have hmap := (recursiveIn_iff_nat_encoded.mp hf).map_primrec (Nat.Primrec.const (encode 0))
    refine hmap.of_eq fun n ↦ ?_
    cases e : decode (α := α) n with
    | none => simp
    | some a => simp [g, Part.map_map, Function.comp_def]
  exact isSigma_one_iff_exists_recursiveIn_domain.mpr
    ⟨g, recursiveIn_iff_nat_encoded.mpr hg_nat, fun a ↦ by simp [g]⟩

/-- Totalize a partial function `f : α →. β` with fallback value `d : β` outside the halting
domain `(f a).Dom`. -/
@[expose]
noncomputable def totalize {α β : Type*} (f : α →. β) (d : β) (a : α) : β :=
  @dite β (f a).Dom (Classical.propDecidable _) (fun h ↦ (f a).get h) fun _ ↦ d

/-- Definitional unfolding of `RecursiveIn.totalize`. -/
theorem totalize_def {α β : Type*} (f : α →. β) (d : β) :
    totalize f d =
      fun a ↦ @dite β (f a).Dom (Classical.propDecidable _) (fun h ↦ (f a).get h) fun _ ↦ d :=
  (rfl)

/-- On elements `a` where `f a` halts, `totalize f d a` equals `(f a).get h`. -/
@[simp, grind =]
theorem totalize_eq_of_dom {α β : Type*} {f : α →. β} {d : β} {a : α} (h : (f a).Dom) :
    totalize f d a = (f a).get h := by
  rw [totalize_def]
  exact dite_eq_left h

/-- On elements `a` where `f a` diverges, `totalize f d a` returns the fallback `d`. -/
@[simp, grind =]
theorem totalize_eq_of_not_dom {α β : Type*} {f : α →. β} {d : β} {a : α} (h : ¬ (f a).Dom) :
    totalize f d a = d := by
  rw [totalize_def]
  exact dite_eq_right h

/-- If `b ∈ f a`, then `totalize f d a = b`. -/
theorem totalize_eq_of_mem {α β : Type*} {f : α →. β} {d : β} {a : α} {b : β}
    (hb : b ∈ f a) : totalize f d a = b := by
  rw [totalize_eq_of_dom hb.fst]
  exact (Part.get_eq_iff_mem hb.fst).mpr hb

/-- Membership `b ∈ f a` holds if and only if `(f a).Dom` and `totalize f d a = b`. -/
theorem mem_iff_dom_and_totalize_eq {α β : Type*} {f : α →. β} {d : β} {a : α} {b : β} :
    b ∈ f a ↔ (f a).Dom ∧ totalize f d a = b := by
  constructor
  · intro hb
    exact ⟨hb.fst, totalize_eq_of_mem hb⟩
  · rintro ⟨hdom, htot⟩
    rw [totalize_eq_of_dom hdom] at htot
    exact htot ▸ Part.get_mem hdom

/-- Totalizing a total function `(fun a ↦ Part.some (g a))` recovers `g`. -/
theorem totalize_some {α β : Type*} (g : α → β) (d : β) :
    totalize (fun a ↦ Part.some (g a)) d = g :=
  funext fun a ↦ totalize_eq_of_mem (Part.mem_some (g a))

/-- If `f : α →. β` is recursive in an oracle set `O` and its halting domain is decided by an
`O`-computable Boolean predicate `b`, then `totalize f d` is computable in `O`. -/
theorem totalize_computableIn_of_computableIn_dom {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f : α →. β} (hf : RecursiveIn O f) {b : α → Bool}
    (hb : ComputableIn O b) (hdom : ∀ a, b a = true ↔ (f a).Dom) (d : β) :
    ComputableIn O (totalize f d) := by
  have hc_dec : ComputableIn O (fun n : ℕ ↦ (decode (α := α) n).isSome) :=
    (Primrec.option_isSome.comp Primrec.decode).computableIn
  have hb_nat : Nat.RecursiveIn O
      fun n ↦ Part.bind (decode (α := α) n) fun a ↦ Part.some (encode (b a)) :=
    recursiveIn_iff_nat_encoded.mp (computableIn_iff_recursiveIn.mp hb)
  let c : ℕ → Bool := fun n ↦ match decode (α := α) n with | some a => b a | none => false
  have hc : ComputableIn O c := by
    have hg1 : Nat.RecursiveIn O fun n ↦
        bif (decode (α := α) n).isSome then
          (Part.bind (decode (α := α) n) fun a ↦ Part.some (encode (b a)))
        else Part.some (encode false) :=
      Nat.RecursiveIn.cond hc_dec hb_nat (Nat.Primrec.const (encode false)).recursiveIn
    refine computableIn_iff_recursiveIn.mpr (recursiveIn_iff_nat_encoded.mpr (hg1.of_eq fun n ↦ ?_))
    cases e : decode (α := α) n <;> simp [c, e]
  have hfalse : Nat.RecursiveIn O
      fun n ↦ bif (decode (α := α) n).isSome then Part.some (encode d) else Part.none :=
    Nat.RecursiveIn.cond hc_dec (Nat.Primrec.const (encode d)).recursiveIn
      (RecursiveIn.iff_nat.mp RecursiveIn.none)
  have hcond := Nat.RecursiveIn.cond hc (recursiveIn_iff_nat_encoded.mp hf) hfalse
  refine computableIn_iff_recursiveIn.mpr (recursiveIn_iff_nat_encoded.mpr (hcond.of_eq fun n ↦ ?_))
  cases e : decode (α := α) n with
  | none => simp [c, e]
  | some a =>
    by_cases ha : (f a).Dom
    · have hbt : b a = true := (hdom a).mpr ha
      have hmap : (f a).map encode = Part.some (encode ((f a).get ha)) :=
        Part.eq_some_iff.mpr (Part.mem_map encode (Part.get_mem ha))
      simp [c, e, hbt, ha, hmap]
    · have hbf : b a = false := Bool.eq_false_iff.mpr fun ht ↦ ha ((hdom a).mp ht)
      simp [c, e, hbf, ha]

/-- **Totalization relative to `f` and its halting oracle.** For every partial function `f : α →. β`
between `Primcodable` types and fallback `d : β`, `totalize f d` is computable in the encoded
partial function of `f` together with the characteristic oracle of its halting set. -/
theorem totalize_computableIn_dom_oracle {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α →. β) (d : β) :
    ComputableIn
      {fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (f a).map encode,
        (encode '' {a | (f a).Dom}).oracle}
      (totalize f d) := by
  let fNat : ℕ →. ℕ := fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (f a).map encode
  let H : Set ℕ := encode '' {a | (f a).Dom}
  let O : Set (ℕ →. ℕ) := {fNat, H.oracle}
  have hfO : RecursiveIn O f :=
    recursiveIn_iff_nat_encoded.mpr (Nat.RecursiveIn.oracle fNat (Set.mem_insert fNat {H.oracle}))
  let b : α → Bool := fun a ↦ H.indicator (1 : ℕ → ℕ) (encode a) == 1
  have hH_ind : ComputableIn O (H.indicator (1 : ℕ → ℕ)) :=
    RecursiveIn.mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem fNat rfl))
      H.computableIn_indicator
  have hb : ComputableIn O b :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp
      (hH_ind.comp Primrec.encode.computableIn)
  have hdom : ∀ a, b a = true ↔ (f a).Dom := fun a ↦ by
    by_cases ha : (f a).Dom
    · have hen : encode a ∈ H := encode_injective.mem_set_image.mpr ha
      simp [b, hen, ha]
    · have hen : encode a ∉ H := fun hmem ↦ ha (encode_injective.mem_set_image.mp hmem)
      simp [b, hen, ha]
  exact totalize_computableIn_of_computableIn_dom hfO hb hdom d

/-- Specialization of `totalize_computableIn_dom_oracle` to partial functions `ℕ →. ℕ`. -/
theorem totalize_computableIn_dom_oracle_nat (f : ℕ →. ℕ) (d : ℕ) :
    ComputableIn {f, {a | (f a).Dom}.oracle} (totalize f d) := by
  have hf_eq : (fun n : ℕ ↦ Part.bind (decode (α := ℕ) n) fun a ↦ (f a).map encode) = f :=
    funext fun n ↦ by simp [Part.map_id' encode_nat]
  have himg : encode '' {a : ℕ | (f a).Dom} = {a : ℕ | (f a).Dom} := by
    ext a
    simp [encode_nat]
  have h := totalize_computableIn_dom_oracle f d
  rw [hf_eq, himg] at h
  exact h

/-- **Totalization using the Turing jump.** If `f : α →. β` is recursive in `Z.oracle`, then for
every fallback `d : β`, `totalize f d` is computable in `Z.jump.oracle`. -/
theorem totalize_computableIn_jump {Z : Set ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : RecursiveIn {Z.oracle} f) (d : β) :
    ComputableIn {Z.jump.oracle} (totalize f d) := by
  have hfJ : RecursiveIn {Z.jump.oracle} f :=
    hf.subst fun g hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      exact Z.turingReducible_jump
  obtain ⟨g, hg_comp, _, hgeq⟩ := (isSigma_one_dom hf).oneOneReducible_jump
  have hJ : IsSigma Z.jump 0 (· ∈ Z.jump) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.mpr
      (TuringReducible.refl Z.jump.oracle)
  have hdomS : IsSigma Z.jump 0 (fun a ↦ (f a).Dom) :=
    (hJ.preimage hg_comp.computableIn).of_eq fun a ↦ (hgeq a).symm
  obtain ⟨b, hb, hdom⟩ := isSigma_zero_iff.mp hdomS
  exact totalize_computableIn_of_computableIn_dom hfJ hb hdom d

/-- **Sharpness of `totalize_computableIn_jump`.** For every oracle `Z : Set ℕ`, there exists a
`Z`-recursive partial function whose totalization is computable in `Z.jump` yet not computable in
`Z`. -/
theorem exists_recursiveIn_totalize_not_computableIn (Z : Set ℕ) :
    ∃ f : ℕ →. ℕ,
      RecursiveIn {Z.oracle} f ∧
      ComputableIn {Z.jump.oracle} (totalize f 0) ∧
      ¬ ComputableIn {Z.oracle} (totalize f 0) := by
  let f : ℕ →. ℕ := fun e ↦ (Code.eval Z.oracle (ofNat Code e) e).map fun _ ↦ 1
  have hf : RecursiveIn {Z.oracle} f :=
    RecursiveIn.iff_nat.mpr (Z.recursiveIn_eval_diag.map_primrec (Nat.Primrec.const 1))
  have htot : totalize f 0 = Z.jump.indicator (1 : ℕ → ℕ) := by
    ext e
    by_cases he : e ∈ Z.jump
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Set.mem_jump.mp he)
      have h1 : 1 ∈ f e := Part.mem_map (fun _ ↦ 1) hy
      simp [totalize_eq_of_mem h1, he]
    · have hnd : ¬ (f e).Dom := fun hdom ↦ he (Set.mem_jump.mpr (by simpa [f] using hdom))
      simp [totalize_eq_of_not_dom hnd, he]
  refine ⟨f, hf, totalize_computableIn_jump hf 0, fun hcomp ↦ Z.not_jump_turingReducible ?_⟩
  rw [htot] at hcomp
  exact (Z.jump.turingReducible_iff_computableIn_indicator Z.oracle).mpr hcomp

end Totalize

end RecursiveIn

namespace TauCeti.ArithmeticalHierarchy

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for
`TuringDegree.ArithmeticalHierarchy.IsDelta.of_symmDiff_finite`. -/
theorem IsDelta.of_symmDiff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {S T : Set α} (hfin : (symmDiff S T).Finite) (hS : IsDelta Z n (· ∈ S)) :
    IsDelta Z n (· ∈ T) :=
  TuringDegree.ArithmeticalHierarchy.IsDelta.of_symmDiff_finite hfin hS

end TauCeti.ArithmeticalHierarchy
