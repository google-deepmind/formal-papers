/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ingleton and Kinser Inequalities for Matroids

This module defines the Ingleton inequality and Kinser's infinite hierarchy of linear rank
inequalities (`Matroid.IngletonInequality`, `Matroid.KinserInequality`, `Matroid.IsInKinserClass`,
`Matroid.IsInKinserClassInf`, and their dual classes `Matroid.IsInDualKinserClass`,
`Matroid.IsInDualKinserClassInf`), proves the equivalence between the fourth Kinser inequality and
the Ingleton inequality, proves Kinser's subspace rank theorem for finite-dimensional subspaces over
arbitrary division rings (`Matroid.kinser_submodule_finrank`), deduces that every finite-rank
linearly representable matroid belongs to every Kinser class
(`Matroid.IsRepresentableOver.isInKinserClass`, `Matroid.IsRepresentableOver.isInKinserClassInf`),
and defines a canonical finite-rank-axiom language together with the open conjectures on
representability axioms and Kinser class duality.

## Main declarations

- **Ingleton & Kinser inequalities**: `Matroid.IngletonInequality`, `Matroid.SatisfiesIngleton`,
  `Matroid.kinserLHS`, `Matroid.kinserRHS`, `Matroid.KinserInequality`,
  `Matroid.IsInKinserClass`, `Matroid.IsInKinserClassInf`, `Matroid.IsInDualKinserClass`,
  `Matroid.IsInDualKinserClassInf`, `Matroid.kinserInequality_four_iff_ingleton`,
  `Matroid.isInKinserClass_four_iff_satisfiesIngleton`.
- **Representable matroids satisfy all Kinser inequalities**: `Matroid.kinser_submodule_finrank`,
  `Matroid.IsRepresentableOver.isInKinserClass`,
  `Matroid.IsRepresentableOver.isInKinserClassInf`.
- **Rank axioms & open conjectures**: `Matroid.RankTerm`, `Matroid.RankFormula`,
  `Matroid.FiniteRankAxiomImpossibilityConjecture`, `Matroid.KinserClassNotDualClosedConjecture`,
  `Matroid.KinserDualShiftConjecture`, `Matroid.KinserInfDualClosedConjecture`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Set Function Submodule Finset

namespace Matroid

/-! ### 1. Ingleton and Kinser Inequalities -/

section KinserDefinitions

variable {α : Type*}

/-- The *Ingleton inequality* for four subsets `X₁, X₂, X₃, X₄` of the ground set in a matroid
`M`: `r(X₃) + r(X₄) + r(X₁ ∪ X₂) + r(X₁ ∪ X₃ ∪ X₄) + r(X₂ ∪ X₃ ∪ X₄) ≤`
`r(X₁ ∪ X₃) + r(X₁ ∪ X₄) + r(X₂ ∪ X₃) + r(X₂ ∪ X₄) + r(X₃ ∪ X₄)`. -/
def IngletonInequality (M : Matroid α) (X₁ X₂ X₃ X₄ : Set α) : Prop :=
  M.rk X₃ + M.rk X₄ + M.rk (X₁ ∪ X₂) + M.rk (X₁ ∪ X₃ ∪ X₄) + M.rk (X₂ ∪ X₃ ∪ X₄) ≤
    M.rk (X₁ ∪ X₃) + M.rk (X₁ ∪ X₄) + M.rk (X₂ ∪ X₃) + M.rk (X₂ ∪ X₄) + M.rk (X₃ ∪ X₄)

/-- Definitional expansion of `Matroid.IngletonInequality`. -/
theorem ingletonInequality_def (M : Matroid α) (X₁ X₂ X₃ X₄ : Set α) :
    M.IngletonInequality X₁ X₂ X₃ X₄ ↔
      M.rk X₃ + M.rk X₄ + M.rk (X₁ ∪ X₂) + M.rk (X₁ ∪ X₃ ∪ X₄) + M.rk (X₂ ∪ X₃ ∪ X₄) ≤
        M.rk (X₁ ∪ X₃) + M.rk (X₁ ∪ X₄) + M.rk (X₂ ∪ X₃) + M.rk (X₂ ∪ X₄) + M.rk (X₃ ∪ X₄) :=
  Iff.rfl

/-- A matroid `M` satisfies the *Ingleton condition* if `M.IngletonInequality` holds for every
quadruple of subsets of its ground set. -/
def SatisfiesIngleton (M : Matroid α) : Prop :=
  ∀ X₁ X₂ X₃ X₄ : Set α, M.IngletonInequality X₁ X₂ X₃ X₄

/-- Definitional expansion of `Matroid.SatisfiesIngleton`. -/
theorem satisfiesIngleton_def (M : Matroid α) :
    M.SatisfiesIngleton ↔ ∀ X₁ X₂ X₃ X₄ : Set α, M.IngletonInequality X₁ X₂ X₃ X₄ :=
  Iff.rfl

/-- Left-hand side of the `n`-th Kinser inequality evaluated on a family `X : Fin n → Set α` in
a matroid `M` (for `n ≥ 4`, and `0` otherwise). -/
noncomputable def kinserLHS (M : Matroid α) (n : ℕ) (X : Fin n → Set α) : ℕ :=
  if hn : 4 ≤ n then
    (∑ i : Fin n with 2 ≤ i.val, M.rk (X i)) +
      M.rk (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩) +
      M.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨n - 1, by omega⟩) +
      ∑ i : Fin n with 3 ≤ i.val, M.rk (X ⟨1, by omega⟩ ∪ X ⟨i.val - 1, by omega⟩ ∪ X i)
  else 0

/-- Definitional expansion of `Matroid.kinserLHS` for `4 ≤ n`. -/
theorem kinserLHS_def (M : Matroid α) {n : ℕ} (hn : 4 ≤ n) (X : Fin n → Set α) :
    M.kinserLHS n X =
      (∑ i : Fin n with 2 ≤ i.val, M.rk (X i)) +
        M.rk (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩) +
        M.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨n - 1, by omega⟩) +
        ∑ i : Fin n with 3 ≤ i.val, M.rk (X ⟨1, by omega⟩ ∪ X ⟨i.val - 1, by omega⟩ ∪ X i) := by
  rw [kinserLHS]; split_ifs; rfl

/-- `kinserLHS` vanishes for `n < 4`. -/
@[simp]
theorem kinserLHS_of_lt (M : Matroid α) {n : ℕ} (hn : n < 4) (X : Fin n → Set α) :
    M.kinserLHS n X = 0 := by
  rw [kinserLHS]; split_ifs <;> omega

/-- Right-hand side of the `n`-th Kinser inequality evaluated on a family `X : Fin n → Set α` in
a matroid `M` (for `n ≥ 4`, and `0` otherwise). -/
noncomputable def kinserRHS (M : Matroid α) (n : ℕ) (X : Fin n → Set α) : ℕ :=
  if hn : 4 ≤ n then
    M.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩) +
      M.rk (X ⟨0, by omega⟩ ∪ X ⟨n - 1, by omega⟩) +
      (∑ i : Fin n with 2 ≤ i.val, M.rk (X ⟨1, by omega⟩ ∪ X i)) +
      ∑ i : Fin n with 3 ≤ i.val, M.rk (X ⟨i.val - 1, by omega⟩ ∪ X i)
  else 0

/-- Definitional expansion of `Matroid.kinserRHS` for `4 ≤ n`. -/
theorem kinserRHS_def (M : Matroid α) {n : ℕ} (hn : 4 ≤ n) (X : Fin n → Set α) :
    M.kinserRHS n X =
      M.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩) +
        M.rk (X ⟨0, by omega⟩ ∪ X ⟨n - 1, by omega⟩) +
        (∑ i : Fin n with 2 ≤ i.val, M.rk (X ⟨1, by omega⟩ ∪ X i)) +
        ∑ i : Fin n with 3 ≤ i.val, M.rk (X ⟨i.val - 1, by omega⟩ ∪ X i) := by
  rw [kinserRHS]; split_ifs; rfl

/-- `kinserRHS` vanishes for `n < 4`. -/
@[simp]
theorem kinserRHS_of_lt (M : Matroid α) {n : ℕ} (hn : n < 4) (X : Fin n → Set α) :
    M.kinserRHS n X = 0 := by
  rw [kinserRHS]; split_ifs <;> omega

/-- The `n`-th *Kinser inequality* (for `n ≥ 4`) holds for `X : Fin n → Set α` in `M` when
`M.kinserLHS n X ≤ M.kinserRHS n X`. -/
def KinserInequality (M : Matroid α) (n : ℕ) (X : Fin n → Set α) : Prop :=
  4 ≤ n → M.kinserLHS n X ≤ M.kinserRHS n X

/-- Definitional characterization of `Matroid.KinserInequality`. -/
theorem kinserInequality_def (M : Matroid α) (n : ℕ) (X : Fin n → Set α) :
    M.KinserInequality n X ↔ (4 ≤ n → M.kinserLHS n X ≤ M.kinserRHS n X) :=
  Iff.rfl

/-- For `4 ≤ n`, `M.KinserInequality n X` is `M.kinserLHS n X ≤ M.kinserRHS n X`. -/
@[simp]
theorem kinserInequality_iff (M : Matroid α) {n : ℕ} (hn : 4 ≤ n) (X : Fin n → Set α) :
    M.KinserInequality n X ↔ M.kinserLHS n X ≤ M.kinserRHS n X :=
  ⟨fun h ↦ h hn, fun h _ ↦ h⟩

/-- `M` belongs to *Kinser class `n`* (`\mathcal{K}_n`) if `n ≥ 4` and `M` satisfies the `n`-th
Kinser inequality for every family `X : Fin n → Set α`. -/
def IsInKinserClass (M : Matroid α) (n : ℕ) : Prop :=
  4 ≤ n ∧ ∀ X : Fin n → Set α, M.KinserInequality n X

/-- Characterization of `Matroid.IsInKinserClass`. -/
@[simp]
theorem isInKinserClass_iff (M : Matroid α) (n : ℕ) :
    M.IsInKinserClass n ↔ 4 ≤ n ∧ ∀ X : Fin n → Set α, M.kinserLHS n X ≤ M.kinserRHS n X := by
  refine ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun X ↦ h X hn⟩, fun ⟨hn, h⟩ ↦ ⟨hn, fun X _ ↦ h X⟩⟩

/-- Every member of `IsInKinserClass M n` satisfies `4 ≤ n`. -/
theorem IsInKinserClass.four_le {M : Matroid α} {n : ℕ} (h : M.IsInKinserClass n) : 4 ≤ n :=
  h.1

/-- `M` belongs to `\mathcal{K}_\infty` if `M` belongs to `IsInKinserClass` for all `n ≥ 4`. -/
def IsInKinserClassInf (M : Matroid α) : Prop :=
  ∀ ⦃n : ℕ⦄, 4 ≤ n → M.IsInKinserClass n

/-- Definitional characterization of `Matroid.IsInKinserClassInf`. -/
@[simp]
theorem isInKinserClassInf_iff (M : Matroid α) :
    M.IsInKinserClassInf ↔ ∀ ⦃n : ℕ⦄, 4 ≤ n → M.IsInKinserClass n :=
  Iff.rfl

/-- `M` belongs to the *dual Kinser class `n`* (`\mathcal{K}_n^*`) if `M✶` belongs to
`\mathcal{K}_n`. -/
def IsInDualKinserClass (M : Matroid α) (n : ℕ) : Prop :=
  M✶.IsInKinserClass n

/-- Characterization of `Matroid.IsInDualKinserClass`. -/
@[simp]
theorem isInDualKinserClass_iff (M : Matroid α) (n : ℕ) :
    M.IsInDualKinserClass n ↔ M✶.IsInKinserClass n :=
  Iff.rfl

/-- Equivalence with the existential image `{N✶ | N ∈ \mathcal{K}_n}`. -/
theorem isInDualKinserClass_iff_exists_dual (M : Matroid α) (n : ℕ) :
    M.IsInDualKinserClass n ↔ ∃ N : Matroid α, N.IsInKinserClass n ∧ M = N✶ :=
  ⟨fun h ↦ ⟨M✶, h, M.dual_dual.symm⟩,
    fun ⟨N, hN, hM⟩ ↦ by rw [isInDualKinserClass_iff, hM, N.dual_dual]; exact hN⟩

/-- `M` belongs to `\mathcal{K}_\infty^*` if `M✶` belongs to `\mathcal{K}_\infty`. -/
def IsInDualKinserClassInf (M : Matroid α) : Prop :=
  M✶.IsInKinserClassInf

/-- Characterization of `Matroid.IsInDualKinserClassInf`. -/
@[simp]
theorem isInDualKinserClassInf_iff (M : Matroid α) :
    M.IsInDualKinserClassInf ↔ M✶.IsInKinserClassInf :=
  Iff.rfl

/-- Evaluating `kinserLHS` for `n = 4` recovers the Ingleton LHS. -/
theorem kinserLHS_four_eq (M : Matroid α) (X : Fin 4 → Set α) :
    M.kinserLHS 4 X =
      M.rk (X 2) + M.rk (X 3) + M.rk (X 0 ∪ X 1) +
        M.rk (X 0 ∪ X 2 ∪ X 3) + M.rk (X 1 ∪ X 2 ∪ X 3) := by
  rw [kinserLHS_def M le_rfl]
  have hf2 : (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ i.val) = {2, 3} := by decide
  have hf3 : (Finset.univ.filter fun i : Fin 4 ↦ 3 ≤ i.val) = {3} := by decide
  rw [hf2, hf3, Finset.sum_pair (by decide), Finset.sum_singleton]
  rfl

/-- Evaluating `kinserRHS` for `n = 4` recovers the Ingleton RHS. -/
theorem kinserRHS_four_eq (M : Matroid α) (X : Fin 4 → Set α) :
    M.kinserRHS 4 X =
      M.rk (X 0 ∪ X 2) + M.rk (X 0 ∪ X 3) +
        (M.rk (X 1 ∪ X 2) + M.rk (X 1 ∪ X 3)) + M.rk (X 2 ∪ X 3) := by
  rw [kinserRHS_def M le_rfl]
  have hf2 : (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ i.val) = {2, 3} := by decide
  have hf3 : (Finset.univ.filter fun i : Fin 4 ↦ 3 ≤ i.val) = {3} := by decide
  rw [hf2, hf3, Finset.sum_pair (by decide), Finset.sum_singleton]
  rfl

/-- The `4`-th Kinser inequality is identical to the Ingleton inequality. -/
theorem kinserInequality_four_iff_ingleton (M : Matroid α) (X : Fin 4 → Set α) :
    M.KinserInequality 4 X ↔ M.IngletonInequality (X 0) (X 1) (X 2) (X 3) := by
  rw [kinserInequality_iff M le_rfl, kinserLHS_four_eq, kinserRHS_four_eq, ingletonInequality_def]
  omega

/-- A matroid belongs to `\mathcal{K}_4` iff it satisfies the Ingleton condition. -/
theorem isInKinserClass_four_iff_satisfiesIngleton (M : Matroid α) :
    M.IsInKinserClass 4 ↔ M.SatisfiesIngleton := by
  rw [isInKinserClass_iff, and_iff_right le_rfl, satisfiesIngleton_def]
  constructor
  · intro h X₁ X₂ X₃ X₄
    have h4 := (kinserInequality_four_iff_ingleton M ![X₁, X₂, X₃, X₄]).mp
      ((kinserInequality_iff M le_rfl _).mpr (h ![X₁, X₂, X₃, X₄]))
    simpa using h4
  · intro h X
    rw [← kinserInequality_iff M le_rfl X, kinserInequality_four_iff_ingleton]
    exact h (X 0) (X 1) (X 2) (X 3)

/-- Replacing each set in `X` by its intersection with `M.E` preserves `kinserLHS`. -/
theorem kinserLHS_inter_ground (M : Matroid α) (n : ℕ) (X : Fin n → Set α) :
    M.kinserLHS n (fun i ↦ X i ∩ M.E) = M.kinserLHS n X := by
  by_cases hn : 4 ≤ n
  · rw [kinserLHS_def M hn, kinserLHS_def M hn]
    have h1 : ∀ A B : Set α, M.rk ((A ∩ M.E) ∪ (B ∩ M.E)) = M.rk (A ∪ B) := fun A B ↦ by
      rw [← Set.union_inter_distrib_right, M.rk_inter_ground]
    have h2 : ∀ A B C : Set α, M.rk ((A ∩ M.E) ∪ (B ∩ M.E) ∪ (C ∩ M.E)) = M.rk (A ∪ B ∪ C) :=
      fun A B C ↦ by
        rw [← Set.union_inter_distrib_right, ← Set.union_inter_distrib_right, M.rk_inter_ground]
    simp only [M.rk_inter_ground, h1, h2]
  · rw [kinserLHS_of_lt M (by omega), kinserLHS_of_lt M (by omega)]

/-- Replacing each set in `X` by its intersection with `M.E` preserves `kinserRHS`. -/
theorem kinserRHS_inter_ground (M : Matroid α) (n : ℕ) (X : Fin n → Set α) :
    M.kinserRHS n (fun i ↦ X i ∩ M.E) = M.kinserRHS n X := by
  by_cases hn : 4 ≤ n
  · rw [kinserRHS_def M hn, kinserRHS_def M hn]
    have h1 : ∀ A B : Set α, M.rk ((A ∩ M.E) ∪ (B ∩ M.E)) = M.rk (A ∪ B) := fun A B ↦ by
      rw [← Set.union_inter_distrib_right, M.rk_inter_ground]
    simp only [h1]
  · rw [kinserRHS_of_lt M (by omega), kinserRHS_of_lt M (by omega)]

/-- Evaluation of `kinserLHS` is preserved along matroid isomorphisms. -/
theorem Iso.kinserLHS_image {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (n : ℕ) (X : Fin n → Set α) :
    N.kinserLHS n (fun i ↦ e.image (X i)) = M.kinserLHS n X := by
  rw [← M.kinserLHS_inter_ground n X]
  by_cases hn : 4 ≤ n
  · rw [kinserLHS_def N hn, kinserLHS_def M hn]
    have himg : ∀ i, e.image (X i ∩ M.E) = e.image (X i) := fun i ↦ e.image_inter_ground _
    have hsub : ∀ i, X i ∩ M.E ⊆ M.E := fun _ ↦ Set.inter_subset_right
    have hrk1 : ∀ A B, A ⊆ M.E → B ⊆ M.E → N.rk (e.image A ∪ e.image B) = M.rk (A ∪ B) :=
      fun A B hA hB ↦ by
        rw [← e.image_union A B, e.rk_image (Set.union_subset hA hB)]
    have hrk2 : ∀ A B C, A ⊆ M.E → B ⊆ M.E → C ⊆ M.E →
        N.rk (e.image A ∪ e.image B ∪ e.image C) = M.rk (A ∪ B ∪ C) :=
      fun A B C hA hB hC ↦ by
        rw [← e.image_union A B, ← e.image_union (A ∪ B) C,
          e.rk_image (Set.union_subset (Set.union_subset hA hB) hC)]
    simp only [← himg]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ e.rk_image (hsub i)
        · exact hrk1 _ _ (hsub _) (hsub _)
      · exact hrk2 _ _ _ (hsub _) (hsub _) (hsub _)
    · refine Finset.sum_congr rfl fun i _ ↦ hrk2 _ _ _ (hsub _) (hsub _) (hsub _)
  · rw [kinserLHS_of_lt N (by omega), kinserLHS_of_lt M (by omega)]

/-- Evaluation of `kinserRHS` is preserved along matroid isomorphisms. -/
theorem Iso.kinserRHS_image {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (n : ℕ) (X : Fin n → Set α) :
    N.kinserRHS n (fun i ↦ e.image (X i)) = M.kinserRHS n X := by
  rw [← M.kinserRHS_inter_ground n X]
  by_cases hn : 4 ≤ n
  · rw [kinserRHS_def N hn, kinserRHS_def M hn]
    have himg : ∀ i, e.image (X i ∩ M.E) = e.image (X i) := fun i ↦ e.image_inter_ground _
    have hsub : ∀ i, X i ∩ M.E ⊆ M.E := fun _ ↦ Set.inter_subset_right
    have hrk1 : ∀ A B, A ⊆ M.E → B ⊆ M.E → N.rk (e.image A ∪ e.image B) = M.rk (A ∪ B) :=
      fun A B hA hB ↦ by
        rw [← e.image_union A B, e.rk_image (Set.union_subset hA hB)]
    simp only [← himg]
    congr 1
    · congr 1
      · congr 1
        · exact hrk1 _ _ (hsub _) (hsub _)
        · exact hrk1 _ _ (hsub _) (hsub _)
      · refine Finset.sum_congr rfl fun i _ ↦ hrk1 _ _ (hsub _) (hsub _)
    · refine Finset.sum_congr rfl fun i _ ↦ hrk1 _ _ (hsub _) (hsub _)
  · rw [kinserRHS_of_lt N (by omega), kinserRHS_of_lt M (by omega)]

/-- Membership in `IsInKinserClass · n` is invariant under matroid isomorphism. -/
theorem Iso.isInKinserClass_iff {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (n : ℕ) : M.IsInKinserClass n ↔ N.IsInKinserClass n := by
  rw [Matroid.isInKinserClass_iff, Matroid.isInKinserClass_iff]
  refine and_congr_right fun hn ↦ ⟨fun h Y ↦ ?_, fun h X ↦ ?_⟩
  · rw [← e.symm.kinserLHS_image n Y, ← e.symm.kinserRHS_image n Y]
    exact h (fun i ↦ e.symm.image (Y i))
  · rw [← e.kinserLHS_image n X, ← e.kinserRHS_image n X]
    exact h (fun i ↦ e.image (X i))

/-- Membership in `IsInKinserClass · n` is invariant under `IsIso`. -/
theorem IsIso.isInKinserClass_iff {β : Type*} {M : Matroid α} {N : Matroid β} (h : M.IsIso N)
    (n : ℕ) : M.IsInKinserClass n ↔ N.IsInKinserClass n :=
  let ⟨e⟩ := h; e.isInKinserClass_iff n

/-- Membership in `\mathcal{K}_\infty` is invariant under `Matroid.Iso`. -/
theorem Iso.isInKinserClassInf_iff {β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N) :
    M.IsInKinserClassInf ↔ N.IsInKinserClassInf :=
  ⟨fun hM _ hn ↦ (e.isInKinserClass_iff _).mp (hM hn),
    fun hN _ hn ↦ (e.isInKinserClass_iff _).mpr (hN hn)⟩

/-- Membership in `\mathcal{K}_\infty` is invariant under `IsIso`. -/
theorem IsIso.isInKinserClassInf_iff {β : Type*} {M : Matroid α} {N : Matroid β} (h : M.IsIso N) :
    M.IsInKinserClassInf ↔ N.IsInKinserClassInf :=
  let ⟨e⟩ := h; e.isInKinserClassInf_iff

/-- Membership in `IsInDualKinserClass · n` is invariant under `Matroid.Iso`. -/
theorem Iso.isInDualKinserClass_iff {β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (n : ℕ) : M.IsInDualKinserClass n ↔ N.IsInDualKinserClass n :=
  e.dual.isInKinserClass_iff n

/-- Membership in `IsInDualKinserClass · n` is invariant under `IsIso`. -/
theorem IsIso.isInDualKinserClass_iff {β : Type*} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) (n : ℕ) : M.IsInDualKinserClass n ↔ N.IsInDualKinserClass n :=
  let ⟨e⟩ := h; e.isInDualKinserClass_iff n

end KinserDefinitions

/-! ### 2. Kinser's Theorem for Finite-Dimensional Subspaces and Representable Matroids -/

section KinserRepresentable

private lemma kinser_prefix_telescope {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {n : ℕ} (hn : 4 ≤ n) (S : Fin n → Submodule K V)
    [∀ i : Fin n, FiniteDimensional K ↥(S i)] :
    ∀ m : ℕ, 2 ≤ m → m < n →
      ∃ P : Submodule K V, FiniteDimensional K ↥P ∧ P ≤ S ⟨1, by omega⟩ ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ m → ∃ hk : k < n, P ≤ S ⟨k, hk⟩) ∧
        (∑ i : Fin n with 2 ≤ i.val ∧ i.val ≤ m, Module.finrank K ↥(S i)) +
          Module.finrank K ↥(S ⟨1, by omega⟩) +
          (∑ i : Fin n with 3 ≤ i.val ∧ i.val ≤ m,
            Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨i.val - 1, by omega⟩ ⊔ S i)) ≤
          Module.finrank K ↥P +
            (∑ i : Fin n with 2 ≤ i.val ∧ i.val ≤ m, Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S i)) +
            (∑ i : Fin n with 3 ≤ i.val ∧ i.val ≤ m,
              Module.finrank K ↥(S ⟨i.val - 1, by omega⟩ ⊔ S i)) := by
  intro m hm2 hmn
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      refine ⟨S ⟨1, by omega⟩ ⊓ S ⟨2, by omega⟩, Submodule.finiteDimensional_inf_left _ _,
        inf_le_left, ?_, ?_⟩
      · intro j hj2 hjle
        have hjeq : j = 2 := by omega
        subst hjeq
        exact ⟨by omega, inf_le_right⟩
      · have hf2 : (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val ∧
          i.val ≤ 2) = {⟨2, by omega⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        have hf3 : (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val ∧ i.val ≤ 2) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hf2, hf3, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty,
          Finset.sum_empty]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S ⟨1, by omega⟩) (S ⟨2, by omega⟩)
        omega
    · obtain ⟨Pk, hPk_fd, hPk_s1, hPk_le, hk_ineq⟩ := ih (by omega) (by omega)
      obtain ⟨_, hPk_sk⟩ := hPk_le k (by omega) le_rfl
      have hsubmod :
          Module.finrank K ↥(S ⟨k + 1, hmn⟩ ⊔ Pk) +
            Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) ≤
            Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) +
              Module.finrank K ↥(S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) := by
        have h1 : S ⟨k + 1, hmn⟩ ⊔ Pk ≤
            (S ⟨k + 1, hmn⟩ ⊔ S ⟨1, by omega⟩) ⊓ (S ⟨k + 1, hmn⟩ ⊔ S ⟨k, by omega⟩) :=
          le_inf (sup_le_sup_left hPk_s1 _) (sup_le_sup_left hPk_sk _)
        have hm := Submodule.finrank_mono h1
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq
          (S ⟨k + 1, hmn⟩ ⊔ S ⟨1, by omega⟩) (S ⟨k + 1, hmn⟩ ⊔ S ⟨k, by omega⟩)
        have hsup : (S ⟨k + 1, hmn⟩ ⊔ S ⟨1, by omega⟩) ⊔ (S ⟨k + 1, hmn⟩ ⊔ S ⟨k, by omega⟩) =
            S ⟨1, by omega⟩ ⊔ S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩ := by
          rw [sup_assoc, sup_left_comm (S ⟨1, by omega⟩) (S ⟨k + 1, hmn⟩) (S ⟨k, by omega⟩),
            ← sup_assoc, sup_comm (S ⟨k + 1, hmn⟩) (S ⟨k + 1, hmn⟩), sup_idem,
            sup_comm (S ⟨k + 1, hmn⟩) (S ⟨1, by omega⟩ ⊔ S ⟨k, by omega⟩)]
        have hsup1 : S ⟨k + 1, hmn⟩ ⊔ S ⟨1, by omega⟩ = S ⟨1, by omega⟩ ⊔ S ⟨k + 1, hmn⟩ :=
          sup_comm _ _
        have hsup2 : S ⟨k + 1, hmn⟩ ⊔ S ⟨k, by omega⟩ = S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩ :=
          sup_comm _ _
        rw [hsup1, hsup2] at hm
        rw [hsup, hsup1, hsup2] at hmod
        omega
      have hmod2 :
          Module.finrank K ↥(S ⟨k + 1, hmn⟩ ⊔ Pk) + Module.finrank K ↥(Pk ⊓ S ⟨k + 1, hmn⟩) =
            Module.finrank K ↥Pk + Module.finrank K ↥(S ⟨k + 1, hmn⟩) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Pk (S ⟨k + 1, hmn⟩)
        rwa [sup_comm Pk (S ⟨k + 1, hmn⟩)] at h
      have hsplit2 : ∀ f : Fin n → ℕ,
          (∑ i : Fin n with 2 ≤ i.val ∧ i.val ≤ k + 1, f i) =
            (∑ i : Fin n with 2 ≤ i.val ∧ i.val ≤ k, f i) + f ⟨k + 1, hmn⟩ := by
        intro f
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val ∧ i.val ≤ k)
            ({⟨k + 1, hmn⟩} : Finset (Fin n)) := by
          simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ,
            true_and]
          omega
        have hun : (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val ∧ i.val ≤ k + 1) =
            (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val ∧ i.val ≤ k) ∪ {⟨k + 1, hmn⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
      have hsplit3 : ∀ f : Fin n → ℕ,
          (∑ i : Fin n with 3 ≤ i.val ∧ i.val ≤ k + 1, f i) =
            (∑ i : Fin n with 3 ≤ i.val ∧ i.val ≤ k, f i) + f ⟨k + 1, hmn⟩ := by
        intro f
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val ∧ i.val ≤ k)
            ({⟨k + 1, hmn⟩} : Finset (Fin n)) := by
          simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ,
            true_and]
          omega
        have hun : (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val ∧ i.val ≤ k + 1) =
            (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val ∧ i.val ≤ k) ∪ {⟨k + 1, hmn⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
      refine ⟨Pk ⊓ S ⟨k + 1, hmn⟩, Submodule.finiteDimensional_inf_left _ _,
        hPk_s1.trans' inf_le_left, ?_, ?_⟩
      · intro j hj2 hjle
        by_cases hjk : j = k + 1
        · subst hjk; exact ⟨hmn, inf_le_right⟩
        · obtain ⟨hj_lt, hle⟩ := hPk_le j hj2 (by omega)
          exact ⟨hj_lt, inf_le_left.trans hle⟩
      · rw [hsplit2 (fun i ↦ Module.finrank K ↥(S i)),
          hsplit3 (fun i ↦ Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨i.val - 1, by omega⟩ ⊔ S i)),
          hsplit2 (fun i ↦ Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S i)),
          hsplit3 (fun i ↦ Module.finrank K ↥(S ⟨i.val - 1, by omega⟩ ⊔ S i))]
        have ht1 :
            Module.finrank K
                ↥(S ⟨1, by omega⟩ ⊔ S ⟨(⟨k + 1, hmn⟩ : Fin n).val - 1, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) =
              Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) := by
          have hi : (⟨(⟨k + 1, hmn⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel k 1)
          rw [hi]
        have ht2 :
            Module.finrank K
                ↥(S ⟨(⟨k + 1, hmn⟩ : Fin n).val - 1, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) =
              Module.finrank K ↥(S ⟨k, by omega⟩ ⊔ S ⟨k + 1, hmn⟩) := by
          have hi : (⟨(⟨k + 1, hmn⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel k 1)
          rw [hi]
        rw [ht1, ht2]
        omega

/-- **Kinser's Subspace Inequality (2011, Theorem 1)**: any `n ≥ 4` finite-dimensional subspaces
`S : Fin n → Submodule K V` over a division ring `K` satisfy the `n`-th Kinser inequality under
`Module.finrank K`. -/
theorem kinser_submodule_finrank {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hn : 4 ≤ n) (S : Fin n → Submodule K V)
    [∀ i : Fin n, FiniteDimensional K ↥(S i)] :
    (∑ i : Fin n with 2 ≤ i.val, Module.finrank K ↥(S i)) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨1, by omega⟩) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨2, by omega⟩ ⊔ S ⟨n - 1, by omega⟩) +
        (∑ i : Fin n with 3 ≤ i.val,
          Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S ⟨i.val - 1, by omega⟩ ⊔ S i)) ≤
      Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨2, by omega⟩) +
        Module.finrank K ↥(S ⟨0, by omega⟩ ⊔ S ⟨n - 1, by omega⟩) +
        (∑ i : Fin n with 2 ≤ i.val, Module.finrank K ↥(S ⟨1, by omega⟩ ⊔ S i)) +
        (∑ i : Fin n with 3 ≤ i.val,
          Module.finrank K ↥(S ⟨i.val - 1, by omega⟩ ⊔ S i)) := by
  classical
  let T : Submodule K V :=
    (Finset.Icc 2 (n - 1)).inf fun k ↦ if hk : k < n then S ⟨k, hk⟩ else ⊥
  have hT_le : ∀ k, 2 ≤ k → k < n → ∃ hk : k < n, T ≤ S ⟨k, hk⟩ := fun k hk2 hkn ↦ by
    refine ⟨hkn, (Finset.inf_le (Finset.mem_Icc.mpr ⟨hk2, by omega⟩)).trans ?_⟩
    simp [hkn]
  have hT_fd : FiniteDimensional K ↥T := by
    have : T ≤ S ⟨2, by omega⟩ := (hT_le 2 le_rfl (by omega)).2
    exact Submodule.finiteDimensional_of_le this
  let s0 := S ⟨0, by omega⟩
  let s1 := S ⟨1, by omega⟩
  let s2 := S ⟨2, by omega⟩
  let sn := S ⟨n - 1, by omega⟩
  have hT2 : T ≤ s2 := (hT_le 2 le_rfl (by omega)).2
  have hTn : T ≤ sn := (hT_le (n - 1) (by omega) (by omega)).2
  have hstep1 : Module.finrank K ↥(s0 ⊔ T) + Module.finrank K ↥(s0 ⊔ s2 ⊔ sn) ≤
      Module.finrank K ↥(s0 ⊔ s2) + Module.finrank K ↥(s0 ⊔ sn) := by
    have h1 : s0 ⊔ T ≤ (s0 ⊔ s2) ⊓ (s0 ⊔ sn) :=
      le_inf (sup_le_sup_left hT2 s0) (sup_le_sup_left hTn s0)
    have hm := Submodule.finrank_mono h1
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (s0 ⊔ s2) (s0 ⊔ sn)
    have hsup : (s0 ⊔ s2) ⊔ (s0 ⊔ sn) = s0 ⊔ s2 ⊔ sn := by
      rw [sup_assoc, sup_left_comm s2 s0 sn, ← sup_assoc, sup_idem, sup_assoc]
    rw [hsup] at hmod
    omega
  have hstep2 : Module.finrank K ↥T + Module.finrank K ↥(s0 ⊔ s1) ≤
      Module.finrank K ↥(s0 ⊔ T) + Module.finrank K ↥(T ⊔ s1) := by
    have h1 : T ≤ (T ⊔ s0) ⊓ (T ⊔ s1) := le_inf le_sup_left le_sup_left
    have h2 : s0 ⊔ s1 ≤ (T ⊔ s0) ⊔ (T ⊔ s1) :=
      sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
    have hm1 := Submodule.finrank_mono h1
    have hm2 := Submodule.finrank_mono h2
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (T ⊔ s0) (T ⊔ s1)
    rw [sup_comm T s0] at hm1 hm2 hmod
    omega
  have hstep3 : Module.finrank K ↥(T ⊔ s1) + Module.finrank K ↥(s1 ⊓ T) =
      Module.finrank K ↥T + Module.finrank K ↥s1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T s1
    rwa [inf_comm T s1] at h
  obtain ⟨P, hP_fd, hP_s1, hP_le, hP_tel⟩ := kinser_prefix_telescope hn S (n - 1) (by omega)
    (by omega)
  have hP_le_T : P ≤ s1 ⊓ T := by
    refine le_inf hP_s1 (Finset.le_inf fun k hk ↦ ?_)
    have hk_cc := Finset.mem_Icc.mp hk
    have hkn : k < n := by omega
    split_ifs
    exact (hP_le k hk_cc.1 hk_cc.2).2
  have hP_finrank_le : Module.finrank K ↥P ≤ Module.finrank K ↥(s1 ⊓ T) :=
    Submodule.finrank_mono hP_le_T
  have hfilt2 : (Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val ∧ i.val ≤ n - 1) =
      Finset.univ.filter fun i : Fin n ↦ 2 ≤ i.val := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hfilt3 : (Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val ∧ i.val ≤ n - 1) =
      Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.val := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt2, hfilt3] at hP_tel
  change _ + Module.finrank K ↥s1 + _ ≤ _ at hP_tel
  change _ + Module.finrank K ↥(s0 ⊔ s1) + Module.finrank K ↥(s0 ⊔ s2 ⊔ sn) + _ ≤
    Module.finrank K ↥(s0 ⊔ s2) + Module.finrank K ↥(s0 ⊔ sn) + _ + _
  omega

private lemma vectorMatroid_rk_eq_finrank_of_rankFinite {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α)
    [hv : (vectorMatroid K v E).RankFinite] (X : Set α) :
    (vectorMatroid K v E).rk X = Module.finrank K ↥(Submodule.span K (v '' (X ∩ E))) := by
  have _ : Module.Finite K ↥(Submodule.span K (v '' (X ∩ E))) := by
    obtain ⟨I, hI⟩ := (vectorMatroid K v E).exists_isBasis (X ∩ E) Set.inter_subset_right
    have hIfin : I.Finite := hI.indep.finite
    have hspan : Submodule.span K (v '' (X ∩ E)) = Submodule.span K (v '' I) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono hI.subset))
      rintro _ ⟨a, haXE, rfl⟩
      have ha_cl : a ∈ (vectorMatroid K v E).closure I := hI.subset_closure haXE
      have hIE : I ⊆ E := hI.indep.subset_ground
      rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left hIE] at ha_cl
      exact ha_cl.2
    rw [hspan]
    exact Module.Finite.span_of_finite K (hIfin.image v)
  exact vectorMatroid_rk_eq_finrank K v E X

/-- Every finite-rank matroid linearly representable over a division ring `K` satisfies the
`n`-th Kinser inequality for every `n ≥ 4`. -/
theorem IsRepresentableOver.isInKinserClass {K : Type*} [DivisionRing K] {α : Type*}
    {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K) {n : ℕ} (hn : 4 ≤ n) :
    M.IsInKinserClass n := by
  classical
  rw [isInKinserClass_iff, and_iff_right hn]
  intro X
  obtain ⟨v, hMv⟩ := hrep
  have _ : (vectorMatroid K v M.E).RankFinite := by rwa [← hMv]
  let S : Fin n → Submodule K (M.E →₀ K) := fun i ↦ Submodule.span K (v '' (X i ∩ M.E))
  have _ : ∀ i : Fin n, FiniteDimensional K ↥(S i) := fun i ↦ by
    obtain ⟨I, hI⟩ := M.exists_isBasis (X i ∩ M.E) Set.inter_subset_right
    have hIfin : I.Finite := hI.indep.finite
    have hspan : S i = Submodule.span K (v '' I) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (image_mono hI.subset))
      rintro _ ⟨a, haXE, rfl⟩
      have ha_cl : a ∈ M.closure I := hI.subset_closure haXE
      rw [hMv, mem_vectorMatroid_closure_iff,
        inter_eq_self_of_subset_left (hMv ▸ hI.indep.subset_ground)] at ha_cl
      exact ha_cl.2
    change Module.Finite K ↥(S i)
    rw [hspan]
    exact Module.Finite.span_of_finite K (hIfin.image v)
  have hrk1 : ∀ i, M.rk (X i) = Module.finrank K ↥(S i) := fun i ↦ by
    calc M.rk (X i) = (vectorMatroid K v M.E).rk (X i) := congrArg (·.rk (X i)) hMv
      _ = Module.finrank K ↥(S i) := vectorMatroid_rk_eq_finrank_of_rankFinite v M.E (X i)
  have hrk2 : ∀ i j, M.rk (X i ∪ X j) = Module.finrank K ↥(S i ⊔ S j) := fun i j ↦ by
    calc M.rk (X i ∪ X j) = (vectorMatroid K v M.E).rk (X i ∪ X j) :=
          congrArg (·.rk (X i ∪ X j)) hMv
      _ = Module.finrank K ↥(S i ⊔ S j) := by
          rw [vectorMatroid_rk_eq_finrank_of_rankFinite, Set.union_inter_distrib_right,
            Set.image_union, Submodule.span_union]
  have hrk3 : ∀ i j k, M.rk (X i ∪ X j ∪ X k) = Module.finrank K ↥(S i ⊔ S j ⊔ S k) :=
    fun i j k ↦ by
      calc M.rk (X i ∪ X j ∪ X k) = (vectorMatroid K v M.E).rk (X i ∪ X j ∪ X k) :=
            congrArg (·.rk (X i ∪ X j ∪ X k)) hMv
        _ = Module.finrank K ↥(S i ⊔ S j ⊔ S k) := by
            rw [vectorMatroid_rk_eq_finrank_of_rankFinite, Set.union_inter_distrib_right,
              Set.union_inter_distrib_right, Set.image_union, Set.image_union,
              Submodule.span_union, Submodule.span_union]
  rw [kinserLHS_def M hn, kinserRHS_def M hn]
  simp_rw [hrk1, hrk2, hrk3]
  exact kinser_submodule_finrank hn S

/-- Every finite-rank matroid linearly representable over a division ring `K` belongs to
`\mathcal{K}_\infty`. -/
theorem IsRepresentableOver.isInKinserClassInf {K : Type*} [DivisionRing K] {α : Type*}
    {M : Matroid α} [M.RankFinite] (hrep : M.IsRepresentableOver K) :
    M.IsInKinserClassInf :=
  fun _ hn ↦ hrep.isInKinserClass hn

end KinserRepresentable

/-! ### 3. Rank-Axiom Language, Open Conjectures, and Base Witnesses -/

section RankAxiomsAndConjectures

/-- Boolean combinations of `k` ground-set variables, representing the argument of a rank
function in a rank axiom. -/
inductive RankTerm (k : ℕ) : Type
  | empty : RankTerm k
  | ground : RankTerm k
  | var : Fin k → RankTerm k
  | union : RankTerm k → RankTerm k → RankTerm k
  | inter : RankTerm k → RankTerm k → RankTerm k
  | sdiff : RankTerm k → RankTerm k → RankTerm k
  deriving DecidableEq

/-- Evaluating a `RankTerm k` at subsets `X : Fin k → Set α` inside the ground set `M.E`. -/
def RankTerm.eval {α : Type*} (M : Matroid α) {k : ℕ} (X : Fin k → Set α) :
    RankTerm k → Set α
  | .empty => ∅
  | .ground => M.E
  | .var i => X i ∩ M.E
  | .union a b => a.eval M X ∪ b.eval M X
  | .inter a b => a.eval M X ∩ b.eval M X
  | .sdiff a b => a.eval M X \ b.eval M X

/-- First-order quantifier-free Boolean combinations of linear rank inequalities of arity `k`. -/
inductive RankFormula (k : ℕ) : Type
  | le : List (ℕ × RankTerm k) → List (ℕ × RankTerm k) → RankFormula k
  | not : RankFormula k → RankFormula k
  | and : RankFormula k → RankFormula k → RankFormula k
  | or : RankFormula k → RankFormula k → RankFormula k
  deriving DecidableEq

/-- Evaluating a `RankFormula k` at a specific `k`-tuple of subsets `X : Fin k → Set α` in `M`. -/
noncomputable def RankFormula.HoldsAt {α : Type*} (M : Matroid α) {k : ℕ} (X : Fin k → Set α) :
    RankFormula k → Prop
  | .le lhs rhs =>
      (lhs.map fun p ↦ p.1 * M.rk (p.2.eval M X)).sum ≤
        (rhs.map fun p ↦ p.1 * M.rk (p.2.eval M X)).sum
  | .not φ => ¬ φ.HoldsAt M X
  | .and φ ψ => φ.HoldsAt M X ∧ ψ.HoldsAt M X
  | .or φ ψ => φ.HoldsAt M X ∨ ψ.HoldsAt M X

/-- Universal validity of a `RankFormula k` over all `k`-tuples of subsets of `M.E`. -/
def RankFormula.Holds {α : Type*} (M : Matroid α) {k : ℕ} (φ : RankFormula k) : Prop :=
  ∀ X : Fin k → Set α, (∀ i, X i ⊆ M.E) → φ.HoldsAt M X

/-- `RankTerm.eval` always produces a subset of `M.E`. -/
theorem RankTerm.eval_subset_ground {α : Type*} (M : Matroid α) {k : ℕ} (X : Fin k → Set α)
    (t : RankTerm k) : t.eval M X ⊆ M.E := by
  induction t with
  | empty => exact Set.empty_subset _
  | ground => exact Subset.rfl
  | var _ => exact Set.inter_subset_right
  | union _ _ iha ihb => exact Set.union_subset iha ihb
  | inter _ _ iha _ => exact Set.inter_subset_left.trans iha
  | sdiff _ _ iha _ => exact Set.sdiff_subset.trans iha

/-- The explicit `RankFormula n` encoding the `n`-th Kinser inequality (for `4 ≤ n`). -/
def kinserFormula {n : ℕ} (hn : 4 ≤ n) : RankFormula n :=
  let singletons : List (ℕ × RankTerm n) :=
    (List.finRange n).filterMap fun i ↦ if 2 ≤ i.val then some (1, .var i) else none
  let lhsTriples : List (ℕ × RankTerm n) :=
    (List.finRange n).filterMap fun i ↦
      if 3 ≤ i.val then
        some (1, .union (.union (.var ⟨1, by omega⟩) (.var ⟨i.val - 1, by omega⟩)) (.var i))
      else none
  let rhsPairs2 : List (ℕ × RankTerm n) :=
    (List.finRange n).filterMap fun i ↦
      if 2 ≤ i.val then some (1, .union (.var ⟨1, by omega⟩) (.var i)) else none
  let rhsPairs3 : List (ℕ × RankTerm n) :=
    (List.finRange n).filterMap fun i ↦
      if 3 ≤ i.val then some (1, .union (.var ⟨i.val - 1, by omega⟩) (.var i)) else none
  .le
    (singletons ++
      [(1, .union (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)),
       (1, .union (.union (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
         (.var ⟨n - 1, by omega⟩))] ++
      lhsTriples)
    ([(1, .union (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩)),
      (1, .union (.var ⟨0, by omega⟩) (.var ⟨n - 1, by omega⟩))] ++
      rhsPairs2 ++ rhsPairs3)

private lemma list_sum_filterMap_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (P : α → Prop) [DecidablePred P] (f : α → ℕ) :
    (l.filterMap (fun i ↦ if P i then some (f i) else none)).sum =
      ∑ i ∈ l.toFinset with P i, f i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha_not : a ∉ t := (List.nodup_cons.mp hl).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
    by_cases ha : P a
    · have ha_mem : a ∉ t.toFinset.filter P := by
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact fun h ↦ ha_not h.1
      have hf_eq : (a :: t).toFinset.filter P = insert a (t.toFinset.filter P) := by
        ext x
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hPx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hPx⟩
        · rintro (rfl | ⟨hx, hPx⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr hx, hPx⟩
      rw [List.filterMap_cons]
      split_ifs
      rw [List.sum_cons, ih ht_nd, hf_eq, Finset.sum_insert ha_mem]
    · have hf_eq : (a :: t).toFinset.filter P = t.toFinset.filter P := by
        ext x
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
        exact ⟨fun ⟨hx, hPx⟩ ↦ ⟨hx.elim (fun h ↦ (ha (h ▸ hPx)).elim) id, hPx⟩,
          fun ⟨hx, hPx⟩ ↦ ⟨Or.inr hx, hPx⟩⟩
      rw [List.filterMap_cons]
      split_ifs
      rw [ih ht_nd, hf_eq]

private lemma sum_filterMap_ite_eq {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → ℕ) :
    ((List.finRange n).filterMap (fun i ↦ if P i then some (f i) else none)).sum =
      ∑ i : Fin n with P i, f i := by
  rw [list_sum_filterMap_nodup (List.finRange n) (List.nodup_finRange n) P f]
  congr 1
  ext x
  simp

/-- `kinserFormula hn` holds in `M` if and only if `M` belongs to `IsInKinserClass M n`. -/
theorem kinserFormula_holds_iff {α : Type*} (M : Matroid α) {n : ℕ} (hn : 4 ≤ n) :
    (kinserFormula hn).Holds M ↔ M.IsInKinserClass n := by
  rw [RankFormula.Holds, isInKinserClass_iff, and_iff_right hn]
  have hmap_eval : ∀ (X : Fin n → Set α) (P : Fin n → Prop) [DecidablePred P]
      (g : Fin n → RankTerm n),
      (((List.finRange n).filterMap fun i ↦ if P i then some (1, g i) else none).map
        fun p ↦ p.1 * M.rk (p.2.eval M X)).sum =
        ∑ i : Fin n with P i, M.rk ((g i).eval M X) := by
    intro X P _ g
    have hmap : ((List.finRange n).filterMap fun i ↦ if P i then some (1, g i) else none).map
        (fun p ↦ p.1 * M.rk (p.2.eval M X)) =
        (List.finRange n).filterMap fun i ↦
          if P i then some (M.rk ((g i).eval M X)) else none := by
      induction List.finRange n with
      | nil => simp
      | cons a l ih =>
        by_cases ha : P a <;> simp [ha, ih]
    rw [hmap, sum_filterMap_ite_eq]
  constructor
  · intro h X
    have hX := h (fun i ↦ X i ∩ M.E) (fun _ ↦ Set.inter_subset_right)
    simp only [kinserFormula, RankFormula.HoldsAt, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
      hmap_eval, RankTerm.eval] at hX
    have hsub : ∀ i, X i ∩ M.E ∩ M.E = X i ∩ M.E := fun i ↦ by
      rw [Set.inter_assoc, Set.inter_self]
    simp only [hsub] at hX
    rw [← M.kinserLHS_inter_ground n X, ← M.kinserRHS_inter_ground n X,
      kinserLHS_def M hn, kinserRHS_def M hn]
    simpa only [add_assoc] using hX
  · intro h X _
    have hX := h X
    rw [kinserLHS_def M hn, kinserRHS_def M hn] at hX
    simp only [kinserFormula, RankFormula.HoldsAt, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
      hmap_eval, RankTerm.eval]
    have h1 : ∀ i, M.rk (X i ∩ M.E) = M.rk (X i) := fun i ↦ M.rk_inter_ground _
    have h2 : ∀ i j, M.rk ((X i ∩ M.E) ∪ (X j ∩ M.E)) = M.rk (X i ∪ X j) := fun i j ↦ by
      rw [← Set.union_inter_distrib_right, M.rk_inter_ground]
    have h3 : ∀ i j k, M.rk (((X i ∩ M.E) ∪ (X j ∩ M.E)) ∪ (X k ∩ M.E)) =
        M.rk (X i ∪ X j ∪ X k) := fun i j k ↦ by
      rw [← Set.union_inter_distrib_right, ← Set.union_inter_distrib_right, M.rk_inter_ground]
    simp only [h1, h2, h3]
    simpa only [add_assoc] using hX

/-- **Mayhew–Newman–Whittle Finite Rank-Axiom Impossibility Conjecture**: it is impossible to
characterize the class of field-representable finite matroids using a finite collection of
quantifier-free rank-inequality formulas. -/
def FiniteRankAxiomImpossibilityConjecture : Prop :=
  ¬ ∃ (axioms : List (Σ k : ℕ, RankFormula k)),
    ∀ (m : ℕ) (M : Matroid (Fin m)),
      (∃ (K : Type) (_ : Field K), M.IsRepresentableOver K) ↔ ∀ a ∈ axioms, a.2.Holds M

/-- Definitional expansion of `Matroid.FiniteRankAxiomImpossibilityConjecture`. -/
theorem finiteRankAxiomImpossibilityConjecture_def :
    FiniteRankAxiomImpossibilityConjecture ↔
      ¬ ∃ (axioms : List (Σ k : ℕ, RankFormula k)),
        ∀ (m : ℕ) (M : Matroid (Fin m)),
          (∃ (K : Type) (_ : Field K), M.IsRepresentableOver K) ↔
            ∀ a ∈ axioms, a.2.Holds M :=
  Iff.rfl

/-- **Open Conjecture (Cameron, Ch. 8)**: no Kinser class `\mathcal{K}_n` with `n > 5` is
closed under matroid duality. -/
def KinserClassNotDualClosedConjecture : Prop :=
  ∀ n : ℕ, 5 < n → ∃ (m : ℕ) (M : Matroid (Fin m)),
    M.IsInKinserClass n ∧ ¬ M.IsInDualKinserClass n

/-- Definitional expansion of `Matroid.KinserClassNotDualClosedConjecture`. -/
theorem kinserClassNotDualClosedConjecture_def :
    KinserClassNotDualClosedConjecture ↔
      ∀ n : ℕ, 5 < n → ∃ (m : ℕ) (M : Matroid (Fin m)),
        M.IsInKinserClass n ∧ ¬ M.IsInDualKinserClass n :=
  Iff.rfl

/-- **Open Conjecture (Cameron, Ch. 8)**: for every `n > 4`, `\mathcal{K}_{n+1}^* ⊆ \mathcal{K}_n`
on finite matroids. -/
def KinserDualShiftConjecture : Prop :=
  ∀ n : ℕ, 4 < n → ∀ (m : ℕ) (M : Matroid (Fin m)),
    M.IsInDualKinserClass (n + 1) → M.IsInKinserClass n

/-- Definitional expansion of `Matroid.KinserDualShiftConjecture`. -/
theorem kinserDualShiftConjecture_def :
    KinserDualShiftConjecture ↔
      ∀ n : ℕ, 4 < n → ∀ (m : ℕ) (M : Matroid (Fin m)),
        M.IsInDualKinserClass (n + 1) → M.IsInKinserClass n :=
  Iff.rfl

private def isoRestrictMapEquiv {α β : Type*} (M : Matroid α) (eqv : M.E ≃ β) :
    M.Iso ((M.restrictSubtype M.E).mapEquiv eqv) :=
  let hmem : ∀ x : β, x ∈ ((M.restrictSubtype M.E).mapEquiv eqv).E := fun x ↦ by
    rw [mapEquiv_ground_eq, restrictSubtype_ground]
    exact ⟨eqv.symm x, Set.mem_univ _, by simp⟩
  Matroid.Iso.ofForallIndep
    (eqv.trans (Equiv.subtypeUnivEquiv hmem).symm) fun I ↦ by
      have hsub :
          Subtype.val '' ((eqv.trans (Equiv.subtypeUnivEquiv hmem).symm) '' I) = eqv '' I := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have himg : eqv.symm '' (eqv '' I) = I := by ext y; simp
      rw [hsub, mapEquiv_indep_iff, himg, restrictSubtype_indep_iff]

/-- Lift `KinserDualShiftConjecture` to arbitrary finite matroids `M : Matroid α`. -/
theorem KinserDualShiftConjecture.for_finite (h : KinserDualShiftConjecture) {n : ℕ}
    (hn : 4 < n) {α : Type*} (M : Matroid α) [M.Finite]
    (hdual : M.IsInDualKinserClass (n + 1)) : M.IsInKinserClass n := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let m := Fintype.card M.E
  let eqv : M.E ≃ Fin m := Fintype.equivFin M.E
  let N : Matroid (Fin m) := (M.restrictSubtype M.E).mapEquiv eqv
  have hiso : M.Iso N := isoRestrictMapEquiv M eqv
  have hN : N.IsInDualKinserClass (n + 1) := (hiso.isInDualKinserClass_iff (n + 1)).mp hdual
  exact (hiso.isInKinserClass_iff n).mpr (h n hn m N hN)

/-- **Open Conjecture (Cameron, Ch. 8)**: `\mathcal{K}_\infty` is self-dual
(`\mathcal{K}_\infty^* = \mathcal{K}_\infty`) on finite matroids. -/
def KinserInfDualClosedConjecture : Prop :=
  ∀ (m : ℕ) (M : Matroid (Fin m)), M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf

/-- Definitional expansion of `Matroid.KinserInfDualClosedConjecture`. -/
theorem kinserInfDualClosedConjecture_def :
    KinserInfDualClosedConjecture ↔
      ∀ (m : ℕ) (M : Matroid (Fin m)), M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf :=
  Iff.rfl

/-- Lift `KinserInfDualClosedConjecture` to arbitrary finite matroids `M : Matroid α`. -/
theorem KinserInfDualClosedConjecture.for_finite (h : KinserInfDualClosedConjecture)
    {α : Type*} (M : Matroid α) [M.Finite] :
    M.IsInDualKinserClassInf ↔ M.IsInKinserClassInf := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  let m := Fintype.card M.E
  let eqv : M.E ≃ Fin m := Fintype.equivFin M.E
  let N : Matroid (Fin m) := (M.restrictSubtype M.E).mapEquiv eqv
  have hiso : M.Iso N := isoRestrictMapEquiv M eqv
  have h1 : M.IsInDualKinserClassInf ↔ N.IsInDualKinserClassInf :=
    ⟨fun hM n hn ↦ (hiso.dual.isInKinserClass_iff n).mp (hM hn),
      fun hN n hn ↦ (hiso.dual.isInKinserClass_iff n).mpr (hN hn)⟩
  have h2 : M.IsInKinserClassInf ↔ N.IsInKinserClassInf := hiso.isInKinserClassInf_iff
  rw [h1, h2]
  exact h m N

end RankAxiomsAndConjectures

/-! ### 4. Base-Case Witnesses -/

section Witnesses

/-- Every finite free matroid `freeOn E` belongs to `\mathcal{K}_\infty`. -/
theorem freeOn_isInKinserClassInf {α : Type*} {E : Set α} (hE : E.Finite) :
    (freeOn E).IsInKinserClassInf := by
  have _ : (freeOn E).Finite := ⟨hE⟩
  exact (isRepresentableOver_freeOn ℚ E).isInKinserClassInf

/-- Positive and negative base witnesses for `\mathcal{K}_\infty` and `\mathcal{K}_n` on
`freeOn (Set.univ : Set (Fin 4))`. -/
theorem freeOn_fin_four_isInKinserClassInf :
    (freeOn (Set.univ : Set (Fin 4))).IsInKinserClassInf ∧
      ¬ (freeOn (Set.univ : Set (Fin 4))).IsInKinserClass 3 :=
  ⟨freeOn_isInKinserClassInf Set.finite_univ, fun h ↦ by have := h.four_le; omega⟩

end Witnesses

end Matroid
