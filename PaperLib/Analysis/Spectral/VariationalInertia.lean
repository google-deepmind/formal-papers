/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Variational Inertia, Courant–Fischer Min-Max Eigenvalues, and Involution Merging

Variational spectral theory for pairs of bilinear forms `(a, b)` on real vector spaces: submodule
definiteness, negative inertia (Morse) index, orthogonal splitting invariance (projection-bundled
and projection-free), generalized eigenspaces, Courant–Fischer min-max eigenvalues with Rayleigh
boundedness and eigenbasis characterization, principal eigenvalue and ground-state criteria, and
linear involution parity decomposition with two-pointer sorted spectral merging.

## Main declarations

* Definiteness & orthogonality: `LinearMap.BilinForm.IsNegDefOn`, `LinearMap.BilinForm.IsPosDefOn`,
  `LinearMap.BilinForm.IsNonnegOn`, `LinearMap.BilinForm.IsSubmoduleOrtho`, and `ℝ` witnesses.
* Negative inertia & splitting: `LinearMap.BilinForm.negDefDims`,
  `LinearMap.BilinForm.negInertiaIndex`, `LinearMap.BilinForm.negInertiaIndex_mono`,
  `LinearMap.BilinForm.negInertiaIndex_bot`, `LinearMap.BilinForm.negDefDims_eq_of_orthogonal_proj`,
  `LinearMap.BilinForm.negInertiaIndex_eq_of_orthogonal_proj`,
  `LinearMap.BilinForm.negInertiaIndex_eq_of_orthogonal_proj_of_isPosDefOn`,
  `LinearMap.BilinForm.negDefDims_eq_of_exists_ortho_decomp`,
  `LinearMap.BilinForm.negInertiaIndex_eq_of_exists_ortho_decomp`.
* Generalized eigenspaces & inertia count: `LinearMap.BilinForm.genEigenspace`,
  `LinearMap.BilinForm.IsGenEigenvec`,
  `LinearMap.BilinForm.negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs`,
  `LinearMap.BilinForm.neg_eigenvalue_count_eq_of_orthogonal_proj`,
  `LinearMap.BilinForm.neg_eigenvalue_count_eq_of_exists_ortho_decomp`.
* Courant–Fischer min-max: `LinearMap.BilinForm.rayleighQuotient`,
  `LinearMap.BilinForm.subspaceRayleighSet`, `LinearMap.BilinForm.subspaceRayleighSup`,
  `LinearMap.BilinForm.courantFischerSet`, `LinearMap.BilinForm.courantFischer`,
  `LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite`,
  `LinearMap.BilinForm.exists_submodule_le_finrank_eq`,
  `LinearMap.BilinForm.exists_ne_zero_of_finrank_pos`,
  `LinearMap.BilinForm.courantFischer_le_of_le`, `LinearMap.BilinForm.courantFischer_le_succ`,
  `LinearMap.BilinForm.courantFischer_lt_of_disjoint_genEigenspace`,
  `LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal`.
* Principal eigenvalue, involution parity & sorted merge:
  `LinearMap.BilinForm.principal_eigenvalue_neg_of_zero_eigenvec_of_b_ortho`,
  `LinearMap.BilinForm.ground_state_eigenvalue_eq_zero_of_b_ne_zero`,
  `LinearMap.BilinForm.zero_eigenvec_mem_span_of_b_ne_zero`, `LinearMap.BilinForm.evenSubmodule`,
  `LinearMap.BilinForm.oddSubmodule`,
  `LinearMap.BilinForm.symmetrize_ne_zero_or_antisymmetrize_ne_zero`,
  `LinearMap.BilinForm.mergeIndices`, `LinearMap.BilinForm.sortedMerge`,
  `LinearMap.BilinForm.sortedMergeEigenvec`, `LinearMap.BilinForm.sortedMerge_monotone`,
  `LinearMap.BilinForm.sortedMerge_eigenvec_mem_genEigenspace`,
  `LinearMap.BilinForm.sortedMerge_eigenvec_orthonormal`,
  `LinearMap.BilinForm.sortedMerge_courantFischer_eq`.

## References

* Vladimir Kozlov, *Spectral properties of the Frechet derivatives of stratified steady Stokes
  waves*, arXiv:2512.03831 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### Submodule Definiteness and Mutual Orthogonality -/

section SubmoduleDefiniteness

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A bilinear form `a` is strictly negative definite on `W` if `a u u < 0` for nonzero `u ∈ W`. -/
def IsNegDefOn (a : BilinForm ℝ X) (W : Submodule ℝ X) : Prop :=
  ∀ u ∈ W, u ≠ 0 → a u u < 0

@[simp, grind =]
lemma isNegDefOn_iff (a : BilinForm ℝ X) (W : Submodule ℝ X) :
    a.IsNegDefOn W ↔ ∀ u ∈ W, u ≠ 0 → a u u < 0 := Iff.rfl

lemma isNegDefOn_bot (a : BilinForm ℝ X) : a.IsNegDefOn ⊥ :=
  fun _ hu hne ↦ False.elim (hne ((Submodule.mem_bot ℝ).mp hu))

/-- A bilinear form `a` is strictly positive definite on `W` if `0 < a u u` for nonzero `u ∈ W`. -/
def IsPosDefOn (a : BilinForm ℝ X) (W : Submodule ℝ X) : Prop :=
  ∀ u ∈ W, u ≠ 0 → 0 < a u u

@[simp, grind =]
lemma isPosDefOn_iff (a : BilinForm ℝ X) (W : Submodule ℝ X) :
    a.IsPosDefOn W ↔ ∀ u ∈ W, u ≠ 0 → 0 < a u u := Iff.rfl

lemma isPosDefOn_bot (a : BilinForm ℝ X) : a.IsPosDefOn ⊥ :=
  fun _ hu hne ↦ False.elim (hne ((Submodule.mem_bot ℝ).mp hu))

lemma isPosDefOn_neg_iff (a : BilinForm ℝ X) (W : Submodule ℝ X) :
    (-a).IsPosDefOn W ↔ a.IsNegDefOn W := by
  simp only [isPosDefOn_iff, isNegDefOn_iff, neg_apply, Left.neg_pos_iff]

lemma isNegDefOn_neg_iff (a : BilinForm ℝ X) (W : Submodule ℝ X) :
    (-a).IsNegDefOn W ↔ a.IsPosDefOn W := by
  simp only [isNegDefOn_iff, isPosDefOn_iff, neg_apply, neg_lt_zero]

/-- A bilinear form `a` is nonnegative on `W` if `0 ≤ a u u` for all `u ∈ W`. -/
def IsNonnegOn (a : BilinForm ℝ X) (W : Submodule ℝ X) : Prop := ∀ u ∈ W, 0 ≤ a u u

@[simp, grind =]
lemma isNonnegOn_iff (a : BilinForm ℝ X) (W : Submodule ℝ X) :
    a.IsNonnegOn W ↔ ∀ u ∈ W, 0 ≤ a u u := Iff.rfl

lemma isNonnegOn_bot (a : BilinForm ℝ X) : a.IsNonnegOn ⊥ := fun _ hu ↦ by
  rw [(Submodule.mem_bot ℝ).mp hu]; simp

/-- Two submodules `Y` and `Z` are mutually `a`-orthogonal if `a y z = 0` and `a z y = 0` for all
`y ∈ Y` and `z ∈ Z`. -/
def IsSubmoduleOrtho (a : BilinForm ℝ X) (Y Z : Submodule ℝ X) : Prop :=
  (∀ y ∈ Y, ∀ z ∈ Z, a y z = 0) ∧ (∀ z ∈ Z, ∀ y ∈ Y, a z y = 0)

@[simp, grind =]
lemma isSubmoduleOrtho_iff (a : BilinForm ℝ X) (Y Z : Submodule ℝ X) :
    a.IsSubmoduleOrtho Y Z ↔
      (∀ y ∈ Y, ∀ z ∈ Z, a y z = 0) ∧ (∀ z ∈ Z, ∀ y ∈ Y, a z y = 0) := Iff.rfl

variable {a : BilinForm ℝ X} {W W₁ W₂ Y Z : Submodule ℝ X}

lemma IsNegDefOn.mono (h : W₁ ≤ W₂) (hW₂ : a.IsNegDefOn W₂) : a.IsNegDefOn W₁ :=
  fun u hu hne ↦ hW₂ u (h hu) hne

lemma IsNegDefOn.eq_zero_of_nonneg (hW : a.IsNegDefOn W) {u : X} (hu : u ∈ W) (h : 0 ≤ a u u) :
    u = 0 := by by_contra hne; exact not_lt_of_ge h (hW u hu hne)

lemma IsPosDefOn.mono (h : W₁ ≤ W₂) (hW₂ : a.IsPosDefOn W₂) : a.IsPosDefOn W₁ :=
  fun u hu hne ↦ hW₂ u (h hu) hne

lemma IsPosDefOn.eq_zero_of_nonpos (hW : a.IsPosDefOn W) {u : X} (hu : u ∈ W) (h : a u u ≤ 0) :
    u = 0 := by by_contra hne; exact not_lt_of_ge h (hW u hu hne)

lemma IsNonnegOn.mono (h : W₁ ≤ W₂) (hW₂ : a.IsNonnegOn W₂) : a.IsNonnegOn W₁ :=
  fun u hu ↦ hW₂ u (h hu)

lemma IsPosDefOn.isNonnegOn (hW : a.IsPosDefOn W) : a.IsNonnegOn W := fun u hu ↦ by
  by_cases hne : u = 0
  · subst hne; simp
  · exact le_of_lt (hW u hu hne)

lemma IsNegDefOn.disjoint_of_isNonnegOn (hW : a.IsNegDefOn W) (hZ : a.IsNonnegOn Z) :
    Disjoint W Z := Submodule.disjoint_def.mpr fun u huW huZ ↦ hW.eq_zero_of_nonneg huW (hZ u huZ)

lemma IsSubmoduleOrtho.symm (h : a.IsSubmoduleOrtho Y Z) : a.IsSubmoduleOrtho Z Y := ⟨h.2, h.1⟩

lemma IsSymm.isSubmoduleOrtho_of_left (ha : a.IsSymm) (h : ∀ y ∈ Y, ∀ z ∈ Z, a y z = 0) :
    a.IsSubmoduleOrtho Y Z := ⟨h, fun z hz y hy ↦ (ha.eq z y).trans (h y hy z hz)⟩

lemma IsSubmoduleOrtho.apply_add_self (h : a.IsSubmoduleOrtho Y Z) {y z : X} (hy : y ∈ Y)
    (hz : z ∈ Z) : a (y + z) (y + z) = a y y + a z z := by
  simp only [map_add, LinearMap.add_apply]; rw [h.1 y hy z hz, h.2 z hz y hy]; ring

lemma IsSubmoduleOrtho.disjoint_of_isPosDefOn (hOrtho : a.IsSubmoduleOrtho Y Z)
    (hZ : a.IsPosDefOn Z) : Disjoint Y Z :=
  Submodule.disjoint_def.mpr fun u huY huZ ↦
    hZ.eq_zero_of_nonpos huZ (le_of_eq (hOrtho.1 u huY u huZ))

/-- Non-vacuity witness for `IsNegDefOn` on `ℝ`. -/
lemma exists_isNegDefOn : ∃ a : BilinForm ℝ ℝ, a.IsNegDefOn ⊤ :=
  ⟨-LinearMap.mul ℝ ℝ, fun _ _ hne ↦ by
    simp only [neg_apply, LinearMap.mul_apply', neg_lt_zero]; exact mul_self_pos.mpr hne⟩

/-- Non-tautology witness for `IsNegDefOn` on `ℝ`. -/
lemma exists_not_isNegDefOn : ∃ a : BilinForm ℝ ℝ, ¬ a.IsNegDefOn ⊤ :=
  ⟨0, fun h ↦ by have hlt := h 1 Submodule.mem_top one_ne_zero; simp at hlt⟩

/-- Non-vacuity witness for `IsPosDefOn` on `ℝ`. -/
lemma exists_isPosDefOn : ∃ a : BilinForm ℝ ℝ, a.IsPosDefOn ⊤ :=
  ⟨LinearMap.mul ℝ ℝ, fun _ _ hne ↦ mul_self_pos.mpr hne⟩

/-- Non-tautology witness for `IsPosDefOn` on `ℝ`. -/
lemma exists_not_isPosDefOn : ∃ a : BilinForm ℝ ℝ, ¬ a.IsPosDefOn ⊤ :=
  ⟨0, fun h ↦ by have hlt := h 1 Submodule.mem_top one_ne_zero; simp at hlt⟩

/-- Non-vacuity witness for `IsNonnegOn` on `ℝ`. -/
lemma exists_isNonnegOn : ∃ a : BilinForm ℝ ℝ, a.IsNonnegOn ⊤ :=
  let ⟨a, ha⟩ := exists_isPosDefOn; ⟨a, ha.isNonnegOn⟩

/-- Non-tautology witness for `IsNonnegOn` on `ℝ`. -/
lemma exists_not_isNonnegOn : ∃ a : BilinForm ℝ ℝ, ¬ a.IsNonnegOn ⊤ :=
  ⟨-LinearMap.mul ℝ ℝ, fun h ↦ by have hge := h 1 Submodule.mem_top; simp at hge; linarith⟩

/-- Non-vacuity witness for `IsSubmoduleOrtho` on `ℝ`. -/
lemma exists_isSubmoduleOrtho : ∃ a : BilinForm ℝ ℝ, a.IsSubmoduleOrtho ⊤ ⊥ :=
  ⟨LinearMap.mul ℝ ℝ, fun _ _ z hz ↦ by rw [(Submodule.mem_bot ℝ).mp hz, map_zero],
    fun z hz _ _ ↦ by rw [(Submodule.mem_bot ℝ).mp hz]; simp⟩

/-- Non-tautology witness for `IsSubmoduleOrtho` on `ℝ`. -/
lemma exists_not_isSubmoduleOrtho : ∃ a : BilinForm ℝ ℝ, ¬ a.IsSubmoduleOrtho ⊤ ⊤ :=
  ⟨LinearMap.mul ℝ ℝ, fun h ↦ by have h1 := h.1 1 Submodule.mem_top 1 Submodule.mem_top; simp at h1⟩

end SubmoduleDefiniteness

/-! ### Negative Inertia (Morse) Index -/

section NegativeInertiaIndex

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Dimensions of finite-dimensional subspaces of `U` on which `a` is strictly negative definite. -/
def negDefDims (a : BilinForm ℝ X) (U : Submodule ℝ X) : Set ℕ :=
  {d : ℕ | ∃ W : Submodule ℝ X, W ≤ U ∧ Module.Finite ℝ W ∧ a.IsNegDefOn W ∧
    Module.finrank ℝ W = d}

@[simp, grind =]
lemma mem_negDefDims_iff (a : BilinForm ℝ X) (U : Submodule ℝ X) (d : ℕ) :
    d ∈ a.negDefDims U ↔
      ∃ W : Submodule ℝ X, W ≤ U ∧ Module.Finite ℝ W ∧ a.IsNegDefOn W ∧
        Module.finrank ℝ W = d := Iff.rfl

lemma zero_mem_negDefDims (a : BilinForm ℝ X) (U : Submodule ℝ X) : 0 ∈ a.negDefDims U :=
  ⟨⊥, bot_le, inferInstance, a.isNegDefOn_bot, finrank_bot ℝ X⟩

lemma negDefDims_nonempty (a : BilinForm ℝ X) (U : Submodule ℝ X) : (a.negDefDims U).Nonempty :=
  ⟨0, a.zero_mem_negDefDims U⟩

lemma negDefDims_bddAbove_of_finite (a : BilinForm ℝ X) (U : Submodule ℝ X) [Module.Finite ℝ U] :
    BddAbove (a.negDefDims U) :=
  ⟨Module.finrank ℝ U, by rintro d ⟨W, hWU, _, _, rfl⟩; exact Submodule.finrank_mono hWU⟩

/-- The negative inertia (Morse) index of `a` on `U`: the supremum of dimensions of
finite-dimensional subspaces of `U` on which `a` is strictly negative definite. -/
noncomputable def negInertiaIndex (a : BilinForm ℝ X) (U : Submodule ℝ X) : ℕ :=
  sSup (a.negDefDims U)

lemma negInertiaIndex_def (a : BilinForm ℝ X) (U : Submodule ℝ X) :
    a.negInertiaIndex U = sSup (a.negDefDims U) := rfl

@[simp]
lemma negInertiaIndex_bot (a : BilinForm ℝ X) : a.negInertiaIndex ⊥ = 0 :=
  le_antisymm (csSup_le (a.negDefDims_nonempty ⊥) fun _ ⟨W, hW, _, _, hd⟩ ↦ by
    rw [← hd, le_bot_iff.mp hW, finrank_bot]) (Nat.zero_le _)

variable {a : BilinForm ℝ X} {U U₁ U₂ W : Submodule ℝ X}

lemma negDefDims_mono (h : U₁ ≤ U₂) : a.negDefDims U₁ ⊆ a.negDefDims U₂ := by
  rintro d ⟨W, hWU₁, hFin, hNeg, rfl⟩; exact ⟨W, hWU₁.trans h, hFin, hNeg, rfl⟩

lemma finrank_le_negInertiaIndex (hBdd : BddAbove (a.negDefDims U)) (hWU : W ≤ U)
    [Module.Finite ℝ W] (hW : a.IsNegDefOn W) : Module.finrank ℝ W ≤ a.negInertiaIndex U :=
  le_csSup hBdd ⟨W, hWU, ‹_›, hW, rfl⟩

lemma negInertiaIndex_le_of_forall_le (n : ℕ)
    (h : ∀ W : Submodule ℝ X, W ≤ U → Module.Finite ℝ W → a.IsNegDefOn W →
      Module.finrank ℝ W ≤ n) : a.negInertiaIndex U ≤ n :=
  csSup_le (a.negDefDims_nonempty U) (by
    rintro d ⟨W, hWU, hFin, hNeg, rfl⟩; exact h W hWU hFin hNeg)

lemma bddAbove_negDefDims_of_forall_le (n : ℕ)
    (h : ∀ W : Submodule ℝ X, W ≤ U → Module.Finite ℝ W → a.IsNegDefOn W →
      Module.finrank ℝ W ≤ n) : BddAbove (a.negDefDims U) :=
  ⟨n, by rintro d ⟨W, hWU, hFin, hNeg, rfl⟩; exact h W hWU hFin hNeg⟩

/-- Subspace monotonicity of the negative inertia index. -/
lemma negInertiaIndex_mono (h : U₁ ≤ U₂) (hBdd : BddAbove (a.negDefDims U₂)) :
    a.negInertiaIndex U₁ ≤ a.negInertiaIndex U₂ :=
  csSup_le_csSup hBdd (a.negDefDims_nonempty U₁) (a.negDefDims_mono h)

end NegativeInertiaIndex

/-! ### Orthogonal Splitting Invariance -/

section OrthogonalSplittingInvariance

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {a : BilinForm ℝ X} {P : X →ₗ[ℝ] X} {U Y Z W : Submodule ℝ X}

private lemma negDefDims_eq_of_dom_proj (hYU : Y ≤ U) (Q : U →ₗ[ℝ] X)
    (hQY : ∀ w : U, Q w ∈ Y) (hQZ : ∀ w : U, w.val - Q w ∈ Z)
    (hOrtho : a.IsSubmoduleOrtho Y Z) (hZ : a.IsNonnegOn Z) : a.negDefDims U = a.negDefDims Y := by
  have hle : ∀ w : U, a (Q w) (Q w) ≤ a w.val w.val := fun w ↦ by
    have hpyth := hOrtho.apply_add_self (hQY w) (hQZ w)
    rw [add_sub_cancel] at hpyth; linarith [hZ (w.val - Q w) (hQZ w)]
  refine Set.Subset.antisymm (fun d ⟨W, hWU, hFin, hW, hd⟩ ↦ ?_) (negDefDims_mono hYU)
  let R : W →ₗ[ℝ] X := Q.comp (Submodule.inclusion hWU)
  have hInj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; ext
    have hle' := hle ⟨w.val, hWU w.property⟩
    rw [show Q ⟨w.val, hWU w.property⟩ = 0 from LinearMap.mem_ker.mp hw, map_zero] at hle'
    exact hW.eq_zero_of_nonneg w.property hle'
  refine ⟨LinearMap.range R, by rintro _ ⟨w, rfl⟩; exact hQY ⟨w.val, hWU w.property⟩, inferInstance,
    fun y ⟨w, hw⟩ hyne ↦ hw ▸ lt_of_le_of_lt (hle ⟨w.val, hWU w.property⟩)
      (hW w.val w.property fun h ↦ hyne (hw ▸ by rw [show w = 0 from Subtype.ext h, map_zero])),
    ((LinearEquiv.ofInjective R hInj).symm.finrank_eq).trans hd⟩

section ProjSplitting

variable (hPY : ∀ w ∈ U, P w ∈ Y) (hPZ : ∀ w ∈ U, w - P w ∈ Z) (hOrtho : a.IsSubmoduleOrtho Y Z)
include hPY hPZ hOrtho

lemma apply_eq_add_of_orthogonal_proj {w : X} (hw : w ∈ U) :
    a w w = a (P w) (P w) + a (w - P w) (w - P w) := by
  have hpyth := hOrtho.apply_add_self (hPY w hw) (hPZ w hw); rwa [add_sub_cancel] at hpyth

lemma apply_proj_le_self_of_orthogonal_proj (hZ : a.IsNonnegOn Z) {w : X} (hw : w ∈ U) :
    a (P w) (P w) ≤ a w w := by
  rw [apply_eq_add_of_orthogonal_proj hPY hPZ hOrtho hw]; linarith [hZ (w - P w) (hPZ w hw)]

lemma eq_zero_of_proj_eq_zero_of_isNegDefOn (hWU : W ≤ U) (hZ : a.IsNonnegOn Z)
    (hW : a.IsNegDefOn W) {w : X} (hw : w ∈ W) (hPw : P w = 0) : w = 0 := by
  have hle := apply_proj_le_self_of_orthogonal_proj hPY hPZ hOrtho hZ (hWU hw)
  rw [hPw, map_zero] at hle; exact hW.eq_zero_of_nonneg hw hle

lemma ker_domRestrict_proj_eq_bot_of_isNegDefOn (hWU : W ≤ U) (hZ : a.IsNonnegOn Z)
    (hW : a.IsNegDefOn W) : LinearMap.ker (P.domRestrict W) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw; ext
  exact eq_zero_of_proj_eq_zero_of_isNegDefOn hPY hPZ hOrtho hWU hZ hW w.property
    (LinearMap.mem_ker.mp hw)

lemma isNegDefOn_map_of_orthogonal_proj (hWU : W ≤ U) (hZ : a.IsNonnegOn Z) (hW : a.IsNegDefOn W) :
    a.IsNegDefOn (W.map P) := by
  intro y hy hyne; rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
  have hwne : w ≠ 0 := by rintro rfl; exact hyne (map_zero P)
  exact lt_of_le_of_lt (apply_proj_le_self_of_orthogonal_proj hPY hPZ hOrtho hZ (hWU hw))
    (hW w hw hwne)

lemma finrank_map_eq_of_isNegDefOn (hWU : W ≤ U) (hZ : a.IsNonnegOn Z) (hW : a.IsNegDefOn W) :
    Module.finrank ℝ (W.map P) = Module.finrank ℝ W := by
  have hInj : Function.Injective (P.domRestrict W) :=
    LinearMap.ker_eq_bot.mp (ker_domRestrict_proj_eq_bot_of_isNegDefOn hPY hPZ hOrtho hWU hZ hW)
  rw [← LinearMap.range_domRestrict W P]
  exact (LinearEquiv.ofInjective (P.domRestrict W) hInj).symm.finrank_eq

/-- Under an `a`-orthogonal projection from `U` onto `Y ≤ U` with `a`-nonnegative remainder in `Z`,
`a.negDefDims U = a.negDefDims Y`. -/
theorem negDefDims_eq_of_orthogonal_proj (hYU : Y ≤ U) (hZ : a.IsNonnegOn Z) :
    a.negDefDims U = a.negDefDims Y :=
  negDefDims_eq_of_dom_proj hYU (P.domRestrict U) (fun w ↦ hPY w.val w.property)
    (fun w ↦ hPZ w.val w.property)
    hOrtho hZ

/-- Orthogonal splitting invariance of the negative inertia index under a linear projection `P`. -/
theorem negInertiaIndex_eq_of_orthogonal_proj (hYU : Y ≤ U) (hZ : a.IsNonnegOn Z) :
    a.negInertiaIndex U = a.negInertiaIndex Y := by
  rw [negInertiaIndex_def, negInertiaIndex_def,
    negDefDims_eq_of_orthogonal_proj hPY hPZ hOrtho hYU hZ]

/-- Orthogonal splitting invariance of the negative inertia index when `a` is strictly positive
definite on `Z`. -/
theorem negInertiaIndex_eq_of_orthogonal_proj_of_isPosDefOn (hYU : Y ≤ U) (hZ : a.IsPosDefOn Z) :
    a.negInertiaIndex U = a.negInertiaIndex Y :=
  negInertiaIndex_eq_of_orthogonal_proj hPY hPZ hOrtho hYU hZ.isNonnegOn

end ProjSplitting

/-- Projection-free orthogonal splitting invariance of `negDefDims`: if `Y ≤ U`, every `w ∈ U`
decomposes as `w = y + z` with `y ∈ Y` and `z ∈ Z`, `Y` and `Z` are mutually `a`-orthogonal, and
`a` is strictly positive definite on `Z`, then `a.negDefDims U = a.negDefDims Y`. -/
theorem negDefDims_eq_of_exists_ortho_decomp (hYU : Y ≤ U) (hDecomp : ∀ w ∈ U, ∃ y ∈ Y, w - y ∈ Z)
    (hOrtho : a.IsSubmoduleOrtho Y Z) (hZ : a.IsPosDefOn Z) : a.negDefDims U = a.negDefDims Y := by
  have hDisj := hOrtho.disjoint_of_isPosDefOn hZ
  have hUniq : ∀ {w y₁ y₂ : X}, y₁ ∈ Y → w - y₁ ∈ Z → y₂ ∈ Y → w - y₂ ∈ Z → y₁ = y₂ :=
    fun {w y₁ y₂} hy₁ hz₁ hy₂ hz₂ ↦ sub_eq_zero.mp <| Submodule.disjoint_def.mp hDisj (y₁ - y₂)
      (Y.sub_mem hy₁ hy₂)
      (by rw [show y₁ - y₂ = (w - y₂) - (w - y₁) by abel]; exact Z.sub_mem hz₂ hz₁)
  let pFun : U → X := fun w ↦ (hDecomp w.val w.property).choose
  have hpY : ∀ w : U, pFun w ∈ Y := fun w ↦ (hDecomp w.val w.property).choose_spec.1
  have hpZ : ∀ w : U, w.val - pFun w ∈ Z := fun w ↦ (hDecomp w.val w.property).choose_spec.2
  let Q : U →ₗ[ℝ] X :=
    { toFun := pFun
      map_add' := fun w₁ w₂ ↦ hUniq (hpY _) (hpZ _) (Y.add_mem (hpY w₁) (hpY w₂)) <| by
        rw [show (w₁ + w₂).val - (pFun w₁ + pFun w₂) = (w₁.val - pFun w₁) + (w₂.val - pFun w₂) by
          simp only [Submodule.coe_add]; abel]
        exact Z.add_mem (hpZ w₁) (hpZ w₂)
      map_smul' := fun c w ↦ hUniq (hpY _) (hpZ _) (Y.smul_mem c (hpY w)) <| by
        simp only [RingHom.id_apply, SetLike.val_smul, ← smul_sub]; exact Z.smul_mem c (hpZ w) }
  exact negDefDims_eq_of_dom_proj hYU Q hpY hpZ hOrtho hZ.isNonnegOn

/-- Projection-free orthogonal splitting invariance of the negative inertia index. -/
theorem negInertiaIndex_eq_of_exists_ortho_decomp (hYU : Y ≤ U)
    (hDecomp : ∀ w ∈ U, ∃ y ∈ Y, w - y ∈ Z) (hOrtho : a.IsSubmoduleOrtho Y Z)
    (hZ : a.IsPosDefOn Z) : a.negInertiaIndex U = a.negInertiaIndex Y := by
  rw [negInertiaIndex_def, negInertiaIndex_def,
    negDefDims_eq_of_exists_ortho_decomp hYU hDecomp hOrtho hZ]

end OrthogonalSplittingInvariance

/-! ### Generalized Eigenspaces and Inertia-Count Equality -/

section GeneralizedEigenvaluesAndInertia

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The generalized eigenspace of `(a, b)` on `V` for eigenvalue `μ`: all `u ∈ V` such that
`a u v = μ * b u v` for every `v ∈ V`. -/
def genEigenspace (a b : BilinForm ℝ X) (V : Submodule ℝ X) (μ : ℝ) : Submodule ℝ X where
  carrier := {u : X | u ∈ V ∧ ∀ v ∈ V, a u v = μ * b u v}
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨V.add_mem hu₁.1 hu₂.1, fun v hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu₁.2 v hv, hu₂.2 v hv, mul_add]⟩
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ by simp⟩
  smul_mem' c {u} hu := ⟨V.smul_mem c hu.1, fun v hv ↦ by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu.2 v hv, mul_left_comm]⟩

@[simp, grind =]
lemma mem_genEigenspace_iff (a b : BilinForm ℝ X) (V : Submodule ℝ X) (μ : ℝ) (u : X) :
    u ∈ a.genEigenspace b V μ ↔ u ∈ V ∧ ∀ v ∈ V, a u v = μ * b u v := Iff.rfl

lemma genEigenspace_le (a b : BilinForm ℝ X) (V : Submodule ℝ X) (μ : ℝ) :
    a.genEigenspace b V μ ≤ V := fun _ hu ↦ hu.1

/-- A vector `u` is a generalized eigenvector of `(a, b)` on `V` with eigenvalue `μ` if
`u ∈ a.genEigenspace b V μ` and `u ≠ 0`. -/
def IsGenEigenvec (a b : BilinForm ℝ X) (V : Submodule ℝ X) (μ : ℝ) (u : X) : Prop :=
  u ∈ a.genEigenspace b V μ ∧ u ≠ 0

@[simp, grind =]
lemma isGenEigenvec_iff (a b : BilinForm ℝ X) (V : Submodule ℝ X) (μ : ℝ) (u : X) :
    a.IsGenEigenvec b V μ u ↔ u ∈ a.genEigenspace b V μ ∧ u ≠ 0 := Iff.rfl

/-- Non-vacuity witness for `IsGenEigenvec` on `ℝ`. -/
lemma exists_isGenEigenvec : ∃ (a b : BilinForm ℝ ℝ) (u : ℝ), a.IsGenEigenvec b ⊤ 1 u :=
  ⟨LinearMap.mul ℝ ℝ, LinearMap.mul ℝ ℝ, 1, by simp⟩

/-- Non-tautology witness for `IsGenEigenvec` on `ℝ`. -/
lemma exists_not_isGenEigenvec : ∃ (a b : BilinForm ℝ ℝ) (u : ℝ), ¬ a.IsGenEigenvec b ⊤ 2 u :=
  ⟨LinearMap.mul ℝ ℝ, LinearMap.mul ℝ ℝ, 1, fun h ↦ by
    have h1 := h.1.2 1 Submodule.mem_top; norm_num at h1⟩

variable {a b : BilinForm ℝ X} {V : Submodule ℝ X}

lemma apply_eq_mul_of_mem_genEigenspace {μ : ℝ} {u v : X} (hu : u ∈ a.genEigenspace b V μ)
    (hv : v ∈ V) : a u v = μ * b u v := hu.2 v hv

lemma b_eq_zero_of_mem_genEigenspace_of_ne (ha : a.IsSymm) (hb : b.IsSymm) {μ₁ μ₂ : ℝ} {u₁ u₂ : X}
    (hu₁ : u₁ ∈ a.genEigenspace b V μ₁) (hu₂ : u₂ ∈ a.genEigenspace b V μ₂) (hne : μ₁ ≠ μ₂) :
    b u₁ u₂ = 0 := by
  have h1 : a u₁ u₂ = μ₁ * b u₁ u₂ := hu₁.2 u₂ hu₂.1
  have h2 : a u₁ u₂ = μ₂ * b u₁ u₂ := by rw [ha.eq u₁ u₂, hu₂.2 u₁ hu₁.1, hb.eq u₂ u₁]
  exact (mul_eq_zero.mp (by linarith : (μ₁ - μ₂) * b u₁ u₂ = 0)).resolve_left (sub_ne_zero.mpr hne)

lemma a_eq_zero_of_mem_genEigenspace_of_ne (ha : a.IsSymm) (hb : b.IsSymm) {μ₁ μ₂ : ℝ} {u₁ u₂ : X}
    (hu₁ : u₁ ∈ a.genEigenspace b V μ₁) (hu₂ : u₂ ∈ a.genEigenspace b V μ₂) (hne : μ₁ ≠ μ₂) :
    a u₁ u₂ = 0 := by
  rw [hu₁.2 u₂ hu₂.1, b_eq_zero_of_mem_genEigenspace_of_ne ha hb hu₁ hu₂ hne, mul_zero]

lemma eigenvalue_eq_of_b_ne_zero (ha : a.IsSymm) (hb : b.IsSymm) {μ₁ μ₂ : ℝ} {u₁ u₂ : X}
    (hu₁ : u₁ ∈ a.genEigenspace b V μ₁) (hu₂ : u₂ ∈ a.genEigenspace b V μ₂) (hbne : b u₁ u₂ ≠ 0) :
    μ₁ = μ₂ := by by_contra hne; exact hbne (b_eq_zero_of_mem_genEigenspace_of_ne ha hb hu₁ hu₂ hne)

lemma linearIndependent_of_b_orthonormal {ι : Type*} [DecidableEq ι] (b : BilinForm ℝ X)
    {e : ι → X} (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  rw [linearIndependent_iff']; intro s c hc j hj
  have hsum : b (∑ i ∈ s, c i • e i) (e j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
  have hval : b (∑ i ∈ s, c i • e i) (e j) = c j := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hortho]
    simp [hj]
  linarith

lemma b_apply_sum_smul_of_b_orthonormal {n : ℕ} {e : Fin n → X}
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) (c : Fin n → ℝ) :
    b (∑ i, c i • e i) (∑ j, c j • e j) = ∑ i, (c i) ^ 2 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hortho]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : (∑ x : Fin n, c x * if x = i then (1 : ℝ) else 0) = c i := by simp [mul_ite]
  rw [hinner]; ring

lemma apply_sum_smul_of_b_orthonormal_eigenvecs {n : ℕ} {e : Fin n → X} {μ : Fin n → ℝ}
    (he : ∀ i, e i ∈ a.genEigenspace b V (μ i))
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) (c : Fin n → ℝ) :
    a (∑ i, c i • e i) (∑ j, c j • e j) = ∑ i, (c i) ^ 2 * μ i := by
  have hae : ∀ i j, a (e i) (e j) = if i = j then μ i else 0 := fun i j ↦ by
    rw [(he i).2 (e j) (he j).1, hortho i j]; split_ifs <;> ring
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hae]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : (∑ x : Fin n, c x * if x = i then μ x else 0) = c i * μ i := by simp [mul_ite]
  rw [hinner]; ring

lemma isNegDefOn_span_of_b_orthonormal_neg_eigenvecs {n : ℕ} {e : Fin n → X} {μ : Fin n → ℝ}
    (he : ∀ i, e i ∈ a.genEigenspace b V (μ i)) (hμ : ∀ i, μ i < 0)
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    a.IsNegDefOn (Submodule.span ℝ (Set.range e)) := by
  intro u hu hune; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [apply_sum_smul_of_b_orthonormal_eigenvecs he hortho c]
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, c i ≠ 0 := by by_contra! hall; apply hune; simp [hall]
  exact Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt (hμ i)))
    ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi₀) (hμ i₀)⟩

lemma mem_negDefDims_of_b_orthonormal_neg_eigenvecs {n : ℕ} {e : Fin n → X} {μ : Fin n → ℝ}
    (he : ∀ i, e i ∈ a.genEigenspace b V (μ i)) (hμ : ∀ i, μ i < 0)
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) : n ∈ a.negDefDims V :=
  ⟨Submodule.span ℝ (Set.range e), Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (he i).1),
    Module.Finite.span_of_finite ℝ (Set.finite_range e),
    isNegDefOn_span_of_b_orthonormal_neg_eigenvecs he hμ hortho,
    by rw [finrank_span_eq_card (linearIndependent_of_b_orthonormal b hortho), Fintype.card_fin]⟩

lemma finrank_le_of_isNegDefOn_of_nonneg_on_ortho {W : Submodule ℝ X} {n : ℕ} {e : Fin n → X}
    (hComp : ∀ v ∈ V, (∀ i : Fin n, b (e i) v = 0) → 0 ≤ a v v)
    (hWV : W ≤ V) (hW : a.IsNegDefOn W) : Module.finrank ℝ W ≤ n := by
  let Φ : W →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i ↦ (b (e i)).domRestrict W
  have hInj : Function.Injective Φ := by
    rw [← _root_.LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; ext
    have hΦ : Φ w = 0 := _root_.LinearMap.mem_ker.mp hw
    exact hW.eq_zero_of_nonneg w.property (hComp w.val (hWV w.property) fun i ↦
      _root_.congr_fun hΦ i)
  simpa [Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hInj

/-- Variational equality between the negative inertia index and the number of negative generalized
eigenvalues (counting multiplicity). -/
theorem negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs {n : ℕ} {e : Fin n → X} {μ : Fin n → ℝ}
    (he : ∀ i, e i ∈ a.genEigenspace b V (μ i)) (hμ : ∀ i, μ i < 0)
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hComp : ∀ v ∈ V, (∀ i : Fin n, b (e i) v = 0) → 0 ≤ a v v) : a.negInertiaIndex V = n := by
  have hle : ∀ W : Submodule ℝ X, W ≤ V → Module.Finite ℝ W → a.IsNegDefOn W →
      Module.finrank ℝ W ≤ n :=
    fun W hWV _ hW ↦ finrank_le_of_isNegDefOn_of_nonneg_on_ortho hComp hWV hW
  exact le_antisymm (a.negInertiaIndex_le_of_forall_le n hle)
    (le_csSup (a.bddAbove_negDefDims_of_forall_le n hle)
      (mem_negDefDims_of_b_orthonormal_neg_eigenvecs he hμ hortho))

section NegCountConservation

variable {b₁ b₂ : BilinForm ℝ X} {U Y Z : Submodule ℝ X}
  {n₁ n₂ : ℕ} {e₁ : Fin n₁ → X} {μ₁ : Fin n₁ → ℝ} {e₂ : Fin n₂ → X} {μ₂ : Fin n₂ → ℝ}
  (he₁ : ∀ i, e₁ i ∈ a.genEigenspace b₁ U (μ₁ i)) (hμ₁ : ∀ i, μ₁ i < 0)
  (hortho₁ : ∀ i j, b₁ (e₁ i) (e₁ j) = if i = j then 1 else 0)
  (hComp₁ : ∀ v ∈ U, (∀ i : Fin n₁, b₁ (e₁ i) v = 0) → 0 ≤ a v v)
  (he₂ : ∀ i, e₂ i ∈ a.genEigenspace b₂ Y (μ₂ i)) (hμ₂ : ∀ i, μ₂ i < 0)
  (hortho₂ : ∀ i j, b₂ (e₂ i) (e₂ j) = if i = j then 1 else 0)
  (hComp₂ : ∀ v ∈ Y, (∀ i : Fin n₂, b₂ (e₂ i) v = 0) → 0 ≤ a v v)
include he₁ hμ₁ hortho₁ hComp₁ he₂ hμ₂ hortho₂ hComp₂

/-- Under an `a`-orthogonal projection `P` with `a`-nonnegative remainder `Z`, the generalized
eigenvalue problems `(a, b₁)` on `U` and `(a, b₂)` on `Y ≤ U` have equal negative eigenvalue
counts. -/
theorem neg_eigenvalue_count_eq_of_orthogonal_proj {P : X →ₗ[ℝ] X}
    (hYU : Y ≤ U) (hPY : ∀ w ∈ U, P w ∈ Y) (hPZ : ∀ w ∈ U, w - P w ∈ Z)
    (hOrtho : a.IsSubmoduleOrtho Y Z) (hZ : a.IsNonnegOn Z) : n₁ = n₂ := by
  rw [← negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs he₁ hμ₁ hortho₁ hComp₁,
    ← negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs he₂ hμ₂ hortho₂ hComp₂]
  exact negInertiaIndex_eq_of_orthogonal_proj hPY hPZ hOrtho hYU hZ

/-- Projection-free conservation of negative eigenvalue counts under an `a`-orthogonal decomposition
with `a` strictly positive definite on `Z`. -/
theorem neg_eigenvalue_count_eq_of_exists_ortho_decomp (hYU : Y ≤ U)
    (hDecomp : ∀ w ∈ U, ∃ y ∈ Y, w - y ∈ Z) (hOrtho : a.IsSubmoduleOrtho Y Z)
    (hZ : a.IsPosDefOn Z) : n₁ = n₂ := by
  rw [← negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs he₁ hμ₁ hortho₁ hComp₁,
    ← negInertiaIndex_eq_of_b_orthonormal_neg_eigenvecs he₂ hμ₂ hortho₂ hComp₂]
  exact negInertiaIndex_eq_of_exists_ortho_decomp hYU hDecomp hOrtho hZ

end NegCountConservation

end GeneralizedEigenvaluesAndInertia

/-! ### Courant–Fischer Min-Max Variational Eigenvalues -/

section CourantFischerAndDomainMonotonicity

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The Rayleigh quotient `a u u / b u u` of a pair of bilinear forms `(a, b)`.
Use under `0 < b u u` (or `b.IsPosDefOn V`); see `rayleighQuotient_le_iff` and
`le_rayleighQuotient_iff` for guarded equivalences. -/
noncomputable def rayleighQuotient (a b : BilinForm ℝ X) (u : X) : ℝ := a u u / b u u

lemma rayleighQuotient_def (a b : BilinForm ℝ X) (u : X) :
    a.rayleighQuotient b u = a u u / b u u := rfl

@[grind =]
lemma rayleighQuotient_apply (a b : BilinForm ℝ X) (u : X) :
    a.rayleighQuotient b u = a u u / b u u := rfl

@[simp, grind =]
lemma rayleighQuotient_zero (a b : BilinForm ℝ X) : a.rayleighQuotient b 0 = 0 := by
  simp [rayleighQuotient]

@[simp, grind =]
lemma rayleighQuotient_neg (a b : BilinForm ℝ X) (u : X) :
    a.rayleighQuotient b (-u) = a.rayleighQuotient b u := by simp [rayleighQuotient]

lemma rayleighQuotient_smul (a b : BilinForm ℝ X) {c : ℝ} (hc : c ≠ 0) (u : X) :
    a.rayleighQuotient b (c • u) = a.rayleighQuotient b u := by
  simp only [rayleighQuotient, map_smul, LinearMap.smul_apply, smul_eq_mul]
  calc c * (c * a u u) / (c * (c * b u u))
      = (c * c) * a u u / ((c * c) * b u u) := by ring
    _ = a u u / b u u := mul_div_mul_left (a u u) (b u u) (mul_ne_zero hc hc)

/-- The set of Rayleigh quotients over nonzero vectors in `W`. -/
noncomputable def subspaceRayleighSet (a b : BilinForm ℝ X) (W : Submodule ℝ X) : Set ℝ :=
  a.rayleighQuotient b '' {u : X | u ∈ W ∧ u ≠ 0}

lemma subspaceRayleighSet_def (a b : BilinForm ℝ X) (W : Submodule ℝ X) :
    a.subspaceRayleighSet b W = a.rayleighQuotient b '' {u : X | u ∈ W ∧ u ≠ 0} := rfl

@[simp, grind =]
lemma mem_subspaceRayleighSet_iff (a b : BilinForm ℝ X) (W : Submodule ℝ X) (r : ℝ) :
    r ∈ a.subspaceRayleighSet b W ↔ ∃ u ∈ W, u ≠ 0 ∧ a.rayleighQuotient b u = r := by
  simp [subspaceRayleighSet, and_assoc]

/-- The supremum of the Rayleigh quotient over nonzero vectors in `W`. -/
noncomputable def subspaceRayleighSup (a b : BilinForm ℝ X) (W : Submodule ℝ X) : ℝ :=
  sSup (a.subspaceRayleighSet b W)

lemma subspaceRayleighSup_def (a b : BilinForm ℝ X) (W : Submodule ℝ X) :
    a.subspaceRayleighSup b W = sSup (a.subspaceRayleighSet b W) := rfl

lemma subspaceRayleighSet_span_singleton (a b : BilinForm ℝ X) {u : X} (hune : u ≠ 0) :
    a.subspaceRayleighSet b (Submodule.span ℝ {u}) = {a.rayleighQuotient b u} := by
  ext r
  simp only [mem_subspaceRayleighSet_iff, Submodule.mem_span_singleton, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hwne, h⟩ ↦ h ▸ a.rayleighQuotient_smul b
      (by rintro rfl; exact hwne (zero_smul ℝ u)) u,
    fun h ↦ ⟨u, ⟨1, one_smul ℝ u⟩, hune, h.symm⟩⟩

lemma subspaceRayleighSup_span_singleton (a b : BilinForm ℝ X) {u : X} (hune : u ≠ 0) :
    a.subspaceRayleighSup b (Submodule.span ℝ {u}) = a.rayleighQuotient b u := by
  rw [subspaceRayleighSup_def, a.subspaceRayleighSet_span_singleton b hune, csSup_singleton]

/-- The set of subspace Rayleigh suprema over `(k + 1)`-dimensional subspaces of `V`. -/
noncomputable def courantFischerSet (a b : BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) : Set ℝ :=
  a.subspaceRayleighSup b ''
    {W : Submodule ℝ X | W ≤ V ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1}

lemma courantFischerSet_def (a b : BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) :
    a.courantFischerSet b V k = a.subspaceRayleighSup b ''
      {W : Submodule ℝ X | W ≤ V ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1} := rfl

@[simp, grind =]
lemma mem_courantFischerSet_iff (a b : BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) (r : ℝ) :
    r ∈ a.courantFischerSet b V k ↔ ∃ W : Submodule ℝ X, W ≤ V ∧ Module.Finite ℝ W ∧
      Module.finrank ℝ W = k + 1 ∧ a.subspaceRayleighSup b W = r := by
  simp [courantFischerSet, and_assoc]

/-- The `k`-th Courant–Fischer min-max variational eigenvalue on `V` (0-indexed). -/
noncomputable def courantFischer (a b : BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) : ℝ :=
  sInf (a.courantFischerSet b V k)

lemma courantFischer_def (a b : BilinForm ℝ X) (V : Submodule ℝ X) (k : ℕ) :
    a.courantFischer b V k = sInf (a.courantFischerSet b V k) := rfl

variable {a b : BilinForm ℝ X} {V V₁ V₂ W W₁ W₂ : Submodule ℝ X}

lemma rayleighQuotient_le_iff {u : X} {μ : ℝ} (hb : 0 < b u u) :
    a.rayleighQuotient b u ≤ μ ↔ a u u ≤ μ * b u u := div_le_iff₀ hb

lemma le_rayleighQuotient_iff {u : X} {μ : ℝ} (hb : 0 < b u u) :
    μ ≤ a.rayleighQuotient b u ↔ μ * b u u ≤ a u u := le_div_iff₀ hb

lemma rayleighQuotient_eq_of_mem_genEigenspace {μ : ℝ} {u : X}
    (hu : u ∈ a.genEigenspace b V μ) (hb : b u u ≠ 0) : a.rayleighQuotient b u = μ := by
  rw [rayleighQuotient_def, hu.2 u hu.1, mul_div_cancel_right₀ μ hb]

lemma subspaceRayleighSet_mono (h : W₁ ≤ W₂) :
    a.subspaceRayleighSet b W₁ ⊆ a.subspaceRayleighSet b W₂ := by
  rintro r ⟨u, ⟨huW₁, hune⟩, rfl⟩; exact ⟨u, ⟨h huW₁, hune⟩, rfl⟩

lemma subspaceRayleighSup_mono (h : W₁ ≤ W₂) (hne : (a.subspaceRayleighSet b W₁).Nonempty)
    (hbdd : BddAbove (a.subspaceRayleighSet b W₂)) :
    a.subspaceRayleighSup b W₁ ≤ a.subspaceRayleighSup b W₂ :=
  csSup_le_csSup hbdd hne (a.subspaceRayleighSet_mono h)

/-- On any finite-dimensional submodule `W` where `b` is strictly positive definite, the set of
Rayleigh quotients `a.subspaceRayleighSet b W` is bounded above. -/
theorem bddAbove_subspaceRayleighSet_of_finite [Module.Finite ℝ W] (hb : b.IsPosDefOn W) :
    BddAbove (a.subspaceRayleighSet b W) := by
  set n := Module.finrank ℝ W
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [Module.finrank_pi, Fintype.card_fin] :
      Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ W)
  have hcont : ∀ q : BilinForm ℝ X, Continuous (fun x : Fin n → ℝ ↦ q (e x).val (e x).val) :=
    fun q ↦ by
      have hexp : ∀ x : Fin n → ℝ, q (e x).val (e x).val =
          ∑ i : Fin n, ∑ j : Fin n,
            x i * (x j * q (e (Pi.single i 1)).val (e (Pi.single j 1)).val) :=
        fun x ↦ by
          have hx : (e x).val = ∑ i : Fin n, x i • (e (Pi.single i 1)).val := by
            conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) by
              ext k; simp [Finset.sum_apply, Pi.single_apply]]
            simp [map_sum, map_smul]
          rw [hx]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]; fun_prop
  have hf_cont : ContinuousOn (fun x : Fin n → ℝ ↦ a (e x).val (e x).val / b (e x).val (e x).val)
      (Metric.sphere 0 1) :=
    (hcont a).continuousOn.div (hcont b).continuousOn fun x hx ↦ ne_of_gt <|
      hb (e x).val (e x).property fun h ↦ by
        have hx0 : x = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h)
        rw [Metric.mem_sphere, hx0, dist_self] at hx; norm_num at hx
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : Fin n → ℝ) 1).image_of_continuousOn hf_cont).bddAbove
  refine ⟨M, fun r ⟨u, ⟨huW, hune⟩, hr⟩ ↦ hr ▸ ?_⟩
  let x : Fin n → ℝ := e.symm ⟨u, huW⟩
  have hxne : x ≠ 0 := fun h ↦ hune (congrArg Subtype.val
    (show (⟨u, huW⟩ : W) = 0 by simpa [x] using congrArg e h))
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
  have hy_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hxne)), inv_mul_cancel₀ hnorm]
  have hey : (e (‖x‖⁻¹ • x)).val = ‖x‖⁻¹ • u := by
    simp only [map_smul, SetLike.val_smul, x, LinearEquiv.apply_symm_apply]
  rw [← a.rayleighQuotient_smul b (inv_ne_zero hnorm) u, rayleighQuotient_def, ← hey]
  exact hM ⟨‖x‖⁻¹ • x, hy_mem, rfl⟩

lemma courantFischer_zero_le_rayleighQuotient {u : X} (hu : u ∈ V) (hune : u ≠ 0)
    (hbdd : BddBelow (a.courantFischerSet b V 0)) :
    a.courantFischer b V 0 ≤ a.rayleighQuotient b u := by
  rw [← a.subspaceRayleighSup_span_singleton b hune]
  refine csInf_le hbdd ⟨Submodule.span ℝ {u}, ⟨?_, inferInstance, finrank_span_singleton hune⟩, rfl⟩
  rw [Submodule.span_singleton_le_iff_mem]; exact hu

lemma courantFischerSet_mono (h : V₁ ≤ V₂) (k : ℕ) :
    a.courantFischerSet b V₁ k ⊆ a.courantFischerSet b V₂ k := by
  rintro r ⟨W, ⟨hWV₁, hFin, hDim⟩, rfl⟩; exact ⟨W, ⟨hWV₁.trans h, hFin, hDim⟩, rfl⟩

/-- Domain monotonicity of Courant–Fischer min-max eigenvalues. -/
theorem courantFischer_le_of_le (h : V₁ ≤ V₂) {k : ℕ}
    (hne : (a.courantFischerSet b V₁ k).Nonempty) (hbdd : BddBelow (a.courantFischerSet b V₂ k)) :
    a.courantFischer b V₂ k ≤ a.courantFischer b V₁ k :=
  csInf_le_csInf hbdd hne (a.courantFischerSet_mono h k)

lemma courantFischer_lt_of_le_of_ne (h : V₁ ≤ V₂) {k : ℕ}
    (hne : (a.courantFischerSet b V₁ k).Nonempty) (hbdd : BddBelow (a.courantFischerSet b V₂ k))
    (hne_val : a.courantFischer b V₂ k ≠ a.courantFischer b V₁ k) :
    a.courantFischer b V₂ k < a.courantFischer b V₁ k :=
  lt_of_le_of_ne (a.courantFischer_le_of_le h hne hbdd) hne_val

/-- Every finite-dimensional submodule `W'` contains a submodule of any dimension
`m ≤ finrank W'`. -/
lemma exists_submodule_le_finrank_eq {W' : Submodule ℝ X} [Module.Finite ℝ W'] {m : ℕ}
    (hm : m ≤ Module.finrank ℝ W') :
    ∃ W : Submodule ℝ X, W ≤ W' ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = m := by
  set n := Module.finrank ℝ W'
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [Module.finrank_pi, Fintype.card_fin] :
      Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ W')
  let B : Module.Basis (Fin n) ℝ W' := (Pi.basisFun ℝ (Fin n)).map e
  let f : Fin m → X := fun i ↦ (B (Fin.castLE hm i)).val
  have hli : LinearIndependent ℝ f :=
    (B.linearIndependent.comp (Fin.castLE hm) (Fin.castLE_injective hm)).map'
      W'.subtype W'.ker_subtype
  exact ⟨Submodule.span ℝ (Set.range f),
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (B (Fin.castLE hm i)).property),
    Module.Finite.span_of_finite ℝ (Set.finite_range f),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- Any submodule `W` of positive `finrank` contains a nonzero vector. -/
lemma exists_ne_zero_of_finrank_pos (hpos : 0 < Module.finrank ℝ W) : ∃ u ∈ W, u ≠ 0 := by
  have _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  exact ⟨u.val, u.property, fun h ↦ hu (Subtype.ext h)⟩

/-- Sequence monotonicity of Courant–Fischer eigenvalues. -/
theorem courantFischer_le_succ {k : ℕ} (hne : (a.courantFischerSet b V (k + 1)).Nonempty)
    (hbdd : BddBelow (a.courantFischerSet b V k))
    (hbddSup : ∀ W' : Submodule ℝ X, W' ≤ V → Module.Finite ℝ W' →
      Module.finrank ℝ W' = k + 2 → BddAbove (a.subspaceRayleighSet b W')) :
    a.courantFischer b V k ≤ a.courantFischer b V (k + 1) := by
  apply le_csInf hne; rintro r ⟨W', ⟨hW'V, hFin', hDim'⟩, rfl⟩
  obtain ⟨W, hWW', hFinW, hDimW⟩ :=
    @exists_submodule_le_finrank_eq X _ _ W' hFin' (k + 1) (by omega)
  obtain ⟨u, huW, hune⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hleSup := a.subspaceRayleighSup_mono hWW'
    ⟨a.rayleighQuotient b u, u, ⟨huW, hune⟩, rfl⟩ (hbddSup W' hW'V hFin' hDim')
  exact le_trans (csInf_le hbdd ⟨W, ⟨hWW'.trans hW'V, hFinW, hDimW⟩, rfl⟩) hleSup

/-- If `m < Module.finrank ℝ W` and `e : Fin m → X`, there is a nonzero `v ∈ W` that is
`b`-orthogonal to every `e i`. -/
lemma exists_nonzero_ortho_of_lt_finrank (b : BilinForm ℝ X) {m : ℕ}
    (hm : m < Module.finrank ℝ W) (e : Fin m → X) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i : Fin m, b (e i) v = 0 := by
  let Φ : W →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i ↦ (b (e i)).domRestrict W
  have hNotInj : ¬ Function.Injective Φ := fun hInj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
  rw [← _root_.LinearMap.ker_eq_bot] at hNotInj
  obtain ⟨w, hwKer, hwne⟩ := (Submodule.ne_bot_iff _).mp hNotInj
  have hΦ : Φ w = 0 := _root_.LinearMap.mem_ker.mp hwKer
  exact ⟨w.val, w.property, fun h ↦ hwne (Subtype.ext h), fun i ↦ _root_.congr_fun hΦ i⟩

/-- Strict domain monotonicity criterion for Courant–Fischer eigenvalues. -/
theorem courantFischer_lt_of_disjoint_genEigenspace (h : V₁ ≤ V₂) {k m : ℕ} (hm : m ≤ k)
    (hne : (a.courantFischerSet b V₁ k).Nonempty) (hbdd : BddBelow (a.courantFischerSet b V₂ k))
    (hWV₁ : W ≤ V₁) (hDimW : Module.finrank ℝ W = k + 1)
    (hWmin : ∀ u ∈ W, a u u ≤ a.courantFischer b V₁ k * b u u) (e : Fin m → X)
    (hCharV₂ : ∀ u ∈ V₂, (∀ i : Fin m, b (e i) u = 0) →
      a u u ≤ a.courantFischer b V₂ k * b u u →
      u ∈ a.genEigenspace b V₂ (a.courantFischer b V₂ k))
    (hDisj : ∀ u ∈ V₁, u ∈ a.genEigenspace b V₂ (a.courantFischer b V₂ k) → u = 0) :
    a.courantFischer b V₂ k < a.courantFischer b V₁ k := by
  refine a.courantFischer_lt_of_le_of_ne h hne hbdd fun heq ↦ ?_
  obtain ⟨v, hvW, hvne, hvOrtho⟩ :=
    exists_nonzero_ortho_of_lt_finrank b (by omega : m < Module.finrank ℝ W) e
  exact hvne (hDisj v (hWV₁ hvW)
    (hCharV₂ v (h (hWV₁ hvW)) hvOrtho (by rw [heq]; exact hWmin v hvW)))

/-- Eigenbasis characterization of Courant–Fischer min-max eigenvalues: if `b` is strictly positive
definite on `V`, `e : Fin (k + 1) → X` is a `b`-orthonormal family of generalized eigenvectors in
`V` with monotone eigenvalues `μ`, and `μ (Fin.last k) * b v v ≤ a v v` holds on the
`b`-orthogonal complement of `e 0, ..., e (k - 1)` in `V`, then
`a.courantFischer b V k = μ (Fin.last k)`. -/
theorem courantFischer_eq_eigenvalue_of_b_orthonormal (hb : b.IsPosDefOn V)
    {k : ℕ} {e : Fin (k + 1) → X} {μ : Fin (k + 1) → ℝ} (hμ : Monotone μ)
    (he : ∀ i, e i ∈ a.genEigenspace b V (μ i))
    (hortho : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hComp : ∀ v ∈ V, (∀ i : Fin k, b (e i.castSucc) v = 0) → μ (Fin.last k) * b v v ≤ a v v) :
    a.courantFischer b V k = μ (Fin.last k) := by
  let W₀ : Submodule ℝ X := Submodule.span ℝ (Set.range e)
  have hW₀V : W₀ ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (he i).1)
  have hFinW₀ : Module.Finite ℝ W₀ := Module.Finite.span_of_finite ℝ (Set.finite_range e)
  have hDimW₀ : Module.finrank ℝ W₀ = k + 1 := by
    rw [finrank_span_eq_card (linearIndependent_of_b_orthonormal b hortho), Fintype.card_fin]
  have hW₀_mem : a.subspaceRayleighSup b W₀ ∈ a.courantFischerSet b V k :=
    ⟨W₀, ⟨hW₀V, hFinW₀, hDimW₀⟩, rfl⟩
  have hlower : ∀ r ∈ a.courantFischerSet b V k, μ (Fin.last k) ≤ r := by
    rintro r ⟨W, ⟨hWV, hFinW, hDimW⟩, rfl⟩
    obtain ⟨v, hvW, hvne, hvOrtho⟩ := exists_nonzero_ortho_of_lt_finrank b
      (by omega : k < Module.finrank ℝ W) (fun i : Fin k ↦ e i.castSucc)
    have hle_ray := (le_rayleighQuotient_iff (hb v (hWV hvW) hvne)).mpr (hComp v (hWV hvW) hvOrtho)
    have hbddW := @bddAbove_subspaceRayleighSet_of_finite X _ _ a b W hFinW (hb.mono hWV)
    exact le_trans hle_ray (le_csSup hbddW ⟨v, ⟨hvW, hvne⟩, rfl⟩)
  refine le_antisymm ?_ (le_csInf ⟨_, hW₀_mem⟩ hlower)
  refine le_trans (csInf_le ⟨μ (Fin.last k), hlower⟩ hW₀_mem) ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W₀)
  refine csSup_le ⟨a.rayleighQuotient b u₀, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW₀, hune⟩, rfl⟩
  rw [rayleighQuotient_le_iff (hb u (hW₀V huW₀) hune)]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW₀
  rw [apply_sum_smul_of_b_orthonormal_eigenvecs he hortho c,
    b_apply_sum_smul_of_b_orthonormal hortho c, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := mul_le_mul_of_nonneg_left (hμ (Fin.le_last i)) (sq_nonneg (c i)); linarith

end CourantFischerAndDomainMonotonicity

/-! ### Principal Eigenvalue and Ground State -/

section PrincipalEigenvalueAndGroundState

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {a b : BilinForm ℝ X} {V : Submodule ℝ X} {μ₁ μ : ℝ} {w₁ v : X}

lemma principal_eigenvalue_le_of_mem_genEigenspace
    (hmin : ∀ u ∈ V, u ≠ 0 → μ₁ ≤ a.rayleighQuotient b u)
    (hv : v ∈ a.genEigenspace b V μ) (hvne : v ≠ 0) (hbv : b v v ≠ 0) : μ₁ ≤ μ := by
  rw [← rayleighQuotient_eq_of_mem_genEigenspace hv hbv]; exact hmin v hv.1 hvne

lemma principal_eigenvalue_le_zero_of_zero_eigenvec (hb : b.IsPosDefOn V)
    (hmin : ∀ u ∈ V, u ≠ 0 → μ₁ ≤ a.rayleighQuotient b u)
    (hv : v ∈ a.genEigenspace b V 0) (hvne : v ≠ 0) : μ₁ ≤ 0 :=
  principal_eigenvalue_le_of_mem_genEigenspace hmin hv hvne (ne_of_gt (hb v hv.1 hvne))

/-- If the principal eigenspace `a.genEigenspace b V μ₁` is spanned by `w₁`, and `v` is a nonzero
`0`-eigenfunction on `V` that is `b`-orthogonal to `w₁`, then `μ₁ < 0`. -/
theorem principal_eigenvalue_neg_of_zero_eigenvec_of_b_ortho (hb : b.IsPosDefOn V)
    (hmin : ∀ u ∈ V, u ≠ 0 → μ₁ ≤ a.rayleighQuotient b u)
    (hSimple : a.genEigenspace b V μ₁ ≤ Submodule.span ℝ {w₁})
    (hv : v ∈ a.genEigenspace b V 0) (hvne : v ≠ 0) (hortho : b v w₁ = 0) : μ₁ < 0 := by
  refine lt_of_le_of_ne (principal_eigenvalue_le_zero_of_zero_eigenvec hb hmin hv hvne) fun heq ↦ ?_
  obtain ⟨c, hcv⟩ := Submodule.mem_span_singleton.mp (hSimple (heq.symm ▸ hv))
  have hbv : b v v = 0 := by calc b v v = b v (c • w₁) := by rw [hcv]
    _ = 0 := by simp [hortho]
  exact hvne (hb.eq_zero_of_nonpos hv.1 (le_of_eq hbv))

/-- If `w₁` is a `μ₁`-eigenfunction and `v` is a `0`-eigenfunction with `b w₁ v ≠ 0`, then
`μ₁ = 0`. -/
theorem ground_state_eigenvalue_eq_zero_of_b_ne_zero (ha : a.IsSymm) (hb : b.IsSymm)
    (hw₁ : w₁ ∈ a.genEigenspace b V μ₁) (hv : v ∈ a.genEigenspace b V 0) (hbne : b w₁ v ≠ 0) :
    μ₁ = 0 := eigenvalue_eq_of_b_ne_zero ha hb hw₁ hv hbne

/-- If `w₁` spans the simple principal eigenspace and `v` is a `0`-eigenfunction with
`b w₁ v ≠ 0`, then `v ∈ Submodule.span ℝ {w₁}`. -/
lemma zero_eigenvec_mem_span_of_b_ne_zero (ha : a.IsSymm) (hb : b.IsSymm)
    (hSimple : a.genEigenspace b V μ₁ ≤ Submodule.span ℝ {w₁})
    (hw₁ : w₁ ∈ a.genEigenspace b V μ₁) (hv : v ∈ a.genEigenspace b V 0) (hbne : b w₁ v ≠ 0) :
    v ∈ Submodule.span ℝ {w₁} :=
  hSimple ((ground_state_eigenvalue_eq_zero_of_b_ne_zero ha hb hw₁ hv hbne).symm ▸ hv)

end PrincipalEigenvalueAndGroundState

/-! ### Two-Pointer Sorted Merge -/

section SortedMerge

/-- Two-pointer index pair `(i_n, j_n)` for merging two sequences `α, β : ℕ → ℝ`. -/
noncomputable def mergeIndices (α β : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => let p := mergeIndices α β n; if α p.1 ≤ β p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- The two-pointer sorted merge of `α, β : ℕ → ℝ`, selecting `min (α i_n) (β j_n)` at step `n`. -/
noncomputable def sortedMerge (α β : ℕ → ℝ) (n : ℕ) : ℝ :=
  let p := mergeIndices α β n; min (α p.1) (β p.2)

lemma sortedMerge_def (α β : ℕ → ℝ) (n : ℕ) :
    sortedMerge α β n = min (α (mergeIndices α β n).1) (β (mergeIndices α β n).2) := rfl

@[simp, grind =]
lemma mergeIndices_zero (α β : ℕ → ℝ) : mergeIndices α β 0 = (0, 0) := rfl

lemma mergeIndices_succ (α β : ℕ → ℝ) (n : ℕ) :
    mergeIndices α β (n + 1) =
      let p := mergeIndices α β n
      if α p.1 ≤ β p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1) := rfl

lemma mergeIndices_fst_add_snd (α β : ℕ → ℝ) (n : ℕ) :
    (mergeIndices α β n).1 + (mergeIndices α β n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mergeIndices_succ]; dsimp only; split_ifs <;> omega

lemma mergeIndices_fst_mono (α β : ℕ → ℝ) : Monotone (fun n ↦ (mergeIndices α β n).1) :=
  monotone_nat_of_le_succ fun n ↦ by rw [mergeIndices_succ]; dsimp only; split_ifs <;> omega

lemma mergeIndices_snd_mono (α β : ℕ → ℝ) : Monotone (fun n ↦ (mergeIndices α β n).2) :=
  monotone_nat_of_le_succ fun n ↦ by rw [mergeIndices_succ]; dsimp only; split_ifs <;> omega

/-- If `α` and `β` are monotone, then `sortedMerge α β` is monotone. -/
theorem sortedMerge_monotone {α β : ℕ → ℝ} (hα : Monotone α) (hβ : Monotone β) :
    Monotone (sortedMerge α β) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [sortedMerge_def, sortedMerge_def, mergeIndices_succ]; dsimp only
  split_ifs with hle
  · rw [min_eq_left hle]; exact le_min (hα (Nat.le_succ _)) hle
  · push Not at hle
    rw [min_eq_right (le_of_lt hle)]; exact le_min (le_of_lt hle) (hβ (Nat.le_succ _))

@[simp, grind =]
lemma sortedMerge_zero (α β : ℕ → ℝ) : sortedMerge α β 0 = min (α 0) (β 0) := rfl

variable {α β α₁ β₁ α₂ β₂ : ℕ → ℝ}

lemma mergeIndices_one_of_le (h₀ : α 0 ≤ β 0) : mergeIndices α β 1 = (1, 0) := by
  rw [mergeIndices_succ, mergeIndices_zero]; simp [h₀]

lemma mergeIndices_two_of_le_of_lt (h₀ : α 0 ≤ β 0) (h₁ : β 0 < α 1) :
    mergeIndices α β 2 = (1, 1) := by
  rw [mergeIndices_succ, mergeIndices_one_of_le h₀]; simp [not_le_of_gt h₁]

lemma sortedMerge_zero_of_le (h₀ : α 0 ≤ β 0) : sortedMerge α β 0 = α 0 := min_eq_left h₀

lemma sortedMerge_one_of_le_of_lt (h₀ : α 0 ≤ β 0) (h₁ : β 0 < α 1) :
    sortedMerge α β 1 = β 0 := by
  rw [sortedMerge_def, mergeIndices_one_of_le h₀]; exact min_eq_right (le_of_lt h₁)

lemma sortedMerge_two_of_le_of_lt (h₀ : α 0 ≤ β 0) (h₁ : β 0 < α 1) :
    sortedMerge α β 2 = min (α 1) (β 1) := by
  rw [sortedMerge_def, mergeIndices_two_of_le_of_lt h₀ h₁]

lemma sortedMerge_two_of_le_of_lt_of_le (h₀ : α 0 ≤ β 0) (h₁ : β 0 < α 1) (h₂ : α 1 ≤ β 1) :
    sortedMerge α β 2 = α 1 := by rw [sortedMerge_two_of_le_of_lt h₀ h₁, min_eq_left h₂]

lemma sortedMerge_zero_lt_zero (h₁ : α₁ 0 ≤ β₁ 0) (h₂ : α₂ 0 ≤ β₂ 0) (hlt : α₁ 0 < α₂ 0) :
    sortedMerge α₁ β₁ 0 < sortedMerge α₂ β₂ 0 := by
  rw [sortedMerge_zero_of_le h₁, sortedMerge_zero_of_le h₂]; exact hlt

lemma sortedMerge_one_lt_one (h₁₀ : α₁ 0 ≤ β₁ 0) (h₁₁ : β₁ 0 < α₁ 1)
    (h₂₀ : α₂ 0 ≤ β₂ 0) (h₂₁ : β₂ 0 < α₂ 1) (hlt : β₁ 0 < β₂ 0) :
    sortedMerge α₁ β₁ 1 < sortedMerge α₂ β₂ 1 := by
  rw [sortedMerge_one_of_le_of_lt h₁₀ h₁₁, sortedMerge_one_of_le_of_lt h₂₀ h₂₁]; exact hlt

lemma sortedMerge_two_pos (h₀ : α 0 ≤ β 0) (h₁ : β 0 < α 1) (hα₁ : 0 < α 1) (hβ₁ : 0 < β 1) :
    0 < sortedMerge α β 2 := by rw [sortedMerge_two_of_le_of_lt h₀ h₁]; exact lt_min hα₁ hβ₁

lemma sortedMerge_zero_neg (h₀ : α 0 < 0) : sortedMerge α β 0 < 0 :=
  lt_of_le_of_lt (min_le_left _ _) h₀

lemma sortedMerge_one_neg (h₀ : α 0 ≤ β 0) (hβ₀ : β 0 < 0) (hα₁ : 0 < α 1) :
    sortedMerge α β 1 < 0 := by rw [sortedMerge_one_of_le_of_lt h₀ (lt_trans hβ₀ hα₁)]; exact hβ₀

lemma sortedMerge_one_eq_zero (h₀ : α 0 ≤ β 0) (hβ₀ : β 0 = 0) (hα₁ : 0 < α 1) :
    sortedMerge α β 1 = 0 := by rw [sortedMerge_one_of_le_of_lt h₀ (hβ₀.symm ▸ hα₁), hβ₀]

/-- The `n`-th vector in the two-pointer sorted merge of eigenvector sequences `u, v : ℕ → X`
associated with eigenvalue sequences `α, β : ℕ → ℝ`. -/
noncomputable def sortedMergeEigenvec {X : Type*} (α β : ℕ → ℝ) (u v : ℕ → X) (n : ℕ) : X :=
  let p := mergeIndices α β n; if α p.1 ≤ β p.2 then u p.1 else v p.2

lemma sortedMergeEigenvec_def {X : Type*} (α β : ℕ → ℝ) (u v : ℕ → X) (n : ℕ) :
    sortedMergeEigenvec α β u v n =
      if α (mergeIndices α β n).1 ≤ β (mergeIndices α β n).2 then
        u (mergeIndices α β n).1 else v (mergeIndices α β n).2 := rfl

private lemma exists_step_of_lt_mergeIndices {X : Type*} (α β : ℕ → ℝ) (u v : ℕ → X) (n : ℕ) :
    (∀ i < (mergeIndices α β n).1, ∃ m < n, sortedMergeEigenvec α β u v m = u i) ∧
    (∀ j < (mergeIndices α β n).2, ∃ m < n, sortedMergeEigenvec α β u v m = v j) := by
  induction n with
  | zero => exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ n ih =>
    constructor <;> (intro k hk; rw [mergeIndices_succ] at hk; dsimp only at hk)
    · split_ifs at hk with hle
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · obtain ⟨m, hmn, hm⟩ := ih.1 k hlt; exact ⟨m, Nat.lt_succ_of_lt hmn, hm⟩
        · exact ⟨n, Nat.lt_succ_self n, by rw [sortedMergeEigenvec_def]; simp [hle]⟩
      · obtain ⟨m, hmn, hm⟩ := ih.1 k hk; exact ⟨m, Nat.lt_succ_of_lt hmn, hm⟩
    · split_ifs at hk with hle
      · obtain ⟨m, hmn, hm⟩ := ih.2 k hk; exact ⟨m, Nat.lt_succ_of_lt hmn, hm⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · obtain ⟨m, hmn, hm⟩ := ih.2 k hlt; exact ⟨m, Nat.lt_succ_of_lt hmn, hm⟩
        · exact ⟨n, Nat.lt_succ_self n, by rw [sortedMergeEigenvec_def]; simp [hle]⟩

end SortedMerge

/-! ### Linear Involution Spectral Decomposition and Merged Eigenbasis -/

section InvolutionSpectralDecomposition

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The even submodule `{u ∈ V | R u = u}` of `V` under a linear map `R`. -/
def evenSubmodule (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) : Submodule ℝ X where
  carrier := {u : X | u ∈ V ∧ R u = u}
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨V.add_mem hu₁.1 hu₂.1, by rw [map_add, hu₁.2, hu₂.2]⟩
  zero_mem' := ⟨V.zero_mem, map_zero R⟩
  smul_mem' c {u} hu := ⟨V.smul_mem c hu.1, by rw [map_smul, hu.2]⟩

@[simp, grind =]
lemma mem_evenSubmodule_iff (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) (u : X) :
    u ∈ evenSubmodule R V ↔ u ∈ V ∧ R u = u := Iff.rfl

lemma evenSubmodule_le (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) : evenSubmodule R V ≤ V :=
  fun _ hu ↦ hu.1

/-- The odd submodule `{u ∈ V | R u = -u}` of `V` under a linear map `R`. -/
def oddSubmodule (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) : Submodule ℝ X where
  carrier := {u : X | u ∈ V ∧ R u = -u}
  add_mem' {u₁ u₂} hu₁ hu₂ := ⟨V.add_mem hu₁.1 hu₂.1, by rw [map_add, hu₁.2, hu₂.2, neg_add]⟩
  zero_mem' := ⟨V.zero_mem, by rw [map_zero, neg_zero]⟩
  smul_mem' c {u} hu := ⟨V.smul_mem c hu.1, by rw [map_smul, hu.2, smul_neg]⟩

@[simp, grind =]
lemma mem_oddSubmodule_iff (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) (u : X) :
    u ∈ oddSubmodule R V ↔ u ∈ V ∧ R u = -u := Iff.rfl

lemma oddSubmodule_le (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) : oddSubmodule R V ≤ V :=
  fun _ hu ↦ hu.1

lemma disjoint_evenSubmodule_oddSubmodule (R : X →ₗ[ℝ] X) (V : Submodule ℝ X) :
    Disjoint (evenSubmodule R V) (oddSubmodule R V) :=
  Submodule.disjoint_def.mpr fun u huEven huOdd ↦ by
    have h2 : (2 : ℝ) • u = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (huEven.2.symm.trans huOdd.2)
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For any nonzero vector `w`, at least one of `w + R w` or `w - R w` is nonzero. -/
lemma symmetrize_ne_zero_or_antisymmetrize_ne_zero (R : X →ₗ[ℝ] X) {w : X} (hw : w ≠ 0) :
    w + R w ≠ 0 ∨ w - R w ≠ 0 := by
  by_contra! h
  have h2 : (2 : ℝ) • w = 0 := by
    calc (2 : ℝ) • w = (w + R w) + (w - R w) := by module
      _ = 0 := by rw [h.1, h.2, add_zero]
  exact hw ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

lemma add_involution_mem_evenSubmodule {R : X →ₗ[ℝ] X} {V : Submodule ℝ X}
    (hR : ∀ x, R (R x) = x) (hV : ∀ x ∈ V, R x ∈ V) {u : X} (hu : u ∈ V) :
    u + R u ∈ evenSubmodule R V := ⟨V.add_mem hu (hV u hu), by rw [map_add, hR u, add_comm]⟩

lemma sub_involution_mem_oddSubmodule {R : X →ₗ[ℝ] X} {V : Submodule ℝ X}
    (hR : ∀ x, R (R x) = x) (hV : ∀ x ∈ V, R x ∈ V) {u : X} (hu : u ∈ V) :
    u - R u ∈ oddSubmodule R V := ⟨V.sub_mem hu (hV u hu), by rw [map_sub, hR u, neg_sub]⟩

private lemma exists_even_odd_decomp {R : X →ₗ[ℝ] X} {V : Submodule ℝ X}
    (hR : ∀ x, R (R x) = x) (hV : ∀ x ∈ V, R x ∈ V) {v : X} (hv : v ∈ V) :
    ∃ y ∈ evenSubmodule R V, ∃ z ∈ oddSubmodule R V, y + z = v :=
  ⟨(1 / 2 : ℝ) • (v + R v),
    (evenSubmodule R V).smul_mem (1 / 2 : ℝ) (add_involution_mem_evenSubmodule hR hV hv),
    (1 / 2 : ℝ) • (v - R v),
    (oddSubmodule R V).smul_mem (1 / 2 : ℝ) (sub_involution_mem_oddSubmodule hR hV hv),
    by module⟩

/-- If `R` is an involution preserving `V`, then `V = evenSubmodule R V ⊔ oddSubmodule R V`. -/
theorem evenSubmodule_sup_oddSubmodule_eq {R : X →ₗ[ℝ] X} {V : Submodule ℝ X}
    (hR : ∀ x, R (R x) = x) (hV : ∀ x ∈ V, R x ∈ V) :
    evenSubmodule R V ⊔ oddSubmodule R V = V := by
  refine le_antisymm (sup_le (evenSubmodule_le R V) (oddSubmodule_le R V)) fun u hu ↦ ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_even_odd_decomp hR hV hu
  exact Submodule.add_mem_sup hy hz

/-- If `a` is `R`-invariant, the even and odd submodules of `V` are mutually `a`-orthogonal. -/
lemma isSubmoduleOrtho_evenSubmodule_oddSubmodule {a : BilinForm ℝ X} {R : X →ₗ[ℝ] X}
    (ha : ∀ x y, a (R x) (R y) = a x y) (V : Submodule ℝ X) :
    a.IsSubmoduleOrtho (evenSubmodule R V) (oddSubmodule R V) :=
  ⟨fun y hy z hz ↦ by
    have h1 := (ha y z).symm; rw [hy.2, hz.2, map_neg] at h1; linarith,
  fun z hz y hy ↦ by
    have h1 := (ha z y).symm; rw [hz.2, hy.2, map_neg, LinearMap.neg_apply] at h1; linarith⟩

section InvolutionForms

variable {a b : BilinForm ℝ X} {R : X →ₗ[ℝ] X} {V : Submodule ℝ X}

lemma min_mul_le_apply_add_of_even_of_odd {μ₁ μ₂ : ℝ} {y z : X}
    (ha : ∀ u v, a (R u) (R v) = a u v) (hb : ∀ u v, b (R u) (R v) = b u v)
    (hy : y ∈ evenSubmodule R V) (hz : z ∈ oddSubmodule R V)
    (hby : 0 ≤ b y y) (hbz : 0 ≤ b z z) (hay : μ₁ * b y y ≤ a y y) (haz : μ₂ * b z z ≤ a z z) :
    min μ₁ μ₂ * b (y + z) (y + z) ≤ a (y + z) (y + z) := by
  rw [(isSubmoduleOrtho_evenSubmodule_oddSubmodule ha V).apply_add_self hy hz,
    (isSubmoduleOrtho_evenSubmodule_oddSubmodule hb V).apply_add_self hy hz, mul_add]
  linarith [mul_le_mul_of_nonneg_right (min_le_left μ₁ μ₂) hby,
    mul_le_mul_of_nonneg_right (min_le_right μ₁ μ₂) hbz]

/-- Merging `b`-orthonormal even and odd sequences produces a `b`-orthonormal sequence on `V`. -/
theorem sortedMerge_eigenvec_orthonormal (hb : ∀ x y, b (R x) (R y) = b x y)
    {α β : ℕ → ℝ} {u v : ℕ → X}
    (huEven : ∀ i, u i ∈ evenSubmodule R V) (hvOdd : ∀ j, v j ∈ oddSubmodule R V)
    (huOrtho : ∀ i₁ i₂, b (u i₁) (u i₂) = if i₁ = i₂ then 1 else 0)
    (hvOrtho : ∀ j₁ j₂, b (v j₁) (v j₂) = if j₁ = j₂ then 1 else 0) (m n : ℕ) :
    b (sortedMergeEigenvec α β u v m) (sortedMergeEigenvec α β u v n) =
      if m = n then 1 else 0 := by
  have hOrtho := isSubmoduleOrtho_evenSubmodule_oddSubmodule hb V
  have hfst : ∀ {r s : ℕ}, r < s → α (mergeIndices α β r).1 ≤ β (mergeIndices α β r).2 →
      (mergeIndices α β r).1 < (mergeIndices α β s).1 := fun {r s} hrs hle ↦ by
    have h : (mergeIndices α β (r + 1)).1 ≤ (mergeIndices α β s).1 :=
      mergeIndices_fst_mono α β (Nat.succ_le_of_lt hrs)
    rw [mergeIndices_succ] at h; simp [hle] at h; omega
  have hsnd : ∀ {r s : ℕ}, r < s → ¬ α (mergeIndices α β r).1 ≤ β (mergeIndices α β r).2 →
      (mergeIndices α β r).2 < (mergeIndices α β s).2 := fun {r s} hrs hnot ↦ by
    have h : (mergeIndices α β (r + 1)).2 ≤ (mergeIndices α β s).2 :=
      mergeIndices_snd_mono α β (Nat.succ_le_of_lt hrs)
    rw [mergeIndices_succ] at h; simp [hnot] at h; omega
  rw [sortedMergeEigenvec_def, sortedMergeEigenvec_def]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; split_ifs <;> simp [huOrtho, hvOrtho]
  · simp only [hmn, ↓reduceIte]; split_ifs with hm hn hn
    · rw [huOrtho]; simp [(lt_or_gt_of_ne hmn).elim
        (fun h ↦ ne_of_lt (hfst h hm)) (fun h ↦ ne_of_gt (hfst h hn))]
    · exact hOrtho.1 _ (huEven _) _ (hvOdd _)
    · exact hOrtho.2 _ (hvOdd _) _ (huEven _)
    · rw [hvOrtho]; simp [(lt_or_gt_of_ne hmn).elim
        (fun h ↦ ne_of_lt (hsnd h hm)) (fun h ↦ ne_of_gt (hsnd h hn))]

variable (hR : ∀ x, R (R x) = x) (hV : ∀ x ∈ V, R x ∈ V)
  (ha : ∀ x y, a (R x) (R y) = a x y) (hb : ∀ x y, b (R x) (R y) = b x y)
include hR hV ha hb

lemma mem_genEigenspace_of_mem_evenSubmodule {μ : ℝ} {u : X}
    (hu : u ∈ a.genEigenspace b (evenSubmodule R V) μ) : u ∈ a.genEigenspace b V μ := by
  refine ⟨hu.1.1, fun v hv ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_even_odd_decomp hR hV hv
  rw [map_add, map_add, (isSubmoduleOrtho_evenSubmodule_oddSubmodule ha V).1 u hu.1 z hz,
    (isSubmoduleOrtho_evenSubmodule_oddSubmodule hb V).1 u hu.1 z hz, add_zero, add_zero]
  exact hu.2 y hy

lemma mem_genEigenspace_of_mem_oddSubmodule {μ : ℝ} {u : X}
    (hu : u ∈ a.genEigenspace b (oddSubmodule R V) μ) : u ∈ a.genEigenspace b V μ := by
  refine ⟨hu.1.1, fun v hv ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_even_odd_decomp hR hV hv
  rw [map_add, map_add, (isSubmoduleOrtho_evenSubmodule_oddSubmodule ha V).2 u hu.1 y hy,
    (isSubmoduleOrtho_evenSubmodule_oddSubmodule hb V).2 u hu.1 y hy, zero_add, zero_add]
  exact hu.2 z hz

lemma involution_mem_genEigenspace {μ : ℝ} {w : X} (hw : w ∈ a.genEigenspace b V μ) :
    R w ∈ a.genEigenspace b V μ :=
  ⟨hV w hw.1, fun v hv ↦ by
    rw [← hR v, ha w (R v), hw.2 (R v) (hV v hv), ← hb w (R v), hR v]⟩

lemma symmetrize_mem_genEigenspace_evenSubmodule {μ : ℝ} {w : X} (hw : w ∈ a.genEigenspace b V μ) :
    w + R w ∈ a.genEigenspace b (evenSubmodule R V) μ :=
  ⟨add_involution_mem_evenSubmodule hR hV hw.1, fun v hv ↦
    ((a.genEigenspace b V μ).add_mem hw (involution_mem_genEigenspace hR hV ha hb hw)).2 v hv.1⟩

lemma antisymmetrize_mem_genEigenspace_oddSubmodule {μ : ℝ} {w : X}
    (hw : w ∈ a.genEigenspace b V μ) : w - R w ∈ a.genEigenspace b (oddSubmodule R V) μ :=
  ⟨sub_involution_mem_oddSubmodule hR hV hw.1, fun v hv ↦
    ((a.genEigenspace b V μ).sub_mem hw (involution_mem_genEigenspace hR hV ha hb hw)).2 v hv.1⟩

/-- Merging even and odd generalized eigenvector sequences produces generalized eigenvectors on `V`
with eigenvalues `sortedMerge α β`. -/
theorem sortedMerge_eigenvec_mem_genEigenspace {α β : ℕ → ℝ} {u v : ℕ → X}
    (hu : ∀ i, u i ∈ a.genEigenspace b (evenSubmodule R V) (α i))
    (hv : ∀ j, v j ∈ a.genEigenspace b (oddSubmodule R V) (β j)) (n : ℕ) :
    sortedMergeEigenvec α β u v n ∈ a.genEigenspace b V (sortedMerge α β n) := by
  rw [sortedMergeEigenvec_def, sortedMerge_def]
  split_ifs with hle
  · rw [min_eq_left hle]; exact mem_genEigenspace_of_mem_evenSubmodule hR hV ha hb (hu _)
  · push Not at hle
    rw [min_eq_right (le_of_lt hle)]; exact mem_genEigenspace_of_mem_oddSubmodule hR hV ha hb (hv _)

/-- Merged Courant–Fischer eigenvalue theorem: under an `R`-invariant pair `(a, b)` with `b`
strictly positive definite on `V`, if `u` and `v` are `b`-orthonormal even and odd eigenbases
satisfying the orthogonal-complement lower bounds for monotone sequences `α, β`, then
`a.courantFischer b V k = sortedMerge α β k` for every `k : ℕ`. -/
theorem sortedMerge_courantFischer_eq (hbPos : b.IsPosDefOn V)
    {α β : ℕ → ℝ} (hα : Monotone α) (hβ : Monotone β) {u v : ℕ → X}
    (hu : ∀ i, u i ∈ a.genEigenspace b (evenSubmodule R V) (α i))
    (hv : ∀ j, v j ∈ a.genEigenspace b (oddSubmodule R V) (β j))
    (huOrtho : ∀ i₁ i₂, b (u i₁) (u i₂) = if i₁ = i₂ then 1 else 0)
    (hvOrtho : ∀ j₁ j₂, b (v j₁) (v j₂) = if j₁ = j₂ then 1 else 0)
    (hCompEven : ∀ p : ℕ, ∀ y ∈ evenSubmodule R V,
      (∀ i < p, b (u i) y = 0) → α p * b y y ≤ a y y)
    (hCompOdd : ∀ q : ℕ, ∀ z ∈ oddSubmodule R V,
      (∀ j < q, b (v j) z = 0) → β q * b z z ≤ a z z) (k : ℕ) :
    a.courantFischer b V k = sortedMerge α β k := by
  have hSteps := exists_step_of_lt_mergeIndices α β u v k
  have hbOrtho := isSubmoduleOrtho_evenSubmodule_oddSubmodule hb V
  refine courantFischer_eq_eigenvalue_of_b_orthonormal hbPos
    (fun _ _ hij ↦ sortedMerge_monotone hα hβ hij)
    (fun i : Fin (k + 1) ↦ sortedMerge_eigenvec_mem_genEigenspace hR hV ha hb hu hv i.val)
    (fun i j ↦ by
      simpa [Fin.ext_iff] using sortedMerge_eigenvec_orthonormal (V := V) (α := α) (β := β) hb
        (fun r ↦ (hu r).1) (fun r ↦ (hv r).1) huOrtho hvOrtho i.val j.val)
    (fun w hw hwo ↦ ?_)
  obtain ⟨y, hy, z, hz, rfl⟩ := exists_even_odd_decomp hR hV hw
  have hyO : ∀ i < (mergeIndices α β k).1, b (u i) y = 0 := fun i hi ↦ by
    obtain ⟨m, hmk, hm⟩ := hSteps.1 i hi
    have h : b (u i) (y + z) = 0 := by simpa [hm] using hwo ⟨m, hmk⟩
    rw [map_add, hbOrtho.1 (u i) (hu i).1 z hz, add_zero] at h; exact h
  have hzO : ∀ j < (mergeIndices α β k).2, b (v j) z = 0 := fun j hj ↦ by
    obtain ⟨m, hmk, hm⟩ := hSteps.2 j hj
    have h : b (v j) (y + z) = 0 := by simpa [hm] using hwo ⟨m, hmk⟩
    rw [map_add, hbOrtho.2 (v j) (hv j).1 y hy, zero_add] at h; exact h
  exact min_mul_le_apply_add_of_even_of_odd ha hb hy hz (hbPos.isNonnegOn y hy.1)
    (hbPos.isNonnegOn z hz.1) (hCompEven _ y hy hyO) (hCompOdd _ z hz hzO)

end InvolutionForms

end InvolutionSpectralDecomposition

end LinearMap.BilinForm

end
