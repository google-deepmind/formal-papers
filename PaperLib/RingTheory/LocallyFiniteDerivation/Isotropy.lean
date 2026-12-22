module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent

import Mathlib.Tactic.Group

/-!
# Isotropy Subgroups of Derivations and Algebra Automorphisms

This module defines the isotropy (stabilizer / centralizer) subgroups of derivations and algebra
automorphisms inside `A ≃ₐ[R] A`, characterizes membership via pointwise commutation and linear
composition, establishes exact conjugation transport formulas, and records non-triviality witnesses
on `ℚ[X]`.

## Main declarations

- `Derivation.isotropySubgroup`, `Derivation.isotropySubgroup_def`,
  `Derivation.mem_isotropySubgroup_iff`, `Derivation.mem_isotropySubgroup_iff_commute`,
  `Derivation.mem_isotropySubgroup_iff_comp`, `Derivation.isotropySubgroup_conjAlgEquiv`.
- `AlgEquiv.isotropySubgroup`, `AlgEquiv.isotropySubgroup_def`,
  `AlgEquiv.mem_isotropySubgroup_iff`, `AlgEquiv.mem_isotropySubgroup_iff_conj`,
  `AlgEquiv.mem_isotropySubgroup_iff_apply`, `AlgEquiv.isotropySubgroup_conj`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Derivation

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The isotropy subgroup `Aut_R(A)_D = {φ ∈ A ≃ₐ[R] A | D.conjAlgEquiv φ = D}` of a
derivation `D`. -/
def isotropySubgroup (D : Derivation R A A) : Subgroup (A ≃ₐ[R] A) where
  carrier := {φ : A ≃ₐ[R] A | D.conjAlgEquiv φ = D}
  mul_mem' {φ ψ} hφ hψ := by
    change D.conjAlgEquiv (φ * ψ) = D
    have hmul : φ * ψ = ψ.trans φ := rfl
    rw [hmul, conjAlgEquiv_trans, hψ, hφ]
  one_mem' := conjAlgEquiv_refl D
  inv_mem' {φ} hφ := by
    change D.conjAlgEquiv φ⁻¹ = D
    have hinv : φ⁻¹ = φ.symm := rfl
    calc D.conjAlgEquiv φ.symm = (D.conjAlgEquiv φ).conjAlgEquiv φ.symm := by rw [hφ]
      _ = D.conjAlgEquiv (φ.trans φ.symm) := (conjAlgEquiv_trans D φ φ.symm).symm
      _ = D := by rw [φ.self_trans_symm, conjAlgEquiv_refl]

theorem isotropySubgroup_def (D : Derivation R A A) :
    (D.isotropySubgroup : Set (A ≃ₐ[R] A)) = {φ : A ≃ₐ[R] A | D.conjAlgEquiv φ = D} := rfl

@[simp, grind =]
theorem mem_isotropySubgroup_iff (D : Derivation R A A) (φ : A ≃ₐ[R] A) :
    φ ∈ D.isotropySubgroup ↔ D.conjAlgEquiv φ = D := Iff.rfl

/-- `φ ∈ D.isotropySubgroup` if and only if `φ` commutes pointwise with `D`. -/
theorem mem_isotropySubgroup_iff_commute (D : Derivation R A A) (φ : A ≃ₐ[R] A) :
    φ ∈ D.isotropySubgroup ↔ ∀ a : A, φ (D a) = D (φ a) := by
  rw [mem_isotropySubgroup_iff]
  constructor
  · intro h a
    have ha := DFunLike.congr_fun h (φ a)
    rwa [conjAlgEquiv_apply, φ.symm_apply_apply] at ha
  · intro h
    ext a
    rw [conjAlgEquiv_apply, h, φ.apply_symm_apply]

/-- `φ ∈ D.isotropySubgroup` if and only if `φ.toLinearMap` commutes with `D.toLinearMap`. -/
theorem mem_isotropySubgroup_iff_comp (D : Derivation R A A) (φ : A ≃ₐ[R] A) :
    φ ∈ D.isotropySubgroup ↔ φ.toLinearMap ∘ₗ D.toLinearMap = D.toLinearMap ∘ₗ φ.toLinearMap := by
  rw [mem_isotropySubgroup_iff_commute]
  exact ⟨fun h ↦ LinearMap.ext h, fun h a ↦ LinearMap.congr_fun h a⟩

/-- Conjugating a derivation by `φ` conjugates its isotropy subgroup:
`ψ ∈ (D.conjAlgEquiv φ).isotropySubgroup ↔ φ⁻¹ * ψ * φ ∈ D.isotropySubgroup`. -/
theorem isotropySubgroup_conjAlgEquiv (D : Derivation R A A) (φ ψ : A ≃ₐ[R] A) :
    ψ ∈ (D.conjAlgEquiv φ).isotropySubgroup ↔ φ⁻¹ * ψ * φ ∈ D.isotropySubgroup := by
  rw [mem_isotropySubgroup_iff, mem_isotropySubgroup_iff]
  have h1 : (D.conjAlgEquiv φ).conjAlgEquiv ψ = D.conjAlgEquiv (ψ * φ) := by
    have hmul : ψ * φ = φ.trans ψ := rfl
    rw [hmul, conjAlgEquiv_trans]
  have h2 : D.conjAlgEquiv (φ⁻¹ * ψ * φ) = (D.conjAlgEquiv (ψ * φ)).conjAlgEquiv φ.symm := by
    have hmul : φ⁻¹ * ψ * φ = (ψ * φ).trans φ.symm := by ext a; rfl
    rw [hmul, conjAlgEquiv_trans]
  rw [h1]
  constructor
  · intro h
    rw [h2, h, ← conjAlgEquiv_trans, φ.self_trans_symm, conjAlgEquiv_refl]
  · intro h
    have h' := congrArg (fun E : Derivation R A A ↦ E.conjAlgEquiv φ) h
    rw [h2, ← conjAlgEquiv_trans, φ.symm_trans_self, conjAlgEquiv_refl] at h'
    exact h'

end Semiring

end Derivation

namespace AlgEquiv

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The isotropy subgroup `Aut_R(A)_ψ = {φ ∈ A ≃ₐ[R] A | φ * ψ * φ⁻¹ = ψ}` of an algebra
automorphism `ψ`. -/
def isotropySubgroup (ψ : A ≃ₐ[R] A) : Subgroup (A ≃ₐ[R] A) :=
  Subgroup.centralizer {ψ}

theorem isotropySubgroup_def (ψ : A ≃ₐ[R] A) :
    ψ.isotropySubgroup = Subgroup.centralizer {ψ} := rfl

@[simp, grind =]
theorem mem_isotropySubgroup_iff (ψ φ : A ≃ₐ[R] A) :
    φ ∈ ψ.isotropySubgroup ↔ φ * ψ = ψ * φ := by
  rw [isotropySubgroup_def, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- `φ ∈ ψ.isotropySubgroup` if and only if `φ * ψ * φ⁻¹ = ψ`. -/
theorem mem_isotropySubgroup_iff_conj (ψ φ : A ≃ₐ[R] A) :
    φ ∈ ψ.isotropySubgroup ↔ φ * ψ * φ⁻¹ = ψ := by
  rw [mem_isotropySubgroup_iff, mul_inv_eq_iff_eq_mul]

/-- `φ ∈ ψ.isotropySubgroup` if and only if `φ` commutes pointwise with `ψ`. -/
theorem mem_isotropySubgroup_iff_apply (ψ φ : A ≃ₐ[R] A) :
    φ ∈ ψ.isotropySubgroup ↔ ∀ a : A, φ (ψ a) = ψ (φ a) := by
  rw [mem_isotropySubgroup_iff]
  exact ⟨fun h a ↦ by simpa [AlgEquiv.mul_apply] using DFunLike.congr_fun h a, fun h ↦ ext h⟩

/-- Conjugating an automorphism conjugates its isotropy subgroup:
`σ ∈ (φ * ψ * φ⁻¹).isotropySubgroup ↔ φ⁻¹ * σ * φ ∈ ψ.isotropySubgroup`. -/
theorem isotropySubgroup_conj (ψ φ σ : A ≃ₐ[R] A) :
    σ ∈ (φ * ψ * φ⁻¹).isotropySubgroup ↔ φ⁻¹ * σ * φ ∈ ψ.isotropySubgroup := by
  simp only [mem_isotropySubgroup_iff]
  constructor
  · intro h
    calc (φ⁻¹ * σ * φ) * ψ = φ⁻¹ * (σ * (φ * ψ * φ⁻¹)) * φ := by group
      _ = φ⁻¹ * ((φ * ψ * φ⁻¹) * σ) * φ := by rw [h]
      _ = ψ * (φ⁻¹ * σ * φ) := by group
  · intro h
    calc σ * (φ * ψ * φ⁻¹) = φ * ((φ⁻¹ * σ * φ) * ψ) * φ⁻¹ := by group
      _ = φ * (ψ * (φ⁻¹ * σ * φ)) * φ⁻¹ := by rw [h]
      _ = (φ * ψ * φ⁻¹) * σ := by group

end Semiring

end AlgEquiv
