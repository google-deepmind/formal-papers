/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronElkikLift

import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Reduced-Base Elkik Assembly (`D₁ → D₂ → D₃ → Smooth`)

This module completes the Elkik lifting assembly over any reduced base ring `A`, combining
`Fintype`-indexed Jacobian smoothness, composite tower localizations, and the `D₁ → D₂ → D₃`
smooth cover construction to produce a globally smooth `A`-algebra factoring `D → R`.

## Main declarations

* `Algebra.smooth_localizationAway_det_fintype`: `Fintype`-indexed Jacobian minor smoothness for
  `MvPolynomial σ A ⧸ Ideal.span (Set.range F)` localized away from `det (∂(F i) / ∂(col j))`.
* `Algebra.smooth_localizationAway_mul_of_tower`: smoothness of `(D₂)_{d₁ · d₂}` over `A` from
  smoothness of `(D₁)_{d₁}` over `A` and `(D₂)_{d₂}` over `D₁`.
* `Algebra.smooth_localizationAway_target_of_smooth`: smoothness of `(L₁[S, X] ⧸ (f, g))_{h(X)}`
  over `A` when `L₁` and `D_h` are smooth over `A`.
* `Algebra.exists_smooth_factorization_of_elkik_D1`: unified reduced-base Elkik assembly from
  `D₁` to a globally smooth `A`-algebra factoring `D → R`.
-/

public section

open MvPolynomial
open scoped TensorProduct

universe u

namespace Algebra

/-! ### 1. Smooth Localization Helpers -/

section SmoothLocalizationHelpers

/-- For a finite variable type `σ`, a `Fintype` relation index `τ`, polynomials
`F : τ → MvPolynomial σ A`, and an injective column selection `col : τ → σ`, localizing
`MvPolynomial σ A ⧸ Ideal.span (Set.range F)` away from the `τ × τ` Jacobian minor
`Δ = det (∂(F i) / ∂(col j))` yields a smooth `A`-algebra. -/
theorem smooth_localizationAway_det_fintype {A : Type u} [CommRing A]
    {σ τ : Type*} [Finite σ] [Fintype τ] [DecidableEq τ]
    (F : τ → MvPolynomial σ A) (col : τ → σ) (hcol : Function.Injective col) :
    let Δ : MvPolynomial σ A :=
      Matrix.det (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (col j) (F i))
    Algebra.Smooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range F)) Δ)) := by
  classical
  intro Δ
  obtain ⟨nσ, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  let eτ : τ ≃ Fin (Fintype.card τ) := Fintype.equivFin τ
  let ren : MvPolynomial σ A ≃ₐ[A] MvPolynomial (Fin nσ) A :=
    MvPolynomial.renameEquiv A eσ
  let F' : Fin (Fintype.card τ) → MvPolynomial (Fin nσ) A :=
    fun i ↦ ren (F (eτ.symm i))
  let col' : Fin (Fintype.card τ) → Fin nσ := fun j ↦ eσ (col (eτ.symm j))
  have hcol' : Function.Injective col' := eσ.injective.comp (hcol.comp eτ.symm.injective)
  let JF : Matrix τ τ (MvPolynomial σ A) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (col j) (F i)
  let JF' : Matrix (Fin (Fintype.card τ)) (Fin (Fintype.card τ))
      (MvPolynomial (Fin nσ) A) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (col' j) (F' i)
  have hΔ' : ren Δ = JF'.det := by
    dsimp only [Δ]
    change ren.toRingHom JF.det = JF'.det
    rw [RingHom.map_det]
    have hreindex : JF'.det = (Matrix.reindex eτ.symm eτ.symm JF').det :=
      (Matrix.det_reindex_self eτ.symm JF').symm
    rw [hreindex]
    congr 1
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, JF, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, JF', F', col', Equiv.symm_symm,
      Equiv.symm_apply_apply]
    change MvPolynomial.rename eσ (MvPolynomial.pderiv (col j) (F i)) =
      MvPolynomial.pderiv (eσ (col j)) (MvPolynomial.rename eσ (F i))
    exact (MvPolynomial.pderiv_rename eσ.injective (col j) (F i)).symm
  have hsm' := smooth_localizationAway_det F' col' hcol'
  have hspan : Ideal.map ren.toRingHom (Ideal.span (Set.range F)) =
      Ideal.span (Set.range F') := by
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, F']
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨eτ i, by simp [ren]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨F (eτ.symm i), ⟨eτ.symm i, rfl⟩, rfl⟩
  let qFwd : (MvPolynomial σ A ⧸ Ideal.span (Set.range F)) →ₐ[A]
      (MvPolynomial (Fin nσ) A ⧸ Ideal.span (Set.range F')) :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ A _).comp ren.toAlgHom) fun p hp ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hspan]
      exact Ideal.mem_map_of_mem _ hp
  let qBwd : (MvPolynomial (Fin nσ) A ⧸ Ideal.span (Set.range F')) →ₐ[A]
      (MvPolynomial σ A ⧸ Ideal.span (Set.range F)) :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ A _).comp ren.symm.toAlgHom) fun p hp ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hspan] at hp
      obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ ren.surjective).mp hp
      have hxeq : ren.symm p = x := by rw [← hxe]; exact ren.symm_apply_apply x
      change ren.symm p ∈ _
      rw [hxeq]
      exact hx
  have hfb : qFwd.comp qBwd = AlgHom.id A _ := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change Ideal.Quotient.mk _ (ren (ren.symm (MvPolynomial.C a))) =
        Ideal.Quotient.mk _ (MvPolynomial.C a)
      rw [AlgEquiv.apply_symm_apply]
    · intro k
      change Ideal.Quotient.mk _ (ren (ren.symm (X k))) = Ideal.Quotient.mk _ (X k)
      rw [AlgEquiv.apply_symm_apply]
  have hbf : qBwd.comp qFwd = AlgHom.id A _ := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change Ideal.Quotient.mk _ (ren.symm (ren (MvPolynomial.C a))) =
        Ideal.Quotient.mk _ (MvPolynomial.C a)
      rw [AlgEquiv.symm_apply_apply]
    · intro v
      change Ideal.Quotient.mk _ (ren.symm (ren (X v))) = Ideal.Quotient.mk _ (X v)
      rw [AlgEquiv.symm_apply_apply]
  let eQ := AlgEquiv.ofAlgHom qFwd qBwd hfb hbf
  let B₁ := MvPolynomial σ A ⧸ Ideal.span (Set.range F)
  let B₂ := MvPolynomial (Fin nσ) A ⧸ Ideal.span (Set.range F')
  let d₁ : B₁ := Ideal.Quotient.mk _ Δ
  let d₂ : B₂ := Ideal.Quotient.mk _ JF'.det
  have heQ_d : eQ d₁ = d₂ := by
    change Ideal.Quotient.mk _ (ren Δ) = Ideal.Quotient.mk _ JF'.det
    rw [hΔ']
  have hu₁ : IsUnit (((IsScalarTower.toAlgHom A B₁ (Localization.Away d₁)).comp
      eQ.symm.toAlgHom) d₂) := by
    have : eQ.symm d₂ = d₁ := eQ.symm_apply_eq.mpr heQ_d.symm
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, this]
    exact IsLocalization.Away.algebraMap_isUnit d₁
  have hu₂ : IsUnit (((IsScalarTower.toAlgHom A B₂ (Localization.Away d₂)).comp
      eQ.toAlgHom) d₁) := by
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, heQ_d]
    exact IsLocalization.Away.algebraMap_isUnit d₂
  let locFwd : Localization.Away d₂ →ₐ[A] Localization.Away d₁ :=
    IsLocalization.Away.liftAlgHom d₂ hu₁
  let locBwd : Localization.Away d₁ →ₐ[A] Localization.Away d₂ :=
    IsLocalization.Away.liftAlgHom d₁ hu₂
  have hlfb : locFwd.comp locBwd = AlgHom.id A (Localization.Away d₁) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₁)
    apply RingHom.ext; intro x
    have h1 : locBwd (algebraMap B₁ (Localization.Away d₁) x) =
        algebraMap B₂ (Localization.Away d₂) (eQ x) := IsLocalization.lift_eq _ _
    have h2 : locFwd (algebraMap B₂ (Localization.Away d₂) (eQ x)) =
        algebraMap B₁ (Localization.Away d₁) (eQ.symm (eQ x)) := IsLocalization.lift_eq _ _
    change locFwd (locBwd (algebraMap B₁ (Localization.Away d₁) x)) =
      algebraMap B₁ (Localization.Away d₁) x
    rw [h1, h2, AlgEquiv.symm_apply_apply]
  have hlbf : locBwd.comp locFwd = AlgHom.id A (Localization.Away d₂) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₂)
    apply RingHom.ext; intro x
    have h1 : locFwd (algebraMap B₂ (Localization.Away d₂) x) =
        algebraMap B₁ (Localization.Away d₁) (eQ.symm x) := IsLocalization.lift_eq _ _
    have h2 : locBwd (algebraMap B₁ (Localization.Away d₁) (eQ.symm x)) =
        algebraMap B₂ (Localization.Away d₂) (eQ (eQ.symm x)) := IsLocalization.lift_eq _ _
    change locBwd (locFwd (algebraMap B₂ (Localization.Away d₂) x)) =
      algebraMap B₂ (Localization.Away d₂) x
    rw [h1, h2, AlgEquiv.apply_symm_apply]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom locFwd locBwd hlfb hlbf)

/-- If `A → D₁ → D₂` is a tower of algebras, `(D₁)_{d₁}` is smooth over `A`, and `(D₂)_{d₂}`
is smooth over `D₁`, then `(D₂)_{algebraMap D₁ D₂ d₁ * d₂}` is smooth over `A`. -/
theorem smooth_localizationAway_mul_of_tower {A D₁ D₂ : Type u} [CommRing A] [CommRing D₁]
    [CommRing D₂] [Algebra A D₁] [Algebra A D₂] [Algebra D₁ D₂]
    [IsScalarTower A D₁ D₂] (d₁ : D₁) (d₂ : D₂)
    (h₁ : Algebra.Smooth A (Localization.Away d₁))
    (h₂ : Algebra.Smooth D₁ (Localization.Away d₂)) :
    Algebra.Smooth A (Localization.Away (algebraMap D₁ D₂ d₁ * d₂)) := by
  let L₁ := Localization.Away d₁
  let L₂ := Localization.Away d₂
  let M := L₁ ⊗[D₁] L₂
  let d := algebraMap D₁ D₂ d₁ * d₂
  let L := Localization.Away d
  have hM_sm : Algebra.Smooth A M := by
    have : Algebra.Smooth L₁ M := Algebra.Smooth.baseChange D₁ L₂ L₁
    exact Algebra.Smooth.comp A L₁ M
  have hd_unit : IsUnit (algebraMap D₂ L d) := IsLocalization.Away.algebraMap_isUnit d
  have hd₁_unit : IsUnit ((Algebra.ofId D₁ L) d₁) := by
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply D₁ D₂ L]
    exact isUnit_of_dvd_unit (map_dvd (algebraMap D₂ L) ⟨d₂, rfl⟩) hd_unit
  have hd₂_unit : IsUnit ((IsScalarTower.toAlgHom D₁ D₂ L) d₂) :=
    isUnit_of_dvd_unit
      (map_dvd (algebraMap D₂ L) ⟨algebraMap D₁ D₂ d₁, mul_comm _ _⟩) hd_unit
  let toL₁ : L₁ →ₐ[D₁] L := IsLocalization.Away.liftAlgHom d₁ hd₁_unit
  let toL₂ : L₂ →ₐ[D₁] L := IsLocalization.Away.liftAlgHom d₂ hd₂_unit
  let fwd : M →ₐ[A] L :=
    (Algebra.TensorProduct.lift toL₁ toL₂ fun _ _ ↦ mul_comm _ _).restrictScalars A
  let ι₂ : D₂ →ₐ[A] M :=
    (Algebra.TensorProduct.includeRight (R := D₁) (A := L₁) (B := L₂)).restrictScalars A
      |>.comp (IsScalarTower.toAlgHom A D₂ L₂)
  have hd_M_unit : IsUnit (ι₂ d) := by
    have h1 : ι₂ (algebraMap D₁ D₂ d₁) =
        algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂) := by
      change (1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ (algebraMap D₁ D₂ d₁) = _
      rw [← IsScalarTower.algebraMap_apply D₁ D₂ L₂, ← mul_one (algebraMap D₁ L₂ d₁),
        ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hu1 : IsUnit (algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) :=
      (IsLocalization.Away.algebraMap_isUnit d₁).map
        (Algebra.TensorProduct.includeLeft
          (R := D₁) (S := D₁) (A := L₁) (B := L₂)).toRingHom
    have hu2 : IsUnit ((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) :=
      (IsLocalization.Away.algebraMap_isUnit d₂).map
        (Algebra.TensorProduct.includeRight (R := D₁) (A := L₁) (B := L₂)).toRingHom
    change IsUnit (ι₂ (algebraMap D₁ D₂ d₁ * d₂))
    rw [map_mul, h1]
    exact hu1.mul hu2
  let bwd : L →ₐ[A] M := IsLocalization.Away.liftAlgHom d hd_M_unit
  have hfb : fwd.comp bwd = AlgHom.id A L := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext; intro x
    have h1 : bwd (algebraMap D₂ L x) = (1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ x :=
      IsLocalization.lift_eq _ _
    change fwd (bwd (algebraMap D₂ L x)) = algebraMap D₂ L x
    rw [h1]
    change toL₁ 1 * toL₂ (algebraMap D₂ L₂ x) = algebraMap D₂ L x
    rw [map_one, one_mul]
    exact IsLocalization.lift_eq _ _
  have hbf : bwd.comp fwd = AlgHom.id A M := by
    ext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x₁ x₂ =>
      obtain ⟨⟨a₁, t₁⟩, ht₁⟩ := IsLocalization.surj (Submonoid.powers d₁) x₁
      obtain ⟨⟨a₂, t₂⟩, ht₂⟩ := IsLocalization.surj (Submonoid.powers d₂) x₂
      obtain ⟨r₁, hr₁⟩ := t₁.property
      obtain ⟨r₂, hr₂⟩ := t₂.property
      have hr₁' : d₁ ^ r₁ = t₁.val := hr₁
      have hr₂' : d₂ ^ r₂ = t₂.val := hr₂
      have huM₁ : IsUnit ((algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) ^ r₁) :=
        ((IsLocalization.Away.algebraMap_isUnit d₁).map
          (Algebra.TensorProduct.includeLeft (R := D₁) (S := D₁)
            (A := L₁) (B := L₂)).toRingHom).pow r₁
      have huM₂ : IsUnit (((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) ^ r₂) :=
        ((IsLocalization.Away.algebraMap_isUnit d₂).map
          (Algebra.TensorProduct.includeRight (R := D₁) (A := L₁) (B := L₂)).toRingHom).pow r₂
      apply (huM₁.mul huM₂).mul_left_cancel
      have hleft_bwd (z : D₁) : bwd (toL₁ (algebraMap D₁ L₁ z)) =
          algebraMap D₁ L₁ z ⊗ₜ[D₁] (1 : L₂) := by
        have h1 : toL₁ (algebraMap D₁ L₁ z) = algebraMap D₂ L (algebraMap D₁ D₂ z) := by
          rw [← IsScalarTower.algebraMap_apply D₁ D₂ L]
          exact IsLocalization.lift_eq _ _
        rw [h1]
        have h2 : bwd (algebraMap D₂ L (algebraMap D₁ D₂ z)) = ι₂ (algebraMap D₁ D₂ z) :=
          IsLocalization.lift_eq _ _
        rw [h2]
        change (1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ (algebraMap D₁ D₂ z) = _
        rw [← IsScalarTower.algebraMap_apply D₁ D₂ L₂, ← mul_one (algebraMap D₁ L₂ z),
          ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have hright_bwd (z : D₂) : bwd (toL₂ (algebraMap D₂ L₂ z)) =
          (1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ z := by
        have h1 : toL₂ (algebraMap D₂ L₂ z) = algebraMap D₂ L z := IsLocalization.lift_eq _ _
        rw [h1]
        exact IsLocalization.lift_eq _ _
      have hfwd_tmul (u : L₁) (v : L₂) : fwd (u ⊗ₜ[D₁] v) = toL₁ u * toL₂ v :=
        Algebra.TensorProduct.lift_tmul toL₁ toL₂ (fun _ _ ↦ mul_comm _ _) u v
      have hprod_rhs : ((algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) ^ r₁ *
          ((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) ^ r₂) * (x₁ ⊗ₜ[D₁] x₂) =
          algebraMap D₁ L₁ a₁ ⊗ₜ[D₁] algebraMap D₂ L₂ a₂ := by
        have hp1 : (algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) ^ r₁ =
            algebraMap D₁ L₁ t₁.val ⊗ₜ[D₁] (1 : L₂) := by
          rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow, hr₁']
        have hp2 : ((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) ^ r₂ =
            (1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ t₂.val := by
          rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow, hr₂']
        rw [hp1, hp2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm (algebraMap D₁ L₁ t₁.val), ht₁,
          mul_comm (algebraMap D₂ L₂ t₂.val), ht₂]
      change ((algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) ^ r₁ *
          ((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) ^ r₂) *
          bwd (fwd (x₁ ⊗ₜ[D₁] x₂)) =
        ((algebraMap D₁ L₁ d₁ ⊗ₜ[D₁] (1 : L₂)) ^ r₁ *
          ((1 : L₁) ⊗ₜ[D₁] algebraMap D₂ L₂ d₂) ^ r₂) * (x₁ ⊗ₜ[D₁] x₂)
      rw [hprod_rhs, hfwd_tmul, ← hleft_bwd d₁, ← hright_bwd d₂,
        ← map_pow bwd, ← map_pow bwd, ← map_mul bwd, ← map_mul bwd]
      have hinner : (toL₁ (algebraMap D₁ L₁ d₁) ^ r₁ *
          toL₂ (algebraMap D₂ L₂ d₂) ^ r₂) * (toL₁ x₁ * toL₂ x₂) =
          toL₁ (algebraMap D₁ L₁ a₁) * toL₂ (algebraMap D₂ L₂ a₂) := by
        have h1 : toL₁ (algebraMap D₁ L₁ d₁) ^ r₁ * toL₁ x₁ =
            toL₁ (algebraMap D₁ L₁ a₁) := by
          rw [← map_pow, ← map_pow, ← map_mul, hr₁', mul_comm, ht₁]
        have h2 : toL₂ (algebraMap D₂ L₂ d₂) ^ r₂ * toL₂ x₂ =
            toL₂ (algebraMap D₂ L₂ a₂) := by
          rw [← map_pow, ← map_pow, ← map_mul, hr₂', mul_comm, ht₂]
        calc (toL₁ (algebraMap D₁ L₁ d₁) ^ r₁ * toL₂ (algebraMap D₂ L₂ d₂) ^ r₂) *
              (toL₁ x₁ * toL₂ x₂)
            = (toL₁ (algebraMap D₁ L₁ d₁) ^ r₁ * toL₁ x₁) *
                (toL₂ (algebraMap D₂ L₂ d₂) ^ r₂ * toL₂ x₂) := by ring
          _ = toL₁ (algebraMap D₁ L₁ a₁) *
                toL₂ (algebraMap D₂ L₂ a₂) := by rw [h1, h2]
      rw [hinner, map_mul, hleft_bwd a₁, hright_bwd a₂,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom fwd bwd hfb hbf)

/-- If `L₁` and `D_h` are smooth over `A`, where `D = A[X] ⧸ (f, g)`, then the localization of
`L₁[S, X] ⧸ (f, g)` at `h(X)` is smooth over `A`. -/
theorem smooth_localizationAway_target_of_smooth {A L₁ : Type u} [CommRing A] [CommRing L₁]
    [Algebra A L₁] {n m t : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (g : Fin t → MvPolynomial (Fin n) A)
    (h : MvPolynomial (Fin n) A)
    (hL₁_sm : Algebra.Smooth A L₁)
    (hDh_sm : Algebra.Smooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) h))) :
    let fL : Fin m → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun j ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (f j))
    let gL : Fin t → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun l ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (g l))
    let hL : MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) h)
    let IL : Ideal (MvPolynomial (Fin m ⊕ Fin n) L₁) :=
      Ideal.span (Set.range fL ∪ Set.range gL)
    Algebra.Smooth A (Localization.Away (Ideal.Quotient.mk IL hL)) := by
  classical
  intro fL gL hL IL
  let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
  let hD : D := Ideal.Quotient.mk _ h
  let Dh := Localization.Away hD
  let Target := MvPolynomial (Fin m ⊕ Fin n) L₁ ⧸ IL
  let hT : Target := Ideal.Quotient.mk IL hL
  let LT := Localization.Away hT
  let M := MvPolynomial (Fin m) L₁ ⊗[A] Dh
  have hM_sm : Algebra.Smooth A M := by
    have : Algebra.Smooth A (MvPolynomial (Fin m) L₁) :=
      Algebra.Smooth.comp A L₁ (MvPolynomial (Fin m) L₁)
    have : Algebra.Smooth (MvPolynomial (Fin m) L₁) M :=
      Algebra.Smooth.baseChange A Dh (MvPolynomial (Fin m) L₁)
    exact Algebra.Smooth.comp A (MvPolynomial (Fin m) L₁) M
  let ιLeft : MvPolynomial (Fin m) L₁ →ₐ[A] M := Algebra.TensorProduct.includeLeft
  let ιRight : Dh →ₐ[A] M := Algebra.TensorProduct.includeRight
  let fwdPoly : MvPolynomial (Fin m ⊕ Fin n) L₁ →ₐ[A] M :=
    { MvPolynomial.eval₂Hom
        (ιLeft.toRingHom.comp MvPolynomial.C)
        (Sum.elim (fun i ↦ ιLeft (X i))
          (fun k ↦ ιRight (algebraMap D Dh (Ideal.Quotient.mk _ (X k))))) with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap A L₁ a)) = algebraMap A M a
        rw [MvPolynomial.eval₂_C]
        change ιLeft (MvPolynomial.C (algebraMap A L₁ a)) = algebraMap A M a
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply A L₁ (MvPolynomial (Fin m) L₁), AlgHom.commutes] }
  have hfwd_eval (p : MvPolynomial (Fin n) A) :
      fwdPoly (MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) p)) =
        ιRight (algebraMap D Dh (Ideal.Quotient.mk _ p)) := by
    have hcomp : (fwdPoly.toRingHom.comp (MvPolynomial.rename Sum.inr).toRingHom).comp
        (MvPolynomial.map (algebraMap A L₁)) =
        ((ιRight.comp (IsScalarTower.toAlgHom A D Dh)).comp
          (Ideal.Quotient.mkₐ A (Ideal.span (Set.range f ∪ Set.range g)))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.rename_C, AlgHom.comp_apply,
          IsScalarTower.coe_toAlgHom']
        have hL : fwdPoly (MvPolynomial.C (algebraMap A L₁ a)) = algebraMap A M a := by
          rw [← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply A L₁ (MvPolynomial (Fin m ⊕ Fin n) L₁),
            AlgHom.commutes]
        have hR : ιRight (algebraMap D Dh
            (Ideal.Quotient.mkₐ A (Ideal.span (Set.range f ∪ Set.range g))
              (MvPolynomial.C a))) = algebraMap A M a := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            ← IsScalarTower.algebraMap_apply A D Dh, AlgHom.commutes]
        rw [hL, hR]
      · intro k
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.rename_X, AlgHom.comp_apply,
          IsScalarTower.coe_toAlgHom']
        exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
    exact RingHom.congr_fun hcomp p
  have hfwd_ker : IL ≤ RingHom.ker fwdPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fL]
      rw [hfwd_eval (f j), Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Or.inl (Set.mem_range_self j))), map_zero, map_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gL]
      rw [hfwd_eval (g l), Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Or.inr (Set.mem_range_self l))), map_zero, map_zero]
  let fwd₀ : Target →ₐ[A] M := Ideal.Quotient.liftₐ IL fwdPoly fun p hp ↦ hfwd_ker hp
  have hfwd₀_u : IsUnit (fwd₀ hT) := by
    change IsUnit (fwdPoly hL)
    rw [hfwd_eval h]
    exact (IsLocalization.Away.algebraMap_isUnit hD).map ιRight.toRingHom
  let fwd : LT →ₐ[A] M := IsLocalization.Away.liftAlgHom hT hfwd₀_u
  let qT : MvPolynomial (Fin m ⊕ Fin n) L₁ →ₐ[A] Target := Ideal.Quotient.mkₐ A IL
  let toLT_L₁ : MvPolynomial (Fin m) L₁ →ₐ[A] LT :=
    (IsScalarTower.toAlgHom A Target LT).comp
      (qT.comp
        { (MvPolynomial.rename (R := L₁) Sum.inl).toRingHom with
          commutes' := fun a ↦ by
            change MvPolynomial.rename Sum.inl (MvPolynomial.C (algebraMap A L₁ a)) =
              MvPolynomial.C (algebraMap A L₁ a)
            rw [MvPolynomial.rename_C] })
  let toT_Dpoly : MvPolynomial (Fin n) A →ₐ[A] Target :=
    qT.comp
      { (MvPolynomial.rename Sum.inr).toRingHom.comp (MvPolynomial.map (algebraMap A L₁)) with
        commutes' := fun a ↦ by
          change MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁)
            (MvPolynomial.C a)) = MvPolynomial.C (algebraMap A L₁ a)
          rw [MvPolynomial.map_C, MvPolynomial.rename_C] }
  have htoT_ker : Ideal.span (Set.range f ∪ Set.range g) ≤ RingHom.ker toT_Dpoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Set.mem_range_self j)))
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Set.mem_range_self l)))
  let toT_D : D →ₐ[A] Target := Ideal.Quotient.liftₐ _ toT_Dpoly fun p hp ↦ htoT_ker hp
  have htoLT_Dh_u : IsUnit (((IsScalarTower.toAlgHom A Target LT).comp toT_D) hD) := by
    change IsUnit (algebraMap Target LT hT)
    exact IsLocalization.Away.algebraMap_isUnit hT
  let toLT_Dh : Dh →ₐ[A] LT := IsLocalization.Away.liftAlgHom hD htoLT_Dh_u
  let bwd : M →ₐ[A] LT := Algebra.TensorProduct.lift toLT_L₁ toLT_Dh fun _ _ ↦ mul_comm _ _
  have hfb : fwd.comp bwd = AlgHom.id A M := by
    apply Algebra.TensorProduct.ext' (R := A) (A := MvPolynomial (Fin m) L₁) (B := Dh)
    intro pL xD
    change fwd (toLT_L₁ pL * toLT_Dh xD) = pL ⊗ₜ[A] xD
    rw [map_mul]
    have h1 : fwd (toLT_L₁ pL) = ιLeft pL := by
      have hcomp : (fwd.comp toLT_L₁).toRingHom = ιLeft.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro xL
          change fwd (algebraMap Target LT
            (qT (MvPolynomial.rename Sum.inl (MvPolynomial.C xL)))) =
            ιLeft (MvPolynomial.C xL)
          rw [MvPolynomial.rename_C, show fwd (algebraMap Target LT (qT (MvPolynomial.C xL))) =
            fwd₀ (qT (MvPolynomial.C xL)) from IsLocalization.lift_eq _ _]
          exact MvPolynomial.eval₂Hom_C _ _ xL
        · intro i
          change fwd (algebraMap Target LT
            (qT (MvPolynomial.rename Sum.inl (X i)))) = ιLeft (X i)
          rw [MvPolynomial.rename_X, show fwd (algebraMap Target LT (qT (X (Sum.inl i)))) =
            fwd₀ (qT (X (Sum.inl i))) from IsLocalization.lift_eq _ _]
          exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
      exact RingHom.congr_fun hcomp pL
    have h2 : fwd (toLT_Dh xD) = ιRight xD := by
      have hcomp : (fwd.comp toLT_Dh).toRingHom = ιRight.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers hD)
        apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro a
          change fwd (toLT_Dh (algebraMap D Dh (algebraMap A D a))) =
            ιRight (algebraMap D Dh (algebraMap A D a))
          rw [← IsScalarTower.algebraMap_apply A D Dh, AlgHom.commutes, AlgHom.commutes,
            AlgHom.commutes]
        · intro k
          change fwd (toLT_Dh (algebraMap D Dh (Ideal.Quotient.mk _ (X k)))) =
            ιRight (algebraMap D Dh (Ideal.Quotient.mk _ (X k)))
          have hl : toLT_Dh (algebraMap D Dh (Ideal.Quotient.mk _ (X k))) =
              algebraMap Target LT (qT (X (Sum.inr k))) := by
            have hlift : toLT_Dh (algebraMap D Dh (Ideal.Quotient.mk _ (X k))) =
                algebraMap Target LT (toT_D (Ideal.Quotient.mk _ (X k))) :=
              IsLocalization.lift_eq _ _
            rw [hlift]
            change algebraMap Target LT
              (qT (MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (X k)))) = _
            rw [MvPolynomial.map_X, MvPolynomial.rename_X]
          rw [hl, show fwd (algebraMap Target LT (qT (X (Sum.inr k)))) =
            fwd₀ (qT (X (Sum.inr k))) from IsLocalization.lift_eq _ _]
          exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
      exact RingHom.congr_fun hcomp xD
    rw [h1, h2]
    change (pL ⊗ₜ[A] (1 : Dh)) * ((1 : MvPolynomial (Fin m) L₁) ⊗ₜ[A] xD) =
      pL ⊗ₜ[A] xD
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hbf : bwd.comp fwd = AlgHom.id A LT := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers hT)
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro xL
      change bwd (fwd (algebraMap Target LT (qT (MvPolynomial.C xL)))) =
        algebraMap Target LT (qT (MvPolynomial.C xL))
      rw [show fwd (algebraMap Target LT (qT (MvPolynomial.C xL))) =
        fwd₀ (qT (MvPolynomial.C xL)) from IsLocalization.lift_eq _ _]
      rw [show fwd₀ (qT (MvPolynomial.C xL)) = ιLeft (MvPolynomial.C xL) from
        MvPolynomial.eval₂Hom_C _ _ xL]
      change toLT_L₁ (MvPolynomial.C xL) * toLT_Dh 1 = _
      rw [map_one, mul_one]
      change algebraMap Target LT (qT (MvPolynomial.rename Sum.inl (MvPolynomial.C xL))) = _
      rw [MvPolynomial.rename_C]
    · intro v
      cases v with
      | inl i =>
        change bwd (fwd (algebraMap Target LT (qT (X (Sum.inl i))))) =
          algebraMap Target LT (qT (X (Sum.inl i)))
        rw [show fwd (algebraMap Target LT (qT (X (Sum.inl i)))) =
          fwd₀ (qT (X (Sum.inl i))) from IsLocalization.lift_eq _ _]
        rw [show fwd₀ (qT (X (Sum.inl i))) = ιLeft (X i) from
          MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)]
        change toLT_L₁ (X i) * toLT_Dh 1 = _
        rw [map_one, mul_one]
        change algebraMap Target LT (qT (MvPolynomial.rename Sum.inl (X i))) = _
        rw [MvPolynomial.rename_X]
      | inr k =>
        change bwd (fwd (algebraMap Target LT (qT (X (Sum.inr k))))) =
          algebraMap Target LT (qT (X (Sum.inr k)))
        rw [show fwd (algebraMap Target LT (qT (X (Sum.inr k)))) =
          fwd₀ (qT (X (Sum.inr k))) from IsLocalization.lift_eq _ _]
        rw [show fwd₀ (qT (X (Sum.inr k))) =
          ιRight (algebraMap D Dh (Ideal.Quotient.mk _ (X k))) from
          MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)]
        change toLT_L₁ 1 * toLT_Dh (algebraMap D Dh (Ideal.Quotient.mk _ (X k))) = _
        rw [map_one, one_mul]
        have hlift : toLT_Dh (algebraMap D Dh (Ideal.Quotient.mk _ (X k))) =
            algebraMap Target LT (toT_D (Ideal.Quotient.mk _ (X k))) :=
          IsLocalization.lift_eq _ _
        rw [hlift]
        change algebraMap Target LT
          (qT (MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (X k)))) = _
        rw [MvPolynomial.map_X, MvPolynomial.rename_X]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom bwd fwd hbf hfb)

end SmoothLocalizationHelpers

/-! ### 2. Unified Reduced-Base Elkik Assembly (`D₁ → D₂ → D₃ → Smooth`) -/

section ReducedElkikAssembly

/-- **Unified Reduced-Base Elkik Assembly**:
Given a reduced base ring `A`, a denominator-cleared presentation `D = A[X] ⧸ (f, g) → R` with
`J_f H ≡ h I (mod f)`, `h · g_l ∈ (f)`, and `D_h` smooth over `A`, together with a lifting ring
`D₁ → R` and elements `c, Δ₁ ∈ D₁` such that `(D₁)_{Δ₁}` and `(D₁)_c` are smooth over `A`,
`ψ₁ c = ψD (mk h)`, `ψ₁(Δ₁) R + ψ₁(c) R = R`, `P` lifts `X` mod `ψ₁(c)⁴`, `f(P), g(P) ∈ (c⁴)`,
`h(P) ≡ c (mod c⁴)`, and `ψ₁(c)² · a = 0 → ψ₁(c) · a = 0` in `R`, then `D → R` factors through
a smooth `A`-algebra. -/
theorem exists_smooth_factorization_of_elkik_D1 {A D₁ R : Type u}
    [CommRing A] [IsReduced A] [CommRing D₁] [CommRing R] [Algebra A D₁] [Algebra A R]
    (ψ₁ : D₁ →ₐ[A] R) (c Δ₁ : D₁)
    (hD₁_Δ : Algebra.Smooth A (Localization.Away Δ₁))
    (hD₁_c : Algebra.Smooth A (Localization.Away c))
    (hΔ₁_unit : ∃ u v : R, u * ψ₁ Δ₁ + v * ψ₁ c = 1)
    {n m t : ℕ} (f : Fin m → MvPolynomial (Fin n) A) (g : Fin t → MvPolynomial (Fin n) A)
    (h : MvPolynomial (Fin n) A) (H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A))
    (ψD : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)) →ₐ[A] R)
    (hψ₁_c : ψ₁ c = ψD (Ideal.Quotient.mk _ h))
    (hJH : ∀ i j : Fin m,
      (∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0) ∈
        Ideal.span (Set.range f))
    (hfg : ∀ l : Fin t, h * g l ∈ Ideal.span (Set.range f))
    (hDh_sm : Algebra.Smooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) h)))
    (P : Fin n → D₁) (w : Fin n → R)
    (v_f : Fin m → D₁) (v_g : Fin t → D₁) (v_h : D₁)
    (hx_P : ∀ k : Fin n, ψ₁ (P k) + (ψ₁ c) ^ 4 * w k = ψD (Ideal.Quotient.mk _ (X k)))
    (hf_P : ∀ j : Fin m, MvPolynomial.aeval P (f j) = c ^ 4 * v_f j)
    (hg_P : ∀ l : Fin t, MvPolynomial.aeval P (g l) = c ^ 4 * v_g l)
    (hh_P : MvPolynomial.aeval P h = c + c ^ 4 * v_h)
    (hann : ∀ a : R, (ψ₁ c) ^ 2 * a = 0 → ψ₁ c * a = 0) :
    let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (gC : D →ₐ[A] C) (ψC : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψC.comp gC = ψD := by
  classical
  intro D
  let x : Fin n → R := fun k ↦ ψD (Ideal.Quotient.mk _ (X k))
  have hψD_eval (p : MvPolynomial (Fin n) A) :
      MvPolynomial.aeval x p = ψD (Ideal.Quotient.mk _ p) := by
    have hcomp : MvPolynomial.aeval x =
        ψD.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range f ∪ Set.range g))) := by
      ext k; simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, x]; rfl
    exact AlgHom.congr_fun hcomp p
  have hf_x (j : Fin m) : MvPolynomial.aeval x (f j) = 0 := by
    rw [hψD_eval (f j), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl (Set.mem_range_self j))), map_zero]
  have hg_x (l : Fin t) : MvPolynomial.aeval x (g l) = 0 := by
    rw [hψD_eval (g l), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inr (Set.mem_range_self l))), map_zero]
  let HP : Matrix (Fin n) (Fin m) D₁ := Matrix.of fun k j ↦ MvPolynomial.aeval P (H k j)
  have hM_ex (i j : Fin m) : ∃ m_ij : D₁,
      (∑ k : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv k (f i)) * HP k j) =
        (if i = j then c else 0) + c ^ 4 * m_ij := by
    have hmem := hJH i j
    have hev_mem : MvPolynomial.aeval P
        ((∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0)) ∈
        Ideal.span {c ^ 4} := by
      refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
        (fun p q _ _ hp hq ↦ by rw [map_add]; exact Ideal.add_mem _ hp hq)
        (fun a p _ hp ↦ by
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ hp) hmem
      obtain ⟨r, rfl⟩ := hp
      rw [hf_P r]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at hev_mem
    obtain ⟨m₀, hm₀⟩ := hev_mem
    refine ⟨m₀ + (if i = j then v_h else 0), ?_⟩
    simp only [map_sub, map_sum, map_mul] at hm₀
    have hite : MvPolynomial.aeval P (if i = j then h else 0) =
        (if i = j then c else 0) + c ^ 4 * (if i = j then v_h else 0) := by
      by_cases hij : i = j
      · subst hij; simp [hh_P]
      · simp [hij]
    have hsum_eq : (∑ k : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv k (f i)) * HP k j) =
        MvPolynomial.aeval P (if i = j then h else 0) + c ^ 4 * m₀ := by
      dsimp only [HP, Matrix.of_apply]
      linear_combination hm₀
    rw [hsum_eq, hite]
    ring
  choose M hM using hM_ex
  -- Step 1: Run `exists_elkik_D2`.
  obtain ⟨F, X_poly, ψ₂, Δ_F, hX, hF, hψ₂_C, hψ₂_X, _, hΔF_mod, hD₂_sm⟩ :=
    exists_elkik_D2 ψ₁ c f P HP x w v_f M hx_P hf_x hf_P hM hann
  let Poly₂ := MvPolynomial (Fin m ⊕ Fin n) D₁
  let ιP : A →+* Poly₂ := MvPolynomial.C.comp (algebraMap A D₁)
  let I₂ : Ideal Poly₂ := Ideal.span (Set.range F)
  let D₂ := Poly₂ ⧸ I₂
  -- Step 2: Express `h(X_poly) = C c * u_h` with `u_h - 1 ∈ (C c)` and `gX l ∈ (C c)`.
  have hX_diff (k : Fin n) :
      X_poly k - MvPolynomial.C (P k) ∈ Ideal.span {MvPolynomial.C (c ^ 2)} := by
    rw [hX k, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have heval_diff (p : MvPolynomial (Fin n) A) :
      MvPolynomial.eval₂ ιP X_poly p - MvPolynomial.C (MvPolynomial.aeval P p) ∈
        Ideal.span {MvPolynomial.C (c ^ 2)} := by
    have hC_eval : MvPolynomial.C (MvPolynomial.aeval P p) =
        MvPolynomial.eval₂ ιP (fun k ↦ MvPolynomial.C (P k)) p := by
      change MvPolynomial.C (MvPolynomial.eval₂ (algebraMap A D₁) P p) = _
      rw [MvPolynomial.hom_eval₂]
    rw [hC_eval]
    exact mvPolynomial_eval₂_sub_mem_ideal ιP (Ideal.span {MvPolynomial.C (c ^ 2)}) p hX_diff
  obtain ⟨a_h, ha_h⟩ := Ideal.mem_span_singleton.mp (heval_diff h)
  let u_h : Poly₂ := 1 + MvPolynomial.C c * (MvPolynomial.C (c ^ 2 * v_h) + a_h)
  have hh_Xpoly : MvPolynomial.eval₂ ιP X_poly h = MvPolynomial.C c * u_h := by
    have h1 : MvPolynomial.eval₂ ιP X_poly h =
        MvPolynomial.C (MvPolynomial.aeval P h) + MvPolynomial.C (c ^ 2) * a_h := by
      linear_combination ha_h
    rw [h1, hh_P]
    dsimp only [u_h]
    simp only [map_add, map_mul, map_pow]
    ring
  have huh_mod : u_h - 1 ∈ Ideal.span {MvPolynomial.C c} := by
    dsimp only [u_h]
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let gX : Fin t → Poly₂ := fun l ↦ MvPolynomial.eval₂ ιP X_poly (g l)
  have hgX_mem_c (l : Fin t) : gX l ∈ Ideal.span {MvPolynomial.C c} := by
    obtain ⟨a_g, ha_g⟩ := Ideal.mem_span_singleton.mp (heval_diff (g l))
    rw [Ideal.mem_span_singleton]
    refine ⟨MvPolynomial.C (c ^ 3 * v_g l) + MvPolynomial.C c * a_g, ?_⟩
    have h1 : gX l =
        MvPolynomial.C (MvPolynomial.aeval P (g l)) + MvPolynomial.C (c ^ 2) * a_g := by
      dsimp only [gX]; linear_combination ha_g
    rw [h1, hg_P l]
    simp only [map_mul, map_pow]
    ring
  -- Step 3: Form `D₃ = Poly₂ ⧸ (F, gX)`, `ι₃ : D → D₃`, and `ψ₃ : D₃ → R`.
  let I₃ : Ideal Poly₂ := Ideal.span (Set.range F ∪ Set.range gX)
  let D₃ := Poly₂ ⧸ I₃
  let evXAlg : MvPolynomial (Fin n) A →ₐ[A] Poly₂ :=
    { MvPolynomial.eval₂Hom ιP X_poly with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ ιP X_poly (MvPolynomial.C a) =
          MvPolynomial.C (algebraMap A D₁ a)
        rw [MvPolynomial.eval₂_C]; rfl }
  have hι₃_ker : Ideal.span (Set.range f ∪ Set.range g) ≤
      RingHom.ker ((Ideal.Quotient.mkₐ A I₃).comp evXAlg).toRingHom := by
    rw [Ideal.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      change MvPolynomial.eval₂ ιP X_poly (f j) ∈ I₃
      rw [hF j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Set.mem_range_self j)))
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Or.inr (Set.mem_range_self l))
  let ι₃ : D →ₐ[A] D₃ :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ A I₃).comp evXAlg) fun p hp ↦ hι₃_ker hp
  have hψ₂_eval (p : MvPolynomial (Fin n) A) :
      ψ₂ (Ideal.Quotient.mk I₂ (MvPolynomial.eval₂ ιP X_poly p)) =
        MvPolynomial.aeval x p := by
    have hcomp :
        ((ψ₂.comp (Ideal.Quotient.mkₐ A I₂)).comp evXAlg) = MvPolynomial.aeval x := by
      ext k
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
      change ψ₂ (Ideal.Quotient.mk I₂ (MvPolynomial.eval₂ ιP X_poly (X k))) = x k
      rw [MvPolynomial.eval₂_X]
      exact hψ₂_X k
    exact AlgHom.congr_fun hcomp p
  have hψ₃_ker : I₃ ≤ RingHom.ker (ψ₂.comp (Ideal.Quotient.mkₐ A I₂)).toRingHom := by
    rw [Ideal.span_le]
    rintro p (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, gX]
      rw [hψ₂_eval (g l), hg_x l]
  let ψ₃ : D₃ →ₐ[A] R :=
    Ideal.Quotient.liftₐ I₃ (ψ₂.comp (Ideal.Quotient.mkₐ A I₂)) fun p hp ↦ hψ₃_ker hp
  have hψ₃_ι₃ : ψ₃.comp ι₃ = ψD := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ₃ (ι₃ (algebraMap A D a)) = ψD (algebraMap A D a)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    · intro k
      change ψ₂ (Ideal.Quotient.mk I₂ (MvPolynomial.eval₂ ιP X_poly (X k))) = x k
      rw [MvPolynomial.eval₂_X]
      exact hψ₂_X k
  -- Step 4: Smoothness of `(D₃)_{d_sm₁}` where `d_sm₁ = C Δ₁ * Δ_F * u_h`.
  let d₂₀ : D₂ := algebraMap D₁ D₂ Δ₁ * Ideal.Quotient.mk I₂ Δ_F
  have hd₂₀_sm : Algebra.Smooth A (Localization.Away d₂₀) :=
    smooth_localizationAway_mul_of_tower Δ₁ (Ideal.Quotient.mk I₂ Δ_F) hD₁_Δ hD₂_sm
  let d₂ : D₂ := d₂₀ * Ideal.Quotient.mk I₂ u_h
  have hd₂_sm : Algebra.Smooth A (Localization.Away d₂) := by
    let L₀ := Localization.Away d₂₀
    let u₀ : L₀ := algebraMap D₂ L₀ (Ideal.Quotient.mk I₂ u_h)
    have hsm_L : Algebra.Smooth A (Localization.Away u₀) := by
      have : Algebra.Smooth L₀ (Localization.Away u₀) :=
        Algebra.Smooth.of_isLocalization_Away u₀
      exact Algebra.Smooth.comp A L₀ (Localization.Away u₀)
    have hu₀_d₂ : IsUnit ((IsScalarTower.toAlgHom A D₂ (Localization.Away d₂)) d₂₀) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap D₂ (Localization.Away d₂)) ⟨_, rfl⟩)
        (IsLocalization.Away.algebraMap_isUnit d₂)
    let fromL₀ : L₀ →ₐ[A] Localization.Away d₂ :=
      IsLocalization.Away.liftAlgHom d₂₀ hu₀_d₂
    have hu_u₀ : IsUnit (fromL₀ u₀) := by
      have h1 : fromL₀ u₀ =
          algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ u_h) :=
        IsLocalization.lift_eq _ _
      rw [h1]
      exact isUnit_of_dvd_unit
        (map_dvd (algebraMap D₂ (Localization.Away d₂)) ⟨d₂₀, mul_comm _ _⟩)
        (IsLocalization.Away.algebraMap_isUnit d₂)
    let fwd : Localization.Away u₀ →ₐ[A] Localization.Away d₂ :=
      IsLocalization.Away.liftAlgHom u₀ hu_u₀
    have hd₂_u₀ : IsUnit ((IsScalarTower.toAlgHom A D₂ (Localization.Away u₀)) d₂) := by
      change IsUnit
        (algebraMap D₂ (Localization.Away u₀) (d₂₀ * Ideal.Quotient.mk I₂ u_h))
      rw [map_mul, IsScalarTower.algebraMap_apply D₂ L₀ (Localization.Away u₀),
        IsScalarTower.algebraMap_apply D₂ L₀ (Localization.Away u₀)]
      exact ((IsLocalization.Away.algebraMap_isUnit d₂₀).map
        (algebraMap L₀ (Localization.Away u₀))).mul (IsLocalization.Away.algebraMap_isUnit u₀)
    let bwd : Localization.Away d₂ →ₐ[A] Localization.Away u₀ :=
      IsLocalization.Away.liftAlgHom d₂ hd₂_u₀
    have hfb : fwd.comp bwd = AlgHom.id A (Localization.Away d₂) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers d₂)
      apply RingHom.ext; intro y
      have h1 : bwd (algebraMap D₂ (Localization.Away d₂) y) =
          algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y) := by
        have hlift : bwd (algebraMap D₂ (Localization.Away d₂) y) =
            algebraMap D₂ (Localization.Away u₀) y := IsLocalization.lift_eq _ y
        rw [hlift, IsScalarTower.algebraMap_apply D₂ L₀ (Localization.Away u₀)]
      change fwd (bwd (algebraMap D₂ (Localization.Away d₂) y)) =
        algebraMap D₂ (Localization.Away d₂) y
      rw [h1]
      have h2 : fwd (algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y)) =
          fromL₀ (algebraMap D₂ L₀ y) := IsLocalization.lift_eq _ _
      rw [h2]
      exact IsLocalization.lift_eq _ _
    have hbf : bwd.comp fwd = AlgHom.id A (Localization.Away u₀) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers u₀)
      apply IsLocalization.ringHom_ext (Submonoid.powers d₂₀)
      apply RingHom.ext; intro y
      have h1 : fwd (algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y)) =
          algebraMap D₂ (Localization.Away d₂) y := by
        have ha : fwd (algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y)) =
            fromL₀ (algebraMap D₂ L₀ y) := IsLocalization.lift_eq _ _
        rw [ha]; exact IsLocalization.lift_eq _ _
      change bwd (fwd (algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y))) =
        algebraMap L₀ (Localization.Away u₀) (algebraMap D₂ L₀ y)
      rw [h1]
      have hlift : bwd (algebraMap D₂ (Localization.Away d₂) y) =
          algebraMap D₂ (Localization.Away u₀) y := IsLocalization.lift_eq _ y
      rw [hlift, IsScalarTower.algebraMap_apply D₂ L₀ (Localization.Away u₀)]
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom fwd bwd hfb hbf)
  have hd₂_red : IsReduced (Localization.Away d₂) :=
    TauCeti.isReduced_of_smooth A (Localization.Away d₂)
  have hgX_vanish_d₂ (l : Fin t) :
      algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l)) = 0 := by
    have hhg_mem : evXAlg (h * g l) ∈ I₂ := by
      refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
        (fun p q _ _ hp hq ↦ by rw [map_add]; exact Ideal.add_mem _ hp hq)
        (fun a p _ hp ↦ by
          rw [smul_eq_mul, map_mul]
          exact Ideal.mul_mem_left _ _ hp) (hfg l)
      obtain ⟨j, rfl⟩ := hp
      change MvPolynomial.eval₂ ιP X_poly (f j) ∈ I₂
      rw [hF j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
    have hprod0 :
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (MvPolynomial.C c)) *
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ u_h) *
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l)) = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← hh_Xpoly]
      have hmul_eq : MvPolynomial.eval₂ ιP X_poly h * gX l =
          evXAlg (h * g l) := (map_mul evXAlg h (g l)).symm
      rw [hmul_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hhg_mem, map_zero]
    have huh_u : IsUnit (algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ u_h)) :=
      isUnit_of_dvd_unit
        (map_dvd (algebraMap D₂ (Localization.Away d₂)) ⟨d₂₀, mul_comm _ _⟩)
        (IsLocalization.Away.algebraMap_isUnit d₂)
    have hcg0 :
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (MvPolynomial.C c)) *
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l)) = 0 := by
      have hre : algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ u_h) *
          (algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (MvPolynomial.C c)) *
            algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l))) = 0 := by
        calc _ =
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (MvPolynomial.C c)) *
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ u_h) *
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l)) := by ring
          _ = 0 := hprod0
      exact huh_u.mul_right_eq_zero.mp hre
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hgX_mem_c l)
    have hsq :
        (algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l))) ^ 2 = 0 := by
      calc (algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l))) ^ 2
          = algebraMap D₂ (Localization.Away d₂)
              (Ideal.Quotient.mk I₂ (MvPolynomial.C c * b)) *
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l)) := by
                rw [sq, ← hb]
        _ = (algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (MvPolynomial.C c)) *
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ (gX l))) *
              algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ b) := by
                rw [map_mul, map_mul]; ring
        _ = 0 := by rw [hcg0, zero_mul]
    exact IsReduced.eq_zero _ ⟨2, hsq⟩
  let d_sm₁ : D₃ := Ideal.Quotient.mk I₃ (MvPolynomial.C Δ₁ * Δ_F * u_h)
  have hd_sm₁_sm : Algebra.Smooth A (Localization.Away d_sm₁) := by
    have hI₂₃ : I₂ ≤ I₃ := Ideal.span_mono Set.subset_union_left
    have hI₃_van : ∀ p ∈ I₃,
        algebraMap D₂ (Localization.Away d₂) (Ideal.Quotient.mk I₂ p) = 0 := by
      intro p hp
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
        (fun r z _ hz ↦ by rw [smul_eq_mul, map_mul, map_mul, hz, mul_zero]) hp
      rcases hz with ⟨j, rfl⟩ | ⟨l, rfl⟩
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)),
          map_zero]
      · exact hgX_vanish_d₂ l
    obtain ⟨eQuot⟩ := quotient_localizationAway_equiv_of_vanish (A := A) hI₂₃ d₂ hI₃_van
    have hfac : Ideal.Quotient.factor hI₂₃ d₂ = d_sm₁ := by
      have hd₂_eq : d₂ = Ideal.Quotient.mk I₂ (MvPolynomial.C Δ₁ * Δ_F * u_h) := by
        dsimp only [d₂, d₂₀]
        simp only [map_mul]
        rfl
      rw [hd₂_eq]
      rfl
    rw [← hfac]
    exact Algebra.Smooth.of_equiv eQuot.symm
  -- Step 5: Smoothness of `(D₃)_{d_sm₂}` where `d_sm₂ = C c * u_h = h(X_poly)`.
  let d_sm₂ : D₃ := Ideal.Quotient.mk I₃ (MvPolynomial.C c * u_h)
  have hd_sm₂_sm : Algebra.Smooth A (Localization.Away d_sm₂) := by
    let c₃ : D₃ := Ideal.Quotient.mk I₃ (MvPolynomial.C c)
    let L₁ := Localization.Away c
    let fL : Fin m → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun j ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (f j))
    let gL : Fin t → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun l ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (g l))
    let hL : MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) h)
    let IL : Ideal (MvPolynomial (Fin m ⊕ Fin n) L₁) :=
      Ideal.span (Set.range fL ∪ Set.range gL)
    let Target := MvPolynomial (Fin m ⊕ Fin n) L₁ ⧸ IL
    obtain ⟨eC, _, heC_X⟩ := elkik_D3_localizationAway_c_equiv c f g P HP F X_poly hX hF
    have hT_sm : Algebra.Smooth A (Localization.Away (Ideal.Quotient.mk IL hL)) :=
      smooth_localizationAway_target_of_smooth f g h hD₁_c hDh_sm
    have heC_h :
        eC (algebraMap D₃ (Localization.Away c₃) d_sm₂) = Ideal.Quotient.mk IL hL := by
      have hd_eq : d_sm₂ = Ideal.Quotient.mk I₃ (MvPolynomial.eval₂ ιP X_poly h) := by
        dsimp only [d_sm₂]; rw [hh_Xpoly]
      rw [hd_eq]
      have hcomp : ((eC.toAlgHom.comp (IsScalarTower.toAlgHom A D₃ (Localization.Away c₃))).comp
          ((Ideal.Quotient.mkₐ A I₃).comp evXAlg)) =
          (Ideal.Quotient.mkₐ A IL).comp
            { (MvPolynomial.rename Sum.inr).toRingHom.comp
                (MvPolynomial.map (algebraMap A L₁)) with
              commutes' := fun a ↦ by
                change MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁)
                  (MvPolynomial.C a)) = MvPolynomial.C (algebraMap A L₁ a)
                rw [MvPolynomial.map_C, MvPolynomial.rename_C] } := by
        ext k
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom',
          AlgEquiv.coe_toAlgHom]
        change eC (algebraMap D₃ (Localization.Away c₃)
          (Ideal.Quotient.mk I₃ (MvPolynomial.eval₂ ιP X_poly (X k)))) =
          Ideal.Quotient.mk IL (MvPolynomial.rename Sum.inr
            (MvPolynomial.map (algebraMap A L₁) (X k)))
        rw [MvPolynomial.eval₂_X, MvPolynomial.map_X, MvPolynomial.rename_X]
        exact heC_X k
      exact AlgHom.congr_fun hcomp h
    have hc₃_unit : IsUnit ((IsScalarTower.toAlgHom A D₃ (Localization.Away d_sm₂)) c₃) :=
      isUnit_of_dvd_unit
        (map_dvd (algebraMap D₃ (Localization.Away d_sm₂))
          ⟨Ideal.Quotient.mk I₃ u_h, by dsimp only [d_sm₂, c₃]; rw [map_mul]⟩)
        (IsLocalization.Away.algebraMap_isUnit d_sm₂)
    let fromLc : Localization.Away c₃ →ₐ[A] Localization.Away d_sm₂ :=
      IsLocalization.Away.liftAlgHom c₃ hc₃_unit
    have hhL_unit : IsUnit ((fromLc.comp eC.symm.toAlgHom) (Ideal.Quotient.mk IL hL)) := by
      have : eC.symm (Ideal.Quotient.mk IL hL) = algebraMap D₃ (Localization.Away c₃) d_sm₂ :=
        eC.symm_apply_eq.mpr heC_h.symm
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this]
      have hl : fromLc (algebraMap D₃ (Localization.Away c₃) d_sm₂) =
          algebraMap D₃ (Localization.Away d_sm₂) d_sm₂ := IsLocalization.lift_eq _ _
      rw [hl]
      exact IsLocalization.Away.algebraMap_isUnit d_sm₂
    let fwd : Localization.Away (Ideal.Quotient.mk IL hL) →ₐ[A] Localization.Away d_sm₂ :=
      IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk IL hL) hhL_unit
    let toLh : D₃ →ₐ[A] Localization.Away (Ideal.Quotient.mk IL hL) :=
      (IsScalarTower.toAlgHom A Target (Localization.Away (Ideal.Quotient.mk IL hL))).comp
        (eC.toAlgHom.comp (IsScalarTower.toAlgHom A D₃ (Localization.Away c₃)))
    have hd_sm₂_u : IsUnit (toLh d_sm₂) := by
      simp only [toLh, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, heC_h]
      exact IsLocalization.Away.algebraMap_isUnit _
    let bwd : Localization.Away d_sm₂ →ₐ[A] Localization.Away (Ideal.Quotient.mk IL hL) :=
      IsLocalization.Away.liftAlgHom d_sm₂ hd_sm₂_u
    have hfb : fwd.comp bwd = AlgHom.id A (Localization.Away d_sm₂) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers d_sm₂)
      apply RingHom.ext; intro y
      have h1 : bwd (algebraMap D₃ (Localization.Away d_sm₂) y) = toLh y :=
        IsLocalization.lift_eq _ _
      change fwd (bwd (algebraMap D₃ (Localization.Away d_sm₂) y)) = _
      rw [h1]
      have h2 : fwd (toLh y) = fromLc (eC.symm (eC (algebraMap D₃ (Localization.Away c₃) y))) :=
        IsLocalization.lift_eq _ _
      rw [h2, AlgEquiv.symm_apply_apply]
      exact IsLocalization.lift_eq _ _
    let Lh := Localization.Away (Ideal.Quotient.mk IL hL)
    have hbf : bwd.comp fwd = AlgHom.id A Lh := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk IL hL))
      apply RingHom.ext; intro y
      obtain ⟨z, rfl⟩ := eC.surjective y
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers c₃) z
      obtain ⟨k, hk⟩ := s.property
      have hk' : c₃ ^ k = s.val := hk
      have h1 : fwd (algebraMap Target Lh (eC z)) = fromLc z := by
        have hlift : fwd (algebraMap Target Lh (eC z)) = fromLc (eC.symm (eC z)) :=
          IsLocalization.lift_eq _ _
        rw [hlift, AlgEquiv.symm_apply_apply]
      change bwd (fwd (algebraMap Target Lh (eC z))) = algebraMap Target Lh (eC z)
      rw [h1]
      have hu_c : IsUnit ((algebraMap Target Lh
          (eC (algebraMap D₃ (Localization.Away c₃) c₃))) ^ k) := by
        have hc_u : IsUnit (eC (algebraMap D₃ (Localization.Away c₃) c₃)) :=
          (IsLocalization.Away.algebraMap_isUnit c₃).map eC.toRingHom
        exact (hc_u.map (algebraMap Target Lh)).pow k
      apply hu_c.mul_left_cancel
      have hleft_bwd (w : D₃) : bwd (fromLc (algebraMap D₃ (Localization.Away c₃) w)) =
          algebraMap Target Lh (eC (algebraMap D₃ (Localization.Away c₃) w)) := by
        have ha : fromLc (algebraMap D₃ (Localization.Away c₃) w) =
            algebraMap D₃ (Localization.Away d_sm₂) w := IsLocalization.lift_eq _ _
        rw [ha]
        exact IsLocalization.lift_eq _ _
      have hprod : algebraMap D₃ (Localization.Away c₃) c₃ ^ k * z =
          algebraMap D₃ (Localization.Away c₃) a := by
        rw [← map_pow, hk', mul_comm, hs]
      calc (algebraMap Target Lh (eC (algebraMap D₃ (Localization.Away c₃) c₃))) ^ k *
            bwd (fromLc z)
          = bwd (fromLc (algebraMap D₃ (Localization.Away c₃) c₃)) ^ k * bwd (fromLc z) := by
            rw [hleft_bwd c₃]
        _ = bwd (fromLc (algebraMap D₃ (Localization.Away c₃) c₃ ^ k * z)) := by
            rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
        _ = bwd (fromLc (algebraMap D₃ (Localization.Away c₃) a)) := by rw [hprod]
        _ = algebraMap Target Lh (eC (algebraMap D₃ (Localization.Away c₃) a)) := hleft_bwd a
        _ = algebraMap Target Lh (eC (algebraMap D₃ (Localization.Away c₃) c₃ ^ k * z)) := by
            rw [hprod]
        _ = (algebraMap Target Lh (eC (algebraMap D₃ (Localization.Away c₃) c₃))) ^ k *
            algebraMap Target Lh (eC z) := by
            rw [map_mul, map_pow, map_mul, map_pow]
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom fwd bwd hfb hbf)
  -- Step 6: `ψ₂ (u_h) = 1`, hence `ψ₃ d_sm₁` and `ψ₃ d_sm₂` generate `⊤` in `R`.
  have hspan_one : ∃ w₁ w₂ : R, w₁ * ψ₃ d_sm₁ + w₂ * ψ₃ d_sm₂ = 1 := by
    obtain ⟨u₀, v₀, huv₀⟩ := hΔ₁_unit
    obtain ⟨qF, hqF⟩ := Ideal.mem_span_singleton.mp hΔF_mod
    obtain ⟨qu, hqu⟩ := Ideal.mem_span_singleton.mp huh_mod
    have hψ_d₁ : ψ₃ d_sm₁ = ψ₁ Δ₁ * ψ₂ (Ideal.Quotient.mk I₂ Δ_F) *
        ψ₂ (Ideal.Quotient.mk I₂ u_h) := by
      change ψ₂ (Ideal.Quotient.mk I₂ (MvPolynomial.C Δ₁ * Δ_F * u_h)) = _
      rw [map_mul, map_mul, map_mul, map_mul, hψ₂_C Δ₁]
    have hψ_d₂_mul : ψ₃ d_sm₂ = ψ₁ c * ψ₂ (Ideal.Quotient.mk I₂ u_h) := by
      change ψ₂ (Ideal.Quotient.mk I₂ (MvPolynomial.C c * u_h)) = _
      rw [map_mul, map_mul, hψ₂_C c]
    have hψ_d₂_eq : ψ₃ d_sm₂ = ψ₁ c := by
      have hd_eq : d_sm₂ = ι₃ (Ideal.Quotient.mk _ h) := by
        dsimp only [d_sm₂]
        change Ideal.Quotient.mk I₃ (MvPolynomial.C c * u_h) =
          Ideal.Quotient.mk I₃ (MvPolynomial.eval₂ ιP X_poly h)
        rw [hh_Xpoly]
      rw [hd_eq, ← AlgHom.comp_apply, hψ₃_ι₃, hψ₁_c]
    have hF_val : ψ₂ (Ideal.Quotient.mk I₂ Δ_F) =
        1 + ψ₁ c * ψ₂ (Ideal.Quotient.mk I₂ qF) := by
      have h1 := congrArg (fun p ↦ ψ₂ (Ideal.Quotient.mk I₂ p)) hqF
      simp only [map_sub, map_one, map_mul] at h1
      rw [hψ₂_C c] at h1
      linear_combination h1
    have hu_val : ψ₂ (Ideal.Quotient.mk I₂ u_h) =
        1 + ψ₁ c * ψ₂ (Ideal.Quotient.mk I₂ qu) := by
      have h1 := congrArg (fun p ↦ ψ₂ (Ideal.Quotient.mk I₂ p)) hqu
      simp only [map_sub, map_one, map_mul] at h1
      rw [hψ₂_C c] at h1
      linear_combination h1
    have hu_one : ψ₂ (Ideal.Quotient.mk I₂ u_h) = 1 := by
      have hsq : (ψ₁ c) ^ 2 * ψ₂ (Ideal.Quotient.mk I₂ qu) = 0 := by
        have h1 : ψ₁ c * (1 + ψ₁ c * ψ₂ (Ideal.Quotient.mk I₂ qu)) = ψ₁ c := by
          rw [← hu_val, ← hψ_d₂_mul, hψ_d₂_eq]
        linear_combination h1
      have hlin : ψ₁ c * ψ₂ (Ideal.Quotient.mk I₂ qu) = 0 := hann _ hsq
      rw [hu_val, hlin, add_zero]
    let q₁ := ψ₂ (Ideal.Quotient.mk I₂ qF)
    refine ⟨u₀, v₀ - q₁ + v₀ * q₁ * ψ₁ c, ?_⟩
    rw [hψ_d₁, hu_one, mul_one, hF_val, hψ_d₂_eq]
    linear_combination (1 + ψ₁ c * q₁) * huv₀
  obtain ⟨w₁, w₂, hw⟩ := hspan_one
  let b : Fin 2 → D₃ := ![d_sm₁, d_sm₂]
  let wt : Fin 2 → R := ![w₁, w₂]
  have hsum1 : ∑ i : Fin 2, wt i * ψ₃ (b i) = 1 := by
    rw [Fin.sum_univ_two]
    exact hw
  have hsm_b (i : Fin 2) : Algebra.Smooth A (Localization.Away (b i)) := by
    fin_cases i
    · exact hd_sm₁_sm
    · exact hd_sm₂_sm
  obtain ⟨C, _, _, g₃, ψC, hC_sm, hψC_comp⟩ :=
    exists_smooth_factorization_of_smooth_span ψ₃ b wt hsum1 hsm_b
  refine ⟨C, inferInstance, inferInstance, g₃.comp ι₃, ψC, hC_sm, ?_⟩
  rw [← AlgHom.comp_assoc, hψC_comp, hψ₃_ι₃]

end ReducedElkikAssembly

end Algebra
