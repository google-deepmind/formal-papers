/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronBaseElkik
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronSquareZero

/-!
# Outer Noetherian Reduction to the Field Case for Néron–Popescu Desingularization

Reduces smooth factorization (`Algebra.HasSmoothFactorization A R`) for a regular homomorphism of
Noetherian rings `A → R` (with optional fiber-dimension bound) to the case where the base ring `A`
is a field, via stability under quotients and localizations, spreading from the fraction field,
and Noetherian induction.

## Main declarations

* `Algebra.FiberDimLE`, `Algebra.fiberDimLE_def`, `Algebra.fiberDimLE_none`,
  `Algebra.fiberDimLE_some_iff`: optional uniform upper bound on fiber Krull dimensions and its
  basic API.
* `Algebra.fiberDimLE_field_self`, `Algebra.not_fiberDimLE_field_polynomial_zero`: positive and
  negative nontrivial witnesses for `Algebra.FiberDimLE`.
* `Algebra.regularAlgebraMap_quotient`, `Algebra.fiberDimLE_quotient`: stability of regularity
  and fiber-dimension bounds under base quotients.
* `Algebra.regularAlgebraMap_localization_target`, `Algebra.regularAlgebraMap_localization_base`,
  `Algebra.fiberDimLE_localization_base`: stability under target and base localizations.
* `Algebra.exists_away_factorization_of_fractionRing`: spreading of smooth factorizations from
  `FractionRing A → R_K` to `A → R_b` (`b ≠ 0`).
* `Algebra.hasSmoothFactorization_of_field_case`: outer Noetherian induction reducing any regular
  Noetherian map `A → R` with fiber-dimension bound to the field case.
-/

public section

universe u

open MvPolynomial TensorProduct

namespace Algebra

/-! ### 1. Fiber Dimension Bound and Stability under Base Quotient and Localization -/

section FiberDimStability

/-- Optional upper bound on the Krull dimensions of all fibers `κ(p) ⊗[A] R` of `A → R`.
`bound = none` imposes no bound; `bound = some d` requires every fiber to have Krull dimension
at most `d`. -/
@[expose]
def FiberDimLE (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (bound : Option ℕ) : Prop :=
  match bound with
  | none => True
  | some d => ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (p.Fiber R) ≤ (d : WithBot ℕ∞)

/-- Definitional unfolding of `Algebra.FiberDimLE`. -/
theorem fiberDimLE_def (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (bound : Option ℕ) :
    FiberDimLE A R bound =
      match bound with
      | none => True
      | some d => ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (p.Fiber R) ≤ (d : WithBot ℕ∞) :=
  rfl

/-- An unbounded fiber dimension condition `FiberDimLE A R none` holds unconditionally. -/
@[simp]
theorem fiberDimLE_none (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    FiberDimLE A R none :=
  trivial

/-- Characterization of `FiberDimLE A R (some d)` as a uniform upper bound on fiber Krull
dimensions. -/
theorem fiberDimLE_some_iff (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] (d : ℕ) :
    FiberDimLE A R (some d) ↔
      ∀ (p : Ideal A) [p.IsPrime], ringKrullDim (p.Fiber R) ≤ (d : WithBot ℕ∞) :=
  Iff.rfl

/-- Positive witness: every fiber of the identity algebra `k → k` over a field `k` has Krull
dimension `0`. -/
theorem fiberDimLE_field_self (k : Type u) [Field k] : FiberDimLE k k (some 0) := by
  intro p _
  let e : p.Fiber k ≃+* k :=
    ((Algebra.TensorProduct.congr p.algEquivResidueFieldOfField.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k k)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  rfl

/-- Negative witness: the polynomial ring `k[X]` over a field `k` has a `1`-dimensional fiber at
`⊥`, so it does not satisfy `FiberDimLE k (Polynomial k) (some 0)`. -/
theorem not_fiberDimLE_field_polynomial_zero (k : Type u) [Field k] :
    ¬ FiberDimLE k (Polynomial k) (some 0) := by
  intro h
  have h0 := (fiberDimLE_some_iff k (Polynomial k) 0).mp h (⊥ : Ideal k)
  let e : (⊥ : Ideal k).Fiber (Polynomial k) ≃+* Polynomial k :=
    ((Algebra.TensorProduct.congr (⊥ : Ideal k).algEquivResidueFieldOfField.symm
      AlgEquiv.refl).trans (Algebra.TensorProduct.lid k (Polynomial k))).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e] at h0
  have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (Polynomial k) := by
    have hsucc := ringKrullDim_succ_le_ringKrullDim_polynomial (R := k)
    rwa [ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add] at hsucc
  have hcontra : (1 : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := h1.trans (by simpa using h0)
  exact not_lt_of_ge hcontra (by norm_cast : (0 : WithBot ℕ∞) < 1)

/-- Regularity of `A → R` passes to base quotients `A ⧸ I → R ⧸ I R`. -/
theorem regularAlgebraMap_quotient {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [TauCeti.Excellence.RegularAlgebraMap A R] (I : Ideal A) :
    TauCeti.Excellence.RegularAlgebraMap (A ⧸ I) (R ⧸ I.map (algebraMap A R)) where
  flat := by
    have : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] R) := inferInstance
    exact Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).toLinearEquiv
  geometricallyRegular_fiber p' _ := by
    let p : Ideal A := p'.comap (Ideal.Quotient.mk I)
    let : Algebra p.ResidueField p'.ResidueField :=
      (Ideal.ResidueField.map p p' (Ideal.Quotient.mk I) rfl).toAlgebra
    have : IsScalarTower A p.ResidueField p'.ResidueField := .of_algebraMap_eq fun r ↦
      (IsScalarTower.algebraMap_apply A (A ⧸ I) p'.ResidueField r).trans
        (Ideal.ResidueField.map_algebraMap p p' _ rfl r).symm
    have hκ : Function.Bijective (algebraMap p.ResidueField p'.ResidueField) :=
      (RingHom.surjectiveOnStalks_of_surjective
        Ideal.Quotient.mk_surjective).residueFieldMap_bijective p p' rfl
    have := (TauCeti.Excellence.geometricallyRegular_tensorProduct_iff_of_bijective hκ
      (p.Fiber R)).mpr inferInstance
    let e₁ : p'.ResidueField ⊗[p.ResidueField] p.Fiber R ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A] R :=
      Algebra.TensorProduct.cancelBaseChange A p.ResidueField p'.ResidueField p'.ResidueField R
    let e₂ : p'.ResidueField ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A] R :=
      Algebra.TensorProduct.cancelBaseChange A (A ⧸ I) p'.ResidueField p'.ResidueField R
    let e₃ : p'.ResidueField ⊗[A ⧸ I] (R ⧸ I.map (algebraMap A R)) ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) :=
      Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I)
    exact ((e₁.trans e₂.symm).trans e₃.symm).geometricallyRegular

/-- Fiber dimension bounds pass to base quotients `A ⧸ I → R ⧸ I R`. -/
theorem fiberDimLE_quotient {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {bound : Option ℕ} (hdim : FiberDimLE A R bound) (I : Ideal A) :
    FiberDimLE (A ⧸ I) (R ⧸ I.map (algebraMap A R)) bound := by
  cases bound with
  | none => trivial
  | some d =>
    intro p' _
    let p : Ideal A := p'.comap (Ideal.Quotient.mk I)
    let : Algebra p.ResidueField p'.ResidueField :=
      (Ideal.ResidueField.map p p' (Ideal.Quotient.mk I) rfl).toAlgebra
    have : IsScalarTower A p.ResidueField p'.ResidueField := .of_algebraMap_eq fun r ↦
      (IsScalarTower.algebraMap_apply A (A ⧸ I) p'.ResidueField r).trans
        (Ideal.ResidueField.map_algebraMap p p' _ rfl r).symm
    have hκ : Function.Bijective (algebraMap p.ResidueField p'.ResidueField) :=
      (RingHom.surjectiveOnStalks_of_surjective
        Ideal.Quotient.mk_surjective).residueFieldMap_bijective p p' rfl
    let eκ : p.ResidueField ≃ₐ[p.ResidueField] p'.ResidueField :=
      AlgEquiv.ofBijective (Algebra.ofId p.ResidueField p'.ResidueField) hκ
    let e₀ : p.Fiber R ≃ₐ[p.ResidueField] p'.ResidueField ⊗[p.ResidueField] p.Fiber R :=
      (Algebra.TensorProduct.lid p.ResidueField (p.Fiber R)).symm.trans
        (Algebra.TensorProduct.congr eκ AlgEquiv.refl)
    let e₁ : p'.ResidueField ⊗[p.ResidueField] p.Fiber R ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A] R :=
      Algebra.TensorProduct.cancelBaseChange A p.ResidueField p'.ResidueField p'.ResidueField R
    let e₂ : p'.ResidueField ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A] R :=
      Algebra.TensorProduct.cancelBaseChange A (A ⧸ I) p'.ResidueField p'.ResidueField R
    let e₃ : p'.ResidueField ⊗[A ⧸ I] (R ⧸ I.map (algebraMap A R)) ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A ⧸ I] ((A ⧸ I) ⊗[A] R) :=
      Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I)
    let eTot : p'.Fiber (R ⧸ I.map (algebraMap A R)) ≃+* p.Fiber R :=
      ((e₃.toRingEquiv.trans e₂.toRingEquiv).trans e₁.symm.toRingEquiv).trans e₀.symm.toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv eTot]
    exact hdim p

/-- Localizing a regular `A`-algebra `R` at any submonoid `S : Submonoid R` preserves
`RegularAlgebraMap A R'`. -/
theorem regularAlgebraMap_localization_target {A R R' : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [TauCeti.Excellence.RegularAlgebraMap A R] (S : Submonoid R)
    [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] [IsLocalization S R'] :
    TauCeti.Excellence.RegularAlgebraMap A R' where
  flat := by
    have : Module.Flat R R' := IsLocalization.flat R' S
    exact Module.Flat.trans A R R'
  geometricallyRegular_fiber p _ := by
    let : Algebra (p.Fiber R) (p.Fiber R') :=
      (Algebra.TensorProduct.map (AlgHom.id A p.ResidueField)
        (IsScalarTower.toAlgHom A R R')).toAlgebra
    have : IsScalarTower p.ResidueField (p.Fiber R) (p.Fiber R') :=
      .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
    have hfib_loc : IsLocalization (S.map (Algebra.TensorProduct.includeRight (R := A)
        (A := p.ResidueField) (B := R))) (p.Fiber R') :=
      IsLocalization.tensorProduct_tensorProduct_right A p.ResidueField S R'
        (by ext r; simp [RingHom.algebraMap_toAlgebra])
    have hNoeth : IsNoetherianRing (p.Fiber R') := by
      have : IsNoetherianRing (p.Fiber R) :=
        (TauCeti.Excellence.RegularAlgebraMap.geometricallyRegular_fiber (R := A) (B := R)
          p).isNoetherianRing
      exact IsLocalization.isNoetherianRing
        (S.map (Algebra.TensorProduct.includeRight (R := A) (A := p.ResidueField) (B := R)))
        (p.Fiber R') inferInstance
    refine ⟨hNoeth, fun L _ _ _ _ ↦ ?_⟩
    let M₁ : Submonoid (p.Fiber R) :=
      S.map (Algebra.TensorProduct.includeRight (R := A) (A := p.ResidueField) (B := R))
    let : Algebra (L ⊗[p.ResidueField] p.Fiber R) (L ⊗[p.ResidueField] p.Fiber R') :=
      (Algebra.TensorProduct.map (AlgHom.id p.ResidueField L)
        (IsScalarTower.toAlgHom p.ResidueField (p.Fiber R) (p.Fiber R'))).toAlgebra
    have : IsScalarTower L (L ⊗[p.ResidueField] p.Fiber R) (L ⊗[p.ResidueField] p.Fiber R') :=
      .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
    have hL_loc : IsLocalization
        (M₁.map (Algebra.TensorProduct.includeRight (R := p.ResidueField) (A := L)
          (B := p.Fiber R))) (L ⊗[p.ResidueField] p.Fiber R') :=
      IsLocalization.tensorProduct_tensorProduct_right p.ResidueField L M₁ (p.Fiber R')
        (by ext x <;> simp [RingHom.algebraMap_toAlgebra])
    exact TauCeti.IsRegularRing.of_isLocalization
      (M₁.map (Algebra.TensorProduct.includeRight (R := p.ResidueField) (A := L)
        (B := p.Fiber R))) _

/-- Krull dimension does not increase under localization. -/
private theorem ringKrullDim_le_of_isLocalization {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (M : Submonoid S) [IsLocalization M T] :
    ringKrullDim T ≤ ringKrullDim S := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S T)) ?_
  intro p q hpq
  refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun heq ↦ hpq.ne ?_
  apply PrimeSpectrum.ext
  have h1 : p.asIdeal.comap (algebraMap S T) = q.asIdeal.comap (algebraMap S T) :=
    congrArg PrimeSpectrum.asIdeal heq
  exact (IsLocalization.orderEmbedding M T).injective h1

/-- Stability of `RegularAlgebraMap` under simultaneous base localization `A_M → R_M`. -/
theorem regularAlgebraMap_localization_base {A R A' R' : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [TauCeti.Excellence.RegularAlgebraMap A R] (M : Submonoid A)
    [CommRing A'] [Algebra A A'] [IsLocalization M A']
    [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R']
    [IsLocalization (M.map (algebraMap A R)) R']
    [Algebra A' R'] [IsScalarTower A A' R'] :
    TauCeti.Excellence.RegularAlgebraMap A' R' := by
  have : TauCeti.Excellence.RegularAlgebraMap A R' :=
    regularAlgebraMap_localization_target (M.map (algebraMap A R))
  exact TauCeti.Excellence.RegularAlgebraMap.localization_base M

/-- Stability of `FiberDimLE` under simultaneous base localization `A_M → R_M`. -/
theorem fiberDimLE_localization_base {A R A' R' : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {bound : Option ℕ} (hdim : FiberDimLE A R bound) (M : Submonoid A)
    [CommRing A'] [Algebra A A'] [IsLocalization M A']
    [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R']
    [IsLocalization (M.map (algebraMap A R)) R']
    [Algebra A' R'] [IsScalarTower A A' R'] :
    FiberDimLE A' R' bound := by
  cases bound with
  | none => trivial
  | some d =>
    intro p' _
    let p : Ideal A := p'.comap (algebraMap A A')
    let : Algebra p.ResidueField p'.ResidueField :=
      (Ideal.ResidueField.map p p' (algebraMap A A') rfl).toAlgebra
    have : IsScalarTower A p.ResidueField p'.ResidueField := .of_algebraMap_eq fun r ↦
      (IsScalarTower.algebraMap_apply A A' p'.ResidueField r).trans
        (Ideal.ResidueField.map_algebraMap p p' _ rfl r).symm
    have hκ : Function.Bijective (algebraMap p.ResidueField p'.ResidueField) :=
      (RingHom.surjectiveOnStalks_of_isLocalization M A').residueFieldMap_bijective p p' rfl
    have : TensorProduct.CompatibleSMul A A' p'.ResidueField R' :=
      IsLocalization.tensorProduct_compatibleSMul M A' _ _
    let eκ : p.ResidueField ≃ₐ[p.ResidueField] p'.ResidueField :=
      AlgEquiv.ofBijective (Algebra.ofId p.ResidueField p'.ResidueField) hκ
    let e₀ : p.Fiber R' ≃ₐ[p.ResidueField] p'.ResidueField ⊗[p.ResidueField] p.Fiber R' :=
      (Algebra.TensorProduct.lid p.ResidueField (p.Fiber R')).symm.trans
        (Algebra.TensorProduct.congr eκ AlgEquiv.refl)
    let e₁ : p'.ResidueField ⊗[p.ResidueField] p.Fiber R' ≃ₐ[p'.ResidueField]
        p'.ResidueField ⊗[A] R' :=
      Algebra.TensorProduct.cancelBaseChange A p.ResidueField p'.ResidueField p'.ResidueField R'
    let e₂ : p'.ResidueField ⊗[A'] R' ≃ₐ[p'.ResidueField] p'.ResidueField ⊗[A] R' :=
      Algebra.TensorProduct.equivOfCompatibleSMul A A' p'.ResidueField p'.ResidueField R'
    let eTot : p'.Fiber R' ≃+* p.Fiber R' :=
      (e₂.toRingEquiv.trans e₁.symm.toRingEquiv).trans e₀.symm.toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv eTot]
    let : Algebra (p.Fiber R) (p.Fiber R') :=
      (Algebra.TensorProduct.map (AlgHom.id A p.ResidueField)
        (IsScalarTower.toAlgHom A R R')).toAlgebra
    have : IsScalarTower p.ResidueField (p.Fiber R) (p.Fiber R') :=
      .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
    have hloc : IsLocalization ((M.map (algebraMap A R)).map
        (Algebra.TensorProduct.includeRight (R := A) (A := p.ResidueField) (B := R)))
        (p.Fiber R') :=
      IsLocalization.tensorProduct_tensorProduct_right A p.ResidueField
        (M.map (algebraMap A R)) R' (by ext r; simp [RingHom.algebraMap_toAlgebra])
    exact (ringKrullDim_le_of_isLocalization ((M.map (algebraMap A R)).map
      (Algebra.TensorProduct.includeRight (R := A) (A := p.ResidueField) (B := R)))).trans
      (hdim p)

end FiberDimStability

/-! ### 2. Spreading from the Fraction Field of a Domain -/

section Spreading

/-- Over a commutative ring `A`, any finite set of elements in `Localization (nonZeroDivisors A)`
lifts to `Localization.Away s` for a single `s ∈ nonZeroDivisors A`. -/
private theorem exists_away_lift_finset {A : Type u} [CommRing A]
    (S : Finset (Localization (nonZeroDivisors A))) :
    ∃ (s : A) (hs : s ∈ nonZeroDivisors A),
      ∀ x ∈ S, ∃ y : Localization.Away s,
        IsLocalization.map (Localization (nonZeroDivisors A)) (RingHom.id A)
          (M := Submonoid.powers s) (T := nonZeroDivisors A)
          (fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.pow_mem _ hs k) y = x := by
  classical
  have hex (x : Localization (nonZeroDivisors A)) :
      ∃ p : A × nonZeroDivisors A,
        IsLocalization.mk' (Localization (nonZeroDivisors A)) p.1 p.2 = x :=
    IsLocalization.mk'_surjective (nonZeroDivisors A) x
  choose rep hrep using hex
  let s : A := ∏ x ∈ S, (rep x).2.val
  have hs : s ∈ nonZeroDivisors A := Submonoid.prod_mem _ fun x _ ↦ (rep x).2.property
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  let s' : A := ∏ y ∈ S.erase x, (rep y).2.val
  have hs_eq : (rep x).2.val * s' = s := Finset.mul_prod_erase S (fun y ↦ (rep y).2.val) hx
  refine ⟨IsLocalization.mk' (M := Submonoid.powers s) (Localization.Away s)
    ((rep x).1 * s') ⟨s, 1, pow_one s⟩, ?_⟩
  rw [IsLocalization.map_mk']
  conv_rhs => rw [← hrep x]
  simp only [RingHom.id_apply]
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1; dsimp only; rw [← hs_eq]; ring

/-- Over a commutative ring `A`, the canonical map `Localization.Away s → FractionRing` for
`s ∈ nonZeroDivisors A` is injective. -/
private theorem localizationAway_to_fractionRing_injective {A : Type u} [CommRing A]
    {s : A} (hs : s ∈ nonZeroDivisors A) :
    Function.Injective (IsLocalization.map (S := Localization.Away s)
      (Localization (nonZeroDivisors A)) (RingHom.id A)
      (M := Submonoid.powers s) (T := nonZeroDivisors A)
      (fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.pow_mem _ hs k)) := by
  intro x y hxy
  obtain ⟨⟨a₁, t₁⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  obtain ⟨⟨a₂, t₂⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
  rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq] at hxy
  simp only [RingHom.id_apply] at hxy
  have heq : t₂.val * a₁ = t₁.val * a₂ :=
    IsFractionRing.injective A (Localization (nonZeroDivisors A)) hxy
  exact (IsLocalization.mk'_eq_iff_eq).mpr (congrArg (algebraMap A (Localization.Away s)) heq)

/-- **Spreading from the Fraction Field**:
Let `A` be a domain, `K = Localization (nonZeroDivisors A)`, and `RK` the localization of `R` at
`(nonZeroDivisors A).map (algebraMap A R)`. If `K → RK` has smooth factorization, then every
finitely presented `A`-algebra map `φ : B →ₐ[A] R` factors over
`Localization.Away (algebraMap A R b)` through a smooth `A`-algebra for some `b ≠ 0`. -/
theorem exists_away_factorization_of_fractionRing {A R : Type u} [CommRing A] [IsDomain A]
    [CommRing R] [Algebra A R]
    [Algebra (Localization (nonZeroDivisors A))
      (Localization ((nonZeroDivisors A).map (algebraMap A R)))]
    [IsScalarTower A (Localization (nonZeroDivisors A))
      (Localization ((nonZeroDivisors A).map (algebraMap A R)))]
    (hK : HasSmoothFactorization (Localization (nonZeroDivisors A))
      (Localization ((nonZeroDivisors A).map (algebraMap A R))))
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B] (φ : B →ₐ[A] R) :
    ∃ (b : A), b ≠ 0 ∧
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
        (g : B →ₐ[A] C) (ψ : C →ₐ[A] Localization.Away (algebraMap A R b)),
        Algebra.Smooth A C ∧
        ψ.comp g = (IsScalarTower.toAlgHom A R (Localization.Away (algebraMap A R b))).comp φ := by
  classical
  let M := nonZeroDivisors A
  let K := Localization M
  let RK := Localization (M.map (algebraMap A R))
  -- Step 1: Present `B ≃ₐ[A] A[X] ⧸ (rB)` and factor `K ⊗[A] B → RK` through standard smooth `C_K`.
  obtain ⟨nB, mB, rB, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  let BK := K ⊗[A] B
  let φK : BK →ₐ[K] RK :=
    Algebra.TensorProduct.lift (Algebra.ofId K RK)
      ((IsScalarTower.toAlgHom A R RK).comp φ) (fun _ _ ↦ mul_comm _ _)
  obtain ⟨C₀, _, _, g₀, ψ₀, hC₀_sm, hψ₀_comp⟩ := hK BK φK
  obtain ⟨CK, _, _, g₁, ψK, hCK_std, hψK_comp⟩ := exists_isStandardSmooth_factorization ψ₀
  obtain ⟨n₁, m₁, q, col, u_q, hcol, hu_q, ⟨eCK⟩⟩ :=
    exists_standardSmooth_presentation (A := K) (C := CK)
  let Cpres := MvPolynomial (Fin n₁) K ⧸ Ideal.span (Set.range q)
  let gBC : B →ₐ[A] Cpres :=
    ((eCK.symm.toAlgHom.comp (g₁.comp g₀)).restrictScalars A).comp
      Algebra.TensorProduct.includeRight
  let ψCR : Cpres →ₐ[K] RK := ψK.comp eCK.toAlgHom
  have hBC_comm : (ψCR.restrictScalars A).comp gBC =
      (IsScalarTower.toAlgHom A R RK).comp φ := by
    ext b
    change ψK (eCK (eCK.symm (g₁ (g₀ (1 ⊗ₜ[A] b))))) = algebraMap R RK (φ b)
    rw [AlgEquiv.apply_symm_apply, ← AlgHom.comp_apply, hψK_comp, ← AlgHom.comp_apply, hψ₀_comp]
    change (Algebra.ofId K RK) 1 * algebraMap R RK (φ b) = algebraMap R RK (φ b)
    rw [map_one, one_mul]
  -- Step 2: Unpack finite witnesses over `K` (`c_q`, `P_K`, `d_K`, `y_K`).
  let Δ_q : MvPolynomial (Fin n₁) K :=
    Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i))
  have hcq_ex : ∃ c_q : Fin m₁ → MvPolynomial (Fin n₁) K,
      u_q * Δ_q - 1 = ∑ β : Fin m₁, c_q β * q β := by
    rw [Ideal.mem_span_range_iff_exists_fun] at hu_q
    obtain ⟨c_q, hc_q⟩ := hu_q
    exact ⟨c_q, by simpa only [smul_eq_mul] using hc_q.symm⟩
  obtain ⟨c_q, hcq⟩ := hcq_ex
  have hPK_ex (k : Fin nB) : ∃ p : MvPolynomial (Fin n₁) K,
      Ideal.Quotient.mk (Ideal.span (Set.range q)) p =
        gBC (eB (Ideal.Quotient.mk _ (X k))) := Ideal.Quotient.mk_surjective _
  choose P_K hPK using hPK_ex
  have hgBC_eval (p : MvPolynomial (Fin nB) A) :
      Ideal.Quotient.mk (Ideal.span (Set.range q))
          (MvPolynomial.eval₂ (algebraMap A (MvPolynomial (Fin n₁) K)) P_K p) =
        gBC (eB (Ideal.Quotient.mk _ p)) := by
    let evA : MvPolynomial (Fin nB) A →ₐ[A] MvPolynomial (Fin n₁) K :=
      MvPolynomial.aeval P_K
    have h1 : ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range q))).restrictScalars A).comp evA =
        (gBC.comp eB.toAlgHom).comp (Ideal.Quotient.mkₐ A _) := by
      ext k
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Ideal.Quotient.mkₐ_eq_mk,
        AlgEquiv.coe_toAlgHom, evA, MvPolynomial.aeval_X]
      exact hPK k
    exact AlgHom.congr_fun h1 p
  have hdK_ex (j : Fin mB) : ∃ d : Fin m₁ → MvPolynomial (Fin n₁) K,
      MvPolynomial.aeval P_K (rB j) = ∑ β : Fin m₁, d β * q β := by
    have hmem : MvPolynomial.aeval P_K (rB j) ∈ Ideal.span (Set.range q) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk (Ideal.span (Set.range q))
          (MvPolynomial.eval₂ (algebraMap A (MvPolynomial (Fin n₁) K)) P_K (rB j)) = 0
      rw [hgBC_eval (rB j), Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self j)), map_zero, map_zero]
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨d, hd⟩ := hmem
    exact ⟨d, by simpa only [smul_eq_mul] using hd.symm⟩
  choose d_K hdK using hdK_ex
  let y_K : Fin n₁ → RK := fun α ↦ ψCR (Ideal.Quotient.mk _ (X α))
  have hψCR_eval (p : MvPolynomial (Fin n₁) K) :
      MvPolynomial.aeval y_K p = ψCR (Ideal.Quotient.mk _ p) := by
    have h1 : MvPolynomial.aeval (R := K) y_K = ψCR.comp (Ideal.Quotient.mkₐ K _) := by
      apply MvPolynomial.algHom_ext
      intro α
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    exact AlgHom.congr_fun h1 p
  -- Step 3: Collect all finitely many coefficients in `K` and denominators of `y_K` in `RK`.
  let coeffSet (p : MvPolynomial (Fin n₁) K) : Finset K := p.support.image p.coeff
  let allK : Finset K :=
    coeffSet u_q ∪
    (Finset.univ.biUnion fun β ↦ coeffSet (q β)) ∪
    (Finset.univ.biUnion fun β ↦ coeffSet (c_q β)) ∪
    (Finset.univ.biUnion fun k ↦ coeffSet (P_K k)) ∪
    (Finset.univ.biUnion fun j ↦ Finset.univ.biUnion fun β ↦ coeffSet (d_K j β))
  obtain ⟨s₁, hs₁, hs₁_lift⟩ := exists_away_lift_finset allK
  have hy_rep (α : Fin n₁) : ∃ (rα : R) (tα : A) (htα : tα ∈ M),
      IsLocalization.mk' (M := M.map (algebraMap A R)) RK rα
        ⟨algebraMap A R tα, ⟨tα, htα, rfl⟩⟩ = y_K α := by
    obtain ⟨⟨rα, ⟨_, tα, htα, rfl⟩⟩, heq⟩ :=
      IsLocalization.mk'_surjective (M.map (algebraMap A R)) (y_K α)
    exact ⟨rα, tα, htα, heq⟩
  choose r_y t_y ht_y hy_eq using hy_rep
  let s₂ : A := s₁ * ∏ α : Fin n₁, t_y α
  have hs₂ : s₂ ∈ M := Submonoid.mul_mem _ hs₁ (Submonoid.prod_mem _ fun α _ ↦ ht_y α)
  -- Helper: lift any polynomial `p ∈ K[U]` whose coefficients lie in `allK` to `A_{s₂}[U]`.
  let As₂ := Localization.Away s₂
  let Rs₂ := Localization.Away (algebraMap A R s₂)
  let : Algebra As₂ Rs₂ := (IsLocalization.map Rs₂ (algebraMap A R)
    (M := Submonoid.powers s₂) (T := Submonoid.powers (algebraMap A R s₂))
    (fun _ ⟨k, hk⟩ ↦ ⟨k, by dsimp only at hk ⊢; rw [← map_pow, hk]⟩)).toAlgebra
  have : IsScalarTower A As₂ Rs₂ := .of_algebraMap_eq fun a ↦ by
    change algebraMap R Rs₂ (algebraMap A R a) =
      IsLocalization.map Rs₂ (algebraMap A R) (M := Submonoid.powers s₂)
        (T := Submonoid.powers (algebraMap A R s₂)) _ (algebraMap A As₂ a)
    rw [IsLocalization.map_eq]
  let ιK : As₂ →+* K := IsLocalization.map K (RingHom.id A)
    (M := Submonoid.powers s₂) (T := M) (fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.pow_mem _ hs₂ k)
  have hιK_inj : Function.Injective ιK := localizationAway_to_fractionRing_injective hs₂
  let ιRK : Rs₂ →+* RK := IsLocalization.map RK (RingHom.id R)
    (M := Submonoid.powers (algebraMap A R s₂)) (T := M.map (algebraMap A R))
    (fun _ ⟨k, hk⟩ ↦ ⟨s₂ ^ k, Submonoid.pow_mem _ hs₂ k, by
      dsimp only at hk ⊢; rw [map_pow, hk]; rfl⟩)
  have hι_comm : ιRK.comp (algebraMap As₂ Rs₂) = (algebraMap K RK).comp ιK := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₂)
    ext a
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A As₂ Rs₂]
    have h1 : ιRK (algebraMap R Rs₂ (algebraMap A R a)) = algebraMap R RK (algebraMap A R a) :=
      IsLocalization.map_eq _ _
    have h2 : ιK (algebraMap A As₂ a) = algebraMap A K a := IsLocalization.map_eq _ _
    rw [IsScalarTower.algebraMap_apply A R Rs₂, h1, h2,
      ← IsScalarTower.algebraMap_apply A K RK, IsScalarTower.algebraMap_apply A R RK]
  have hlift_coeff (x : K) (hx : x ∈ allK) : ∃ y : As₂, ιK y = x := by
    obtain ⟨y1, hy1⟩ := hs₁_lift x hx
    have hs₁_u : IsUnit (algebraMap A As₂ s₁) := by
      have hu : IsUnit (algebraMap A As₂ s₂) := IsLocalization.Away.algebraMap_isUnit s₂
      change IsUnit (algebraMap A As₂ (s₁ * ∏ α : Fin n₁, t_y α)) at hu
      rw [map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    let toAs₂ : Localization.Away s₁ →+* As₂ := IsLocalization.Away.lift s₁ hs₁_u
    refine ⟨toAs₂ y1, ?_⟩
    have hcomp : ιK.comp toAs₂ = IsLocalization.map K (RingHom.id A)
        (M := Submonoid.powers s₁) (T := M) (fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.pow_mem _ hs₁ k) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s₁)
      ext a
      simp only [RingHom.comp_apply, toAs₂, IsLocalization.Away.lift_eq, ιK,
        IsLocalization.map_eq, RingHom.id_apply]
    exact (RingHom.congr_fun hcomp y1).trans hy1
  have hlift_poly (p : MvPolynomial (Fin n₁) K) (hp : coeffSet p ⊆ allK) :
      ∃ p' : MvPolynomial (Fin n₁) As₂, MvPolynomial.map ιK p' = p := by
    have hcoeff (d : Fin n₁ →₀ ℕ) : ∃ c : As₂, ιK c = p.coeff d := by
      by_cases hd : d ∈ p.support
      · exact hlift_coeff (p.coeff d) (hp (Finset.mem_image_of_mem _ hd))
      · rw [MvPolynomial.notMem_support_iff.mp hd]; exact ⟨0, map_zero _⟩
    choose f_c hf_c using hcoeff
    refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d (f_c d), ?_⟩
    rw [map_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.map_monomial, hf_c d]
  have hsub_u : coeffSet u_q ⊆ allK := fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hx)))
  have hsub_q (β : Fin m₁) : coeffSet (q β) ⊆ allK := fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, hx⟩))))
  have hsub_cq (β : Fin m₁) : coeffSet (c_q β) ⊆ allK := fun _ hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, hx⟩)))
  have hsub_P (k : Fin nB) : coeffSet (P_K k) ⊆ allK := fun _ hx ↦
    Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩))
  have hsub_d (j : Fin mB) (β : Fin m₁) : coeffSet (d_K j β) ⊆ allK := fun _ hx ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _, hx⟩⟩)
  obtain ⟨u_s, hu_s⟩ := hlift_poly u_q hsub_u
  choose q_s hq_s using fun β ↦ hlift_poly (q β) (hsub_q β)
  choose cq_s hcq_s using fun β ↦ hlift_poly (c_q β) (hsub_cq β)
  choose P_s hP_s using fun k ↦ hlift_poly (P_K k) (hsub_P k)
  choose d_s hd_s using fun j β ↦ hlift_poly (d_K j β) (hsub_d j β)
  -- Polynomial identities descend to `As₂[U]` by injectivity of `MvPolynomial.map ιK`.
  let Δ_s : MvPolynomial (Fin n₁) As₂ :=
    Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q_s i))
  have hmap_Δ : MvPolynomial.map ιK Δ_s = Δ_q := by
    rw [RingHom.map_det]
    congr 1; apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← MvPolynomial.pderiv_map, hq_s]
  have hu_s_eq : u_s * Δ_s - 1 = ∑ β : Fin m₁, cq_s β * q_s β := by
    apply MvPolynomial.map_injective ιK hιK_inj
    rw [map_sub, map_mul, map_one, map_sum, hu_s, hmap_Δ]
    simp_rw [map_mul, hcq_s, hq_s]
    exact hcq
  have hd_s_eq (j : Fin mB) : MvPolynomial.aeval P_s (rB j) = ∑ β : Fin m₁, d_s j β * q_s β := by
    apply MvPolynomial.map_injective ιK hιK_inj
    rw [map_sum]
    simp_rw [map_mul, hd_s, hq_s]
    rw [← hdK j]
    let ιK_alg : As₂ →ₐ[A] K :=
      { toRingHom := ιK
        commutes' := fun a ↦ IsLocalization.map_eq _ a }
    have hcomp : (MvPolynomial.mapAlgHom ιK_alg).comp (MvPolynomial.aeval P_s) =
        MvPolynomial.aeval P_K := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.mapAlgHom_apply, ιK_alg]
      exact hP_s k
    exact AlgHom.congr_fun hcomp (rB j)
  -- Lift `y_K α ∈ RK` to `y_s α ∈ Rs₂`.
  have hys_ex (α : Fin n₁) : ∃ y : Rs₂, ιRK y = y_K α := by
    let rest : A := s₁ * ∏ γ ∈ Finset.univ.erase α, t_y γ
    have hmul : t_y α * rest = s₂ := by
      dsimp only [rest, s₂]
      rw [mul_left_comm, Finset.mul_prod_erase Finset.univ t_y (Finset.mem_univ α)]
    refine ⟨IsLocalization.mk' (M := Submonoid.powers (algebraMap A R s₂)) Rs₂
      (r_y α * algebraMap A R rest) ⟨algebraMap A R s₂, 1, pow_one _⟩, ?_⟩
    rw [IsLocalization.map_mk', ← hy_eq α]
    simp only [RingHom.id_apply]
    rw [IsLocalization.mk'_eq_iff_eq]
    congr 1; dsimp only
    rw [mul_left_comm, ← map_mul, hmul, mul_comm]
  choose y_s hy_s using hys_ex
  have hιRK_eval (p : MvPolynomial (Fin n₁) As₂) :
      ιRK (MvPolynomial.aeval y_s p) = MvPolynomial.aeval y_K (MvPolynomial.map ιK p) := by
    have h1 : ιRK.comp (MvPolynomial.aeval y_s).toRingHom =
        (MvPolynomial.aeval y_K).toRingHom.comp (MvPolynomial.map ιK) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, MvPolynomial.map_C]
        exact RingHom.congr_fun hι_comm a
      · intro α
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.map_X, hy_s]
    exact RingHom.congr_fun h1 p
  -- Step 4: Kill the `m₁ + nB` discrepancies in `Rs₂` by multiplying `s₂` by elements of `M`.
  have hkill_q (β : Fin m₁) : ∃ t : A, t ∈ M ∧
      algebraMap A Rs₂ t * MvPolynomial.aeval y_s (q_s β) = 0 := by
    have h0 : ιRK (MvPolynomial.aeval y_s (q_s β)) = 0 := by
      rw [hιRK_eval, hq_s β, hψCR_eval, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self β)), map_zero]
    obtain ⟨⟨r0, ⟨_, k, hk⟩⟩, hr0⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A R s₂))
        (MvPolynomial.aeval y_s (q_s β))
    dsimp only at hk hr0
    have hspec : algebraMap R Rs₂ (algebraMap A R s₂ ^ k) * MvPolynomial.aeval y_s (q_s β) =
        algebraMap R Rs₂ r0 := by
      rw [← hr0, hk]
      exact IsLocalization.mk'_spec' (M := Submonoid.powers (algebraMap A R s₂)) Rs₂ r0 ⟨_, k, hk⟩
    have hr0_zero : ιRK (algebraMap R Rs₂ r0) = 0 := by
      rw [← hspec, map_mul, h0, mul_zero]
    have hR0 : algebraMap R RK r0 = 0 := by
      simpa only [ιRK, IsLocalization.map_eq, RingHom.id_apply] using hr0_zero
    obtain ⟨⟨_, t, ht, rfl⟩, ht0⟩ := (IsLocalization.map_eq_zero_iff (M.map (algebraMap A R))
      RK r0).mp hR0
    refine ⟨t, ht, ?_⟩
    have hu : IsUnit (algebraMap R Rs₂ (algebraMap A R s₂ ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (algebraMap A R s₂)).pow k
    apply hu.mul_left_cancel
    rw [mul_zero, mul_left_comm, hspec,
      IsScalarTower.algebraMap_apply A R Rs₂, ← map_mul, ht0, map_zero]
  choose tq htq hkill_q_eq using hkill_q
  have hkill_P (k : Fin nB) : ∃ t : A, t ∈ M ∧
      algebraMap A Rs₂ t * (MvPolynomial.aeval y_s (P_s k) -
        algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k))))) = 0 := by
    have h0 : ιRK (MvPolynomial.aeval y_s (P_s k) -
        algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k))))) = 0 := by
      rw [map_sub, hιRK_eval, hP_s k, hψCR_eval, hPK k]
      have h1 : ιRK (algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k))))) =
          algebraMap R RK (φ (eB (Ideal.Quotient.mk _ (X k)))) := IsLocalization.map_eq _ _
      rw [h1]
      change (ψCR.restrictScalars A) (gBC (eB (Ideal.Quotient.mk _ (X k)))) -
        algebraMap R RK (φ (eB (Ideal.Quotient.mk _ (X k)))) = 0
      rw [← AlgHom.comp_apply, hBC_comm]
      simp [sub_self]
    obtain ⟨⟨r0, ⟨_, l, hl⟩⟩, hr0⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A R s₂))
        (MvPolynomial.aeval y_s (P_s k) -
          algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k)))))
    dsimp only at hl hr0
    have hspec : algebraMap R Rs₂ (algebraMap A R s₂ ^ l) * (MvPolynomial.aeval y_s (P_s k) -
        algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k))))) = algebraMap R Rs₂ r0 := by
      rw [← hr0, hl]
      exact IsLocalization.mk'_spec' (M := Submonoid.powers (algebraMap A R s₂)) Rs₂ r0 ⟨_, l, hl⟩
    have hr0_zero : ιRK (algebraMap R Rs₂ r0) = 0 := by
      rw [← hspec, map_mul, h0, mul_zero]
    have hR0 : algebraMap R RK r0 = 0 := by
      simpa only [ιRK, IsLocalization.map_eq, RingHom.id_apply] using hr0_zero
    obtain ⟨⟨_, t, ht, rfl⟩, ht0⟩ := (IsLocalization.map_eq_zero_iff (M.map (algebraMap A R))
      RK r0).mp hR0
    refine ⟨t, ht, ?_⟩
    have hu : IsUnit (algebraMap R Rs₂ (algebraMap A R s₂ ^ l)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (algebraMap A R s₂)).pow l
    apply hu.mul_left_cancel
    rw [mul_zero, mul_left_comm, hspec,
      IsScalarTower.algebraMap_apply A R Rs₂, ← map_mul, ht0, map_zero]
  choose tP htP hkill_P_eq using hkill_P
  -- Step 5: Assemble `b ≠ 0`, `Cb = Ab[U] ⧸ (q_b)`, and factor `B → Cb → Rb`.
  let b : A := s₂ * (∏ β : Fin m₁, tq β) * (∏ k : Fin nB, tP k)
  have hbM : b ∈ M :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hs₂ (Submonoid.prod_mem _ fun β _ ↦ htq β))
      (Submonoid.prod_mem _ fun k _ ↦ htP k)
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hbM
  let Ab := Localization.Away b
  let Rb := Localization.Away (algebraMap A R b)
  let : Algebra Ab Rb := (IsLocalization.map Rb (algebraMap A R)
    (M := Submonoid.powers b) (T := Submonoid.powers (algebraMap A R b))
    (fun _ ⟨k, hk⟩ ↦ ⟨k, by dsimp only at hk ⊢; rw [← map_pow, hk]⟩)).toAlgebra
  have : IsScalarTower A Ab Rb := .of_algebraMap_eq fun a ↦ by
    change algebraMap R Rb (algebraMap A R a) =
      IsLocalization.map Rb (algebraMap A R) (M := Submonoid.powers b)
        (T := Submonoid.powers (algebraMap A R b)) _ (algebraMap A Ab a)
    rw [IsLocalization.map_eq]
  have hs₂_uA : IsUnit (Algebra.ofId A Ab s₂) := by
    have hu : IsUnit (algebraMap A Ab b) := IsLocalization.Away.algebraMap_isUnit b
    change IsUnit (algebraMap A Ab (s₂ * (∏ β, tq β) * (∏ k, tP k))) at hu
    rw [map_mul, map_mul] at hu
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
  let toAb : As₂ →ₐ[A] Ab := IsLocalization.Away.liftAlgHom s₂ hs₂_uA
  have hs₂_uR : IsUnit ((IsScalarTower.toAlgHom A R Rb) (algebraMap A R s₂)) := by
    have hu : IsUnit (algebraMap R Rb (algebraMap A R b)) :=
      IsLocalization.Away.algebraMap_isUnit (algebraMap A R b)
    have hmap : algebraMap R Rb (algebraMap A R b) =
        algebraMap R Rb (algebraMap A R s₂) *
          algebraMap R Rb (algebraMap A R ((∏ β, tq β) * (∏ k, tP k))) := by
      rw [← map_mul, ← map_mul, ← mul_assoc]
    rw [hmap] at hu
    exact isUnit_of_mul_isUnit_left hu
  let toRb : Rs₂ →ₐ[A] Rb := IsLocalization.Away.liftAlgHom (algebraMap A R s₂) hs₂_uR
  have hto_comm : toRb.toRingHom.comp (algebraMap As₂ Rs₂) =
      (algebraMap Ab Rb).comp toAb.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₂)
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← IsScalarTower.algebraMap_apply A As₂ Rs₂, toRb, toAb, IsLocalization.Away.coe_liftAlgHom,
      IsLocalization.Away.lift_eq]
    rw [IsScalarTower.algebraMap_apply A R Rs₂, IsLocalization.Away.lift_eq]
    change algebraMap R Rb (algebraMap A R a) = algebraMap Ab Rb (algebraMap A Ab a)
    rw [← IsScalarTower.algebraMap_apply A R Rb, ← IsScalarTower.algebraMap_apply A Ab Rb]
  let q_b : Fin m₁ → MvPolynomial (Fin n₁) Ab := fun β ↦ MvPolynomial.map toAb.toRingHom (q_s β)
  let P_b : Fin nB → MvPolynomial (Fin n₁) Ab := fun k ↦ MvPolynomial.map toAb.toRingHom (P_s k)
  let y_b : Fin n₁ → Rb := fun α ↦ toRb (y_s α)
  let Cb := MvPolynomial (Fin n₁) Ab ⧸ Ideal.span (Set.range q_b)
  have hCb_sm : Algebra.Smooth A Cb := by
    let Δ_b : MvPolynomial (Fin n₁) Ab :=
      Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q_b i))
    have hΔ_b_eq : Δ_b = MvPolynomial.map toAb.toRingHom Δ_s := by
      dsimp only [Δ_b, Δ_s]
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, q_b]
      rw [← MvPolynomial.pderiv_map]
    have hΔ_unit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range q_b)) Δ_b) := by
      rw [isUnit_iff_exists_inv]
      refine ⟨Ideal.Quotient.mk (Ideal.span (Set.range q_b)) (MvPolynomial.map toAb.toRingHom u_s),
        ?_⟩
      rw [mul_comm, ← map_mul, ← sub_eq_zero,
        ← map_one (Ideal.Quotient.mk (Ideal.span (Set.range q_b))), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, hΔ_b_eq, ← map_mul,
        ← map_one (MvPolynomial.map toAb.toRingHom), ← map_sub, hu_s_eq, map_sum]
      refine Ideal.sum_mem _ fun β _ ↦ ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self β))
    have hCb_loc : Algebra.Smooth Ab (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range q_b)) Δ_b)) :=
      smooth_localizationAway_det q_b col hcol
    have hCb_Ab : Algebra.Smooth Ab Cb := by
      let eLoc := (IsLocalization.atUnits Cb
        (Submonoid.powers (Ideal.Quotient.mk (Ideal.span (Set.range q_b)) Δ_b))
        (S := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range q_b)) Δ_b))
        (by rintro _ ⟨k, rfl⟩; exact hΔ_unit.pow k)).symm
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofCommutes eLoc.toRingEquiv fun a ↦ by
        change eLoc (algebraMap Cb _ (algebraMap Ab Cb a)) = algebraMap Ab Cb a
        exact eLoc.commutes (algebraMap Ab Cb a))
    have : Algebra.Smooth A Ab := Algebra.Smooth.of_isLocalization_Away b
    exact Algebra.Smooth.comp A Ab Cb
  -- Construct `g : B →ₐ[A] Cb` and `ψ : Cb →ₐ[A] Rb`.
  have hg_ker : Ideal.span (Set.range rB) ≤
      RingHom.ker (((Ideal.Quotient.mkₐ Ab (Ideal.span (Set.range q_b))).restrictScalars A).comp
        (MvPolynomial.aeval P_b)).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, AlgHom.coe_restrictScalars', Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    have hcomp : MvPolynomial.aeval P_b (rB j) =
        MvPolynomial.map toAb.toRingHom (MvPolynomial.aeval P_s (rB j)) := by
      have h1 : MvPolynomial.aeval P_b =
          (MvPolynomial.mapAlgHom toAb).comp (MvPolynomial.aeval P_s) := by
        ext k; simp [P_b]
      exact AlgHom.congr_fun h1 (rB j)
    rw [hcomp, hd_s_eq j, map_sum]
    refine Ideal.sum_mem _ fun β _ ↦ ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self β))
  let g : B →ₐ[A] Cb :=
    (Ideal.Quotient.liftₐ (Ideal.span (Set.range rB))
      (((Ideal.Quotient.mkₐ Ab _).restrictScalars A).comp (MvPolynomial.aeval P_b))
      fun p hp ↦ hg_ker hp).comp eB.symm.toAlgHom
  have htoRb_eval (p : MvPolynomial (Fin n₁) As₂) :
      MvPolynomial.aeval y_b (MvPolynomial.map toAb.toRingHom p) =
        toRb (MvPolynomial.aeval y_s p) := by
    have h1 : (MvPolynomial.aeval y_b).toRingHom.comp (MvPolynomial.map toAb.toRingHom) =
        toRb.toRingHom.comp (MvPolynomial.aeval y_s).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C, MvPolynomial.aeval_C]
        exact (RingHom.congr_fun hto_comm a).symm
      · intro α
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_X, MvPolynomial.aeval_X, y_b]
    exact RingHom.congr_fun h1 p
  have hψ_ker : Ideal.span (Set.range q_b) ≤ RingHom.ker (MvPolynomial.aeval y_b).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨β, rfl⟩
    change MvPolynomial.aeval y_b (MvPolynomial.map toAb.toRingHom (q_s β)) = 0
    rw [htoRb_eval]
    have ht_u : IsUnit (algebraMap A Rb (tq β)) := by
      have hu : IsUnit (algebraMap A Rb b) := by
        rw [IsScalarTower.algebraMap_apply A R Rb]
        exact IsLocalization.Away.algebraMap_isUnit (algebraMap A R b)
      have hdvd : tq β ∣ b := by
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        exact Finset.dvd_prod_of_mem tq (Finset.mem_univ β)
      obtain ⟨c, hc⟩ := hdvd
      have hmap : algebraMap A Rb b = algebraMap A Rb (tq β) * algebraMap A Rb c := by
        rw [← map_mul, ← hc]
      rw [hmap] at hu
      exact isUnit_of_mul_isUnit_left hu
    apply ht_u.mul_left_cancel
    rw [mul_zero, ← toRb.commutes, ← map_mul, hkill_q_eq β, map_zero]
  let ψ : Cb →ₐ[A] Rb :=
    (Ideal.Quotient.liftₐ (Ideal.span (Set.range q_b)) (MvPolynomial.aeval y_b)
      fun p hp ↦ hψ_ker hp).restrictScalars A
  refine ⟨b, hb_ne, Cb, inferInstance, inferInstance, g, ψ, hCb_sm, ?_⟩
  have hcomp_eB : (ψ.comp g).comp eB.toAlgHom =
      ((IsScalarTower.toAlgHom A R Rb).comp φ).comp eB.toAlgHom := by
    apply Ideal.Quotient.algHom_ext A
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk, g, ψ,
      AlgHom.coe_restrictScalars', AlgEquiv.symm_apply_apply, IsScalarTower.coe_toAlgHom']
    have hlift1 : Ideal.Quotient.liftₐ (Ideal.span (Set.range rB))
        (((Ideal.Quotient.mkₐ Ab (Ideal.span (Set.range q_b))).restrictScalars A).comp
          (MvPolynomial.aeval P_b)) (fun p hp ↦ hg_ker hp)
        (Ideal.Quotient.mk (Ideal.span (Set.range rB)) (X k)) =
        Ideal.Quotient.mk (Ideal.span (Set.range q_b)) (P_b k) := by
      change Ideal.Quotient.mk (Ideal.span (Set.range q_b)) (MvPolynomial.aeval P_b (X k)) = _
      rw [MvPolynomial.aeval_X]
    rw [hlift1]
    change MvPolynomial.aeval y_b (P_b k) =
      algebraMap R Rb (φ (eB (Ideal.Quotient.mk _ (X k))))
    rw [show P_b k = MvPolynomial.map toAb.toRingHom (P_s k) from rfl, htoRb_eval]
    have ht_u : IsUnit (algebraMap A Rb (tP k)) := by
      have hu : IsUnit (algebraMap A Rb b) := by
        rw [IsScalarTower.algebraMap_apply A R Rb]
        exact IsLocalization.Away.algebraMap_isUnit (algebraMap A R b)
      have hdvd : tP k ∣ b :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem tP (Finset.mem_univ k)) _
      obtain ⟨c, hc⟩ := hdvd
      have hmap : algebraMap A Rb b = algebraMap A Rb (tP k) * algebraMap A Rb c := by
        rw [← map_mul, ← hc]
      rw [hmap] at hu
      exact isUnit_of_mul_isUnit_left hu
    apply sub_eq_zero.mp
    apply ht_u.mul_left_cancel
    rw [mul_zero]
    have h2 : toRb (algebraMap R Rs₂ (φ (eB (Ideal.Quotient.mk _ (X k))))) =
        algebraMap R Rb (φ (eB (Ideal.Quotient.mk _ (X k)))) := by
      dsimp only [toRb]
      exact IsLocalization.lift_eq _ _
    rw [← h2, ← map_sub, ← toRb.commutes, ← map_mul, hkill_P_eq k, map_zero]
  ext x
  obtain ⟨z, rfl⟩ := eB.surjective x
  exact AlgHom.congr_fun hcomp_eB z

end Spreading

/-! ### 3. Outer Noetherian Induction Reducing to the Field Case -/

section OuterInduction

/-- Transfer `HasSmoothFactorization` across compatible ring isomorphisms `eA : A ≃+* A'` and
`eR : R ≃+* R'`. -/
private theorem hasSmoothFactorization_of_ringEquiv {A R A' R' : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [CommRing A'] [CommRing R'] [Algebra A' R'] (eA : A ≃+* A') (eR : R ≃+* R')
    (hcomm : ∀ a : A, eR (algebraMap A R a) = algebraMap A' R' (eA a))
    (h : HasSmoothFactorization A R) : HasSmoothFactorization A' R' := by
  intro B' _ _ _ φ'
  let : Algebra A B' := ((algebraMap A' B').comp eA.toRingHom).toAlgebra
  have hB'_fp : Algebra.FinitePresentation A B' := by
    let : Algebra A A' := eA.toRingHom.toAlgebra
    have : IsScalarTower A A' B' := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.FinitePresentation A A' := by
      let e : A ≃ₐ[A] A' := AlgEquiv.ofCommutes eA fun _ ↦ rfl
      exact Algebra.FinitePresentation.equiv e
    exact Algebra.FinitePresentation.trans A A' B'
  let φ : B' →ₐ[A] R :=
    { toRingHom := eR.symm.toRingHom.comp φ'.toRingHom
      commutes' := fun a ↦ by
        change eR.symm (φ' (algebraMap A' B' (eA a))) = algebraMap A R a
        rw [φ'.commutes, ← hcomm a, RingEquiv.symm_apply_apply] }
  obtain ⟨C, _, _, g, ψ, hC_sm, hψg⟩ := h B' φ
  let : Algebra A' C := ((algebraMap A C).comp eA.symm.toRingHom).toAlgebra
  have hC_sm' : Algebra.Smooth A' C := by
    let : Algebra A' A := eA.symm.toRingHom.toAlgebra
    have : IsScalarTower A' A C := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Smooth A' A :=
      Algebra.Smooth.of_equiv (AlgEquiv.ofCommutes eA.symm fun _ ↦ rfl)
    exact Algebra.Smooth.comp A' A C
  let g' : B' →ₐ[A'] C :=
    { toRingHom := g.toRingHom
      commutes' := fun a' ↦ by
        change g (algebraMap A' B' a') = algebraMap A C (eA.symm a')
        rw [← g.commutes (eA.symm a')]
        change g (algebraMap A' B' a') = g (algebraMap A' B' (eA (eA.symm a')))
        rw [RingEquiv.apply_symm_apply] }
  let ψ' : C →ₐ[A'] R' :=
    { toRingHom := eR.toRingHom.comp ψ.toRingHom
      commutes' := fun a' ↦ by
        change eR (ψ (algebraMap A C (eA.symm a'))) = algebraMap A' R' a'
        rw [ψ.commutes, hcomm, RingEquiv.apply_symm_apply] }
  refine ⟨C, inferInstance, inferInstance, g', ψ', hC_sm', ?_⟩
  ext b'
  change eR (ψ (g b')) = φ' b'
  have h1 := AlgHom.congr_fun hψg b'
  change ψ (g b') = eR.symm (φ' b') at h1
  rw [h1, RingEquiv.apply_symm_apply]

/-- Unified Case 2/3 Elkik step over a reduced ring `A`: if `A → R` is flat, `φ : B →ₐ[A] R`
factors over `Localization.Away (algebraMap A R b)` for some `b ≠ 0`, and `A ⧸ I → R ⧸ I R` has
smooth factorization for every nonzero ideal `I ≠ ⊥`, then `φ` factors through a smooth
`A`-algebra. -/
private theorem exists_smooth_factorization_of_away_and_ih {A R : Type u} [CommRing A]
    [IsReduced A] [CommRing R] [Algebra A R] [Module.Flat A R]
    (hIH : ∀ (I : Ideal A), I ≠ ⊥ → HasSmoothFactorization (A ⧸ I) (R ⧸ I.map (algebraMap A R)))
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B] (φ : B →ₐ[A] R)
    (b : A) (hb : b ≠ 0)
    (haway : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (g : B →ₐ[A] C) (ψ : C →ₐ[A] Localization.Away (algebraMap A R b)),
      Algebra.Smooth A C ∧
      ψ.comp g = (IsScalarTower.toAlgHom A R (Localization.Away (algebraMap A R b))).comp φ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (g : B →ₐ[A] C) (ψ : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψ.comp g = φ := by
  obtain ⟨n, m, t, L, f, g, h, H, ιD, ψD, hψD_ιD, hψD_h, hJH, hfg, hDh_sm⟩ :=
    exists_denominator_cleared_presentation φ (algebraMap A R b) haway
  let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
  cases L with
  | zero =>
    have hu : IsUnit (ψD (Ideal.Quotient.mk _ h)) := by
      rw [hψD_h, pow_zero]; exact isUnit_one
    let hbar : D := Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) h
    let ψL : Localization.Away hbar →ₐ[A] R := IsLocalization.Away.liftAlgHom hbar hu
    refine ⟨Localization.Away hbar, inferInstance, inferInstance,
      (IsScalarTower.toAlgHom A D _).comp ιD, ψL, hDh_sm, ?_⟩
    ext x
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    have h1 : ψL (algebraMap D _ (ιD x)) = ψD (ιD x) := IsLocalization.lift_eq _ _
    rw [h1, ← AlgHom.comp_apply, hψD_ιD]
  | succ L' =>
    let b' : A := b ^ (L' + 1)
    have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (IsReduced.eq_zero b ⟨L' + 1, h0⟩)
    have hb'4_ne : b' ^ 4 ≠ 0 := fun h0 ↦ hb'_ne (IsReduced.eq_zero b' ⟨4, h0⟩)
    have hI_ne : Ideal.span {b' ^ 4} ≠ ⊥ := by
      intro hbot
      have hmem : b' ^ 4 ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span rfl
      exact hb'4_ne (Ideal.mem_bot.mp hmem)
    have hψD_h' : ψD (Ideal.Quotient.mk _ h) = algebraMap A R b' := by
      rw [hψD_h, map_pow]
    obtain ⟨C, _, _, gDC, ψC, hC_sm, hψC⟩ :=
      exists_smooth_factorization_base_elkik b' f g h H ψD hψD_h' hJH hfg hDh_sm
        (hIH (Ideal.span {b' ^ 4}) hI_ne)
    refine ⟨C, inferInstance, inferInstance, gDC.comp ιD, ψC, hC_sm, ?_⟩
    rw [← AlgHom.comp_assoc, hψC, hψD_ιD]

/-- If `S` is a finite set of ideals of `A` and `p` is a prime ideal with `sInf S ≤ p`, then
some `q ∈ S` satisfies `q ≤ p`. -/
private theorem exists_le_of_sInf_le_prime {A : Type*} [CommRing A] {S : Set (Ideal A)}
    (hS : S.Finite) {p : Ideal A} [p.IsPrime] (hle : sInf S ≤ p) : ∃ q ∈ S, q ≤ p := by
  classical
  have hfin : ∀ F : Finset (Ideal A), F.inf _root_.id ≤ p → ∃ q ∈ F, q ≤ p := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro htop
      exact absurd (top_le_iff.mp htop) (inferInstance : p.IsPrime).ne_top
    | @insert q F hq ih =>
      intro hinf
      rw [Finset.inf_insert] at hinf
      rcases (Ideal.IsPrime.inf_le inferInstance).mp hinf with hqp | hFp
      · exact ⟨q, Finset.mem_insert_self q F, hqp⟩
      · obtain ⟨r, hrF, hrp⟩ := ih hFp
        exact ⟨r, Finset.mem_insert_of_mem hrF, hrp⟩
  have h1 : hS.toFinset.inf _root_.id ≤ p := by
    rwa [Finset.inf_id_eq_sInf, Set.Finite.coe_toFinset]
  obtain ⟨q, hq_mem, hqp⟩ := hfin hS.toFinset h1
  exact ⟨q, hS.mem_toFinset.mp hq_mem, hqp⟩

/-- **Outer Noetherian Reduction to the Field Case**:
If `HasSmoothFactorization k S` holds for every regular algebra `S` over a field `k` satisfying
`FiberDimLE k S bound`, then `HasSmoothFactorization A R` holds for every regular homomorphism
`A → R` of Noetherian rings satisfying `FiberDimLE A R bound`. -/
theorem hasSmoothFactorization_of_field_case (bound : Option ℕ)
    (hField : ∀ (k S : Type u) [Field k] [CommRing S] [Algebra k S] [IsNoetherianRing S]
      [TauCeti.Excellence.RegularAlgebraMap k S],
      FiberDimLE k S bound → HasSmoothFactorization k S)
    (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] [IsNoetherianRing R] [TauCeti.Excellence.RegularAlgebraMap A R]
    (hdim : FiberDimLE A R bound) :
    HasSmoothFactorization A R := by
  classical
  -- Induct on `J : Ideal A` using well-foundedness of `>` on ideals of Noetherian `A`.
  have hMain : ∀ J : Ideal A,
      HasSmoothFactorization (A ⧸ J) (R ⧸ J.map (algebraMap A R)) := by
    intro J
    induction J using (wellFounded_gt (α := Ideal A)).induction with
    | h J ih =>
      let A' := A ⧸ J
      let R' := R ⧸ J.map (algebraMap A R)
      have : TauCeti.Excellence.RegularAlgebraMap A' R' := regularAlgebraMap_quotient J
      have hdim' : FiberDimLE A' R' bound := fiberDimLE_quotient hdim J
      -- Deduce the IH for every nonzero ideal `I' ≠ ⊥` of `A'`.
      have hIH : ∀ (I' : Ideal A'), I' ≠ ⊥ →
          HasSmoothFactorization (A' ⧸ I') (R' ⧸ I'.map (algebraMap A' R')) := by
        intro I' hI'_ne
        let J' : Ideal A := I'.comap (Ideal.Quotient.mk J)
        have hJJ' : J ≤ J' := fun a ha ↦ by
          change Ideal.Quotient.mk J a ∈ I'
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
          exact I'.zero_mem
        have hJ_lt : J < J' := by
          refine lt_of_le_of_ne hJJ' fun heq ↦ hI'_ne ?_
          rw [eq_bot_iff]
          intro x hx
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          have ha : a ∈ J := heq ▸ hx
          exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        have hI'_eq : I' = J'.map (Ideal.Quotient.mk J) :=
          (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I').symm
        let eA : (A ⧸ J') ≃+* (A' ⧸ I') :=
          (DoubleQuot.quotQuotEquivQuotOfLE hJJ').symm.trans (Ideal.quotEquivOfEq hI'_eq.symm)
        have hJR_le : J.map (algebraMap A R) ≤ J'.map (algebraMap A R) := Ideal.map_mono hJJ'
        have hIR'_eq : I'.map (algebraMap A' R') =
            (J'.map (algebraMap A R)).map (Ideal.Quotient.mk (J.map (algebraMap A R))) := by
          rw [hI'_eq, Ideal.map_map, Ideal.map_map]
          congr 1
        let eR : (R ⧸ J'.map (algebraMap A R)) ≃+* (R' ⧸ I'.map (algebraMap A' R')) :=
          (DoubleQuot.quotQuotEquivQuotOfLE hJR_le).symm.trans (Ideal.quotEquivOfEq hIR'_eq.symm)
        refine hasSmoothFactorization_of_ringEquiv eA eR (fun abar ↦ ?_) (ih J' hJ_lt)
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
        rfl
      -- Case 0: `Subsingleton A'`.
      rcases subsingleton_or_nontrivial A' with _ | _
      · intro B _ _ _ φ
        have : Subsingleton B := Module.subsingleton A' B
        have : Subsingleton R' := Module.subsingleton A' R'
        exact ⟨A', inferInstance, inferInstance,
          { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _,
            map_mul' := fun _ _ ↦ Subsingleton.elim _ _, map_zero' := rfl,
            map_add' := fun _ _ ↦ Subsingleton.elim _ _,
            commutes' := fun _ ↦ Subsingleton.elim _ _ },
          Algebra.ofId A' R', inferInstance, by ext x; exact Subsingleton.elim _ _⟩
      -- Case 1: `¬ IsReduced A'`.
      by_cases hRed : IsReduced A'
      · -- Case 2 / 3 / 4: `IsReduced A'`.
        by_cases hDom : IsDomain A'
        · by_cases hF : IsField A'
          · -- Case 4: `A'` is a field.
            let : Field A' := hF.toField
            exact hField A' R' hdim'
          · -- Case 3: `A'` is a domain, not a field.
            intro B _ _ _ φ
            let M := nonZeroDivisors A'
            let K := Localization M
            let RK := Localization (M.map (algebraMap A' R'))
            have hMle : M ≤ (M.map (algebraMap A' R')).comap (algebraMap A' R') :=
              fun m hm ↦ ⟨m, hm, rfl⟩
            let : Algebra K RK := (IsLocalization.map (S := K) RK (algebraMap A' R') hMle).toAlgebra
            have : IsScalarTower A' K RK := .of_algebraMap_eq fun a ↦ by
              change algebraMap R' RK (algebraMap A' R' a) =
                IsLocalization.map (S := K) RK (algebraMap A' R') hMle (algebraMap A' K a)
              rw [IsLocalization.map_eq]
            have : IsNoetherianRing RK :=
              IsLocalization.isNoetherianRing (M.map (algebraMap A' R')) RK inferInstance
            have : TauCeti.Excellence.RegularAlgebraMap K RK :=
              regularAlgebraMap_localization_base (R := R') M
            have hdimK : FiberDimLE K RK bound := fiberDimLE_localization_base (R := R') hdim' M
            have hK_fac : HasSmoothFactorization K RK := hField K RK hdimK
            obtain ⟨b, hb, haway⟩ := exists_away_factorization_of_fractionRing hK_fac φ
            exact exists_smooth_factorization_of_away_and_ih hIH φ b hb haway
        · -- Case 2: `A'` is reduced, nontrivial, not a domain.
          have hmin_fin : (minimalPrimes A').Finite :=
            minimalPrimes.finite_of_isNoetherianRing A'
          obtain ⟨mA, hmA⟩ := Ideal.exists_maximal A'
          obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A') ≤ mA)
          have hp_prime : p.IsPrime := hp_min.1.1
          have hp_ne_bot : p ≠ ⊥ := by
            intro hbot
            apply hDom
            have hbot_p : (⊥ : Ideal A').IsPrime := hbot ▸ hp_prime
            have : NoZeroDivisors A' := ⟨fun {x y} hxy ↦ by
              have hm : x * y ∈ (⊥ : Ideal A') := Ideal.mem_bot.mpr hxy
              rcases hbot_p.mem_or_mem hm with hx | hy
              · exact Or.inl (Ideal.mem_bot.mp hx)
              · exact Or.inr (Ideal.mem_bot.mp hy)⟩
            exact NoZeroDivisors.to_isDomain A'
          let S : Set (Ideal A') := minimalPrimes A' \ {p}
          have hS_fin : S.Finite := hmin_fin.subset Set.sdiff_subset
          have hnot_le : ¬ sInf S ≤ p := by
            intro hle
            obtain ⟨q, hqS, hqp⟩ := exists_le_of_sInf_le_prime hS_fin hle
            exact hqS.2 (le_antisymm hqp (hp_min.2 hqS.1.1 hqp))
          obtain ⟨b, hbS, hbp⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
          have hb_ne : b ≠ 0 := fun h0 ↦ hbp (h0 ▸ p.zero_mem)
          have hba_zero : ∀ a ∈ p, b * a = 0 := by
            intro a ha
            have hmem : b * a ∈ sInf (minimalPrimes A') := by
              rw [Ideal.mem_sInf]
              intro q hq
              by_cases hqp : q = p
              · rw [hqp]; exact Ideal.mul_mem_left p b ha
              · exact Ideal.mul_mem_right a q ((Ideal.mem_sInf.mp hbS) ⟨hq, hqp⟩)
            have hrad : sInf (minimalPrimes A') = (⊥ : Ideal A') := by
              rw [show minimalPrimes A' = (⊥ : Ideal A').minimalPrimes from rfl,
                Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
            exact Ideal.mem_bot.mp (hrad ▸ hmem)
          -- Localize the IH over `A' ⧸ p` at `b̄` to get a smooth `A'`-algebra over `R'_b`.
          have hp_fac : HasSmoothFactorization (A' ⧸ p) (R' ⧸ p.map (algebraMap A' R')) :=
            hIH p hp_ne_bot
          let bbar : A' ⧸ p := Ideal.Quotient.mk p b
          let rbbar : R' ⧸ p.map (algebraMap A' R') :=
            Ideal.Quotient.mk (p.map (algebraMap A' R')) (algebraMap A' R' b)
          have hvanA : ∀ x ∈ p, algebraMap (A' ⧸ (⊥ : Ideal A'))
              (Localization.Away (Ideal.Quotient.mk (⊥ : Ideal A') b))
              (Ideal.Quotient.mk (⊥ : Ideal A') x) = 0 := by
            intro x hx
            rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk ⊥ b))]
            refine ⟨⟨Ideal.Quotient.mk ⊥ b, 1, pow_one _⟩, ?_⟩
            rw [← map_mul, hba_zero x hx, map_zero]
          have hvanR : ∀ x ∈ p.map (algebraMap A' R'),
              algebraMap (R' ⧸ (⊥ : Ideal R'))
                (Localization.Away (Ideal.Quotient.mk (⊥ : Ideal R') (algebraMap A' R' b)))
                (Ideal.Quotient.mk (⊥ : Ideal R') x) = 0 := by
            intro x hx
            rw [IsLocalization.map_eq_zero_iff
              (Submonoid.powers (Ideal.Quotient.mk (⊥ : Ideal R') (algebraMap A' R' b)))]
            refine ⟨⟨Ideal.Quotient.mk ⊥ (algebraMap A' R' b), 1, pow_one _⟩, ?_⟩
            rw [← map_mul]
            have hkill : algebraMap A' R' b * x = 0 := by
              refine Submodule.span_induction (p := fun y _ ↦ algebraMap A' R' b * y = 0)
                ?_ (mul_zero _) (fun u v _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
                (fun r u _ hu ↦ by rw [smul_eq_mul, mul_left_comm, hu, mul_zero]) hx
              rintro _ ⟨a, ha, rfl⟩
              rw [← map_mul, hba_zero a ha, map_zero]
            rw [hkill, map_zero]
          obtain ⟨eA_loc⟩ := quotient_localizationAway_equiv_of_vanish (A := A') bot_le
            (Ideal.Quotient.mk (⊥ : Ideal A') b) hvanA
          obtain ⟨eR_loc⟩ := quotient_localizationAway_equiv_of_vanish (A := R') bot_le
            (Ideal.Quotient.mk (⊥ : Ideal R') (algebraMap A' R' b)) hvanR
          let eA_bot : A' ≃ₐ[A'] A' ⧸ (⊥ : Ideal A') :=
            AlgEquiv.ofCommutes (RingEquiv.quotientBot A').symm fun _ ↦ rfl
          let eA_Ab : Localization.Away bbar ≃ₐ[A'] Localization.Away b :=
            eA_loc.trans (IsLocalization.algEquivOfAlgEquiv
              (M := Submonoid.powers (Ideal.Quotient.mk (⊥ : Ideal A') b))
              (Localization.Away (Ideal.Quotient.mk (⊥ : Ideal A') b))
              (T := Submonoid.powers b) (Localization.Away b) eA_bot.symm (by
                rw [Submonoid.map_powers]
                exact congrArg Submonoid.powers (eA_bot.symm_apply_apply b)))
          let eR_bot : R' ≃ₐ[R'] R' ⧸ (⊥ : Ideal R') :=
            AlgEquiv.ofCommutes (RingEquiv.quotientBot R').symm fun _ ↦ rfl
          let eR_Rb : Localization.Away rbbar ≃ₐ[R'] Localization.Away (algebraMap A' R' b) :=
            eR_loc.trans (IsLocalization.algEquivOfAlgEquiv
              (M := Submonoid.powers (Ideal.Quotient.mk (⊥ : Ideal R') (algebraMap A' R' b)))
              (Localization.Away (Ideal.Quotient.mk (⊥ : Ideal R') (algebraMap A' R' b)))
              (T := Submonoid.powers (algebraMap A' R' b))
              (Localization.Away (algebraMap A' R' b)) eR_bot.symm (by
                rw [Submonoid.map_powers]
                exact congrArg Submonoid.powers (eR_bot.symm_apply_apply (algebraMap A' R' b))))
          intro B _ _ _ φ
          have haway : ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A' C)
              (g : B →ₐ[A'] C) (ψ : C →ₐ[A'] Localization.Away (algebraMap A' R' b)),
              Algebra.Smooth A' C ∧
              ψ.comp g =
                (IsScalarTower.toAlgHom A' R' (Localization.Away (algebraMap A' R' b))).comp φ := by
            let Bp := (A' ⧸ p) ⊗[A'] B
            let φp : Bp →ₐ[A' ⧸ p] (R' ⧸ p.map (algebraMap A' R')) :=
              Algebra.TensorProduct.lift (Algebra.ofId _ _)
                ((Ideal.Quotient.mkₐ A' _).comp φ) (fun _ _ ↦ mul_comm _ _)
            obtain ⟨C₀, _, _, g₀, ψ₀, hC₀_sm, hψ₀_comp⟩ := hp_fac Bp φp
            let : Algebra A' C₀ :=
              ((algebraMap (A' ⧸ p) C₀).comp (algebraMap A' (A' ⧸ p))).toAlgebra
            have : IsScalarTower A' (A' ⧸ p) C₀ := .of_algebraMap_eq fun _ ↦ rfl
            let Cb := Localization.Away (algebraMap (A' ⧸ p) C₀ bbar)
            have hpow_le : Submonoid.powers bbar ≤
                (Submonoid.powers (algebraMap (A' ⧸ p) C₀ bbar)).comap (algebraMap (A' ⧸ p) C₀) :=
              fun _ ⟨k, hk⟩ ↦ ⟨k, by dsimp only at hk ⊢; rw [← map_pow, hk]⟩
            let : Algebra (Localization.Away bbar) Cb :=
              (IsLocalization.map (S := Localization.Away bbar) Cb
                (algebraMap (A' ⧸ p) C₀) hpow_le).toAlgebra
            have : IsScalarTower (A' ⧸ p) (Localization.Away bbar) Cb :=
              .of_algebraMap_eq fun x ↦ by
                change algebraMap C₀ Cb (algebraMap (A' ⧸ p) C₀ x) =
                  IsLocalization.map (S := Localization.Away bbar) Cb
                    (algebraMap (A' ⧸ p) C₀) hpow_le (algebraMap (A' ⧸ p) _ x)
                rw [IsLocalization.map_eq]
            have : IsScalarTower A' (A' ⧸ p) (Localization.Away bbar) := inferInstance
            have : IsScalarTower A' (Localization.Away bbar) Cb := .of_algebraMap_eq fun a ↦ by
              rw [IsScalarTower.algebraMap_apply A' C₀ Cb,
                IsScalarTower.algebraMap_apply A' (A' ⧸ p) C₀,
                ← IsScalarTower.algebraMap_apply (A' ⧸ p) C₀ Cb,
                IsScalarTower.algebraMap_apply (A' ⧸ p) (Localization.Away bbar) Cb,
                ← IsScalarTower.algebraMap_apply A' (A' ⧸ p) (Localization.Away bbar)]
            have hCb_sm : Algebra.Smooth A' Cb := by
              have hCb_loc : Algebra.Smooth (Localization.Away bbar) Cb := by
                let T := Localization.Away bbar ⊗[A' ⧸ p] C₀
                let fwd : T →ₐ[Localization.Away bbar] Cb :=
                  Algebra.TensorProduct.lift (Algebra.ofId _ _)
                    (IsScalarTower.toAlgHom (A' ⧸ p) C₀ Cb) (fun _ _ ↦ mul_comm _ _)
                have huT : IsUnit (Algebra.TensorProduct.includeRight (R := A' ⧸ p)
                    (A := Localization.Away bbar) (B := C₀) (algebraMap (A' ⧸ p) C₀ bbar)) := by
                  rw [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
                    TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                    ← Algebra.algebraMap_eq_smul_one]
                  exact (IsLocalization.Away.algebraMap_isUnit bbar).map
                    (Algebra.TensorProduct.includeLeft (R := A' ⧸ p)
                      (S := Localization.Away bbar) (B := C₀))
                let bwd₀ : Cb →ₐ[A' ⧸ p] T :=
                  IsLocalization.Away.liftAlgHom (algebraMap (A' ⧸ p) C₀ bbar) huT
                have hbwd_comm : ∀ x : Localization.Away bbar,
                    bwd₀ (algebraMap (Localization.Away bbar) Cb x) = x ⊗ₜ[A' ⧸ p] (1 : C₀) := by
                  have h1 : bwd₀.toRingHom.comp (algebraMap (Localization.Away bbar) Cb) =
                      (Algebra.TensorProduct.includeLeft (R := A' ⧸ p)
                        (S := Localization.Away bbar) (B := C₀)).toRingHom := by
                    apply IsLocalization.ringHom_ext (Submonoid.powers bbar)
                    ext a
                    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                      ← IsScalarTower.algebraMap_apply (A' ⧸ p) (Localization.Away bbar) Cb,
                      IsScalarTower.algebraMap_apply (A' ⧸ p) C₀ Cb, bwd₀,
                      IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq,
                      Algebra.TensorProduct.includeLeft_apply]
                    change (1 : Localization.Away bbar) ⊗ₜ[A' ⧸ p]
                      (algebraMap (A' ⧸ p) C₀ (Ideal.Quotient.mk p (Ideal.Quotient.mk J a))) = _
                    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                      TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
                  exact fun x ↦ RingHom.congr_fun h1 x
                let bwd : Cb →ₐ[Localization.Away bbar] T :=
                  { toRingHom := bwd₀.toRingHom, commutes' := hbwd_comm }
                have hfb : fwd.comp bwd = AlgHom.id (Localization.Away bbar) Cb := by
                  apply AlgHom.toRingHom_injective
                  apply IsLocalization.ringHom_ext
                    (Submonoid.powers (algebraMap (A' ⧸ p) C₀ bbar))
                  ext c
                  change fwd (bwd₀ (algebraMap C₀ Cb c)) = algebraMap C₀ Cb c
                  have h1 : bwd₀ (algebraMap C₀ Cb c) = (1 : Localization.Away bbar) ⊗ₜ[A' ⧸ p] c :=
                    IsLocalization.lift_eq _ _
                  rw [h1]
                  change (Algebra.ofId (Localization.Away bbar) Cb) 1 * algebraMap C₀ Cb c =
                    algebraMap C₀ Cb c
                  rw [map_one, one_mul]
                have hbf : bwd.comp fwd = AlgHom.id (Localization.Away bbar) T := by
                  apply Algebra.TensorProduct.ext'
                  intro x c
                  change bwd₀ (algebraMap (Localization.Away bbar) Cb x * algebraMap C₀ Cb c) =
                    x ⊗ₜ[A' ⧸ p] c
                  rw [map_mul, hbwd_comm]
                  have h1 : bwd₀ (algebraMap C₀ Cb c) = (1 : Localization.Away bbar) ⊗ₜ[A' ⧸ p] c :=
                    IsLocalization.lift_eq _ _
                  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
                exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom fwd bwd hfb hbf)
              have hAb_sm : Algebra.Smooth A' (Localization.Away bbar) :=
                Algebra.Smooth.of_equiv eA_Ab.symm
              exact Algebra.Smooth.comp A' (Localization.Away bbar) Cb
            have hψ₀_u : IsUnit ((IsScalarTower.toAlgHom A' (R' ⧸ p.map (algebraMap A' R'))
                (Localization.Away rbbar)).comp (ψ₀.restrictScalars A')
                (algebraMap (A' ⧸ p) C₀ bbar)) := by
              simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
                IsScalarTower.coe_toAlgHom', ψ₀.commutes]
              exact IsLocalization.Away.algebraMap_isUnit rbbar
            let ψb₀ : Cb →ₐ[A'] Localization.Away rbbar :=
              IsLocalization.Away.liftAlgHom (algebraMap (A' ⧸ p) C₀ bbar) hψ₀_u
            let gCb : B →ₐ[A'] Cb :=
              (IsScalarTower.toAlgHom A' C₀ Cb).comp
                ((g₀.restrictScalars A').comp Algebra.TensorProduct.includeRight)
            refine ⟨Cb, inferInstance, inferInstance, gCb,
              (eR_Rb.toAlgHom.restrictScalars A').comp ψb₀, hCb_sm, ?_⟩
            ext x
            simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, gCb, IsScalarTower.coe_toAlgHom',
              AlgHom.coe_restrictScalars']
            change eR_Rb (ψb₀ (algebraMap C₀ Cb (g₀ (1 ⊗ₜ[A'] x)))) =
              algebraMap R' (Localization.Away (algebraMap A' R' b)) (φ x)
            have h1 : ψb₀ (algebraMap C₀ Cb (g₀ (1 ⊗ₜ[A'] x))) =
                algebraMap (R' ⧸ p.map (algebraMap A' R')) (Localization.Away rbbar)
                  (ψ₀ (g₀ (1 ⊗ₜ[A'] x))) := IsLocalization.lift_eq _ _
            rw [h1, ← AlgHom.comp_apply, hψ₀_comp]
            have h2 : φp (1 ⊗ₜ[A'] x) = Ideal.Quotient.mk (p.map (algebraMap A' R')) (φ x) := by
              change (Algebra.ofId (A' ⧸ p) (R' ⧸ p.map (algebraMap A' R'))) 1 *
                Ideal.Quotient.mk _ (φ x) = _
              rw [map_one, one_mul]
            rw [h2]
            change eR_Rb (algebraMap R' (Localization.Away rbbar) (φ x)) =
              algebraMap R' (Localization.Away (algebraMap A' R' b)) (φ x)
            exact eR_Rb.commutes (φ x)
          exact exists_smooth_factorization_of_away_and_ih hIH φ b hb_ne haway
      · -- Case 1: `¬ IsReduced A'`; find `x ≠ 0` with `x² = 0` and apply square-zero lifting.
        have hnil : ∃ x : A', x ≠ 0 ∧ x ^ 2 = 0 := by
          rw [isReduced_iff] at hRed
          push Not at hRed
          obtain ⟨y, ⟨k, hk⟩, hy⟩ := hRed
          -- Smallest `m ≥ 1` with `y ^ m = 0`; then `m ≥ 2` and `x = y ^ (m - 1)` squares to `0`.
          have hex : ∃ m : ℕ, y ^ m = 0 := ⟨k, hk⟩
          let m := Nat.find hex
          have hm0 : y ^ m = 0 := Nat.find_spec hex
          have hm_ge2 : 2 ≤ m := by
            by_contra hlt
            have hm1 : m = 0 ∨ m = 1 := by omega
            rcases hm1 with h0 | h1
            · rw [h0, pow_zero] at hm0; exact zero_ne_one hm0.symm
            · rw [h1, pow_one] at hm0; exact hy hm0
          let x : A' := y ^ (m - 1)
          have hx_ne : x ≠ 0 := Nat.find_min hex (by omega)
          have hx_sq : x ^ 2 = 0 := by
            have hle : m ≤ 2 * (m - 1) := by omega
            calc x ^ 2 = y ^ (2 * (m - 1)) := by dsimp only [x]; rw [← pow_mul, mul_comm]
              _ = y ^ m * y ^ (2 * (m - 1) - m) := by rw [← pow_add, Nat.add_sub_of_le hle]
              _ = 0 := by rw [hm0, zero_mul]
          exact ⟨x, hx_ne, hx_sq⟩
        obtain ⟨x, hx_ne, hx_sq⟩ := hnil
        let Ix : Ideal A' := Ideal.span {x}
        have hIx_ne : Ix ≠ ⊥ := fun hbot ↦
          hx_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
        have hIx_sq : Ix ^ 2 = ⊥ := by
          rw [Ideal.span_singleton_pow, hx_sq, Ideal.span_singleton_eq_bot]
        exact hasSmoothFactorization_of_squareZero (IsNoetherian.noetherian Ix) hIx_sq
          (hIH Ix hIx_ne)
  -- Recover `A → R` from `J = ⊥`.
  let eA : (A ⧸ (⊥ : Ideal A)) ≃+* A := RingEquiv.quotientBot A
  have hmap_bot : (⊥ : Ideal A).map (algebraMap A R) = ⊥ := Ideal.map_bot
  let eR : (R ⧸ (⊥ : Ideal A).map (algebraMap A R)) ≃+* R :=
    (Ideal.quotEquivOfEq hmap_bot).trans (RingEquiv.quotientBot R)
  refine hasSmoothFactorization_of_ringEquiv eA eR (fun abar ↦ ?_) (hMain ⊥)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  rfl

end OuterInduction

end Algebra
