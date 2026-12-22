module

public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.Restricted.Basic
public import TauCeti.Algebra.Lie.Restricted.Jacobson
public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic

import PaperLib.Algebra.CharP.Derivation
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Lie.AdjointAction.Frobenius
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.RingTheory.Ideal.Operations

/-!
# Restricted Modular Lie Algebras and Weisfeiler--Kac Reduced Enveloping Algebras

Building on `TauCeti.RestrictedLieAlgebra` and `TauCeti.LieAlgebra.jacobson`, we develop:
polynomial-extension extractions of Jacobson's iterated-commutator coefficients, restricted Lie
algebra structures on derivations (`TauCeti.derivationLieAlgebra` and `Derivation`), `χ`-reduced
Lie maps and restricted representations, the central Frobenius `p`-shift into `Z(U(L)) ∩ U⁺(L)`,
Weisfeiler--Kac reduced enveloping algebras `u_χ(L) = U(L) / I_χ` (with cocommutative quotient Hopf
structure on `u_0(L)`), and the `p^n`-rank restricted PBW basis and Jacobson's restricted Ado
theorem for finite free `L`.

## Main declarations

* `LieAlgebra.lid_rTensor_lcoeff_ad_pow`, `LieAlgebra.coeff_ad_pow_poly_assoc`
* `LieHom.IsChiReduced`, `LieHom.IsRestrictedRep`
* `TauCeti.derivationLieAlgebra.instRestrictedLieAlgebra`, `Derivation.instRestrictedLieAlgebra`
* `LieAlgebra.pShift`, `LieAlgebra.reducedEnvelopingIdeal`, `LieAlgebra.restrictedHopfIdeal`
* `ReducedEnvelopingAlgebra`, `ReducedEnvelopingAlgebra.liftEquiv`,
  `ReducedEnvelopingAlgebra.pbwBasis`, `ReducedEnvelopingAlgebra.finrank_eq`,
  `ReducedEnvelopingAlgebra.ι_injective`, `LieAlgebra.exists_faithful_restricted_representation`
-/

public section
open scoped TensorProduct
open Polynomial (C X)
open TauCeti.RestrictedLieAlgebra (pMap pMap_smul ad_pMap pMap_add pMap_zero)
open UniversalEnvelopingAlgebra (ι antipode antipode_ι antipode_pow hom_ext lift lift_ι_apply)
local notation "UEA" => _root_.UniversalEnvelopingAlgebra
universe u v w

namespace LieAlgebra
section JacobsonCoeffExtraction
private lemma jacobsonCoeff_eq_zero_of_lt {L : Type v} [LieRing L] {x y : L} :
    ∀ {m k : ℕ}, m < k → TauCeti.LieAlgebra.jacobsonCoeff x y m k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => TauCeti.LieAlgebra.jacobsonCoeff_zero_succ x y _
  | m + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k + 1, h => by
    rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ,
      jacobsonCoeff_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      jacobsonCoeff_eq_zero_of_lt (Nat.lt_trans (Nat.lt_succ_self m) h),
      lie_zero, lie_zero, add_zero]

private lemma sum_jacobsonCoeff_step {L : Type v} [LieRing L] {M : Type*} [AddCommGroup M]
    (x y : L) (m : ℕ) (e : ℕ → L →+ M) :
    ∑ k ∈ Finset.range (m + 1), (e (k + 1) ⁅x, TauCeti.LieAlgebra.jacobsonCoeff x y m k⁆ +
        e k ⁅y, TauCeti.LieAlgebra.jacobsonCoeff x y m k⁆) =
      ∑ k ∈ Finset.range (m + 1 + 1), e k (TauCeti.LieAlgebra.jacobsonCoeff x y (m + 1) k) := by
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ' (fun k ↦ e k (TauCeti.LieAlgebra.jacobsonCoeff x y (m + 1) k)),
    Finset.sum_range_succ' (fun k ↦ e k ⁅y, TauCeti.LieAlgebra.jacobsonCoeff x y m k⁆),
    show ∑ k ∈ Finset.range m, e (k + 1) ⁅y, TauCeti.LieAlgebra.jacobsonCoeff x y m (k + 1)⁆ =
        ∑ k ∈ Finset.range (m + 1),
          e (k + 1) ⁅y, TauCeti.LieAlgebra.jacobsonCoeff x y m (k + 1)⁆ by
      rw [Finset.sum_range_succ, jacobsonCoeff_eq_zero_of_lt (Nat.lt_succ_self m), lie_zero,
        map_zero, add_zero]]
  rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_zero, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.LieAlgebra.jacobsonCoeff_succ_succ, map_add]

/-- Extraction of `TauCeti.LieAlgebra.jacobsonCoeff x y m k` as the `X ^ k`-coefficient of
`(ad_{R[X]}(X ⊗ x + 1 ⊗ y)) ^ m (1 ⊗ x)` in `R[X] ⊗[R] L`. -/
theorem lid_rTensor_lcoeff_ad_pow (R : Type u) [CommRing R] {L : Type v} [LieRing L]
    [LieAlgebra R L] (x y : L) (m k : ℕ) :
    TensorProduct.lid R L ((Polynomial.lcoeff R k).rTensor L (((ad (Polynomial R)
      (Polynomial R ⊗[R] L) ((X : Polynomial R) ⊗ₜ[R] x + 1 ⊗ₜ[R] y)) ^ m) (1 ⊗ₜ[R] x))) =
      TauCeti.LieAlgebra.jacobsonCoeff x y m k := by
  have had : ∀ n : ℕ, ((ad (Polynomial R) (Polynomial R ⊗[R] L)
      ((X : Polynomial R) ⊗ₜ[R] x + 1 ⊗ₜ[R] y)) ^ n) (1 ⊗ₜ[R] x) =
      ∑ j ∈ Finset.range (n + 1),
        ((X : Polynomial R) ^ j) ⊗ₜ[R] TauCeti.LieAlgebra.jacobsonCoeff x y n j := by
    let e (j : ℕ) :=
      (TensorProduct.mk R (Polynomial R) L ((X : Polynomial R) ^ j)).toAddMonoidHom
    intro n; induction n with
    | zero => simp [TauCeti.LieAlgebra.jacobsonCoeff_zero_zero]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_jacobsonCoeff_step x y n e)
      simp only [e, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, ad_apply, add_lie,
        ExtendScalars.bracket_tmul, one_mul]
      rw [mul_comm (X : Polynomial R), pow_succ]
  rw [had m, map_sum, map_sum]; by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Polynomial.coeff_X_pow, hj.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp only [LinearMap.rTensor_tmul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
        show ¬ k = j by rw [Finset.mem_range] at hj; omega, ↓reduceIte, TensorProduct.zero_tmul,
        map_zero], jacobsonCoeff_eq_zero_of_lt (by omega)]

section AssocPoly
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Polynomial.algebra

/-- Identification of `TauCeti.LieAlgebra.jacobsonCoeff x y m k` with the `X ^ k`-coefficient of
`(ad_{A[X]}(C x * X + C y)) ^ m (C x)` in any associative `R`-algebra `A`. -/
theorem coeff_ad_pow_poly_assoc (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]
    (x y : A) (m k : ℕ) :
    (((ad (Polynomial R) (Polynomial A) (C x * X + C y)) ^ m) (C x)).coeff k =
      TauCeti.LieAlgebra.jacobsonCoeff x y m k := by
  have had : ∀ n : ℕ, ((ad (Polynomial R) (Polynomial A) (C x * X + C y)) ^ n) (C x) =
      ∑ j ∈ Finset.range (n + 1), C (TauCeti.LieAlgebra.jacobsonCoeff x y n j) * X ^ j := by
    let e : ℕ → A →+ Polynomial A := fun j ↦
      ⟨⟨fun a ↦ C a * X ^ j, by simp⟩, fun a b ↦ by dsimp only; rw [map_add, add_mul]⟩
    intro n; induction n with
    | zero => simp [TauCeti.LieAlgebra.jacobsonCoeff_zero_zero]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_jacobsonCoeff_step x y n e)
      simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ad_apply]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_eq_monomial]
      simp only [Ring.lie_def, add_mul, mul_add, Polynomial.monomial_mul_monomial,
        Polynomial.C_mul_monomial, Polynomial.monomial_mul_C, Nat.add_comm 1 j, map_sub]
      abel
  rw [had m, Polynomial.finsetSum_coeff]; by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show ¬ k = j by rw [Finset.mem_range] at hj; omega, ↓reduceIte, mul_zero],
      jacobsonCoeff_eq_zero_of_lt (by omega)]
end AssocPoly
end JacobsonCoeffExtraction
end LieAlgebra

namespace LieHom
section ChiReduced
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) {R : Type u} {L : Type v} {A : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [TauCeti.RestrictedLieAlgebra R L p] [Ring A] [Algebra R A]

/-- A Lie homomorphism `ρ : L →ₗ⁅R⁆ A` is **`χ`-reduced** if `ρ(x)^p - ρ(x^[p]) = χ(x)^p • 1`. -/
def IsChiReduced (χ : Module.Dual R L) (ρ : L →ₗ⁅R⁆ A) : Prop :=
  ∀ x : L, ρ x ^ p - ρ (pMap R p x) = (χ x ^ p) • (1 : A)

@[simp, grind =] theorem isChiReduced_iff {χ : Module.Dual R L} {ρ : L →ₗ⁅R⁆ A} :
    ρ.IsChiReduced p χ ↔ ∀ x, ρ x ^ p - ρ (pMap R p x) = (χ x ^ p) • (1 : A) := Iff.rfl

/-- A Lie homomorphism `ρ : L →ₗ⁅R⁆ A` is a **restricted representation** if `ρ(x)^p = ρ(x^[p])`. -/
def IsRestrictedRep (ρ : L →ₗ⁅R⁆ A) : Prop := ∀ x : L, ρ x ^ p = ρ (pMap R p x)

@[simp, grind =] theorem isRestrictedRep_iff {ρ : L →ₗ⁅R⁆ A} :
    ρ.IsRestrictedRep p ↔ ∀ x : L, ρ x ^ p = ρ (pMap R p x) := Iff.rfl

/-- A Lie map is `0`-reduced if and only if it is a restricted representation. -/
theorem isChiReduced_zero_iff {ρ : L →ₗ⁅R⁆ A} (hp : p ≠ 0) :
    ρ.IsChiReduced p 0 ↔ ρ.IsRestrictedRep p := by
  simp [isChiReduced_iff, isRestrictedRep_iff, zero_pow hp, sub_eq_zero]

/-- Postcomposing a `χ`-reduced Lie map with an `R`-algebra map preserves `IsChiReduced`. -/
theorem IsChiReduced.comp_algHom {B : Type*} [Ring B] [Algebra R B] {χ : Module.Dual R L}
    {ρ : L →ₗ⁅R⁆ A} (hρ : ρ.IsChiReduced p χ) (φ : A →ₐ[R] B) :
    ((φ : A →ₗ⁅R⁆ B).comp ρ).IsChiReduced p χ := fun x ↦ by
  simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, map_sub, map_pow, map_smul, map_one] using
    congrArg φ (hρ x)

/-- Postcomposing a restricted representation with an algebra map preserves `IsRestrictedRep`. -/
theorem IsRestrictedRep.comp_algHom {B : Type*} [Ring B] [Algebra R B] {ρ : L →ₗ⁅R⁆ A}
    (hρ : ρ.IsRestrictedRep p) (φ : A →ₐ[R] B) : ((φ : A →ₗ⁅R⁆ B).comp ρ).IsRestrictedRep p :=
  fun x ↦ by
    simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, map_pow] using congrArg φ (hρ x)
end ChiReduced
end LieHom

namespace TauCeti
section DerivationModel
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) (B : Type v) [CommRing R] [ExpChar R p]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Canonical restricted Lie algebra structure on `TauCeti.derivationLieAlgebra R B`. -/
instance derivationLieAlgebra.instRestrictedLieAlgebra :
    TauCeti.RestrictedLieAlgebra R (derivationLieAlgebra R B) p where
  pMap D := ⟨(D : Module.End R B) ^ p, by exact pow_expChar_mem_derivationLieAlgebra p D.property⟩
  pMap_smul c D := Subtype.ext (smul_pow c (D : Module.End R B) p)
  ad_pMap D := by
    cases ‹ExpChar R p› with
    | zero => simp
    | @prime _ hp _ =>
      have : Fact p.Prime := ⟨hp⟩
      have hB : ∀ b : B, p • b = 0 := fun b ↦ by
        rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
      let _ := TauCeti.RestrictedLieAlgebra.ofModuleEnd R B p hB
      have hmem : ∀ x ∈ derivationLieAlgebra R B, pMap R p x ∈ derivationLieAlgebra R B := by
        intro x hx
        rw [TauCeti.RestrictedLieAlgebra.ofModuleEnd_pMap]
        exact pow_expChar_mem_derivationLieAlgebra p hx
      let _ := LieSubalgebra.restrictedLieAlgebra (derivationLieAlgebra R B) hmem
      have hD : (⟨(D : Module.End R B) ^ p, pow_expChar_mem_derivationLieAlgebra p D.property⟩ :
          derivationLieAlgebra R B) = pMap R p D := Subtype.ext <|
        ((LieSubalgebra.coe_pMap _ hmem D).trans
          (TauCeti.RestrictedLieAlgebra.ofModuleEnd_pMap R B p hB D)).symm
      rw [hD]
      exact TauCeti.RestrictedLieAlgebra.ad_pMap (R := R) (p := p) D
  pMap_add D₁ D₂ := by
    cases ‹ExpChar R p› with
    | zero => apply Subtype.ext; simp [TauCeti.LieAlgebra.jacobson_one]
    | @prime _ hp _ =>
      have : Fact p.Prime := ⟨hp⟩
      have hB : ∀ b : B, p • b = 0 := fun b ↦ by
        rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
      let _ := TauCeti.RestrictedLieAlgebra.ofModuleEnd R B p hB
      have hmem : ∀ x ∈ derivationLieAlgebra R B, pMap R p x ∈ derivationLieAlgebra R B := by
        intro x hx
        rw [TauCeti.RestrictedLieAlgebra.ofModuleEnd_pMap]
        exact pow_expChar_mem_derivationLieAlgebra p hx
      let _ := LieSubalgebra.restrictedLieAlgebra (derivationLieAlgebra R B) hmem
      have hpMap (E : derivationLieAlgebra R B) :
          (⟨(E : Module.End R B) ^ p, pow_expChar_mem_derivationLieAlgebra p E.property⟩ :
            derivationLieAlgebra R B) = pMap R p E := Subtype.ext <|
        ((LieSubalgebra.coe_pMap _ hmem E).trans
          (TauCeti.RestrictedLieAlgebra.ofModuleEnd_pMap R B p hB E)).symm
      rw [hpMap, hpMap, hpMap]
      exact TauCeti.RestrictedLieAlgebra.pMap_add (R := R) (p := p) D₁ D₂

@[simp] theorem derivationLieAlgebra.coe_pMap (D : derivationLieAlgebra R B) :
    ((pMap R p D : derivationLieAlgebra R B) : Module.End R B) = (D : Module.End R B) ^ p := (rfl)
end DerivationModel
end TauCeti

namespace Derivation
section CommDerivation
variable (p : ℕ) (R : Type u) (B : Type v) [CommRing R] [ExpChar R p]
  [CommRing B] [Algebra R B]

/-- Canonical restricted Lie algebra structure on `Derivation R B B` for commutative `B`. -/
instance instRestrictedLieAlgebra : TauCeti.RestrictedLieAlgebra R (Derivation R B B) p :=
  let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B)
  e.injective.restrictedLieAlgebra (f := e.toLieHom)
    (fun D ↦ e.symm (pMap R p (e D))) (fun _ ↦ e.apply_symm_apply _)

@[simp] theorem pMap_apply (D : Derivation R B B) (b : B) :
    pMap R p D b = (((D : Module.End R B) ^ p) b) := by
  let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B)
  have hdef : pMap R p D = e.symm (pMap R p (e D)) :=
    Function.Injective.pMap_restrictedLieAlgebra (f := e.toLieHom) e.injective _
      (fun _ ↦ e.apply_symm_apply _) D
  have hend : (e D : Module.End R B) = (D : Module.End R B) :=
    LinearMap.ext fun x ↦ TauCeti.derivationEquivDerivationLieAlgebra_apply D x
  rw [hdef, TauCeti.derivationEquivDerivationLieAlgebra_symm_apply]
  exact LinearMap.congr_fun
    ((TauCeti.derivationLieAlgebra.coe_pMap p R B (e D)).trans (congrArg (· ^ p) hend)) b
end CommDerivation
end Derivation

section SeparationWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Separation witness**: on a nontrivial commutative ring `R` of prime characteristic `p`,
`0 : (R, 0) →ₗ⁅R⁆ (R, ·^p)` preserves `pMap` whereas `id : (R, 0) →ₗ⁅R⁆ (R, ·^p)` is a Lie
automorphism that does not preserve `pMap`. -/
theorem LieHom.exists_map_pMap_and_not_map_pMap (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let rZero := TauCeti.RestrictedLieAlgebra.ofAbelianZero R R p (Fact.out : p.Prime).ne_zero
    let rPow := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R R p
    (∃ f : R →ₗ⁅R⁆ R, ∀ x : R,
        f (@pMap R R _ _ _ p rZero x) = @pMap R R _ _ _ p rPow (f x)) ∧
      (∃ f : R →ₗ⁅R⁆ R, Function.Bijective f ∧
        ¬ ∀ x : R, f (@pMap R R _ _ _ p rZero x) = @pMap R R _ _ _ p rPow (f x)) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  refine ⟨⟨0, fun _ ↦ by
      simp [TauCeti.RestrictedLieAlgebra.pMap_ofAssociativeAlgebra,
        zero_pow (Fact.out : p.Prime).ne_zero]⟩,
    ⟨LieHom.id, Function.bijective_id, fun hid ↦ by
      have h1 := hid 1
      simp [TauCeti.RestrictedLieAlgebra.ofAbelianZero_pMap,
        TauCeti.RestrictedLieAlgebra.pMap_ofAssociativeAlgebra] at h1⟩⟩

/-- Non-vacuity witness for `LieHom.IsRestrictedRep` on a nontrivial ring `R` of char `p`. -/
theorem LieHom.exists_isRestrictedRep_and_not_isRestrictedRep (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let _ := TauCeti.RestrictedLieAlgebra.ofAbelianZero R R p (Fact.out : p.Prime).ne_zero
    (∃ ρ : R →ₗ⁅R⁆ R, ρ.IsRestrictedRep p) ∧ (∃ ρ : R →ₗ⁅R⁆ R, ¬ ρ.IsRestrictedRep p) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let _ := TauCeti.RestrictedLieAlgebra.ofAbelianZero R R p (Fact.out : p.Prime).ne_zero
  refine ⟨⟨0, fun _ ↦ by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩,
    ⟨LieHom.id, fun hid ↦ by
      have h1 := hid 1
      simp [TauCeti.RestrictedLieAlgebra.ofAbelianZero_pMap] at h1⟩⟩

/-- Non-vacuity witness for `LieHom.IsChiReduced` at `χ = id` on a nontrivial ring `R`. -/
theorem LieHom.exists_isChiReduced_and_not_isChiReduced (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let _ := TauCeti.RestrictedLieAlgebra.ofAbelianZero R R p (Fact.out : p.Prime).ne_zero
    (∃ ρ : R →ₗ⁅R⁆ R, ρ.IsChiReduced p LinearMap.id) ∧
      (∃ ρ : R →ₗ⁅R⁆ R, ¬ ρ.IsChiReduced p LinearMap.id) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let _ := TauCeti.RestrictedLieAlgebra.ofAbelianZero R R p (Fact.out : p.Prime).ne_zero
  refine ⟨⟨LieHom.id, fun x ↦ by
      simp [TauCeti.RestrictedLieAlgebra.ofAbelianZero_pMap]⟩, ⟨0, fun h0 ↦ ?_⟩⟩
  have h1 := h0 1; simp [zero_pow (Fact.out : p.Prime).ne_zero] at h1

/-- Non-vacuity witness for restricted vs. non-restricted `LieIdeal`s on `Polynomial R`. -/
theorem LieIdeal.exists_pMap_mem_and_not_pMap_mem (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    let _ := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Polynomial R) p
    (∃ I : LieIdeal R (Polynomial R), ∀ x ∈ I, pMap R p x ∈ I) ∧
      (∃ I : LieIdeal R (Polynomial R), ¬ ∀ x ∈ I, pMap R p x ∈ I) := by
  let _ := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Polynomial R) p
  refine ⟨⟨⊤, fun _ _ ↦ trivial⟩, ⟨{
    carrier := {f | f.coeff p = 0}, zero_mem' := by simp
    add_mem' := fun {f g} hf hg ↦ by simp only [Set.mem_ofPred_eq] at hf hg ⊢; simp [hf, hg]
    smul_mem' := fun c {f} hf ↦ by simp only [Set.mem_ofPred_eq] at hf ⊢; simp [hf]
    lie_mem := fun {g f} _ ↦ by simp [Ring.lie_def, mul_comm] }, fun hI ↦ ?_⟩⟩
  have hX : (X : Polynomial R).coeff p = 0 := by
    simp [Polynomial.coeff_X, (Fact.out : p.Prime).ne_one]
  have hXp : ((X : Polynomial R) ^ p).coeff p = 0 := by
    simpa [TauCeti.RestrictedLieAlgebra.pMap_ofAssociativeAlgebra] using hI X hX
  exact one_ne_zero ((Polynomial.coeff_X_pow_self (R := R) p).symm.trans hXp)

/-- Non-vacuity witness for restricted vs. non-restricted `LieSubalgebra`s on `Polynomial R`. -/
theorem LieSubalgebra.exists_pMap_mem_and_not_pMap_mem (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    let _ := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Polynomial R) p
    (∃ S : LieSubalgebra R (Polynomial R), ∀ x ∈ S, pMap R p x ∈ S) ∧
      (∃ S : LieSubalgebra R (Polynomial R), ¬ ∀ x ∈ S, pMap R p x ∈ S) := by
  let _ := TauCeti.RestrictedLieAlgebra.ofAssociativeAlgebra R (Polynomial R) p
  obtain ⟨⟨I₁, h₁⟩, ⟨I₂, h₂⟩⟩ := LieIdeal.exists_pMap_mem_and_not_pMap_mem p R
  exact ⟨⟨I₁.toLieSubalgebra, h₁⟩, ⟨I₂.toLieSubalgebra, h₂⟩⟩
end SeparationWitnesses

namespace LieAlgebra
section PShift
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [TauCeti.RestrictedLieAlgebra R L p]

private lemma neg_pow_expChar_assoc {A : Type*} [Ring A] [Algebra R A] [ExpChar R p] (a : A) :
    (-a) ^ p = -(a ^ p) := by
  cases ‹ExpChar R p› with
  | zero => simp
  | @prime _ hp _ =>
    rcases hp.eq_two_or_odd' with rfl | hodd
    · symm; rw [← neg_one_smul R (a ^ 2), CharTwo.neg_eq, one_smul, neg_sq]
    · exact Odd.neg_pow hodd a

/-- The **central Frobenius `p`-shift** `ζ_L(x) = ι(x)^p - ι(x^[p]) ∈ U(L)`. -/
noncomputable def pShift (x : L) : UEA R L := ι R x ^ p - ι R (pMap R p x)

/-- Explicit definition of `LieAlgebra.pShift`. -/
theorem pShift_def (x : L) : pShift p R x = ι R x ^ p - ι R (pMap R p x) := (rfl)

@[simp] theorem pShift_zero [ExpChar R p] : pShift p R (0 : L) = 0 := by
  simp [pShift_def, zero_pow (expChar_ne_zero R p)]

/-- Every Frobenius `p`-shift `ζ_L(x)` lies in the center `Z(U(L))`. -/
theorem pShift_mem_center [ExpChar R p] (x : L) :
    pShift p R x ∈ Subalgebra.center R (UEA R L) := by
  have : ExpChar (UEA R L) p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) _) p
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι R L]; intro y
  change ad R (UEA R L) (pShift p R x) (ι R y) = 0
  have had : ad R (UEA R L) (ι R x ^ p) = (ad R (UEA R L) (ι R x)) ^ p := by
    simpa [pow_one] using TauCeti.LieAlgebra.ad_pow_expChar_pow (R := R) p (ι R x) 1
  rw [pShift_def, map_sub, LinearMap.sub_apply, had,
    TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι, ← ad_pMap, ad_apply, ad_apply,
    LieHom.map_lie, sub_self]

/-- Every Frobenius `p`-shift `ζ_L(x)` lies in the augmentation ideal `U⁺(L) = ker ε`. -/
theorem pShift_mem_augmentation [ExpChar R p] (x : L) :
    pShift p R x ∈ TauCeti.HopfIdeal.augmentation R (UEA R L) := by
  rw [← TauCeti.HopfIdeal.mem_toIdeal, pShift_def]
  exact Ideal.sub_mem _ (TauCeti.UniversalEnvelopingAlgebra.pow_ι_mem_augmentation_toIdeal R L x
    (expChar_ne_zero R p)) (TauCeti.HopfIdeal.mem_toIdeal.mpr
      (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L (pMap R p x)))

/-- Comultiplication of `ζ_L(x)` is primitive: `Δ(ζ_L(x)) = ζ_L(x) ⊗ 1 + 1 ⊗ ζ_L(x)`. -/
@[simp] theorem comul_pShift [ExpChar R p] (x : L) :
    Coalgebra.comul (R := R) (pShift p R x) = pShift p R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] pShift p R x := by
  have : ExpChar (UEA R L ⊗[R] UEA R L) p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) _) p
  have hpow : Coalgebra.comul (R := R) (ι R x ^ p) =
      (ι R x ^ p) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (ι R x ^ p) := by
    rw [← Bialgebra.comulAlgHom_apply (R := R), map_pow, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι,
      add_pow_expChar_of_commute p ((Commute.one_right _).tmul (Commute.one_left _))]
    simp [Algebra.TensorProduct.tmul_pow]
  rw [pShift_def, map_sub, hpow, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

/-- Counit of `ζ_L(x)` vanishes: `ε(ζ_L(x)) = 0`. -/
@[simp] theorem counit_pShift [ExpChar R p] (x : L) :
    Coalgebra.counit (R := R) (pShift p R x) = 0 :=
  (TauCeti.HopfIdeal.mem_augmentation R _).mp (pShift_mem_augmentation p R x)

/-- Antipode negates `ζ_L(x)`: `S(ζ_L(x)) = -ζ_L(x)`. -/
@[simp] theorem antipode_pShift [ExpChar R p] (x : L) :
    HopfAlgebra.antipode R (pShift p R x) = -pShift p R x := by
  change antipode R (pShift p R x) = -pShift p R x
  rw [pShift_def, map_sub, antipode_pow, antipode_ι, neg_pow_expChar_assoc p R, antipode_ι]; abel

/-- `p`-semilinearity of the Frobenius `p`-shift: `ζ_L(c • x) = c^p • ζ_L(x)`. -/
@[simp] theorem pShift_smul (c : R) (x : L) : pShift p R (c • x) = (c ^ p) • pShift p R x := by
  rw [pShift_def, map_smul, smul_pow, pMap_smul, map_smul, ← smul_sub, ← pShift_def]

/-- Additivity of the Frobenius `p`-shift: `ζ_L(x + y) = ζ_L(x) + ζ_L(y)`. -/
@[simp] theorem pShift_add [ExpChar R p] (x y : L) :
    pShift p R (x + y) = pShift p R x + pShift p R y := by
  have : ExpChar (UEA R L) p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) _) p
  rw [pShift_def, map_add, TauCeti.LieAlgebra.add_pow_eq_jacobson p, pMap_add, map_add, map_add,
    LieHom.map_jacobson, pShift_def, pShift_def]; abel

@[simp] theorem pShift_neg [ExpChar R p] (x : L) : pShift p R (-x) = -pShift p R x := by
  apply eq_neg_of_add_eq_zero_left; rw [← pShift_add, neg_add_cancel, pShift_zero]

/-- Two-sided ideal `I_χ ◁ U(L)` generated by `{ζ_L(x) - χ(x)^p • 1 | x ∈ L}`. -/
noncomputable def reducedEnvelopingIdeal (χ : Module.Dual R L) : Ideal (UEA R L) :=
  Ideal.span (Set.range fun x ↦ pShift p R x - algebraMap R (UEA R L) (χ x ^ p))

/-- Explicit definition of `LieAlgebra.reducedEnvelopingIdeal`. -/
theorem reducedEnvelopingIdeal_def (χ : Module.Dual R L) : reducedEnvelopingIdeal p R χ =
    Ideal.span (Set.range fun x ↦ pShift p R x - algebraMap R (UEA R L) (χ x ^ p)) := (rfl)

private lemma pShift_sub_algebraMap_mem_center [ExpChar R p] (χ : Module.Dual R L) (x : L) :
    pShift p R x - algebraMap R (UEA R L) (χ x ^ p) ∈ Subalgebra.center R (UEA R L) :=
  (Subalgebra.center R _).sub_mem (pShift_mem_center p R x) (Subalgebra.algebraMap_mem _ _)

/-- `reducedEnvelopingIdeal p R χ` is a two-sided ideal since its generators are central. -/
instance instIsTwoSidedReducedEnvelopingIdeal [ExpChar R p] (χ : Module.Dual R L) :
    (reducedEnvelopingIdeal p R χ).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center fun _ ⟨x, hx⟩ ↦ hx ▸ Semigroup.mem_center_iff.mpr
    (Subalgebra.mem_center_iff.mp (pShift_sub_algebraMap_mem_center p R χ x))

private lemma pShift_sub_algebraMap_mem_reducedEnvelopingIdeal (χ : Module.Dual R L) (x : L) :
    pShift p R x - algebraMap R (UEA R L) (χ x ^ p) ∈ reducedEnvelopingIdeal p R χ :=
  Ideal.subset_span ⟨x, rfl⟩

@[simp] theorem reducedEnvelopingIdeal_zero [ExpChar R p] :
    reducedEnvelopingIdeal p R (0 : Module.Dual R L) = Ideal.span (Set.range (pShift p R)) := by
  simp [reducedEnvelopingIdeal_def, zero_pow (expChar_ne_zero R p)]

variable (L) in
/-- At `χ = 0`, `I_0` forms a bundled Hopf ideal `restrictedHopfIdeal p R L` of `U(L)`. -/
noncomputable def restrictedHopfIdeal [ExpChar R p] : TauCeti.HopfIdeal R (UEA R L) :=
  let S : Set (UEA R L) := Set.range (pShift p R)
  have : (Ideal.span S).IsTwoSided := by rw [← reducedEnvelopingIdeal_zero p R]; infer_instance
  TauCeti.HopfIdeal.ofSpan S (fun _ ⟨x, hx⟩ ↦ by
      subst hx; rw [comul_pShift p R x]
      exact add_mem (Ideal.mem_sup_left
        (Ideal.includeLeft_mem_leftTensorIdeal R _ (Ideal.subset_span ⟨x, rfl⟩)))
        (Ideal.mem_sup_right
          (Ideal.includeRight_mem_rightTensorIdeal R _ (Ideal.subset_span ⟨x, rfl⟩))))
    (fun _ ⟨x, hx⟩ ↦ hx ▸ counit_pShift p R x)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (antipode_pShift p R x).symm ▸ neg_mem (Ideal.subset_span ⟨x, rfl⟩))

@[simp] theorem restrictedHopfIdeal_toIdeal [ExpChar R p] :
    (restrictedHopfIdeal p R L).toIdeal = reducedEnvelopingIdeal p R (0 : Module.Dual R L) := by
  rw [restrictedHopfIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal, reducedEnvelopingIdeal_zero]

/-- `I_0` is a Hopf ideal of `U(L)`. -/
instance instIsHopfIdealReducedEnvelopingIdealZero [ExpChar R p] :
    (reducedEnvelopingIdeal p R (0 : Module.Dual R L)).IsHopfIdeal R := by
  rw [← restrictedHopfIdeal_toIdeal p R]; infer_instance
end PShift
end LieAlgebra

/-- The **Weisfeiler--Kac reduced enveloping algebra** `u_χ(L) = U(L) / I_χ`. -/
abbrev ReducedEnvelopingAlgebra (p : ℕ) (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]
    (χ : Module.Dual R L) : Type (max u v) := UEA R L ⧸ LieAlgebra.reducedEnvelopingIdeal p R χ

namespace ReducedEnvelopingAlgebra
section UniversalProperty
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) (L : Type v) [CommRing R] [ExpChar R p]
  [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p] (χ : Module.Dual R L)

/-- The canonical quotient `R`-algebra homomorphism `U(L) →ₐ[R] u_χ(L)`. -/
noncomputable def mkAlgHom : UEA R L →ₐ[R] ReducedEnvelopingAlgebra p R L χ :=
  Ideal.Quotient.mkₐ R (LieAlgebra.reducedEnvelopingIdeal p R χ)

@[simp] theorem mkAlgHom_apply (u : UEA R L) :
    mkAlgHom p R L χ u = Ideal.Quotient.mk (LieAlgebra.reducedEnvelopingIdeal p R χ) u := (rfl)

/-- Canonical Lie algebra homomorphism `j_χ : L →ₗ⁅R⁆ u_χ(L)`. -/
noncomputable def ι : L →ₗ⁅R⁆ ReducedEnvelopingAlgebra p R L χ :=
  (mkAlgHom p R L χ : UEA R L →ₗ⁅R⁆ _).comp (UniversalEnvelopingAlgebra.ι R)

/-- Explicit quotient-class formula for `ReducedEnvelopingAlgebra.ι`. -/
theorem ι_def (x : L) : ι p R L χ x = Ideal.Quotient.mk
    (LieAlgebra.reducedEnvelopingIdeal p R χ) (UniversalEnvelopingAlgebra.ι R x) := (rfl)

/-- The canonical generator map `j_χ : L →ₗ⁅R⁆ u_χ(L)` is `χ`-reduced. -/
theorem isChiReduced_ι : (ι p R L χ).IsChiReduced p χ := fun x ↦ by
  rw [Algebra.smul_def, mul_one, ← sub_eq_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (LieAlgebra.pShift_sub_algebraMap_mem_reducedEnvelopingIdeal p R χ x)

/-- Defining `p`-power relation `j_χ(x)^p - j_χ(x^[p]) = χ(x)^p • 1` in `u_χ(L)`. -/
theorem ι_pow_sub_ι_pMap (x : L) :
    (ι p R L χ x) ^ p - ι p R L χ (pMap R p x) = (χ x ^ p) • 1 :=
  isChiReduced_ι p R L χ x

/-- At `χ = 0`, `j_0 : L →ₗ⁅R⁆ u_0(L)` is a restricted representation. -/
theorem isRestrictedRep_ι_zero : (ι p R L 0).IsRestrictedRep p :=
  (LieHom.isChiReduced_zero_iff p (expChar_ne_zero R p)).mp (isChiReduced_ι p R L 0)

@[simp] theorem ι_zero_pow (x : L) : (ι p R L 0 x) ^ p = ι p R L 0 (pMap R p x) :=
  isRestrictedRep_ι_zero p R L x

variable {p R L χ}
/-- Algebra homomorphisms out of `u_χ(L)` are determined by their values on `ι`. -/
@[ext] theorem algHom_ext {A : Type w} [Ring A] [Algebra R A]
    {F G : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A}
    (h : ∀ x : L, F (ι p R L χ x) = G (ι p R L χ x)) : F = G := by
  have hcomp : F.comp (mkAlgHom p R L χ) = G.comp (mkAlgHom p R L χ) := hom_ext R (LieHom.ext h)
  ext u; obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u; exact AlgHom.congr_fun hcomp v

/-- Universal lift of a `χ`-reduced Lie homomorphism `f : L →ₗ⁅R⁆ A` to `u_χ(L) →ₐ[R] A`. -/
noncomputable def lift {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A :=
  Ideal.Quotient.liftₐ (LieAlgebra.reducedEnvelopingIdeal p R χ)
    (UniversalEnvelopingAlgebra.lift R f) fun u hu ↦ RingHom.mem_ker.mp <|
      (show LieAlgebra.reducedEnvelopingIdeal p R χ ≤
          RingHom.ker (UniversalEnvelopingAlgebra.lift R f).toRingHom by
        rw [LieAlgebra.reducedEnvelopingIdeal_def, Ideal.span_le]; rintro _ ⟨x, rfl⟩; dsimp only
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          LieAlgebra.pShift_def, map_sub, map_sub, map_pow, lift_ι_apply, lift_ι_apply,
          AlgHom.commutes, hf x, Algebra.smul_def, mul_one, sub_self]) hu

@[simp] theorem lift_mk {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) (u : UEA R L) :
    lift f hf (Ideal.Quotient.mk (LieAlgebra.reducedEnvelopingIdeal p R χ) u) =
      UniversalEnvelopingAlgebra.lift R f u := (rfl)

@[simp] theorem lift_ι {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) (x : L) : lift f hf (ι p R L χ x) = f x := lift_ι_apply R f x

variable (p R L χ) in
/-- **Universal property of `u_χ(L)`**: `R`-algebra homomorphisms `u_χ(L) →ₐ[R] A` correspond
bijectively via precomposition with `j_χ` to `χ`-reduced Lie maps `L →ₗ⁅R⁆ A`. -/
noncomputable def liftEquiv (A : Type w) [Ring A] [Algebra R A] :
    (ReducedEnvelopingAlgebra p R L χ →ₐ[R] A) ≃ {f : L →ₗ⁅R⁆ A // f.IsChiReduced p χ} where
  toFun g := ⟨(g : ReducedEnvelopingAlgebra p R L χ →ₗ⁅R⁆ A).comp (ι p R L χ),
    (isChiReduced_ι p R L χ).comp_algHom p g⟩
  invFun f := lift f.val f.property; left_inv _ := algHom_ext fun x ↦ lift_ι _ _ x
  right_inv f := Subtype.ext (LieHom.ext fun x ↦ lift_ι f.val f.property x)

@[simp] theorem liftEquiv_apply {A : Type w} [Ring A] [Algebra R A]
    (g : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A) (x : L) :
    (liftEquiv p R L χ A g).val x = g (ι p R L χ x) := (rfl)

@[simp] theorem liftEquiv_symm_apply {A : Type w} [Ring A] [Algebra R A]
    (f : {f : L →ₗ⁅R⁆ A // f.IsChiReduced p χ}) :
    (liftEquiv p R L χ A).symm f = lift f.val f.property := (rfl)
end UniversalProperty

section RestrictedHopf
variable (p : ℕ) (R : Type u) (L : Type v) [CommRing R] [ExpChar R p]
  [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- Quotient `R`-Hopf algebra structure on `u_0(L) = U(L) / I_0`. -/
noncomputable instance instHopfAlgebraZero :
    HopfAlgebra R (ReducedEnvelopingAlgebra p R L 0) := inferInstance

/-- The restricted enveloping algebra `u_0(L)` is cocommutative over `R`. -/
noncomputable instance instIsCocommZero :
    Coalgebra.IsCocomm R (ReducedEnvelopingAlgebra p R L 0) :=
  TauCeti.Coalgebra.IsCocomm.of_surjective
    (Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0))
    fun u ↦ Ideal.Quotient.mk_surjective u

@[simp] theorem comul_ι_zero (x : L) :
    Coalgebra.comul (R := R) (ι p R L 0 x) = ι p R L 0 x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι p R L 0 x := by
  let q : UEA R L →ₐc[R] ReducedEnvelopingAlgebra p R L 0 :=
    Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0)
  have hq := CoalgHomClass.map_comp_comul_apply q (UniversalEnvelopingAlgebra.ι R x)
  rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul] at hq; exact hq.symm

@[simp] theorem counit_ι_zero (x : L) : Coalgebra.counit (R := R) (ι p R L 0 x) = 0 := by
  let q : UEA R L →ₐc[R] ReducedEnvelopingAlgebra p R L 0 :=
    Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0)
  change Coalgebra.counit (R := R) (q (UniversalEnvelopingAlgebra.ι R x)) = 0
  rw [CoalgHomClass.counit_comp_apply, TauCeti.UniversalEnvelopingAlgebra.counit_ι]

@[simp] theorem antipode_ι_zero (x : L) :
    HopfAlgebra.antipode R (ι p R L 0 x) = -ι p R L 0 x := by
  rw [ι_def, HopfAlgebra.Quotient.antipode_mk]
  change Ideal.Quotient.mk _ (antipode R (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [antipode_ι, map_neg, ← ι_def]
end RestrictedHopf

section PBW
open TauCeti.UniversalEnvelopingAlgebra
private noncomputable def basisOfSubSupportDegLt {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Module.Basis ι R M) (v : ι → M) (deg : ι → ℕ)
    (hsub : ∀ i, ∀ j ∈ (B.repr (v i - B i)).support, deg j < deg i) : Module.Basis ι R M := by
  classical
  have hspan : ∀ (d : ℕ) (i : ι), deg i < d → B i ∈ Submodule.span R (Set.range v) := fun d ↦ by
    induction d with | zero => intro _ hi; omega | succ d ih =>
      intro i hi; have hdiff : v i - B i ∈ Submodule.span R (Set.range v) := by
        rw [← B.linearCombination_repr (v i - B i), Finsupp.linearCombination_apply, Finsupp.sum]
        exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (ih j (lt_of_lt_of_le (hsub i j hj) (Nat.lt_succ_iff.mp hi)))
      simpa using (Submodule.span R (Set.range v)).sub_mem (Submodule.subset_span ⟨i, rfl⟩) hdiff
  refine Module.Basis.mk (v := v) (linearIndependent_iff.mpr fun c hc ↦ ?_) ?_
  · by_contra hc0; obtain ⟨i, hi_mem, hi_max⟩ := c.support.exists_max_image deg
      (Finsupp.support_nonempty_iff.mpr hc0)
    have h0 : B.repr (Finsupp.linearCombination R v c) i = 0 := by rw [hc, map_zero]; rfl
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_congr rfl (g := fun j ↦ if i = j then c i else 0) fun j hj ↦ by
        have hrepr0 : B.repr (v j - B j) i = 0 := by
          by_contra hnz
          exact not_lt_of_ge (hi_max j hj) (hsub j i (Finsupp.mem_support_iff.mpr hnz))
        rw [map_smul, smul_apply, smul_eq_mul, show v j = (v j - B j) + B j by abel,
          map_add, add_apply, hrepr0, zero_add, Module.Basis.repr_self,
          Finsupp.single_apply]; split_ifs with hij <;> simp [hij],
      Finset.sum_ite_eq c.support i] at h0
    simp only [hi_mem, ↓reduceIte] at h0; exact (Finsupp.mem_support_iff.mp hi_mem) h0
  · rw [← B.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact hspan (deg i + 1) i (Nat.lt_succ_self _)

@[simp] private lemma basisOfSubSupportDegLt_apply {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Module.Basis ι R M) (v : ι → M) (deg : ι → ℕ)
    (hsub : ∀ i, ∀ j ∈ (B.repr (v i - B i)).support, deg j < deg i) (i : ι) :
    basisOfSubSupportDegLt B v deg hsub i = v i := by
  delta basisOfSubSupportDegLt; exact Module.Basis.mk_apply (R := R) (M := M) _ _ i

private noncomputable def restrictExpEquiv (p n : ℕ) [Fact p.Prime] :
    ((Fin n → ℕ) × (Fin n → Fin p)) ≃ (Fin n →₀ ℕ) where
  toFun qc := Finsupp.equivFunOnFinite.symm fun k ↦ p * qc.1 k + (qc.2 k : ℕ)
  invFun d := (fun k ↦ d k / p, fun k ↦ ⟨d k % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩)
  left_inv := fun ⟨q, c⟩ ↦ by
    ext k <;> simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    · rw [Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt (c k).isLt, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (c k).isLt]
  right_inv d := by
    ext k; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; exact Nat.div_add_mod (d k) p

private noncomputable def modifiedMonomial {p n : ℕ} {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (qc : (Fin n → ℕ) × (Fin n → Fin p)) : UEA R L :=
  ((List.finRange n).map fun k ↦ z k ^ qc.1 k).prod *
    ((List.finRange n).map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod

private noncomputable def modifiedPBWBasis {p n : ℕ} [Fact p.Prime] {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1) :
    Module.Basis ((Fin n → ℕ) × (Fin n → Fin p)) R (UEA R L) :=
  basisOfSubSupportDegLt (b.pbwBasis.reindex (restrictExpEquiv p n).symm)
    (modifiedMonomial b z) (fun qc ↦ (restrictExpEquiv p n qc).degree) fun qc _ hmem ↦ by
      have hp : p.Prime := Fact.out
      have hcomm : ∀ l : List (Fin n), (l.map fun k ↦ z k ^ qc.1 k).prod *
          (l.map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod =
          (l.map fun k ↦
            z k ^ qc.1 k * UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod := fun l ↦ by
        induction l with | nil => simp | cons k l ih =>
          simp only [List.map_cons, List.prod_cons]
          have hzc : (l.map fun j ↦ z j ^ qc.1 j).prod ∈ Subalgebra.center R (UEA R L) :=
            list_prod_mem fun _ hu ↦ by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact pow_mem (hz_center j) _
          rw [mul_assoc, ← mul_assoc ((l.map _).prod),
            (Subalgebra.mem_center_iff.mp hzc _).symm, mul_assoc, ih, ← mul_assoc]
      have hz_mem (k : Fin n) : z k ∈ pbwFiltration R L p := by
        simpa using Submodule.add_mem _ (pbwFiltration_mono R L hp.one_lt.le (hz_lead k))
          (ι_pow_mem_pbwFiltration R L (b k) p)
      have hdiff : modifiedMonomial b z qc - b.pbwBasis (restrictExpEquiv p n qc) ∈
          pbwFiltrationPrevious R L (restrictExpEquiv p n qc).degree := by
        simp only [restrictExpEquiv, Equiv.coe_fn_mk]
        rw [modifiedMonomial, hcomm (List.finRange n), b.pbwBasis_eq_prod_pow_fin,
          Finsupp.degree_eq_sum]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
          Fin.sum_univ_def]
        refine prod_map_sub_prod_map_mem_pbwFiltrationPrevious R L (List.finRange n) (fun k _ ↦
          mul_mem_pbwFiltration R L
            (by simpa [Nat.mul_comm] using pow_mem_pbwFiltration R L (hz_mem k) (qc.1 k))
            (ι_pow_mem_pbwFiltration R L (b k) (qc.2 k : ℕ))) fun k _ ↦ ?_
        rw [pow_add, ← sub_mul]
        have h2 : z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈
            pbwFiltrationPrevious R L p := by
          have hprev : pbwFiltrationPrevious R L p = pbwFiltration R L (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hp.one_lt.le, pbwFiltrationPrevious_succ]
          rw [hprev]; exact pbwFiltration_mono R L (by have := hp.two_le; omega) (hz_lead k)
        exact mul_mem_pbwFiltrationPrevious_left R L (by
          simpa [pow_mul, Nat.mul_comm] using prod_map_sub_prod_map_mem_pbwFiltrationPrevious R L
            (List.replicate (qc.1 k) ()) (f := fun _ ↦ z k)
            (g := fun _ ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ p)
            (n := fun _ ↦ p) (fun _ _ ↦ hz_mem k) (fun _ _ ↦ h2))
          (ι_pow_mem_pbwFiltration R L (b k) (qc.2 k : ℕ))
      cases hdeg : (restrictExpEquiv p n qc).degree with
      | zero =>
        rw [hdeg, pbwFiltrationPrevious_zero, Submodule.mem_bot] at hdiff; simp [hdiff] at hmem
      | succ m =>
        rw [hdeg, pbwFiltrationPrevious_succ, b.mem_pbwFiltration_iff_pbwBasis_repr] at hdiff
        exact Nat.lt_succ_of_le (hdiff _ (by simpa using hmem))

@[simp] private lemma modifiedPBWBasis_apply {p n : ℕ} [Fact p.Prime] {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1)
    (qc : (Fin n → ℕ) × (Fin n → Fin p)) :
    modifiedPBWBasis b z hz_center hz_lead qc = modifiedMonomial b z qc :=
  basisOfSubSupportDegLt_apply _ _ _ _ qc

private lemma z_mul_modifiedMonomial {p n : ℕ} {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (k : Fin n) (q : Fin n → ℕ) (c : Fin n → Fin p) : z k * modifiedMonomial b z (q, c) =
      modifiedMonomial b z (q + (Pi.single k 1 : Fin n → ℕ), c) := by
  simp only [modifiedMonomial, ← mul_assoc]; congr 1
  have haux : ∀ l : List (Fin n), k ∈ l → l.Nodup → z k * (l.map fun j ↦ z j ^ q j).prod =
      (l.map fun j ↦ z j ^ (q j + (Pi.single k 1 : Fin n → ℕ) j)).prod := fun l hkl hnd ↦ by
    induction l with | nil => cases hkl | cons j l ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hkl with hjk_eq | hkl'
      · subst hjk_eq
        have hrest : (l.map fun i ↦ z i ^ (q i + (Pi.single k 1 : Fin n → ℕ) i)).prod =
            (l.map fun i ↦ z i ^ q i).prod :=
          congrArg List.prod (List.map_congr_left fun i hi ↦ by
            simp [Pi.single_eq_of_ne fun h : i = k ↦ hnd.1 (h ▸ hi)])
        rw [hrest, Pi.single_eq_same, pow_succ', ← mul_assoc]
      · rw [← mul_assoc, Subalgebra.mem_center_iff.mp (pow_mem (hz_center j) (q j)) (z k),
          mul_assoc, ih hkl' hnd.2, Pi.single_eq_of_ne fun h : j = k ↦ hnd.1 (h ▸ hkl'), add_zero]
  exact haux (List.finRange n) (List.mem_finRange k) (List.nodup_finRange n)

private lemma span_range_z_eq_span_modifiedPBWBasis_ne_zero {p n : ℕ} [Fact p.Prime] {R : Type u}
    {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L)
    (z : Fin n → UEA R L) (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1) :
    (Ideal.span (Set.range z)).restrictScalars R =
      Submodule.span R (modifiedPBWBasis (p := p) b z hz_center hz_lead '' {qc | qc.1 ≠ 0}) := by
  let M := modifiedPBWBasis (p := p) b z hz_center hz_lead
  let S : Submodule R (UEA R L) := Submodule.span R (M '' {qc | qc.1 ≠ 0})
  have mul_z_mem (u : UEA R L) (k : Fin n) : u * z k ∈ S := by
    have hu : u ∈ Submodule.span R (Set.range M) := M.span_eq.symm ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨q, c⟩, rfl⟩ := hx; rw [Subalgebra.mem_center_iff.mp (hz_center k) (M (q, c)),
        modifiedPBWBasis_apply, z_mul_modifiedMonomial b z hz_center k q c,
        ← modifiedPBWBasis_apply b z hz_center hz_lead]
      exact Submodule.subset_span
        ⟨(q + Pi.single k 1, c), fun h0 ↦ by have := congrFun h0 k; simp at this, rfl⟩
    | zero => simp | add _ _ _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul c _ _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Submodule.restrictScalars_mem, Ideal.mem_span_range_iff_exists_fun] at hu
    obtain ⟨f, rfl⟩ := hu; exact S.sum_mem fun k _ ↦ mul_z_mem (f k) k
  · rintro _ ⟨⟨q, c⟩, hq, rfl⟩
    have hex : ∃ k : Fin n, 0 < q k := by
      by_contra h; push Not at h; exact hq (funext fun k ↦ Nat.eq_zero_of_le_zero (h k))
    obtain ⟨k, hk⟩ := hex; let q' : Fin n → ℕ := Function.update q k (q k - 1)
    have hq' : q' + Pi.single k 1 = q := funext fun j ↦ by
      by_cases hjk : j = k; · subst hjk; simp [q']; omega
      · simp [q', hjk]
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, modifiedPBWBasis_apply, ← hq',
      ← z_mul_modifiedMonomial b z hz_center k q' c, ← Subalgebra.mem_center_iff.mp (hz_center k)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- For a finite `R`-basis `b`, `I_χ` is generated by the `n` shifts `ζ_L(b_k) - χ(b_k)^p • 1`. -/
theorem _root_.LieAlgebra.reducedEnvelopingIdeal_eq_span_basis (p : ℕ) {R : Type u} {L : Type v}
    [CommRing R] [ExpChar R p] [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]
    {n : ℕ} (b : Module.Basis (Fin n) R L) (χ : Module.Dual R L) :
    LieAlgebra.reducedEnvelopingIdeal p R χ = Ideal.span (Set.range fun k : Fin n ↦
      LieAlgebra.pShift p R (b k) - algebraMap R (UEA R L) (χ (b k) ^ p)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨k, hk⟩ ↦
    hk ▸ LieAlgebra.pShift_sub_algebraMap_mem_reducedEnvelopingIdeal p R χ (b k))
  rw [LieAlgebra.reducedEnvelopingIdeal_def, Ideal.span_le]; rintro _ ⟨x, rfl⟩
  let φ : L → UEA R L := fun y ↦ LieAlgebra.pShift p R y - algebraMap R (UEA R L) (χ y ^ p)
  have hφ_add (y₁ y₂ : L) : φ (y₁ + y₂) = φ y₁ + φ y₂ := by
    simp only [φ, LieAlgebra.pShift_add, map_add, add_pow_expChar]; abel
  have hφ_smul (r : R) (y : L) : φ (r • y) = (r ^ p) • φ y := by
    simp only [φ, LieAlgebra.pShift_smul, map_smul, smul_eq_mul, mul_pow, map_mul,
      Algebra.smul_def, mul_sub]
  have hφ_sum : ∀ (s : Finset (Fin n)) (c : Fin n → R),
      φ (∑ k ∈ s, c k • b k) = ∑ k ∈ s, (c k ^ p) • φ (b k) := by
    classical intro s c; induction s using Finset.induction_on with
    | empty => simp [φ, zero_pow (expChar_ne_zero R p)]
    | insert k s hks ih => rw [Finset.sum_insert hks, hφ_add, hφ_smul, ih, Finset.sum_insert hks]
  change φ x ∈ _; rw [← b.sum_repr x, hφ_sum]; refine Ideal.sum_mem _ fun k _ ↦ ?_
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

variable (p : ℕ) {R : Type u} {L : Type v} [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- **Restricted Poincaré--Birkhoff--Witt basis**: for an `R`-basis `b` of `L` indexed by `Fin n`,
the `p`-bounded ordered monomials `∏ j_χ(b_k)^{c_k}` (`c : Fin n → Fin p`) form an `R`-basis of
`u_χ(L)`. -/
noncomputable def pbwBasis {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L) :
    Module.Basis (Fin n → Fin p) R (ReducedEnvelopingAlgebra p R L χ) := by
  classical
  let z (k : Fin n) := LieAlgebra.pShift p R (b k) - algebraMap R (UEA R L) (χ (b k) ^ p)
  have hz_center (k) := LieAlgebra.pShift_sub_algebraMap_mem_center p R χ (b k)
  have hz_lead (k : Fin n) :
      z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1 := by
    rw [show z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p =
      -(UniversalEnvelopingAlgebra.ι R (pMap R p (b k)) +
        algebraMap R _ (χ (b k) ^ p)) by simp only [z, LieAlgebra.pShift_def]; abel]
    exact neg_mem (add_mem (ι_mem_pbwFiltration_one R L _) (algebraMap_mem_pbwFiltration R L _ 1))
  let M := modifiedPBWBasis (p := p) b z hz_center hz_lead
  let qmap := (mkAlgHom p R L χ).toLinearMap
  let emb : (Fin n → Fin p) → (Fin n → ℕ) × (Fin n → Fin p) := fun c ↦ (0, c)
  have hker : LinearMap.ker qmap = Submodule.span R (M '' {qc | qc.1 ≠ 0}) := by
    rw [← span_range_z_eq_span_modifiedPBWBasis_ne_zero b z hz_center hz_lead,
      ← LieAlgebra.reducedEnvelopingIdeal_eq_span_basis p b χ]
    ext u; simp [qmap, Ideal.Quotient.eq_zero_iff_mem]
  have hrange : Set.range (M ∘ emb) = M '' {qc | qc.1 = 0} := by
    ext u; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq,
      Prod.exists]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨0, c, rfl, hc⟩, fun ⟨q0, c, hq0, hc⟩ ↦ ⟨c, by subst hq0; exact hc⟩⟩
  have hsurj : Function.Surjective qmap := fun u ↦ Ideal.Quotient.mk_surjective u
  refine Module.Basis.mk
    ((M.linearIndependent.comp emb fun _ _ h ↦ (Prod.mk.inj h).2).map <| by
      rw [hker, hrange]
      exact M.linearIndependent.disjoint_span_image
        (Set.disjoint_left.mpr fun _ h0 hne ↦ hne h0)) ?_
  rw [← LinearMap.range_eq_top.mpr hsurj, ← Submodule.map_top, ← M.span_eq,
    Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨⟨q, c⟩, rfl⟩, rfl⟩
  by_cases hq : q = 0; · subst hq; exact Submodule.subset_span ⟨c, rfl⟩
  · rw [LinearMap.mem_ker.mp (hker.symm ▸ Submodule.subset_span ⟨(q, c), hq, rfl⟩)]
    exact zero_mem _

section Apply
attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] theorem pbwBasis_apply {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L)
    (c : Fin n → Fin p) : pbwBasis p χ b c =
      ((List.finRange n).map fun k ↦ ι p R L χ (b k) ^ (c k : ℕ)).prod := by
  delta pbwBasis; rw [Module.Basis.mk_apply]
  simp only [Function.comp_apply, modifiedPBWBasis_apply, modifiedMonomial, Pi.zero_apply, pow_zero,
    List.map_const', List.prod_replicate, one_pow, one_mul]
  change mkAlgHom p R L χ
    (((List.finRange n).map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (c k : ℕ)).prod) = _
  rw [map_list_prod]; congr 1; simp only [List.map_map, Function.comp_def, map_pow]; rfl

/-- Evaluating `pbwBasis` at the zero exponent tuple gives `1 ∈ u_χ(L)`. -/
theorem pbwBasis_zero {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L) :
    pbwBasis p χ b 0 = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; simp [pbwBasis_apply]

/-- When `L` is finitely generated and free over `R`, `u_χ(L)` is a free `R`-module. -/
instance instModuleFree [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Module.Free R (ReducedEnvelopingAlgebra p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (ReducedEnvelopingAlgebra p R L χ); infer_instance
  · exact Module.Free.of_basis (pbwBasis p χ (Module.finBasis R L))

/-- When `L` is finitely generated and free over `R`, `u_χ(L)` is module-finite over `R`. -/
instance instModuleFinite [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Module.Finite R (ReducedEnvelopingAlgebra p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (ReducedEnvelopingAlgebra p R L χ); infer_instance
  · exact Module.Finite.of_basis (pbwBasis p χ (Module.finBasis R L))

/-- **Exact rank `p^n` of `u_χ(L)`**: over a nontrivial ring `R` of characteristic `p`, `finrank R
u_χ(L) = p ^ finrank R L` for every finite free restricted Lie algebra `L`. -/
@[simp] theorem finrank_eq [Nontrivial R] [Module.Free R L] [Module.Finite R L]
    (χ : Module.Dual R L) :
    Module.finrank R (ReducedEnvelopingAlgebra p R L χ) = p ^ Module.finrank R L := by
  rw [Module.finrank_eq_card_basis (pbwBasis p χ (Module.finBasis R L)), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- When `L` is finitely generated and free over `R`, `j_χ : L →ₗ⁅R⁆ u_χ(L)` is injective. -/
theorem ι_injective [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Function.Injective (ι p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton L := Module.subsingleton R L; exact Function.injective_of_subsingleton _
  · classical
    let b := Module.finBasis R L; have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
    let s1 : Fin (Module.finrank R L) → Fin (Module.finrank R L) → Fin p :=
      fun k ↦ Pi.single k ⟨1, hp.one_lt⟩
    have hsingle (k) : pbwBasis p χ b (s1 k) = ι p R L χ (b k) := by
      rw [pbwBasis_apply, List.prod_map_eq_pow_single k _ fun j hj _ ↦ by simp [s1, hj]]
      simp [s1, (List.nodup_finRange _).count, List.mem_finRange]
    have hinj : Function.Injective s1 := fun k₁ k₂ h ↦ by
      by_contra hk; have h1 := congrFun h k₁
      simp only [s1, Pi.single_eq_same, Pi.single_eq_of_ne hk, Fin.ext_iff] at h1
      exact Nat.one_ne_zero h1
    exact LinearMap.injective_of_linearIndependent (f := (ι p R L χ).toLinearMap) b.span_eq <| by
      simpa only [Function.comp_def, LieHom.coe_toLinearMap, hsingle] using
        (pbwBasis p χ b).linearIndependent.comp _ hinj
end Apply
end PBW
end ReducedEnvelopingAlgebra

namespace LieAlgebra
section RestrictedAdo
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [TauCeti.RestrictedLieAlgebra R L p]

/-- **Jacobson's restricted Ado theorem**: every finite free restricted Lie algebra `L` over `R`
admits a faithful restricted representation on a finite free `R`-module of rank `p ^ finrank R L`
(when `R` is nontrivial). -/
theorem exists_faithful_restricted_representation [Module.Free R L] [Module.Finite R L] :
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Free R M)
      (_ : Module.Finite R M) (ρ : L →ₗ⁅R⁆ Module.End R M),
      Function.Injective ρ ∧ ρ.IsRestrictedRep p ∧
        (Nontrivial R → Module.finrank R M = p ^ Module.finrank R L) := by
  refine ⟨ReducedEnvelopingAlgebra p R L 0, inferInstance, inferInstance, inferInstance,
    inferInstance, LieHom.leftRegularRep (ReducedEnvelopingAlgebra.ι p R L 0),
    (LieHom.leftRegularRep_injective_iff _).mpr (ReducedEnvelopingAlgebra.ι_injective p 0),
    fun x ↦ LinearMap.ext fun u ↦ ?_, fun _ ↦ ReducedEnvelopingAlgebra.finrank_eq p 0⟩
  have hpow : ∀ m : ℕ, ((LieHom.leftRegularRep (ReducedEnvelopingAlgebra.ι p R L 0) x) ^ m) u =
      (ReducedEnvelopingAlgebra.ι p R L 0 x) ^ m * u := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LieHom.leftRegularRep_apply, pow_succ', mul_assoc]
  rw [hpow p, LieHom.leftRegularRep_apply, ReducedEnvelopingAlgebra.ι_zero_pow]
end RestrictedAdo
end LieAlgebra
end
