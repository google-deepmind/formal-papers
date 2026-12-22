/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.EndomorphismOrder
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.RationalDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative

/-!
# Galois-descended Vélu quotients and ideal kernels

This module builds Galois-descended Vélu quotients over finite fields and constructs the
intrinsic `J`-kernel `idealKernel W hπ J` together with the `J`-quotient isogeny
`exists_idealQuotient` preserving the Frobenius trace and quadratic endomorphism order.
-/

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.GlobalNumberFields NumberField
open scoped WeierstrassCurve NumberField Finset nonZeroDivisors

namespace TauCeti.IdealQuotient

/-! ### Section 1: Separability and Galois-descended Vélu quotients -/

section GaloisVelu

variable {F : Type*} [Field F]

/-- An isogeny whose degree is not divisible by the prime characteristic `p` is separable. -/
public theorem isSeparable_of_not_dvd_degree {p : ℕ} (hp : p.Prime) [CharP F p]
    {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂) (hndvd : ¬ p ∣ φ.degree) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  have : ExpChar F p := (expChar_prime_iff F hp).mpr inferInstance
  rw [← φ.inseparableDegree_eq_one_iff_isSeparable]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, φ.inseparableDegree = p ^ r :=
    φ.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ p
  have hdvd : φ.inseparableDegree ∣ φ.degree :=
    ⟨φ.separableDegree, by rw [mul_comm, φ.separableDegree_mul_inseparableDegree]⟩
  rw [hr] at hdvd ⊢
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · exact (hndvd ((dvd_pow_self p hrpos.ne').trans hdvd)).elim

/-- The geometric kernel of an `F`-isogeny is stable under `Gal(K/F)`. -/
private theorem galoisStable_ker_map {K : Type*} [Field K] [Algebra F K] [DecidableEq K]
    (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] (ψ : Isogeny W₁.toAffine W₂.toAffine)
    (σ : K ≃ₐ[F] K) (P : (W₁⁄K).toAffine.Point)
    (hP : Affine.Point.equivBaseChangeSelf (W₁.toAffine.map (algebraMap F K)) P ∈
      (ψ.map (algebraMap F K)).ker) :
    Affine.Point.equivBaseChangeSelf (W₁.toAffine.map (algebraMap F K))
      (Multiplicative.toAdd (W₁.pointGaloisAction σ) P) ∈ (ψ.map (algebraMap F K)).ker := by
  rw [Isogeny.mem_ker_iff] at hP ⊢
  rintro _ ⟨z, rfl⟩
  let ψK : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine := ψ.map (algebraMap F K)
  have heq := (Isogeny.galoisConj_eq_iff_fieldPullback_equivariant W₁ W₂ ψK σ).mp
    (Isogeny.galoisConj_map_algebraMap W₁ W₂ ψ σ)
  let zK : (W₂⁄K).toAffine.FunctionField := z
  set z' : (W₂⁄K).toAffine.FunctionField := W₂.functionFieldGaloisAction σ.symm zK
  have hz : W₂.functionFieldGaloisAction σ z' = zK := by
    change (W₂.functionFieldGaloisAction σ * W₂.functionFieldGaloisAction σ.symm) zK = zK
    have hσ : σ * σ.symm = 1 := by ext a; exact σ.apply_symm_apply a
    rw [← map_mul, hσ, map_one]; rfl
  have hfp : ψK.fieldPullback zK = W₁.functionFieldGaloisAction σ (ψK.fieldPullback z') := by
    rw [← hz, heq z']
  change (W₁⁄K).toAffine.translation
      (Affine.Point.equivBaseChangeSelf (W₁⁄K).toAffine
        (Multiplicative.toAdd (W₁.pointGaloisAction σ) P)) (ψK.fieldPullback zK) =
    ψK.fieldPullback zK
  rw [hfp, ← W₁.functionFieldGaloisAction_translation σ P]
  exact congrArg (W₁.functionFieldGaloisAction σ) (hP _ ⟨z', rfl⟩)

/-- Helper: `variableChangeIsogeny 1 h` pulls back `genericX` and `genericY` to themselves. -/
private theorem fieldPullback_variableChangeOne_genericX {K : Type*} [Field K]
    {V₁ V₂ : WeierstrassCurve.Affine K} (h : (1 : VariableChange K) • V₁ = V₂) :
    (variableChangeIsogeny (1 : VariableChange K) h).fieldPullback V₂.genericX = V₁.genericX := by
  rw [Affine.genericX_def, Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, Affine.genericX_def]
  change algebraMap V₁.CoordinateRing V₁.FunctionField
    ((CoordinateRing.variableChangeEquiv (1 : VariableChange K) h).symm
      (AdjoinRoot.of V₂.polynomial Polynomial.X)) = _
  rw [CoordinateRing.variableChangeEquiv_symm_of_X, inv_one]
  simp [VariableChange.one_def]

private theorem fieldPullback_variableChangeOne_genericY {K : Type*} [Field K]
    {V₁ V₂ : WeierstrassCurve.Affine K} (h : (1 : VariableChange K) • V₁ = V₂) :
    (variableChangeIsogeny (1 : VariableChange K) h).fieldPullback V₂.genericY = V₁.genericY := by
  rw [Affine.genericY_def, Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, Affine.genericY_def]
  change algebraMap V₁.CoordinateRing V₁.FunctionField
    ((CoordinateRing.variableChangeEquiv (1 : VariableChange K) h).symm
      (AdjoinRoot.root V₂.polynomial)) = _
  rw [CoordinateRing.variableChangeEquiv_symm_root, inv_one]
  simp [VariableChange.one_def]

/-- **Galois-descended Vélu quotient over a finite field**: a finite `Gal(Kbar/F)`-stable subgroup
`Φ` of `W(Kbar)` is the geometric kernel of a separable `F`-isogeny `ψ : W → V` of degree `#Φ`. -/
public theorem exists_veluDescent [Finite F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (((W⁄(AlgebraicClosure F))⁄(AlgebraicClosure F)).toAffine.Point)) [Finite Φ]
    (hΦ : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
        (P : (W⁄(AlgebraicClosure F)).toAffine.Point),
        Affine.Point.equivBaseChangeSelf _ P ∈ Φ →
        Affine.Point.equivBaseChangeSelf _ (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ Φ) :
    ∃ (V : WeierstrassCurve F) (_ : V.IsElliptic) (ψ : Isogeny W.toAffine V.toAffine),
      ψ.degree = Nat.card Φ ∧
      Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField ∧
      (ψ.map (algebraMap F (AlgebraicClosure F))).ker = Φ := by
  let Kbar := AlgebraicClosure F
  have : IsGalois F Kbar := {}
  obtain ⟨V, hV⟩ := W.exists_baseChange_eq_veluCurve Φ hΦ
  have hVK : (V⁄(AlgebraicClosure F)).IsElliptic :=
    Eq.mpr (congrArg WeierstrassCurve.IsElliptic hV)
      (Affine.isElliptic_veluCurve (W⁄(AlgebraicClosure F)).toAffine Φ)
  have hV_ell : V.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr fun hΔ ↦ ?_⟩
    have hΔK : (V⁄(AlgebraicClosure F)).Δ = 0 := by
      change (V.map (algebraMap F (AlgebraicClosure F))).Δ = 0
      rw [WeierstrassCurve.map_Δ, hΔ, map_zero]
    exact hVK.isUnit.ne_zero hΔK
  let _ := hV_ell
  have hU : (1 : VariableChange Kbar) • (Affine.veluCurve (W⁄Kbar).toAffine Φ).toAffine =
      (V⁄Kbar).toAffine := by
    rw [one_smul]; exact congrArg WeierstrassCurve.toAffine hV.symm
  let ι := variableChangeIsogeny (1 : VariableChange Kbar) hU
  let φ0 := Affine.veluIsogeny (W⁄Kbar).toAffine Φ
  let φ : Isogeny (W⁄Kbar).toAffine (V⁄Kbar).toAffine := ι.comp φ0
  have hφ_X : φ.fieldPullback (V⁄Kbar).toAffine.genericX =
      Affine.veluX (W⁄Kbar).toAffine Φ := by
    rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
      fieldPullback_variableChangeOne_genericX hU, Affine.fieldPullback_veluIsogeny_genericX]
  have hφ_Y : φ.fieldPullback (V⁄Kbar).toAffine.genericY =
      Affine.veluY (W⁄Kbar).toAffine Φ := by
    rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply,
      fieldPullback_variableChangeOne_genericY hU, Affine.fieldPullback_veluIsogeny_genericY]
  have hgal : ∀ (σ : Kbar ≃ₐ[F] Kbar) (z : (V⁄Kbar).toAffine.FunctionField),
      W.functionFieldGaloisAction σ (φ.fieldPullback z) =
        φ.fieldPullback (V.functionFieldGaloisAction σ z) := fun σ z ↦ by
    have hring :
        (W.functionFieldGaloisAction σ).toRingHom.comp φ.fieldPullback.toRingHom =
          φ.fieldPullback.toRingHom.comp (V.functionFieldGaloisAction σ).toRingHom := by
      refine Affine.FunctionField.ringHom_ext (fun a ↦ ?_) ?_ ?_
      · simp
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingEquiv.coe_toRingHom, WeierstrassCurve.functionFieldGaloisAction_genericX, hφ_X]
        exact W.functionFieldGaloisAction_veluX Φ (hΦ σ)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        RingEquiv.coe_toRingHom, WeierstrassCurve.functionFieldGaloisAction_genericY, hφ_Y]
        exact W.functionFieldGaloisAction_veluY Φ (hΦ σ)
    exact RingHom.congr_fun hring z
  obtain ⟨ψ, hψ, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisEquivariant W V φ).mpr hgal
  have hφ_deg : φ.degree = Nat.card Φ := by
    rw [Isogeny.degree_comp, degree_variableChangeIsogeny, one_mul, Affine.degree_veluIsogeny]
  have hψ_deg : ψ.degree = Nat.card Φ := by
    rw [← Isogeny.degree_map ψ (algebraMap F Kbar), hψ]
    exact hφ_deg
  have hι_sep : Algebra.IsSeparable ι.fieldPullback.fieldRange
      (Affine.veluCurve (W⁄Kbar).toAffine Φ).toAffine.FunctionField := by
    rw [← ι.inseparableDegree_eq_one_iff_isSeparable]
    have h := ι.separableDegree_mul_inseparableDegree
    rw [degree_variableChangeIsogeny] at h
    exact (mul_eq_one.mp h).2
  have hφ_sep : Algebra.IsSeparable φ.fieldPullback.fieldRange
      (W⁄Kbar).toAffine.FunctionField :=
    Isogeny.isSeparable_comp ι φ0
  have hψ_sep : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (Isogeny.isSeparable_map_iff ψ (algebraMap F Kbar)).mp (hψ.symm ▸ hφ_sep)
  have hφ_ker : φ.ker = Φ := by
    have hle : Φ ≤ φ.ker := by
      rw [← Affine.ker_veluIsogeny (W⁄Kbar).toAffine Φ]
      exact Isogeny.ker_le_ker_comp ι φ0
    have hcard : Nat.card φ.ker = Nat.card Φ := by
      rw [Isogeny.card_ker_eq_degree, hφ_deg]
    exact (AddSubgroup.eq_of_le_of_card_ge hle hcard.le).symm
  exact ⟨V, hV_ell, ψ, hψ_deg, hψ_sep, hψ ▸ hφ_ker⟩

/-- **Galois-descended factorisation over `F`**: if `ψ₁` is separable and `ker(ψ₁) ≤ ker(ψ₂)`
over `AlgebraicClosure F`, then `ψ₂ = χ ∘ ψ₁` for an `F`-isogeny `χ`. -/
public theorem exists_comp_eq_of_ker_le [Finite F] [DecidableEq (AlgebraicClosure F)]
    {W V₁ V₂ : WeierstrassCurve F} [W.IsElliptic] [V₁.IsElliptic]
    {ψ₁ : Isogeny W.toAffine V₁.toAffine} {ψ₂ : Isogeny W.toAffine V₂.toAffine}
    [Algebra.IsSeparable ψ₁.fieldPullback.fieldRange W.toAffine.FunctionField]
    (hle : (ψ₁.map (algebraMap F (AlgebraicClosure F))).ker ≤
      (ψ₂.map (algebraMap F (AlgebraicClosure F))).ker) :
    ∃ χ : Isogeny V₁.toAffine V₂.toAffine, χ.comp ψ₁ = ψ₂ := by
  let Kbar := AlgebraicClosure F
  have : IsGalois F Kbar := {}
  let ψ₁K : Isogeny (W⁄Kbar).toAffine (V₁⁄Kbar).toAffine := ψ₁.map (algebraMap F Kbar)
  let ψ₂K : Isogeny (W⁄Kbar).toAffine (V₂⁄Kbar).toAffine := ψ₂.map (algebraMap F Kbar)
  have : Algebra.IsSeparable ψ₁K.fieldPullback.fieldRange (W⁄Kbar).toAffine.FunctionField :=
    Isogeny.isSeparable_map ψ₁ (algebraMap F Kbar)
  have hcard : Nat.card ψ₁K.ker = ψ₁K.degree := Isogeny.card_ker_eq_degree ψ₁K
  obtain ⟨χK, hχK, -⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard ψ₂K).mpr hle
  have hfix : ∀ σ : Kbar ≃ₐ[F] Kbar, χK.galoisConj V₁ V₂ σ = χK := fun σ ↦ by
    apply Isogeny.comp_right_injective ψ₁K
    have h1 : (χK.comp ψ₁K).galoisConj W V₂ σ = χK.comp ψ₁K := by
      rw [hχK]; exact Isogeny.galoisConj_map_algebraMap W V₂ ψ₂ σ
    rw [Isogeny.galoisConj_comp, Isogeny.galoisConj_map_algebraMap W V₁ ψ₁ σ] at h1
    exact h1
  obtain ⟨χ, hχ, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisFixed V₁ V₂ χK).mpr hfix
  refine ⟨χ, Hom.ofIsogeny_injective (Hom.map_injective (algebraMap F Kbar) ?_)⟩
  dsimp only
  rw [Hom.ofIsogeny_map, Hom.ofIsogeny_map, Isogeny.comp_map]
  refine congrArg Hom.ofIsogeny ?_
  exact (congrArg (fun f : Isogeny (V₁⁄Kbar).toAffine (V₂⁄Kbar).toAffine ↦
    f.comp ψ₁K) hχ).trans hχK

/-- **Galois-descended uniqueness up to change of variables over `F`**: two separable `F`-isogenies
with the same geometric kernel differ by an `F`-rational `VariableChange`. -/
public theorem exists_variableChange_of_ker_eq [Finite F]
    [DecidableEq (AlgebraicClosure F)]
    {W V₁ V₂ : WeierstrassCurve F} [W.IsElliptic] [V₁.IsElliptic] [V₂.IsElliptic]
    {ψ₁ : Isogeny W.toAffine V₁.toAffine} {ψ₂ : Isogeny W.toAffine V₂.toAffine}
    [Algebra.IsSeparable ψ₁.fieldPullback.fieldRange W.toAffine.FunctionField]
    [Algebra.IsSeparable ψ₂.fieldPullback.fieldRange W.toAffine.FunctionField]
    (hker : (ψ₁.map (algebraMap F (AlgebraicClosure F))).ker =
      (ψ₂.map (algebraMap F (AlgebraicClosure F))).ker) :
    ∃ (C : VariableChange F) (hC : C • V₁.toAffine = V₂.toAffine),
      (variableChangeIsogeny C hC).comp ψ₁ = ψ₂ := by
  let Kbar := AlgebraicClosure F
  obtain ⟨χ, hχ⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ₁) (ψ₂ := ψ₂) hker.le
  have : Algebra.IsSeparable (ψ₁.map (algebraMap F Kbar)).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F Kbar)).FunctionField :=
    Isogeny.isSeparable_map ψ₁ (algebraMap F Kbar)
  have : Algebra.IsSeparable (ψ₂.map (algebraMap F Kbar)).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F Kbar)).FunctionField :=
    Isogeny.isSeparable_map ψ₂ (algebraMap F Kbar)
  have hdeg_eq : ψ₁.degree = ψ₂.degree := by
    rw [← Isogeny.degree_map ψ₁ (algebraMap F Kbar),
      ← Isogeny.degree_map ψ₂ (algebraMap F Kbar),
      ← Isogeny.card_ker_eq_degree, ← Isogeny.card_ker_eq_degree, hker]
  have hχ_deg : χ.degree = 1 := by
    have h := congrArg Isogeny.degree hχ
    rw [Isogeny.degree_comp, hdeg_eq] at h
    exact (mul_eq_right₀ ψ₂.degree_ne_zero).mp h
  obtain ⟨C, hC, rfl⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχ_deg
  exact ⟨C, hC, hχ⟩

end GaloisVelu

/-! ### Section 2: Ideal arithmetic, CRT generators, and ideal quotients -/

section IdealAction

variable {K : Type*} [Field K] [NumberField K]

/-- An ideal `J` of `𝓞 K` comaximal with `(m)` has `Ideal.absNorm J` coprime to `m`. -/
public theorem coprime_absNorm_of_sup_span_natCast_eq_top {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    {m : ℕ} (hcop : J ⊔ Ideal.span {(m : 𝓞 K)} = ⊤) :
    Nat.Coprime (Ideal.absNorm J) m := by
  classical
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqN : q ∣ Ideal.absNorm J := hqdvd.trans (Nat.gcd_dvd_left _ _)
  have hqm : q ∣ m := hqdvd.trans (Nat.gcd_dvd_right _ _)
  have h1 : (1 : 𝓞 K) ∈ J ⊔ Ideal.span {(m : 𝓞 K)} := hcop ▸ Submodule.mem_top
  obtain ⟨j, hj, y, hy, hjy⟩ := Submodule.mem_sup.mp h1
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hy
  have hfin : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  have hcard : Fintype.card (𝓞 K ⧸ J) = Ideal.absNorm J := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_of_ne_bot hJ, Submodule.cardQuot_apply]
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card q (hcard.symm ▸ hqN)
  have hmz : (m : 𝓞 K ⧸ J) * z = 0 := by
    rw [← nsmul_eq_mul]
    obtain ⟨k, rfl⟩ := hqm
    rw [mul_comm, ← smul_smul, ← hz, addOrderOf_nsmul_eq_zero, smul_zero]
  have hmx : (m : 𝓞 K ⧸ J) * Ideal.Quotient.mk J x = 1 := by
    have hqeq := congrArg (Ideal.Quotient.mk J) hjy
    have hj0 : Ideal.Quotient.mk J j = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hj
    rw [map_add, hj0, zero_add, hx, map_mul, map_natCast, map_one] at hqeq
    exact hqeq
  have hz0 : z = 0 := by
    calc z = 1 * z := (one_mul z).symm
      _ = ((m : 𝓞 K ⧸ J) * Ideal.Quotient.mk J x) * z := by rw [hmx]
      _ = Ideal.Quotient.mk J x * ((m : 𝓞 K ⧸ J) * z) := by ring
      _ = 0 := by rw [hmz, mul_zero]
  rw [hz0, addOrderOf_zero] at hz
  exact hq.ne_one hz.symm

/-- Converse: `Nat.Coprime (Ideal.absNorm J) m` implies `J ⊔ (m) = ⊤`. -/
public theorem sup_span_natCast_eq_top_of_coprime_absNorm {J : Ideal (𝓞 K)} {m : ℕ}
    (hcop : Nat.Coprime (Ideal.absNorm J) m) :
    J ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hbez := Nat.gcd_eq_gcd_ab (Ideal.absNorm J) m
  rw [hcop.gcd_eq_one] at hbez
  have hmem : (Ideal.absNorm J : 𝓞 K) * (Nat.gcdA (Ideal.absNorm J) m : 𝓞 K) +
      (m : 𝓞 K) * (Nat.gcdB (Ideal.absNorm J) m : 𝓞 K) ∈ J ⊔ Ideal.span {(m : 𝓞 K)} := by
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_sup_left (J.mul_mem_right _ (Ideal.absNorm_mem J))
    · exact Submodule.mem_sup_right
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have heq : (Ideal.absNorm J : 𝓞 K) * (Nat.gcdA (Ideal.absNorm J) m : 𝓞 K) +
      (m : 𝓞 K) * (Nat.gcdB (Ideal.absNorm J) m : 𝓞 K) = 1 := by
    exact_mod_cast hbez.symm
  rwa [heq] at hmem

/-- **CRT-Bézout generator**: for an order `O`, a nonzero ideal `J` of `𝓞 K` coprime to
`O.conductor`, and any positive modulus `B : ℕ`, there exist `a ∈ O.toRingOfIntegers` (`a ≠ 0`)
and `L : Ideal (𝓞 K)` such that `(a) = J * L` and `L ⊔ (B) = ⊤`. -/
public theorem exists_crt_generator (O : NumberFieldOrder K) {J : Ideal (𝓞 K)}
    (hJ_bot : J ≠ ⊥) (hJ_cond : J ⊔ O.conductor = ⊤) {B : ℕ} (hB : B ≠ 0) :
    ∃ (a : 𝓞 K) (L : Ideal (𝓞 K)),
      a ∈ O.toRingOfIntegers ∧ a ≠ 0 ∧ Ideal.span {a} = J * L ∧
      L ≠ ⊥ ∧ L ⊔ Ideal.span {(B : 𝓞 K)} = ⊤ := by
  classical
  have hJ_mem : J ∈ integralIdealsPrimeTo O.conductorModulus :=
    O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hJ_bot, hJ_cond⟩
  let I : O.integralIdealsAwayConductor := O.integralIdealsAwayConductorEquiv.symm ⟨J, hJ_mem⟩
  have hIJ : (O.integralIdealsAwayConductorEquiv I : Ideal (𝓞 K)) = J :=
    congrArg Subtype.val (O.integralIdealsAwayConductorEquiv.apply_symm_apply ⟨J, hJ_mem⟩)
  let u : (FractionalIdeal O.toSubalgebra⁰ K)ˣ := O.integralIdealsAwayConductorToInvertible I
  let f : O.toSubalgebra →+* 𝓞 K :=
    O.toRingOfIntegers.val.toRingHom.comp O.toRingOfIntegersEquiv.symm.toRingHom
  have hf_coe : ∀ x : O.toSubalgebra, ((f x : 𝓞 K) : K) = (x : K) := fun x ↦ by
    have h1 := O.coe_toRingOfIntegersEquiv (O.toRingOfIntegersEquiv.symm x)
    rw [RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  let 𝔟 : Ideal (𝓞 K) := Ideal.span {(B : 𝓞 K)}
  have h𝔟_bot : 𝔟 ≠ ⊥ := fun h ↦ hB (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
  let 𝔞 : Ideal O.toSubalgebra := 𝔟.comap f
  have hfin_q : Finite (O.toSubalgebra ⧸ 𝔞) := by
    have hfin_b : Finite (𝓞 K ⧸ 𝔟) := Ideal.finiteQuotientOfFreeOfNeBot 𝔟 h𝔟_bot
    let g : O.toSubalgebra ⧸ 𝔞 →+* 𝓞 K ⧸ 𝔟 :=
      Ideal.Quotient.lift 𝔞 ((Ideal.Quotient.mk 𝔟).comp f) fun x hx ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    have hg_inj : Function.Injective g := by
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      dsimp only [g] at hq
      rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hq
      simp only [RingHom.comp_apply] at hq
      rw [Ideal.Quotient.eq] at hq ⊢
      exact Ideal.mem_comap.mpr (by simpa [map_sub] using hq)
    exact Finite.of_injective g hg_inj
  have hmax : {P : Ideal O.toSubalgebra | P.IsMaximal ∧ 𝔞 ≤ P}.Finite := by
    have hfin_id : Finite (Ideal (O.toSubalgebra ⧸ 𝔞)) :=
      Finite.of_injective (fun I : Ideal (O.toSubalgebra ⧸ 𝔞) ↦ (I : Set (O.toSubalgebra ⧸ 𝔞)))
        SetLike.coe_injective
    refine Set.Finite.of_finite_image (f := Ideal.map (Ideal.Quotient.mk 𝔞))
      (Set.toFinite _) ?_
    intro P₁ hP₁ P₂ hP₂ heq
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk 𝔞)) heq
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    change P₁ ⊔ RingHom.ker (Ideal.Quotient.mk 𝔞) = P₂ ⊔ RingHom.ker (Ideal.Quotient.mk 𝔞) at h1
    rw [Ideal.mk_ker, sup_eq_left.mpr hP₁.2, sup_eq_left.mpr hP₂.2] at h1
    exact h1
  obtain ⟨aK, haK0, M, hM, hMcop⟩ :=
    FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top u⁻¹ hmax
  let I' : Ideal O.toSubalgebra := I.val.map O.toRingOfIntegersEquiv.toRingHom
  have hu_coe : (u : FractionalIdeal O.toSubalgebra⁰ K) =
      (I' : FractionalIdeal O.toSubalgebra⁰ K) :=
    O.coe_integralIdealsAwayConductorToInvertible_apply I
  have hMI_frac : ((M * I' : Ideal O.toSubalgebra) : FractionalIdeal O.toSubalgebra⁰ K) =
      FractionalIdeal.spanSingleton O.toSubalgebra⁰ aK := by
    rw [FractionalIdeal.coeIdeal_mul, ← hu_coe, hM, mul_assoc]
    have hinv : ((↑u⁻¹ : FractionalIdeal O.toSubalgebra⁰ K) *
        (u : FractionalIdeal O.toSubalgebra⁰ K)) = 1 := by
      change ((u⁻¹ * u : (FractionalIdeal O.toSubalgebra⁰ K)ˣ) :
        FractionalIdeal O.toSubalgebra⁰ K) = 1
      rw [inv_mul_cancel, Units.val_one]
    rw [hinv, mul_one]
  have haK_mem : aK ∈ (1 : FractionalIdeal O.toSubalgebra⁰ K) := by
    have hle : FractionalIdeal.spanSingleton O.toSubalgebra⁰ aK ≤ 1 := by
      rw [← hMI_frac]; exact FractionalIdeal.coeIdeal_le_one
    exact hle (FractionalIdeal.mem_spanSingleton_self O.toSubalgebra⁰ aK)
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp haK_mem
  have hMI_eq : Ideal.span {a₀} = M * I' := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [FractionalIdeal.coeIdeal_span_singleton, ha₀, ← hMI_frac]
  let a : 𝓞 K := f a₀
  let L : Ideal (𝓞 K) := M.map f
  have ha_mem : a ∈ O.toRingOfIntegers := (O.toRingOfIntegersEquiv.symm a₀).property
  have ha_ne : a ≠ 0 := fun h ↦ haK0 <| by
    have ha₀_val : (algebraMap O.toSubalgebra K) a₀ = (a₀ : K) := rfl
    have hfa : f a₀ = 0 := h
    rw [← ha₀, ha₀_val, ← hf_coe a₀, hfa]; rfl
  have hI'_map : I'.map f = J := by
    rw [Ideal.map_map]
    have hcomp : f.comp O.toRingOfIntegersEquiv.toRingHom =
        O.toRingOfIntegers.val.toRingHom := by
      ext x; simp [f]
    rw [hcomp]
    simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_apply] using hIJ
  have hspan : Ideal.span {a} = J * L := by
    have h1 := congrArg (Ideal.map f) hMI_eq
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI'_map, mul_comm] at h1
    exact h1
  have hL_bot : L ≠ ⊥ := fun h ↦ by
    rw [h, Submodule.mul_bot] at hspan
    exact ha_ne (Ideal.span_singleton_eq_bot.mp hspan)
  have hL_cop : L ⊔ 𝔟 = ⊤ := by
    have h1 : (M ⊔ 𝔞).map f = ⊤ := by rw [hMcop, Ideal.map_top]
    rw [Ideal.map_sup] at h1
    exact top_unique (h1 ▸ sup_le_sup_left Ideal.map_comap_le L)
  exact ⟨a, L, ha_mem, ha_ne, hspan, hL_bot, hL_cop⟩

/-- Ring equivalence on rings of integers induced by a `ℚ`-algebra equivalence of number fields. -/
@[expose] public def ringOfIntegersEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] (e : K₁ ≃ₐ[ℚ] K₂) : 𝓞 K₁ ≃+* 𝓞 K₂ where
  toFun x := ⟨e x.val, x.property.map (e.toAlgHom.restrictScalars ℤ)⟩
  invFun y := ⟨e.symm y.val, y.property.map (e.symm.toAlgHom.restrictScalars ℤ)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

/-- Ring equivalences preserve `Ideal.absNorm`. -/
public theorem absNorm_map_ringEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] (e : 𝓞 K₁ ≃+* 𝓞 K₂) (J : Ideal (𝓞 K₁)) :
    Ideal.absNorm (J.map e.toRingHom) = Ideal.absNorm J := by
  by_cases hJ : J = ⊥
  · simp [hJ]
  · have hJe : J.map e.toRingHom ≠ ⊥ := fun h ↦ hJ <| by
      have := congrArg (Ideal.map e.symm.toRingHom) h
      simpa [Ideal.map_map] using this
    rw [Ideal.absNorm_of_ne_bot hJe, Ideal.absNorm_of_ne_bot hJ,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv J (J.map e.toRingHom) e rfl).toEquiv).symm

/-- A `ℚ`-algebra equivalence carrying `O₁` onto `O₂` preserves `index` and `discr`. -/
public theorem index_eq_of_order_iff {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] {O₁ : NumberFieldOrder K₁} {O₂ : NumberFieldOrder K₂}
    (e : K₁ ≃ₐ[ℚ] K₂) (hord : ∀ x, x ∈ O₁.toSubalgebra ↔ e x ∈ O₂.toSubalgebra) :
    O₂.index = O₁.index ∧ O₂.discr = O₁.discr := by
  let eO : O₁.toSubalgebra ≃ₐ[ℤ] O₂.toSubalgebra :=
    AlgEquiv.ofLinearEquiv
      { toFun := fun x ↦ ⟨e x, (hord x).mp x.property⟩
        invFun := fun y ↦ ⟨e.symm y, (hord _).mpr (by simp)⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_zsmul _ _ _)
        left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
      (fun _ _ ↦ Subtype.ext (map_mul _ _ _))
  have hdiscrO : O₁.discr = O₂.discr := by
    let b := Module.Free.chooseBasis ℤ O₁.toSubalgebra
    rw [← O₁.discr_eq_discr b, ← O₂.discr_eq_discr (b.map eO.toLinearEquiv)]
    simpa only [Module.Basis.coe_map, AlgEquiv.coe_toLinearEquiv] using
      Algebra.discr_eq_discr_of_algEquiv b eO
  have hdiscrK : NumberField.discr K₁ = NumberField.discr K₂ :=
    NumberField.discr_eq_discr_of_algEquiv K₁ e
  have hidx : O₂.index = O₁.index := by
    have h := hdiscrO
    rw [O₁.discr_eq_index_sq_mul, O₂.discr_eq_index_sq_mul, hdiscrK] at h
    have hsqN : O₁.index ^ 2 = O₂.index ^ 2 := by
      exact_mod_cast mul_right_cancel₀ (NumberField.discr_ne_zero _) h
    exact (Nat.pow_left_injective two_ne_zero hsqN).symm
  exact ⟨hidx, hdiscrO.symm⟩

/-- Transporting a coprime ideal along an order-preserving `ℚ`-algebra equivalence preserves
non-triviality and coprimality to `p * index`. -/
public theorem ideal_map_coprime_prime_index {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] {O₁ : NumberFieldOrder K₁} {O₂ : NumberFieldOrder K₂}
    (e : K₁ ≃ₐ[ℚ] K₂) (hord : ∀ x, x ∈ O₁.toSubalgebra ↔ e x ∈ O₂.toSubalgebra)
    {p : ℕ} {J : Ideal (𝓞 K₁)} (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * O₁.index : ℕ) : 𝓞 K₁)} = ⊤) :
    let eR := ringOfIntegersEquiv e
    J.map eR.toRingHom ≠ ⊥ ∧
      J.map eR.toRingHom ⊔ Ideal.span {((p * O₂.index : ℕ) : 𝓞 K₂)} = ⊤ := by
  intro eR
  refine ⟨fun h ↦ hJ_bot <| by
    have := congrArg (Ideal.map eR.symm.toRingHom) h; simpa [Ideal.map_map] using this, ?_⟩
  rw [(index_eq_of_order_iff e hord).1]
  have h1 := congrArg (Ideal.map eR.toRingHom) hJ_cop
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_top] at h1
  exact h1

/-- For an element `x ∈ 𝓞 K` lying in `O = QuadraticEnd.order hπ`, extract the corresponding
endomorphism of `W`. -/
@[expose] public def homOfOrderElem {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (α : 𝓞 (QuadraticEnd.FractionField hπ))
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) :
    Hom W.toAffine W.toAffine :=
  Classical.choose ((QuadraticEnd.mem_order_iff_exists_hom hπ).mp
    ((NumberFieldOrder.mem_toRingOfIntegers _).mp hα))

@[simp] public theorem toFractionField_homOfOrderElem {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (α : 𝓞 (QuadraticEnd.FractionField hπ))
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) :
    QuadraticEnd.toFractionField hπ (homOfOrderElem hπ α hα) =
      (α : QuadraticEnd.FractionField hπ) :=
  Classical.choose_spec ((QuadraticEnd.mem_order_iff_exists_hom hπ).mp
    ((NumberFieldOrder.mem_toRingOfIntegers _).mp hα))

public theorem homOfOrderElem_ne_zero {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {α : 𝓞 (QuadraticEnd.FractionField hπ)}
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (hα0 : α ≠ 0) :
    homOfOrderElem hπ α hα ≠ 0 := fun h0 ↦ by
  have h := toFractionField_homOfOrderElem hπ α hα
  rw [h0, map_zero] at h
  exact hα0 (RingOfIntegers.coe_eq_zero_iff.mp h.symm)

/-- Extract the underlying `Isogeny` of a nonzero order element `α ∈ O`. -/
@[expose] public def isogenyOfOrderElem {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (α : 𝓞 (QuadraticEnd.FractionField hπ))
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (hα0 : α ≠ 0) :
    Isogeny W.toAffine W.toAffine :=
  Classical.choose ((homOfOrderElem hπ α hα).eq_zero_or_exists_ofIsogeny.resolve_left
    (homOfOrderElem_ne_zero hπ hα hα0))

public theorem ofIsogeny_isogenyOfOrderElem {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (α : 𝓞 (QuadraticEnd.FractionField hπ))
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (hα0 : α ≠ 0) :
    Hom.ofIsogeny (isogenyOfOrderElem hπ α hα hα0) = homOfOrderElem hπ α hα :=
  (Classical.choose_spec ((homOfOrderElem hπ α hα).eq_zero_or_exists_ofIsogeny.resolve_left
    (homOfOrderElem_ne_zero hπ hα hα0))).symm

/-- The degree of `isogenyOfOrderElem hπ α` equals `Ideal.absNorm (Ideal.span {α})`. -/
public theorem degree_isogenyOfOrderElem {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (α : 𝓞 (QuadraticEnd.FractionField hπ))
    (hα : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (hα0 : α ≠ 0) :
    (isogenyOfOrderElem hπ α hα hα0).degree = Ideal.absNorm (Ideal.span {α}) := by
  have hnorm := QuadraticEnd.norm_toFractionField hπ (homOfOrderElem hπ α hα)
  rw [toFractionField_homOfOrderElem, ← ofIsogeny_isogenyOfOrderElem hπ α hα hα0,
    Hom.degree_ofIsogeny, ← Algebra.coe_norm_int α] at hnorm
  have hint : Algebra.norm ℤ α = ((isogenyOfOrderElem hπ α hα hα0).degree : ℤ) := by
    exact_mod_cast hnorm
  rw [Ideal.absNorm_span_singleton, hint, Int.natAbs_natCast]

/-- For a positive natural number `N`, `isogenyOfOrderElem hπ (N : 𝓞 K)` is `[N]`. -/
public theorem isogenyOfOrderElem_natCast {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {N : ℕ} (hN : N ≠ 0) :
    let hN_mem : (N : 𝓞 (QuadraticEnd.FractionField hπ)) ∈
        (QuadraticEnd.order hπ).toRingOfIntegers := Subalgebra.natCast_mem _ N
    let hN_ne : (N : 𝓞 (QuadraticEnd.FractionField hπ)) ≠ 0 := Nat.cast_ne_zero.mpr hN
    isogenyOfOrderElem hπ (N : 𝓞 (QuadraticEnd.FractionField hπ)) hN_mem hN_ne =
      mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN) := by
  intro hN_mem hN_ne
  apply Hom.ofIsogeny_injective
  apply QuadraticEnd.toFractionField_injective hπ
  dsimp only [mulByIntIsogenyOfNeZero]
  rw [ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem, ofIsogeny_mulByIntIsogeny,
    map_zsmul, ← Hom.one_def, map_one, zsmul_eq_mul, mul_one]
  simp

/-- In a finite abelian group `G` of order `N * M` with `Nat.Coprime N M`, the `N`-torsion
subgroup has cardinality `N`. -/
private theorem card_torsion_eq_of_card_mul_coprime {G : Type*} [AddCommGroup G] [Finite G]
    {N M : ℕ} (hcard : Nat.card G = N * M) (hcop : Nat.Coprime N M) :
    Nat.card {x : G // N • x = 0} = N := by
  classical
  have hbez := Nat.gcd_eq_gcd_ab M N
  rw [hcop.symm.gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA M N
  set v : ℤ := Nat.gcdB M N
  have huv : u * (M : ℤ) + v * (N : ℤ) = 1 := by push_cast at hbez; linarith
  let A := {x : G // N • x = 0}
  let B := {x : G // M • x = 0}
  have hNM : ∀ x : G, (N * M) • x = 0 := fun x ↦ hcard ▸ card_nsmul_eq_zero' (x := x)
  let e : G ≃ A × B :=
    { toFun := fun x ↦
        (⟨(u * (M : ℤ)) • x, by
            rw [← natCast_zsmul, smul_smul]
            have : (N : ℤ) * (u * (M : ℤ)) = u * ((N * M : ℕ) : ℤ) := by push_cast; ring
            rw [this, mul_smul, natCast_zsmul, hNM, smul_zero]⟩,
         ⟨(v * (N : ℤ)) • x, by
            rw [← natCast_zsmul, smul_smul]
            have : (M : ℤ) * (v * (N : ℤ)) = v * ((N * M : ℕ) : ℤ) := by push_cast; ring
            rw [this, mul_smul, natCast_zsmul, hNM, smul_zero]⟩)
      invFun := fun p ↦ p.1.val + p.2.val
      left_inv := fun x ↦ by dsimp only; rw [← add_zsmul, huv, one_zsmul]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have haZ : (N : ℤ) • a = 0 := by rwa [natCast_zsmul]
        have hbZ : (M : ℤ) • b = 0 := by rwa [natCast_zsmul]
        have h1 : (u * (M : ℤ)) • (a + b) = a := by
          rw [smul_add, mul_smul u (M : ℤ) b, hbZ, smul_zero, add_zero]
          calc (u * (M : ℤ)) • a
              = (u * (M : ℤ)) • a + (v * (N : ℤ)) • a := by
                rw [mul_smul v (N : ℤ) a, haZ, smul_zero, add_zero]
            _ = (u * (M : ℤ) + v * (N : ℤ)) • a := (add_zsmul a _ _).symm
            _ = a := by rw [huv, one_zsmul]
        have h2 : (v * (N : ℤ)) • (a + b) = b := by
          rw [smul_add, mul_smul v (N : ℤ) a, haZ, smul_zero, zero_add]
          calc (v * (N : ℤ)) • b
              = (u * (M : ℤ)) • b + (v * (N : ℤ)) • b := by
                rw [mul_smul u (M : ℤ) b, hbZ, smul_zero, zero_add]
            _ = (u * (M : ℤ) + v * (N : ℤ)) • b := (add_zsmul b _ _).symm
            _ = b := by rw [huv, one_zsmul]
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2) }
  have hmul : Nat.card A * Nat.card B = N * M := by
    rw [← Nat.card_prod, ← Nat.card_congr e, hcard]
  have hcopA : Nat.Coprime (Nat.card A) M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ Nat.card A := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ M := hqdvd.trans (Nat.gcd_dvd_right _ _)
    let ASub : AddSubgroup G :=
      { carrier := {x : G | N • x = 0}
        zero_mem' := nsmul_zero N
        add_mem' := fun {x y} hx hy ↦ by rw [Set.mem_ofPred_eq, smul_add, hx, hy, add_zero]
        neg_mem' := fun {x} hx ↦ by rw [Set.mem_ofPred_eq, smul_neg, hx, neg_zero] }
    let _ := Fintype.ofFinite ASub
    have hcardASub : Fintype.card ASub = Nat.card A := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.val, x.property⟩
          invFun := fun x ↦ ⟨x.val, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q (hcardASub.symm ▸ hqA)
    have hqN : q ∣ N := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext x.property)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqN hqM)
  have hcopB : Nat.Coprime N (Nat.card B) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqN : q ∣ N := hqdvd.trans (Nat.gcd_dvd_left _ _)
    have hqB : q ∣ Nat.card B := hqdvd.trans (Nat.gcd_dvd_right _ _)
    let BSub : AddSubgroup G :=
      { carrier := {x : G | M • x = 0}
        zero_mem' := nsmul_zero M
        add_mem' := fun {x y} hx hy ↦ by rw [Set.mem_ofPred_eq, smul_add, hx, hy, add_zero]
        neg_mem' := fun {x} hx ↦ by rw [Set.mem_ofPred_eq, smul_neg, hx, neg_zero] }
    let _ := Fintype.ofFinite BSub
    have hcardBSub : Fintype.card BSub = Nat.card B := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.val, x.property⟩
          invFun := fun x ↦ ⟨x.val, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q (hcardBSub.symm ▸ hqB)
    have hqM : q ∣ M := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext x.property)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqN hqM)
  exact Nat.dvd_antisymm
    (hcopA.dvd_of_dvd_mul_right ⟨Nat.card B, hmul.symm⟩)
    (hcopB.dvd_of_dvd_mul_right ⟨M, hmul⟩)

/-- **Intrinsic `J`-kernel** `W[J] = ⋂_{α ∈ J ∩ O, α ≠ 0} ker(φ_α)` over `AlgebraicClosure F`. -/
@[expose] public def idealKernel {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))) :
    AddSubgroup (((W⁄(AlgebraicClosure F))⁄(AlgebraicClosure F)).toAffine.Point) :=
  ⨅ (α : { α : 𝓞 (QuadraticEnd.FractionField hπ) //
      α ∈ J ∧ α ∈ (QuadraticEnd.order hπ).toRingOfIntegers ∧ α ≠ 0 }),
    ((isogenyOfOrderElem hπ α.val α.property.2.1 α.property.2.2).map (algebraMap F
        (AlgebraicClosure F))).ker

/-- If `c * a ∈ O` with `a ∈ O` coprime to `O.index` in a quadratic field, then `c ∈ O`. -/
private theorem mem_toRingOfIntegers_of_mul_mem {O : NumberFieldOrder K}
    (hK : Module.finrank ℚ K = 2) {c a : 𝓞 K}
    (ha_mem : a ∈ O.toRingOfIntegers)
    (ha_cop : Ideal.span {a} ⊔ O.conductor = ⊤)
    (hca : c * a ∈ O.toRingOfIntegers) : c ∈ O.toRingOfIntegers := by
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {a} ⊔ O.conductor := ha_cop ▸ Submodule.mem_top
  obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hu
  rw [NumberFieldOrder.eq_intAddMulOrder_index hK O] at ha_mem hca ⊢
  rw [NumberFieldOrder.conductor_eq_span_index O hK] at ht
  obtain ⟨ka, ya, hya⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp ha_mem
  obtain ⟨kca, yca, hyca⟩ := NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder.mp hca
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ht
  have hka_cop : Nat.Coprime ka.natAbs O.index := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    have hqka : (q : ℤ) ∣ ka := Int.natCast_dvd.mpr (hqdvd.trans (Nat.gcd_dvd_left _ _))
    have hqf : q ∣ O.index := hqdvd.trans (Nat.gcd_dvd_right _ _)
    have hqa : (q : 𝓞 K) ∣ a := by
      rw [hya]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (Nat.cast_dvd_cast hqf) ya)
      obtain ⟨m, hm⟩ := hqka
      exact ⟨(m : 𝓞 K), by exact_mod_cast hm⟩
    have hqt : (q : 𝓞 K) ∣ t := by
      rw [hs]; exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast hqf) s
    have hq1 : (q : 𝓞 K) ∣ 1 := by
      rw [← hut]; exact dvd_add (dvd_trans hqa ⟨r, hr⟩) hqt
    have htop : Ideal.span {(q : 𝓞 K)} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_singleton _))
        (isUnit_of_dvd_one hq1)
    have hnorm := congrArg Ideal.absNorm htop
    have hqcast : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton, hqcast, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank K, hK] at hnorm
    have hqsq : q ^ 2 = 1 := by simpa [Int.natAbs_pow] using hnorm
    exact hq.ne_one (Nat.pow_eq_one.mp hqsq |>.resolve_right two_ne_zero)
  have hbez := Nat.gcd_eq_gcd_ab ka.natAbs O.index
  rw [hka_cop.gcd_eq_one] at hbez
  let inv : ℤ := (if 0 ≤ ka then 1 else -1) * Nat.gcdA ka.natAbs O.index
  have hinv : inv * ka + (Nat.gcdB ka.natAbs O.index) * (O.index : ℤ) = 1 := by
    have habs : (if 0 ≤ ka then (1 : ℤ) else -1) * ka = (ka.natAbs : ℤ) := by
      split_ifs with h
      · rw [one_mul, Int.natAbs_of_nonneg h]
      · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
    calc inv * ka + (Nat.gcdB ka.natAbs O.index) * (O.index : ℤ)
        = (Nat.gcdA ka.natAbs O.index) * ((if 0 ≤ ka then (1 : ℤ) else -1) * ka) +
            (O.index : ℤ) * (Nat.gcdB ka.natAbs O.index) := by dsimp [inv]; ring
      _ = (ka.natAbs : ℤ) * Nat.gcdA ka.natAbs O.index +
            (O.index : ℤ) * Nat.gcdB ka.natAbs O.index := by rw [habs]; ring
      _ = 1 := hbez.symm
  rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
  refine ⟨inv * kca, (inv : 𝓞 K) * yca - (inv : 𝓞 K) * c * ya +
      (Nat.gcdB ka.natAbs O.index : 𝓞 K) * c, ?_⟩
  have hinvO : (inv : 𝓞 K) * (ka : 𝓞 K) + (Nat.gcdB ka.natAbs O.index : 𝓞 K) * (O.index : 𝓞 K) =
      1 := by exact_mod_cast hinv
  have hc_mul : c * (ka : 𝓞 K) + (O.index : 𝓞 K) * (c * ya) =
      (kca : 𝓞 K) + (O.index : 𝓞 K) * yca := by
    calc c * (ka : 𝓞 K) + (O.index : 𝓞 K) * (c * ya)
        = c * ((ka : 𝓞 K) + (O.index : 𝓞 K) * ya) := by ring
      _ = c * a := by rw [← hya]
      _ = (kca : 𝓞 K) + (O.index : 𝓞 K) * yca := hyca
  calc c = c * 1 := (mul_one c).symm
    _ = c * ((inv : 𝓞 K) * (ka : 𝓞 K) + (Nat.gcdB ka.natAbs O.index : 𝓞 K) * (O.index : 𝓞 K)) :=
        by rw [hinvO]
    _ = (inv : 𝓞 K) * (c * (ka : 𝓞 K) + (O.index : 𝓞 K) * (c * ya)) -
          (inv : 𝓞 K) * (O.index : 𝓞 K) * (c * ya) +
          (O.index : 𝓞 K) * ((Nat.gcdB ka.natAbs O.index : 𝓞 K) * c) := by ring
    _ = (inv : 𝓞 K) * ((kca : 𝓞 K) + (O.index : 𝓞 K) * yca) -
          (inv : 𝓞 K) * (O.index : 𝓞 K) * (c * ya) +
          (O.index : 𝓞 K) * ((Nat.gcdB ka.natAbs O.index : 𝓞 K) * c) := by rw [hc_mul]
    _ = ((inv * kca : ℤ) : 𝓞 K) + (O.index : 𝓞 K) *
          ((inv : 𝓞 K) * yca - (inv : 𝓞 K) * c * ya +
            (Nat.gcdB ka.natAbs O.index : 𝓞 K) * c) := by push_cast; ring

/-- **CRT characterization of `idealKernel`**: for any ideal `J` coprime to `p * O.index` and any
CRT generator `a ∈ O` with `(a) = J * L` and `L ⊔ (N * p * O.index) = ⊤` (`N = Ideal.absNorm J`),
`idealKernel W hπ J = ker(φ_a) ⊓ ker([N])`, has cardinality `N`, and is Galois-stable. -/
public theorem idealKernel_eq_inf_crt {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}
    (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    {a : 𝓞 (QuadraticEnd.FractionField hπ)}
    {L : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}
    (ha_mem : a ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (ha0 : a ≠ 0)
    (hspan : Ideal.span {a} = J * L) (hL_bot : L ≠ ⊥)
    (hL_cop : L ⊔ Ideal.span {((Ideal.absNorm J * p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤) :
    let Kbar := AlgebraicClosure F
    let N := Ideal.absNorm J
    let hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
    let Φ := ((isogenyOfOrderElem hπ a ha_mem ha0).map (algebraMap F Kbar)).ker ⊓
      ((mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)).map
        (algebraMap F Kbar)).ker
    idealKernel W hπ J = Φ ∧ Nat.card Φ = N ∧
      ∀ (σ : Kbar ≃ₐ[F] Kbar) (P : (W⁄Kbar).toAffine.Point),
        Affine.Point.equivBaseChangeSelf (W.toAffine.map (algebraMap F Kbar)) P ∈ Φ →
        Affine.Point.equivBaseChangeSelf (W.toAffine.map (algebraMap F Kbar))
          (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ Φ := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let Kbar := AlgebraicClosure F
  let N := Ideal.absNorm J
  have hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
  let φa := isogenyOfOrderElem hπ a ha_mem ha0
  let φN := mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)
  let Φ := (φa.map (algebraMap F Kbar)).ker ⊓ (φN.map (algebraMap F Kbar)).ker
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hN_cop_pf : Nat.Coprime N (p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hJ_bot hJ_cop
  have hM_cop : Nat.Coprime (Ideal.absNorm L) (N * p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hL_bot hL_cop
  have hN_cop_p : Nat.Coprime N p := hN_cop_pf.coprime_mul_right_right
  have hM_cop_Np : Nat.Coprime (Ideal.absNorm L) (N * p) := hM_cop.coprime_mul_right_right
  have hM_cop_N : Nat.Coprime (Ideal.absNorm L) N := hM_cop_Np.coprime_mul_right_right
  have hM_cop_p : Nat.Coprime (Ideal.absNorm L) p := hM_cop_Np.coprime_mul_left_right
  have hφa_deg : φa.degree = N * Ideal.absNorm L := by
    rw [degree_isogenyOfOrderElem, hspan, map_mul]
  have hφa_ndvd : ¬ p ∣ φa.degree := by
    rw [hφa_deg]
    have hcop : Nat.Coprime p (N * Ideal.absNorm L) := (hN_cop_p.mul_left hM_cop_p).symm
    exact fun h ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)
  have hφa_sep : Algebra.IsSeparable φa.fieldPullback.fieldRange W.toAffine.FunctionField :=
    isSeparable_of_not_dvd_degree hp φa hφa_ndvd
  have : Algebra.IsSeparable (φa.map (algebraMap F Kbar)).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F Kbar)).FunctionField :=
    Isogeny.isSeparable_map φa (algebraMap F Kbar)
  have hgal : ∀ (σ : Kbar ≃ₐ[F] Kbar) (P : (W⁄Kbar).toAffine.Point),
      Affine.Point.equivBaseChangeSelf (W.toAffine.map (algebraMap F Kbar)) P ∈ Φ →
      Affine.Point.equivBaseChangeSelf (W.toAffine.map (algebraMap F Kbar))
        (Multiplicative.toAdd (W.pointGaloisAction σ) P) ∈ Φ :=
    fun σ P hP ↦ ⟨galoisStable_ker_map W W φa σ P hP.1, galoisStable_ker_map W W φN σ P hP.2⟩
  have hφa_card : Nat.card (φa.map (algebraMap F Kbar)).ker = N * Ideal.absNorm L := by
    rw [Isogeny.card_ker_eq_degree, Isogeny.degree_map, hφa_deg]
  have hφN_map : φN.map (algebraMap F Kbar) =
      mulByIntIsogenyOfNeZero (W.toAffine.map (algebraMap F Kbar))
        (Int.natCast_ne_zero.mpr hN) := by
    apply Hom.ofIsogeny_injective
    dsimp only [φN, mulByIntIsogenyOfNeZero]
    rw [← Hom.ofIsogeny_map, ofIsogeny_mulByIntIsogeny, ofIsogeny_mulByIntIsogeny]
    simpa [Hom.mapAddHom_apply, Hom.id_map] using
      map_zsmul (Hom.mapAddHom (W₁ := W.toAffine) (W₂ := W.toAffine) (algebraMap F Kbar))
        (N : ℤ) (Hom.id W.toAffine)
  have hΦ_card : Nat.card Φ = N := by
    let e : Φ ≃ {x : (φa.map (algebraMap F Kbar)).ker // N • x = 0} :=
      { toFun := fun P ↦ ⟨⟨P.val, P.property.1⟩, Subtype.ext <| by
          have hP2 : P.val ∈ (φN.map (algebraMap F Kbar)).ker := P.property.2
          rw [hφN_map, mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul] at hP2
          exact hP2⟩
        invFun := fun x ↦ ⟨x.val.val, x.val.property, by
          change x.val.val ∈ (φN.map (algebraMap F Kbar)).ker
          rw [hφN_map, mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul]
          exact congrArg Subtype.val x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    exact card_torsion_eq_of_card_mul_coprime hφa_card hM_cop_N.symm
  have hΦ_eq : idealKernel W hπ J = Φ := by
    refine le_antisymm ?_ ?_
    · refine le_inf ?_ ?_
      · have haJ : a ∈ J := (hspan ▸ Ideal.mul_le_left) (Ideal.subset_span (Set.mem_singleton a))
        exact iInf_le (fun α : { α : 𝓞 K // α ∈ J ∧ α ∈ O.toRingOfIntegers ∧ α ≠ 0 } ↦
            ((isogenyOfOrderElem hπ α.val α.property.2.1 α.property.2.2).map
                (algebraMap F Kbar)).ker)
          ⟨a, haJ, ha_mem, ha0⟩
      · have hN_mem : (N : 𝓞 K) ∈ O.toRingOfIntegers := Subalgebra.natCast_mem _ N
        have hN_ne : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
        have h := iInf_le (fun α : { α : 𝓞 K // α ∈ J ∧ α ∈ O.toRingOfIntegers ∧ α ≠ 0 } ↦
            ((isogenyOfOrderElem hπ α.val α.property.2.1 α.property.2.2).map
                (algebraMap F Kbar)).ker)
          ⟨(N : 𝓞 K), Ideal.absNorm_mem J, hN_mem, hN_ne⟩
        dsimp only at h
        rw [isogenyOfOrderElem_natCast hπ hN] at h
        exact h
    · have hfinΦ : Finite ↥Φ := by
        let emb : ↥Φ → ↥(φa.map (algebraMap F Kbar)).ker := fun x ↦ ⟨x.val, x.property.1⟩
        have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Subtype.ext (by simpa [emb] using h)
        exact @Finite.of_injective _ _ (Isogeny.finite_ker (φa.map (algebraMap F Kbar))) emb hemb
      obtain ⟨V, hV, ψ, -, hψ_sep, hψ_ker⟩ := @exists_veluDescent F _ _ _ W _ Φ hfinΦ hgal
      let _ := hV; let _ := hψ_sep
      obtain ⟨g1, hg1⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ) (ψ₂ := φa) (hψ_ker.symm ▸ inf_le_left)
      obtain ⟨g2, hg2⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ) (ψ₂ := φN) (hψ_ker.symm ▸ inf_le_right)
      have ha_cond : Ideal.span {a} ⊔ O.conductor = ⊤ := by
        rw [O.conductor_eq_span_index hK2]
        have hN_cop_f : Nat.Coprime N O.index := hN_cop_pf.coprime_mul_left_right
        have hM_cop_f : Nat.Coprime (Ideal.absNorm L) O.index := hM_cop.coprime_mul_left_right
        exact sup_span_natCast_eq_top_of_coprime_absNorm
          (by rw [hspan, map_mul]; exact hN_cop_f.mul_left hM_cop_f)
      refine le_iInf fun ⟨α, hαJ, hαO, hα0⟩ ↦ ?_
      have h1 : (1 : 𝓞 K) ∈ L ⊔ Ideal.span {((N * p * O.index : ℕ) : 𝓞 K)} :=
        hL_cop ▸ Submodule.mem_top
      obtain ⟨r, hrL, w, hw, hrw⟩ := Submodule.mem_sup.mp h1
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.mul_mem_mul hαJ hrL)
      have hca_eq : c * a = α - α * ((N * p * O.index : ℕ) : 𝓞 K) * s := by
        have hmul := congrArg (fun z : 𝓞 K ↦ α * z) hrw
        rw [mul_add, mul_one, hc, hs] at hmul
        linear_combination hmul
      have hterm_cond : α * ((N * p * O.index : ℕ) : 𝓞 K) * s ∈ O.conductor := by
        rw [O.conductor_eq_span_index hK2, Ideal.mem_span_singleton]
        exact ⟨α * ((N * p : ℕ) : 𝓞 K) * s, by push_cast; ring⟩
      have hc_O : c ∈ O.toRingOfIntegers :=
        mem_toRingOfIntegers_of_mul_mem hK2 ha_mem ha_cond
          (hca_eq ▸ sub_mem hαO (O.conductor_le_toRingOfIntegers hterm_cond))
      let d : 𝓞 K := α * ((p * O.index : ℕ) : 𝓞 K) * s
      have hd_O : d ∈ O.toRingOfIntegers := by
        have hd_cond : d ∈ O.conductor := by
          rw [O.conductor_eq_span_index hK2, Ideal.mem_span_singleton]
          exact ⟨α * (p : 𝓞 K) * s, by dsimp [d]; push_cast; ring⟩
        exact O.conductor_le_toRingOfIntegers hd_cond
      have hα_lin : α = c * a + d * (N : 𝓞 K) := by
        dsimp [d]
        have : α * ((N * p * O.index : ℕ) : 𝓞 K) * s =
            α * ((p * O.index : ℕ) : 𝓞 K) * s * (N : 𝓞 K) := by push_cast; ring
        linear_combination hca_eq.symm + this
      set hcomb : Hom V.toAffine W.toAffine :=
        (homOfOrderElem hπ c hc_O).comp (Hom.ofIsogeny g1) +
          (homOfOrderElem hπ d hd_O).comp (Hom.ofIsogeny g2)
      have hcomb_eq : Hom.ofIsogeny (isogenyOfOrderElem hπ α hαO hα0) =
          hcomb.comp (Hom.ofIsogeny ψ) := by
        have hcomp_eq :
            homOfOrderElem hπ α hαO =
              homOfOrderElem hπ c hc_O * Hom.ofIsogeny φa +
                homOfOrderElem hπ d hd_O * Hom.ofIsogeny φN := by
          apply QuadraticEnd.toFractionField_injective hπ
          dsimp only [φN, mulByIntIsogenyOfNeZero]
          rw [map_add, map_mul, map_mul, toFractionField_homOfOrderElem,
            toFractionField_homOfOrderElem, toFractionField_homOfOrderElem,
            ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem,
            ofIsogeny_mulByIntIsogeny, map_zsmul, ← Hom.one_def, map_one, zsmul_eq_mul, mul_one]
          have h := congrArg (algebraMap (𝓞 K) K) hα_lin
          rw [map_add, map_mul, map_mul, map_natCast] at h
          rw [Int.cast_natCast]
          exact h
        rw [ofIsogeny_isogenyOfOrderElem, hcomp_eq, ← hg1, ← hg2, ← Hom.ofIsogeny_comp_ofIsogeny,
          ← Hom.ofIsogeny_comp_ofIsogeny]
        simp only [hcomb, Hom.add_comp, Hom.mul_def, Hom.comp_assoc]
      have hcomb_ne : hcomb ≠ 0 := fun h0 ↦ by
        rw [h0, Hom.zero_comp] at hcomb_eq
        exact Hom.ofIsogeny_ne_zero _ hcomb_eq
      obtain ⟨χ, hχ⟩ := hcomb.eq_zero_or_exists_ofIsogeny.resolve_left hcomb_ne
      have hfact : isogenyOfOrderElem hπ α hαO hα0 = χ.comp ψ :=
        Hom.ofIsogeny_injective (by rw [hcomb_eq, hχ, Hom.ofIsogeny_comp_ofIsogeny])
      rw [hfact, Isogeny.comp_map, ← hψ_ker]
      exact Isogeny.ker_le_ker_comp _ _
  exact ⟨hΦ_eq, hΦ_card, hgal⟩

/-- `FractionField hπ` is generated as a `ℚ`-subalgebra by `frobenius hπ`. -/
private theorem adjoin_frobenius_eq_top {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Algebra.adjoin ℚ ({QuadraticEnd.frobenius hπ} : Set (QuadraticEnd.FractionField hπ)) = ⊤ := by
  let L : IntermediateField ℚ (QuadraticEnd.FractionField hπ) :=
    IntermediateField.adjoin ℚ {QuadraticEnd.frobenius hπ}
  have hle : Module.finrank ℚ L ≤ Module.finrank ℚ (QuadraticEnd.FractionField hπ) :=
    Submodule.finrank_le L.toSubmodule
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hgt : 1 < Module.finrank ℚ L := by
    by_contra h1
    have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by omega)
    have hfr_mem : QuadraticEnd.frobenius hπ ∈
        (⊥ : IntermediateField ℚ (QuadraticEnd.FractionField hπ)) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ _
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfr_mem
    have hint : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp <| by
      rw [hq]
      exact (QuadraticEnd.order hπ).le_ringOfIntegers (QuadraticEnd.frobenius_mem_order hπ)
    obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hπ
    refine ⟨m, QuadraticEnd.toFractionField_injective hπ ?_⟩
    rw [← QuadraticEnd.frobenius_def, ← hq, map_intCast,
      ← IsScalarTower.algebraMap_apply ℤ ℚ, eq_intCast]
  have h2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  let eL : ↥L.toSubmodule ≃ₗ[ℚ] ↥L :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin :
      Module.finrank ℚ L.toSubmodule = Module.finrank ℚ (QuadraticEnd.FractionField hπ) := by
    rw [LinearEquiv.finrank_eq eL]; omega
  have hLsub : L.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hLtop : L = ⊤ := by
    ext x
    have hx : x ∈ L.toSubmodule := hLsub ▸ Submodule.mem_top
    simpa using hx
  have halg_q : IsAlgebraic ℚ (QuadraticEnd.frobenius hπ) := Algebra.IsAlgebraic.isAlgebraic _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg_q]
  change L.toSubalgebra = ⊤
  rw [hLtop, IntermediateField.top_toSubalgebra]

/-- Any two `ℚ`-algebra homomorphisms `FractionField hπ₁ →ₐ[ℚ] FractionField hπ₂` sending
`frobenius hπ₁` to `frobenius hπ₂` are equal. -/
public theorem algHom_eq_of_map_frobenius {F : Type*} [Field F] [Finite F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    {f g : QuadraticEnd.FractionField hπ₁ →ₐ[ℚ] QuadraticEnd.FractionField hπ₂}
    (hf : f (QuadraticEnd.frobenius hπ₁) = QuadraticEnd.frobenius hπ₂)
    (hg : g (QuadraticEnd.frobenius hπ₁) = QuadraticEnd.frobenius hπ₂) : f = g := by
  ext x
  have hle : Algebra.adjoin ℚ ({QuadraticEnd.frobenius hπ₁} :
      Set (QuadraticEnd.FractionField hπ₁)) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hf.trans hg.symm))
  rw [adjoin_frobenius_eq_top hπ₁] at hle
  exact hle trivial

/-- Composition of `isogenyAlgEquiv` along `ψ₂ ∘ ψ₁`. -/
public theorem isogenyAlgEquiv_comp {F : Type*} [Field F] [Finite F]
    {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (ψ₁ : Isogeny W₁.toAffine W₂.toAffine) (ψ₂ : Isogeny W₂.toAffine W₃.toAffine)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₁.toAffine W₁.toAffine))
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₂.toAffine W₂.toAffine))
    (hπ₃ : Hom.ofIsogeny (frobeniusIsogeny W₃.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W₃.toAffine W₃.toAffine)) (x : QuadraticEnd.FractionField hπ₁) :
    isogenyAlgEquiv ψ₂ hπ₂ hπ₃ (isogenyAlgEquiv ψ₁ hπ₁ hπ₂ x) =
      isogenyAlgEquiv (ψ₂.comp ψ₁) hπ₁ hπ₃ x := by
  have heq := algHom_eq_of_map_frobenius hπ₁ hπ₃
    (f := (isogenyAlgEquiv ψ₂ hπ₂ hπ₃).toAlgHom.comp (isogenyAlgEquiv ψ₁ hπ₁ hπ₂).toAlgHom)
    (g := (isogenyAlgEquiv (ψ₂.comp ψ₁) hπ₁ hπ₃).toAlgHom)
    (by simp [isogenyAlgEquiv_frobenius]) (by simp [isogenyAlgEquiv_frobenius])
  exact AlgHom.congr_fun heq x

/-- Conjugation by any endomorphism of `W` is the identity on `FractionField hπ`. -/
public theorem isogenyAlgEquiv_self {F : Type*} [Field F] [Finite F]
    {W : WeierstrassCurve F} [W.IsElliptic] (φ : Isogeny W.toAffine W.toAffine)
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) (x : QuadraticEnd.FractionField hπ) :
    isogenyAlgEquiv φ hπ hπ x = x := by
  have heq := algHom_eq_of_map_frobenius hπ hπ
    (f := (isogenyAlgEquiv φ hπ hπ).toAlgHom) (g := AlgHom.id ℚ _)
    (by simp [isogenyAlgEquiv_frobenius]) (by simp)
  exact AlgHom.congr_fun heq x

/-- **Existence and endomorphism-ring invariance of the `J`-quotient**: for `J` coprime to
`p * O.index`, there is a separable `F`-isogeny `ψ : W → W'` of degree `Ideal.absNorm J` with
geometric kernel `idealKernel W hπ J`, preserving `frobeniusTrace`, mapping `order hπ` bijectively
onto `order hπ'`, and preserving `endDiscr`. -/
public theorem exists_idealQuotient {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)]
    {p : ℕ} (hp : p.Prime) [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}
    (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤) :
    ∃ (W' : WeierstrassCurve F) (_ : W'.IsElliptic) (ψ : Isogeny W.toAffine W'.toAffine),
      ψ.degree = Ideal.absNorm J ∧
      Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField ∧
      (ψ.map (algebraMap F (AlgebraicClosure F))).ker = idealKernel W hπ J ∧
      W'.frobeniusTrace = W.frobeniusTrace ∧
      (let hπ' := frobenius_notMem_intCast_of_isogeny ψ hπ
       (∀ x, x ∈ (QuadraticEnd.order hπ).toSubalgebra ↔
          isogenyAlgEquiv ψ hπ hπ' x ∈ (QuadraticEnd.order hπ').toSubalgebra) ∧
       QuadraticEnd.endDiscr W' hπ' = QuadraticEnd.endDiscr W hπ) := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let N := Ideal.absNorm J
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
  have hB : N * p * O.index ≠ 0 := mul_ne_zero (mul_ne_zero hN hp.ne_zero) O.index_ne_zero
  have hN_cop_pf : Nat.Coprime N (p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hJ_bot hJ_cop
  have hJ_cond : J ⊔ O.conductor = ⊤ := by
    rw [O.conductor_eq_span_index hK2]
    exact sup_span_natCast_eq_top_of_coprime_absNorm hN_cop_pf.coprime_mul_left_right
  obtain ⟨a, L, ha_mem, ha0, hspan, hL_bot, hL_cop⟩ :=
    exists_crt_generator O hJ_bot hJ_cond hB
  obtain ⟨hker_eq, hcard, hgal⟩ :=
    idealKernel_eq_inf_crt hp W hπ hJ_bot hJ_cop ha_mem ha0 hspan hL_bot hL_cop
  let φa := isogenyOfOrderElem hπ a ha_mem ha0
  have : Finite (idealKernel W hπ J) := by
    rw [hker_eq]
    let emb : ↥((φa.map (algebraMap F (AlgebraicClosure F))).ker ⊓
        ((mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)).map
          (algebraMap F (AlgebraicClosure F))).ker) →
        ↥(φa.map (algebraMap F (AlgebraicClosure F))).ker := fun x ↦ ⟨x.val, x.property.1⟩
    have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (by simpa [emb] using h)
    exact @Finite.of_injective _ _ (Isogeny.finite_ker (φa.map (algebraMap F (AlgebraicClosure F))))
      emb hemb
  obtain ⟨W', hW', ψ, hψ_deg, hψ_sep, hψ_ker⟩ :=
    exists_veluDescent W (idealKernel W hπ J) (hker_eq ▸ hgal)
  let _ := hW'; let _ := hψ_sep
  have hdeg : ψ.degree = N := hψ_deg.trans (hker_eq ▸ hcard)
  have htr : W'.frobeniusTrace = W.frobeniusTrace := ψ.frobeniusTrace_eq.symm
  let hπ' := frobenius_notMem_intCast_of_isogeny ψ hπ
  obtain ⟨g1, hg1⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ) (ψ₂ := φa)
    (by rw [hψ_ker, hker_eq]; exact inf_le_left)
  have hM_deg : g1.degree = Ideal.absNorm L := by
    have h1 := congrArg Isogeny.degree hg1
    rw [Isogeny.degree_comp, hdeg, degree_isogenyOfOrderElem, hspan, map_mul] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) (by linarith)
  have hL_cop' : Nat.Coprime (Ideal.absNorm L) (N * p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hL_bot hL_cop
  have hL_cop_Np : Nat.Coprime (Ideal.absNorm L) (N * p) := hL_cop'.coprime_mul_right_right
  have hcopNM : Nat.Coprime N (Ideal.absNorm L) := hL_cop_Np.coprime_mul_right_right.symm
  have hbez := Nat.gcd_eq_gcd_ab N (Ideal.absNorm L)
  rw [hcopNM.gcd_eq_one] at hbez
  set u : ℤ := Nat.gcdA N (Ideal.absNorm L)
  set v : ℤ := Nat.gcdB N (Ideal.absNorm L)
  have huv : u * (N : ℤ) + v * (Ideal.absNorm L : ℤ) = 1 := by
    push_cast at hbez; linarith
  have hinv_g1 : ∀ x : K, (isogenyAlgEquiv g1 hπ' hπ).symm x = isogenyAlgEquiv ψ hπ hπ' x := by
    intro x
    apply (isogenyAlgEquiv g1 hπ' hπ).injective
    rw [AlgEquiv.apply_symm_apply, isogenyAlgEquiv_comp, hg1, isogenyAlgEquiv_self]
  have hinv_ψ : ∀ y : QuadraticEnd.FractionField hπ',
      isogenyAlgEquiv g1 hπ' hπ y = (isogenyAlgEquiv ψ hπ hπ').symm y := by
    intro y
    apply (isogenyAlgEquiv ψ hπ hπ').injective
    rw [AlgEquiv.apply_symm_apply, ← hinv_g1, AlgEquiv.symm_apply_apply]
  have horder_iff : ∀ x : K,
      x ∈ O.toSubalgebra ↔
        isogenyAlgEquiv ψ hπ hπ' x ∈ (QuadraticEnd.order hπ').toSubalgebra := by
    intro x
    constructor
    · intro hx
      have h1 := degree_mul_isogenyAlgEquiv_mem_order ψ hπ hπ' hx
      rw [hdeg] at h1
      have h2 := degree_mul_isogenyAlgEquiv_symm_mem_order g1 hπ' hπ hx
      rw [hM_deg, hinv_g1] at h2
      have hcomb : (u : QuadraticEnd.FractionField hπ') * ((N : QuadraticEnd.FractionField hπ') *
          isogenyAlgEquiv ψ hπ hπ' x) + (v : QuadraticEnd.FractionField hπ') *
          ((Ideal.absNorm L : QuadraticEnd.FractionField hπ') * isogenyAlgEquiv ψ hπ hπ' x) ∈
          (QuadraticEnd.order hπ').toSubalgebra :=
        add_mem (mul_mem (Subalgebra.intCast_mem _ u) h1)
          (mul_mem (Subalgebra.intCast_mem _ v) h2)
      have hbezK : (u : QuadraticEnd.FractionField hπ') * (N : QuadraticEnd.FractionField hπ') +
          (v : QuadraticEnd.FractionField hπ') *
            (Ideal.absNorm L : QuadraticEnd.FractionField hπ') = 1 := by
        exact_mod_cast huv
      have heq : (u : QuadraticEnd.FractionField hπ') * ((N : QuadraticEnd.FractionField hπ') *
          isogenyAlgEquiv ψ hπ hπ' x) + (v : QuadraticEnd.FractionField hπ') *
          ((Ideal.absNorm L : QuadraticEnd.FractionField hπ') * isogenyAlgEquiv ψ hπ hπ' x) =
          isogenyAlgEquiv ψ hπ hπ' x := by
        linear_combination isogenyAlgEquiv ψ hπ hπ' x * hbezK
      rwa [heq] at hcomb
    · intro hy
      have h1 := degree_mul_isogenyAlgEquiv_symm_mem_order ψ hπ hπ' hy
      rw [hdeg, AlgEquiv.symm_apply_apply] at h1
      have h2 := degree_mul_isogenyAlgEquiv_mem_order g1 hπ' hπ hy
      rw [hM_deg, hinv_ψ, AlgEquiv.symm_apply_apply] at h2
      have hcomb : (u : K) * ((N : K) * x) + (v : K) * ((Ideal.absNorm L : K) * x) ∈
          O.toSubalgebra :=
        add_mem (mul_mem (Subalgebra.intCast_mem _ u) h1)
          (mul_mem (Subalgebra.intCast_mem _ v) h2)
      have hbezK : (u : K) * (N : K) + (v : K) * (Ideal.absNorm L : K) = 1 := by
        exact_mod_cast huv
      have heq : (u : K) * ((N : K) * x) + (v : K) * ((Ideal.absNorm L : K) * x) = x := by
        linear_combination x * hbezK
      rwa [heq] at hcomb
  have hdiscr : QuadraticEnd.endDiscr W' hπ' = QuadraticEnd.endDiscr W hπ := by
    have h1 := QuadraticEnd.neg_endDiscr_eq_discr hπ'
    have h2 := QuadraticEnd.neg_endDiscr_eq_discr hπ
    have h3 := (index_eq_of_order_iff (isogenyAlgEquiv ψ hπ hπ') horder_iff).2
    have h4 : (QuadraticEnd.endDiscr W' hπ' : ℤ) = (QuadraticEnd.endDiscr W hπ : ℤ) := by
      linarith
    exact_mod_cast h4
  exact ⟨W', hW', ψ, hdeg, hψ_sep, hψ_ker, htr, horder_iff, hdiscr⟩

end IdealAction

end TauCeti.IdealQuotient
