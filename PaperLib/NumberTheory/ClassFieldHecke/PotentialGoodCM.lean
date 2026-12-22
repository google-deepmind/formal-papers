/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Potential good reduction of CM elliptic curves over local fields

Let `K` be a nonarchimedean local field and `W / K` an elliptic curve possessing a quadratic
endomorphism `φ ∈ End_K(W)` satisfying `φ² - b φ + c = 0` with negative discriminant
`b² - 4 c < 0`.

This module proves (in all residue characteristics, including `2` and `3`) that `W` acquires good
reduction over a finite extension `K'` of `K` inside `AlgebraicClosure K`:

1. **Semistable reduction**: using the Legendre normal form when `2` is a unit in `𝒪[K]` and the
   Deuring normal form when `3` is a unit in `𝒪[K]`, some finite extension `K' / K` eliminates
   additive reduction (`exists_finiteExtension_not_hasAdditiveReduction`).
2. **No multiplicative reduction with CM**: on a minimal model with multiplicative reduction, for
   a sufficiently large prime `ℓ`, the inertia subgroup `I_K` fixes a nonzero `ℓ`-torsion point
   (lifted from a split residue node over a finite unramified extension) and fixes all `ℓ`-th
   roots of unity, hence acts on `E[ℓ]` via unipotent matrices `[[1, u], [0, 1]]`.
   Commuting with `ψ = 2 φ - b` (`ψ² = -D`, `det ψ = D`, `ℓ ∤ 2 D`) forces `u = 0`, so
   `K(E[ℓ])/K` is unramified and `ℓ ≤ s.componentCount`, a contradiction
   (`not_hasMultiplicativeReduction_of_cm`).
3. **Good reduction over a finite extension**: combining (1) and (2) yields a finite extension
   `K' / K` inside `AlgebraicClosure K`, a curve `W'` over `K'` isomorphic to `W⁄K'` with good
   reduction over `𝒪[K']`, and a transported quadratic endomorphism `φ' ∈ End_{K'}(W')`
   (`exists_finiteExtension_goodReduction_of_cm`).
-/

public section

noncomputable section

open WeierstrassCurve TauCeti TauCeti.Isogeny ValuativeRel IsLocalRing

namespace TauCeti.PotentialGoodCM

/-! ### Helper: transporting endomorphisms across a `VariableChange` -/

/-- Conjugate an endomorphism across a `VariableChange` `C • W₁ = W₂`. -/
private theorem exists_hom_quadratic_of_variableChange {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (C : VariableChange F) (hC : C • W₁ = W₂) {b c : ℤ}
    (φ : Hom W₁.toAffine W₁.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ φ' : Hom W₂.toAffine W₂.toAffine, φ' ^ 2 - b • φ' + c • 1 = 0 := by
  have hCinv : C⁻¹ • W₂ = W₁ := by rw [← hC, inv_smul_smul]
  let α : Hom W₁.toAffine W₂.toAffine := Hom.ofIsogeny (variableChangeIsogeny C hC)
  let β : Hom W₂.toAffine W₁.toAffine := Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hCinv)
  have hαβ : α.comp β = Hom.id W₂.toAffine := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.id_def]
    congr 1
    have hC' : (C⁻¹)⁻¹ • W₁.toAffine = W₂.toAffine := by rw [inv_inv]; exact hC
    have heq : variableChangeIsogeny C hC = variableChangeIsogeny C⁻¹⁻¹ hC' :=
      (variableChangeIsogeny_inj C C⁻¹⁻¹ hC hC').mpr (inv_inv C).symm
    rw [heq]
    exact variableChangeIsogeny_inv_comp C⁻¹ hCinv hC'
  have hβα : β.comp α = Hom.id W₁.toAffine := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp C hC hCinv, ← Hom.id_def]
  let φ' : Hom W₂.toAffine W₂.toAffine := (α.comp φ).comp β
  refine ⟨φ', ?_⟩
  have hsq : φ' ^ 2 = (α.comp (φ ^ 2)).comp β := by
    rw [sq, sq, Hom.mul_def, Hom.mul_def]
    simp only [φ', Hom.comp_assoc]
    congr 1
    rw [← Hom.comp_assoc β α, hβα, Hom.id_comp]
  have h1 : (1 : Hom W₂.toAffine W₂.toAffine) = (α.comp 1).comp β := by
    rw [Hom.one_def, Hom.one_def, Hom.comp_id, hαβ]
  have hlin : φ' ^ 2 - b • φ' + c • 1 = (α.comp (φ ^ 2 - b • φ + c • 1)).comp β := by
    rw [hsq, h1]
    simp only [φ', Hom.comp_add, Hom.comp_sub, Hom.comp_zsmul, Hom.add_comp, Hom.sub_comp,
      Hom.zsmul_comp]
  rw [hlin, hφ, Hom.comp_zero, Hom.zero_comp]

/-! ### Part 1: Semistable reduction over a finite extension -/

/-- Rescaling `freyCurve 1 (u ^ 2)` by `(u, 0, 0, 0)` yields `freyCurve (u ^ 2)⁻¹ 1`. -/
private lemma variableChange_smul_freyCurve_one_sq {F : Type*} [Field F]
    {u : F} (hu : u ≠ 0) :
    (⟨Units.mk0 u hu, 0, 0, 0⟩ : VariableChange F) • freyCurve 1 (u ^ 2) =
      freyCurve (u ^ 2)⁻¹ 1 := by
  ext
  · simp [variableChange_a₁]
  · simp only [variableChange_a₂, freyCurve_a₁, freyCurve_a₂, Units.val_inv_eq_inv_val,
      Units.val_mk0, sub_zero, mul_zero, add_zero, zero_pow two_ne_zero]
    field_simp [hu]
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄,
      Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, sub_zero, mul_zero, add_zero, one_mul,
      mul_one, zero_pow two_ne_zero]
    field_simp [hu]
  · simp [variableChange_a₆]

/-- Rescaling `deuringNormalForm a` by `(a, 0, 0, 0)` yields `y² + xy + a⁻³ y = x³`. -/
private lemma variableChange_smul_deuringNormalForm {F : Type*} [Field F]
    {a : F} (ha : a ≠ 0) :
    (⟨Units.mk0 a ha, 0, 0, 0⟩ : VariableChange F) • deuringNormalForm a =
      ⟨1, 0, a⁻¹ ^ 3, 0, 0⟩ := by
  ext
  · simp [variableChange_a₁, Units.val_inv_eq_inv_val, ha]
  · simp [variableChange_a₂]
  · simp [variableChange_a₃, Units.val_inv_eq_inv_val]
  · simp [variableChange_a₄]
  · simp [variableChange_a₆]

/-- Over a local ring where `3` is a unit, an integral Deuring normal form has unit `Δ`
or `c₄`. -/
private lemma isUnit_deuringNormalForm_Δ_or_c₄ {R : Type*} [CommRing R] [IsLocalRing R]
    (h3 : IsUnit (3 : R)) (α : R) :
    IsUnit (deuringNormalForm α).Δ ∨ IsUnit (deuringNormalForm α).c₄ := by
  by_contra h
  push Not at h
  obtain ⟨hΔ, hc₄⟩ := h
  have hΔm : α ^ 3 - 27 ∈ maximalIdeal R := by
    rw [← deuringNormalForm_Δ]; exact (mem_maximalIdeal _).2 hΔ
  have hc₄m : α * (α ^ 3 - 24) ∈ maximalIdeal R := by
    rw [← deuringNormalForm_c₄]; exact (mem_maximalIdeal _).2 hc₄
  have h3m : (3 : R) ∉ maximalIdeal R := notMem_maximalIdeal.2 h3
  have hα : α ∉ maximalIdeal R := by
    intro hαm
    have h27 : (27 : R) ∈ maximalIdeal R := by
      have h1 := (maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_left (α ^ 2) hαm) hΔm
      simpa [show α ^ 2 * α - (α ^ 3 - 27) = 27 by ring] using h1
    have h3pow : (3 : R) ^ 3 ∈ maximalIdeal R := by norm_num at h27 ⊢; exact h27
    exact h3m ((maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem 3 h3pow)
  have h24 : α ^ 3 - 24 ∈ maximalIdeal R :=
    ((maximalIdeal.isMaximal R).isPrime.mem_or_mem hc₄m).resolve_left hα
  have h3in : (3 : R) ∈ maximalIdeal R := by
    have h1 := (maximalIdeal R).sub_mem h24 hΔm
    simpa [show (α ^ 3 - 24) - (α ^ 3 - 27) = 3 by ring] using h1
  exact h3m h3in

/-- Every elliptic curve over a nonarchimedean local field acquires non-additive (good or
multiplicative) reduction over a finite extension inside `AlgebraicClosure K`. -/
private theorem exists_finiteExtension_not_hasAdditiveReduction
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
      let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
      let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
      let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
      let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
      ¬ ((W⁄L).minimal 𝒪[L]).HasAdditiveReduction 𝒪[L] := by
  by_cases h2 : IsUnit (2 : 𝒪[K])
  · have h2K : (2 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap 𝒪[K] K) 2]
      exact (h2.map _).ne_zero
    obtain ⟨E, _, _, _, _, C, B, hC⟩ :=
      W.exists_variableChange_smul_baseChange_eq_freyCurve_one h2K
    let ι : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    let L₁ : IntermediateField K (AlgebraicClosure K) := ι.fieldRange
    have hfin₁ : FiniteDimensional K L₁ :=
      (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
    let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L₁
    let e₁ : E ≃ₐ[K] L₁ := AlgEquiv.ofInjectiveField ι
    let B₁ : L₁ := e₁ B
    let C₁ : VariableChange L₁ := C.map e₁.toRingHom
    have hC₁ : C₁ • W⁄L₁ = freyCurve 1 B₁ := by
      have h1 := congrArg (·.map e₁.toRingHom) hC
      have hcomp : e₁.toRingHom.comp (algebraMap K E) = algebraMap K L₁ :=
        RingHom.ext e₁.commutes
      rw [← map_variableChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
        hcomp, map_freyCurve, map_one] at h1
      exact h1
    by_cases hval : valuation L₁ B₁ ≤ 1
    · refine ⟨L₁, hfin₁, ?_⟩
      let b₁ : 𝒪[L₁] := ⟨B₁, hval⟩
      have h2L₁ : (2 : 𝒪[L₁]) ∉ maximalIdeal 𝒪[L₁] := by
        rw [notMem_maximalIdeal, ← map_ofNat (algebraMap 𝒪[K] 𝒪[L₁]) 2]
        exact h2.map _
      have hun : IsUnit (freyCurve 1 b₁).Δ ∨ IsUnit (freyCurve 1 b₁).c₄ :=
        (freyCurve_Δ_notMem_or_c₄_notMem (isCoprime_one_left (x := b₁)) h2L₁).imp
          notMem_maximalIdeal.1 notMem_maximalIdeal.1
      refine (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L₁] (W⁄L₁)).2
        ⟨freyCurve 1 b₁, C₁, hun, ?_⟩
      rw [hC₁, WeierstrassCurve.baseChange, map_freyCurve, map_one]
      rfl
    · push Not at hval
      have hB₁_ne : B₁ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hval; exact not_lt_of_ge zero_le hval
      obtain ⟨u, hu⟩ : ∃ u : AlgebraicClosure K, u ^ 2 = (B₁ : AlgebraicClosure K) := by
        have hdeg : (Polynomial.X ^ 2 - Polynomial.C (B₁ : AlgebraicClosure K)).degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨u, ?_⟩
        simpa [Polynomial.IsRoot, sub_eq_zero] using hu
      let L₂ : IntermediateField K (AlgebraicClosure K) :=
        L₁ ⊔ IntermediateField.adjoin K {u}
      have hfinu : FiniteDimensional K (IntermediateField.adjoin K {u}) :=
        IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
      have hfin₂ : FiniteDimensional K L₂ := inferInstance
      let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L₂
      let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L₂
      let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L₂
      let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L₂
      let inc : L₁ →ₐ[K] L₂ := IntermediateField.inclusion le_sup_left
      let u₂ : L₂ :=
        ⟨u, (le_sup_right : _ ≤ L₂) (IntermediateField.subset_adjoin K {u} rfl)⟩
      have hu₂_sq : u₂ ^ 2 = inc B₁ := Subtype.ext hu
      have hu₂_ne : u₂ ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hu₂_sq
        exact hB₁_ne (inc.injective (by simpa using hu₂_sq.symm))
      let _ : Algebra L₁ L₂ := inc.toAlgebra
      have _ : IsScalarTower K L₁ L₂ :=
        IsScalarTower.of_algebraMap_eq fun x ↦ (inc.commutes x).symm
      have _ : ValuativeExtension L₁ L₂ := inc.valuativeExtension
      have hb₁_mem : valuation L₁ B₁⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ hval.le
      let b₁_inv : 𝒪[L₁] := ⟨B₁⁻¹, hb₁_mem⟩
      let b₂ : 𝒪[L₂] := algebraMap 𝒪[L₁] 𝒪[L₂] b₁_inv
      have hb₂_val : (b₂ : L₂) = (u₂ ^ 2)⁻¹ := by
        rw [hu₂_sq]
        have h1 : (b₂ : L₂) = algebraMap L₁ L₂ (b₁_inv : L₁) := by
          change algebraMap 𝒪[L₂] L₂ (algebraMap 𝒪[L₁] 𝒪[L₂] b₁_inv) = _
          rw [← IsScalarTower.algebraMap_apply,
            IsScalarTower.algebraMap_apply 𝒪[L₁] L₁ L₂]
          rfl
        rw [h1]
        change algebraMap L₁ L₂ B₁⁻¹ = (algebraMap L₁ L₂ B₁)⁻¹
        rw [map_inv₀]
      have h2L₂ : (2 : 𝒪[L₂]) ∉ maximalIdeal 𝒪[L₂] := by
        rw [notMem_maximalIdeal, ← map_ofNat (algebraMap 𝒪[K] 𝒪[L₂]) 2]
        exact h2.map _
      have hun : IsUnit (freyCurve b₂ 1).Δ ∨ IsUnit (freyCurve b₂ 1).c₄ :=
        (freyCurve_Δ_notMem_or_c₄_notMem (isCoprime_one_right (x := b₂)) h2L₂).imp
          notMem_maximalIdeal.1 notMem_maximalIdeal.1
      let U : VariableChange L₂ := ⟨Units.mk0 u₂ hu₂_ne, 0, 0, 0⟩
      refine ⟨L₂, hfin₂,
        (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L₂] (W⁄L₂)).2
          ⟨freyCurve b₂ 1, U * C₁.map inc.toRingHom, hun, ?_⟩⟩
      have hC₂ : C₁.map inc.toRingHom • W⁄L₂ = freyCurve 1 (u₂ ^ 2) := by
        have h1 := congrArg (·.map inc.toRingHom) hC₁
        have hcomp : inc.toRingHom.comp (algebraMap K L₁) = algebraMap K L₂ :=
          RingHom.ext inc.commutes
        rw [← map_variableChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
          hcomp, map_freyCurve, map_one] at h1
        change C₁.map inc.toRingHom • W⁄L₂ = freyCurve 1 (inc B₁) at h1
        rwa [← hu₂_sq] at h1
      rw [mul_smul, hC₂, variableChange_smul_freyCurve_one_sq hu₂_ne,
        WeierstrassCurve.baseChange, map_freyCurve, map_one]
      exact congrArg (freyCurve · 1) hb₂_val.symm
  · have h3 : IsUnit (3 : 𝒪[K]) := (isUnit_or_isUnit_one_sub_self (3 : 𝒪[K])).resolve_right
      fun h ↦ h2 (by rw [show (1 : 𝒪[K]) - 3 = -2 by norm_num, IsUnit.neg_iff] at h; exact h)
    have h3K : (3 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap 𝒪[K] K) 3]
      exact (h3.map _).ne_zero
    obtain ⟨E, _, _, _, _, C, a, hC⟩ :=
      W.exists_variableChange_smul_baseChange_eq_deuringNormalForm h3K
    let ι : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    let L₁ : IntermediateField K (AlgebraicClosure K) := ι.fieldRange
    have hfin₁ : FiniteDimensional K L₁ :=
      (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
    let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L₁
    let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L₁
    let e₁ : E ≃ₐ[K] L₁ := AlgEquiv.ofInjectiveField ι
    let a₁ : L₁ := e₁ a
    let C₁ : VariableChange L₁ := C.map e₁.toRingHom
    have hC₁ : C₁ • W⁄L₁ = deuringNormalForm a₁ := by
      have h1 := congrArg (·.map e₁.toRingHom) hC
      have hcomp : e₁.toRingHom.comp (algebraMap K E) = algebraMap K L₁ :=
        RingHom.ext e₁.commutes
      rw [← map_variableChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
        hcomp, map_deuringNormalForm] at h1
      exact h1
    refine ⟨L₁, hfin₁, ?_⟩
    by_cases hval : valuation L₁ a₁ ≤ 1
    · let α : 𝒪[L₁] := ⟨a₁, hval⟩
      have h3L₁ : IsUnit (3 : 𝒪[L₁]) := by
        rw [← map_ofNat (algebraMap 𝒪[K] 𝒪[L₁]) 3]
        exact h3.map _
      refine (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L₁] (W⁄L₁)).2
        ⟨deuringNormalForm α, C₁, isUnit_deuringNormalForm_Δ_or_c₄ h3L₁ α, ?_⟩
      rw [hC₁, WeierstrassCurve.baseChange, map_deuringNormalForm]
      rfl
    · push Not at hval
      have ha₁ : a₁ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hval; exact not_lt_of_ge zero_le hval
      have hinv_lt : valuation L₁ a₁⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hval
      let β : 𝒪[L₁] := ⟨a₁⁻¹, hinv_lt.le⟩
      have hβm : β ∈ maximalIdeal 𝒪[L₁] := by
        rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        exact hinv_lt
      let W₀ : WeierstrassCurve 𝒪[L₁] := ⟨1, 0, β ^ 3, 0, 0⟩
      have hc₄_eq : W₀.c₄ = 1 - 24 * β ^ 3 := by
        simp [W₀, c₄, b₂, b₄]
      have hc₄_unit : IsUnit W₀.c₄ := by
        rw [hc₄_eq, ← notMem_maximalIdeal]
        intro hmem
        have hβ3 : β ^ 3 ∈ maximalIdeal 𝒪[L₁] := by
          rw [pow_succ]; exact (maximalIdeal 𝒪[L₁]).mul_mem_left (β ^ 2) hβm
        have h24 : 24 * β ^ 3 ∈ maximalIdeal 𝒪[L₁] :=
          (maximalIdeal 𝒪[L₁]).mul_mem_left 24 hβ3
        have h1 : (1 : 𝒪[L₁]) ∈ maximalIdeal 𝒪[L₁] := by
          simpa using (maximalIdeal 𝒪[L₁]).add_mem hmem h24
        exact (maximalIdeal.isMaximal 𝒪[L₁]).ne_top ((Ideal.eq_top_iff_one _).2 h1)
      let U : VariableChange L₁ := ⟨Units.mk0 a₁ ha₁, 0, 0, 0⟩
      refine (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L₁] (W⁄L₁)).2
        ⟨W₀, U * C₁, Or.inr hc₄_unit, ?_⟩
      rw [mul_smul, hC₁, variableChange_smul_deuringNormalForm ha₁]
      ext
      · simp [W₀, WeierstrassCurve.baseChange]
      · simp [W₀, WeierstrassCurve.baseChange]
      · simp only [W₀, WeierstrassCurve.baseChange, map_a₃, map_pow]
        rfl
      · simp [W₀, WeierstrassCurve.baseChange]
      · simp [W₀, WeierstrassCurve.baseChange]

/-! ### Part 2: Ruling out multiplicative reduction for CM curves -/

/-- An upper-triangular unipotent `2 × 2` matrix over a field commuting with a matrix `A` whose
square is `-d • I` and determinant is `d` (with `2 d ≠ 0`) must be the identity. -/
private lemma unipotent_eq_one_of_commute_quadratic {F : Type*} [Field F]
    {d : F} (hd : (2 : F) * d ≠ 0) {u : F} {A : Matrix (Fin 2) (Fin 2) F}
    (hcomm : !![1, u; 0, 1] * A = A * !![1, u; 0, 1])
    (hdet : A.det = d) (hsq : (A * A) 0 0 = -d) : u = 0 := by
  by_contra hu
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, add_zero, mul_one,
    mul_zero] at h00 h01
  have h10 : A 1 0 = 0 := by
    have : u * A 1 0 = 0 := by linear_combination h00
    exact (mul_eq_zero.mp this).resolve_left hu
  have hdiag : A 1 1 = A 0 0 := by
    have : u * (A 1 1 - A 0 0) = 0 := by linear_combination h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu)
  have hdet' : A 0 0 * A 0 0 = d := by
    rw [Matrix.det_fin_two, h10, hdiag] at hdet
    linear_combination hdet
  have hsq' : A 0 0 * A 0 0 = -d := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero] at hsq
    exact hsq
  exact hd (by linear_combination hsq' - hdet')

/-- Every element of `inertiaSubgroup K` fixes every `ℓ`-th root of unity in `AlgebraicClosure K`
when `ℓ` is a prime different from the residue characteristic. -/
private lemma inertia_fixes_rootOfUnity {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓk : (ℓ : 𝓀[K]) ≠ 0) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K)
    {ζ : AlgebraicClosure K} (hζ : ζ ^ ℓ = 1) : σ ζ = ζ := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hf : ℓ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hℓ.one_lt
  let q := Nat.card 𝓀[K]
  have hq_not_dvd : ¬ ℓ ∣ q := by
    intro hdvd
    have hprime : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] (ringChar 𝓀[K])
    obtain ⟨n, hn⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
    have hq_eq : q = (ringChar 𝓀[K]) ^ (n : ℕ) := by
      dsimp only [q]; rw [Nat.card_eq_fintype_card, hn.2]
    rw [hq_eq] at hdvd
    have heq : ℓ = ringChar 𝓀[K] :=
      (Nat.prime_dvd_prime_iff_eq hℓ hprime).mp (hℓ.dvd_of_dvd_pow hdvd)
    exact hℓk (by rw [heq]; exact ringChar.Nat.cast_ringChar)
  have hq_ne : (q : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hflt : (q : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne
  have hdvd : ℓ ∣ q ^ (ℓ - 1) - 1 := by
    have h1 : ((q ^ (ℓ - 1) - 1 : ℕ) : ZMod ℓ) = 0 := by
      have hpos : 1 ≤ q ^ (ℓ - 1) := Nat.one_le_pow _ _ Nat.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, hflt, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  obtain ⟨m, hm⟩ := hdvd
  have hζ_pow : ζ ^ (q ^ (ℓ - 1) - 1) = 1 := by
    rw [hm, pow_mul, hζ, one_pow]
  let E := unramifiedExtension K (AlgebraicClosure K) (ℓ - 1)
  have hmem : ζ ∈ E := by
    rw [show E = unramifiedExtension K (AlgebraicClosure K) (ℓ - 1) from rfl,
      unramifiedExtension_eq_adjoin_setOf_pow_eq_one hf]
    exact IntermediateField.subset_adjoin K _ hζ_pow
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) E
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
  have _ : NeZero (ℓ - 1) := ⟨hf⟩
  have hunram : IsUnramified K E := isUnramified_unramifiedExtension
  have hfix : inertiaSubgroup K ≤ E.fixingSubgroup :=
    (inertiaSubgroup_le_fixingSubgroup_iff E).2 hunram
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hfix hσ) ζ hmem

/-- **No multiplicative reduction for CM curves**: a minimal elliptic curve over a nonarchimedean
local field admitting a quadratic endomorphism with negative discriminant cannot have
multiplicative reduction. -/
private theorem not_hasMultiplicativeReduction_of_cm
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal 𝒪[K] W]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ¬ W.HasMultiplicativeReduction 𝒪[K] := by
  intro hmult
  let _ : DecidableEq (AlgebraicClosure K) := Classical.decEq _
  let D : ℕ := (4 * c - b ^ 2).toNat
  have hD_cast : (D : ℤ) = 4 * c - b ^ 2 := Int.toNat_of_nonneg (by omega)
  have hD_pos : 0 < D := by omega
  let ψ : Hom W.toAffine W.toAffine := (2 : ℤ) • φ - b • 1
  have hψ_sq : ψ ^ 2 = (-D : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
    have h1 : φ ^ 2 = b • φ - c • (1 : Hom W.toAffine W.toAffine) := by
      rw [← sub_eq_zero]
      have heq : φ ^ 2 - (b • φ - c • (1 : Hom W.toAffine W.toAffine)) =
          φ ^ 2 - b • φ + c • 1 := by abel
      rw [heq, hφ]
    have h4 : (4 : ℤ) • (φ ^ 2) =
        (4 * b) • φ - (4 * c) • (1 : Hom W.toAffine W.toAffine) := by
      rw [h1, smul_sub, smul_smul, smul_smul]
    calc
      ψ ^ 2 = ((2 : ℤ) • φ - b • 1) * ((2 : ℤ) • φ - b • 1) := sq _
      _ = (4 : ℤ) • (φ ^ 2) - (4 * b) • φ +
          (b ^ 2) • (1 : Hom W.toAffine W.toAffine) := by
        rw [sub_mul, mul_sub, mul_sub]
        simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
        rw [← sq φ]
        have h22 : (2 : ℤ) * 2 = 4 := rfl
        have hbb : b * b = b ^ 2 := (sq b).symm
        have hb2 : (b * 2) • φ = (2 * b) • φ := by congr 1; ring
        have h4b : (4 * b) • φ = (2 * b) • φ + (2 * b) • φ := by
          rw [← add_smul]; congr 1; ring
        rw [h22, hbb, hb2, h4b]
        abel
      _ = (b ^ 2 - 4 * c) • (1 : Hom W.toAffine W.toAffine) := by
        rw [h4, sub_smul]; abel
      _ = (-D : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
        congr 1; omega
  have hψ_deg : ψ.degree = D := by
    have hdeg2 : (ψ ^ 2).degree = D ^ 2 := by
      rw [hψ_sq, Hom.one_def, Hom.degree_zsmul, Hom.degree_id, mul_one, Int.natAbs_neg,
        Int.natAbs_natCast]
    rw [sq, Hom.mul_def, Hom.degree_comp, ← sq] at hdeg2
    exact Nat.pow_left_injective two_ne_zero hdeg2
  -- Run Tate's algorithm on `W` to get the component count bound `s.componentCount`.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have _ : IsMinimal 𝒪[K] ((integralModel 𝒪[K] W).baseChange K) := by
    rw [baseChange_integralModel_eq]; infer_instance
  have hΔ₀ : (integralModel 𝒪[K] W).Δ ≠ 0 := fun h₀ ↦ W.isUnit_Δ.ne_zero <| by
    rw [← integralModel_Δ_eq 𝒪[K] W, h₀, map_zero]
  obtain ⟨C, s, hs⟩ := exists_isTateTerminal (K := K) hϖ (integralModel 𝒪[K] W) hΔ₀
  rw [← integralModel_baseChange_smul] at hs
  have hunit : ¬ IsUnit (integralModel 𝒪[K] W).Δ := by
    rw [← hasGoodReduction_iff_isUnit_integralModel_Δ]
    exact hmult.not_hasGoodReduction 𝒪[K]
  have hΔ_dvd : ϖ ∣ (integralModel 𝒪[K] W).Δ := by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
    exact (mem_maximalIdeal _).2 hunit
  have hs₀ : s ≠ .I 0 := by
    rw [← hs.dvd_Δ_iff, integralModel_baseChange_smul, variableChange_Δ]
    exact dvd_mul_of_dvd_right hΔ_dvd _
  -- Pick a prime `ℓ` larger than `ringChar 𝓀[K]`, `2 * D`, and `s.componentCount`.
  obtain ⟨ℓ, hℓ_ge, hℓ⟩ :=
    Nat.exists_infinite_primes (max (ringChar 𝓀[K]) (max (2 * D) s.componentCount) + 1)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_gt_char : ringChar 𝓀[K] < ℓ :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hℓ_ge
  have hℓ_gt_2D : 2 * D < ℓ :=
    lt_of_lt_of_le (Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))) hℓ_ge
  have hℓ_gt_comp : s.componentCount < ℓ :=
    lt_of_lt_of_le (Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))) hℓ_ge
  have hℓk : (ℓ : 𝓀[K]) ≠ 0 := by
    intro h0
    have hdvd : ringChar 𝓀[K] ∣ ℓ := ringChar.dvd h0
    have hp : (ringChar 𝓀[K]).Prime := CharP.char_is_prime 𝓀[K] (ringChar 𝓀[K])
    have heq := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hdvd
    omega
  have hℓK : (ℓ : K) ≠ 0 := fun h₀ ↦ hℓk <| by
    have : (ℓ : 𝒪[K]) = 0 := Subtype.ext (by simpa using h₀)
    rw [← map_natCast (residue 𝒪[K]), this, map_zero]
  have hℓΩ : (ℓ : AlgebraicClosure K) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap K (AlgebraicClosure K))).2 hℓK
  -- Step A: Obtain an inertia-fixed nonzero `ℓ`-torsion point `e₁` over an unramified field.
  obtain ⟨f, hP₀_ex⟩ :=
    Affine.Point.exists_addOrderOf_eq_unramifiedExtension hmult hℓ hℓk (AlgebraicClosure K)
  dsimp only at hP₀_ex
  let L_ur := unramifiedExtension K (AlgebraicClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L_ur
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L_ur
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L_ur
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L_ur
  obtain ⟨P₀, _, hP₀_ord⟩ := hP₀_ex
  let e₁_pt : (W⁄(AlgebraicClosure K)).toAffine.Point := Affine.Point.map L_ur.val P₀
  have he₁_ord : addOrderOf e₁_pt = ℓ := by
    rw [addOrderOf_injective (Affine.Point.map L_ur.val) (Affine.Point.map_injective L_ur.val)]
    exact hP₀_ord
  have he₁_mem :
      e₁_pt ∈ AddSubgroup.torsionBy (W⁄(AlgebraicClosure K)).toAffine.Point (ℓ : ℤ) := by
    change (ℓ : ℤ) • e₁_pt = 0
    rw [natCast_zsmul, ← he₁_ord, addOrderOf_nsmul_eq_zero]
  let e₁ : AddSubgroup.torsionBy (W⁄(AlgebraicClosure K)).toAffine.Point (ℓ : ℤ) :=
    ⟨e₁_pt, he₁_mem⟩
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hpt : e₁_pt = 0 := congrArg Subtype.val h0
    rw [hpt, addOrderOf_zero] at he₁_ord
    exact hℓ.ne_one he₁_ord.symm
  have hunram_L : IsUnramified K L_ur := isUnramified_unramifiedExtension
  have he₁_fix : ∀ σ ∈ inertiaSubgroup K,
      Affine.Point.map σ.toAlgHom e₁_pt = e₁_pt := by
    intro σ hσ
    have hfix : σ ∈ L_ur.fixingSubgroup :=
      (inertiaSubgroup_le_fixingSubgroup_iff L_ur).2 hunram_L hσ
    have hcomp : σ.toAlgHom.comp L_ur.val = L_ur.val :=
      AlgHom.ext fun x ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix x.val x.property
    change Affine.Point.map σ.toAlgHom (Affine.Point.map L_ur.val P₀) = _
    rw [Affine.Point.map_map, hcomp]
  -- Step B: Extend `e₁` to a `ZMod ℓ`-basis `b` of `E[ℓ]`.
  let T := AddSubgroup.torsionBy (W⁄(AlgebraicClosure K)).toAffine.Point (ℓ : ℤ)
  obtain ⟨b₀⟩ :=
    WeierstrassCurve.nonempty_basis_torsionBy (W⁄(AlgebraicClosure K)).toAffine ℓ hℓΩ
  have hrank : Module.finrank (ZMod ℓ) T = 2 := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have hspan_lt : Submodule.span (ZMod ℓ) ({e₁} : Set T) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hle : Module.finrank (ZMod ℓ) (Submodule.span (ZMod ℓ) ({e₁} : Set T)) = 1 :=
      finrank_span_singleton he₁_ne
    rw [htop, finrank_top, hrank] at hle
    omega
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : T, e₂ ∉ Submodule.span (ZMod ℓ) ({e₁} : Set T) := by
    by_contra h
    push Not at h
    exact hspan_lt.ne (top_unique fun x _ ↦ h x)
  have hli : LinearIndependent (ZMod ℓ) (![e₁, e₂] : Fin 2 → T) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • e₁ + g 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have : e₂ = (-((g 1)⁻¹ * g 0)) • e₁ := by
        have h2 : g 1 • e₂ = (-g 0) • e₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg'
        calc
          e₂ = (g 1)⁻¹ • (g 1 • e₂) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (g 1)⁻¹ • ((-g 0) • e₁) := by rw [h2]
          _ = (-((g 1)⁻¹ * g 0)) • e₁ := by rw [smul_smul, mul_neg]
      exact he₂ (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg'
      exact (smul_eq_zero.mp hg').resolve_right he₁_ne
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) (ZMod ℓ) T :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [hrank, Fintype.card_fin])
  have hb0 : b 0 = e₁ := by simp [b]
  -- Step C: Show every `σ ∈ inertiaSubgroup K` acts trivially on `E[ℓ]`.
  let ψΩ : Hom (W⁄(AlgebraicClosure K)).toAffine (W⁄(AlgebraicClosure K)).toAffine :=
    ψ.map (algebraMap K (AlgebraicClosure K))
  let Φ : Module.End (ZMod ℓ) T := ψΩ.torsionLinearMap ℓ
  let A : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := LinearMap.toMatrix b b Φ
  have hdetA : A.det = (D : ZMod ℓ) := by
    rw [LinearMap.det_toMatrix, Hom.det_torsionLinearMap hℓΩ]
    exact congrArg Nat.cast
      ((Hom.degree_map ψ (algebraMap K (AlgebraicClosure K))).trans hψ_deg)
  have hΦ_sq : Φ ^ 2 = (-D : ZMod ℓ) • LinearMap.id := by
    ext x
    have h1 : (Φ ^ 2) x = Φ (Φ x) := rfl
    rw [h1, LinearMap.smul_apply, LinearMap.id_apply, Hom.torsionLinearMap_apply,
      Hom.torsionLinearMap_apply]
    have hcomp : ψΩ.pointMap (ψΩ.pointMap x.val) = (ψΩ ^ 2).pointMap x.val := by
      rw [sq, Hom.mul_def, Hom.comp_pointMap]
    rw [hcomp]
    have hψΩ_sq :
        ψΩ ^ 2 = (-D : ℤ) • (1 : Hom (W⁄(AlgebraicClosure K)).toAffine
          (W⁄(AlgebraicClosure K)).toAffine) := by
      have hmap := congrArg (·.map (algebraMap K (AlgebraicClosure K))) hψ_sq
      simp only [sq, Hom.mul_def, Hom.comp_map, Hom.map_zsmul, Hom.one_def, Hom.id_map] at hmap
      rw [sq, Hom.mul_def, Hom.one_def]
      exact hmap
    rw [hψΩ_sq, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]
    simp only [neg_smul, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
  have hA_sq : (A * A) 0 0 = -(D : ZMod ℓ) := by
    have hmat : A * A = (-D : ZMod ℓ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
      rw [← LinearMap.toMatrix_mul, ← sq, hΦ_sq, map_smul, LinearMap.toMatrix_id]
    rw [hmat]; simp
  have h2D_ne : (2 : ZMod ℓ) * (D : ZMod ℓ) ≠ 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hℓ_gt_2D
  have hinertia_triv : ∀ σ ∈ inertiaSubgroup K,
      ∀ P : (W⁄(AlgebraicClosure K)).toAffine.Point,
        ℓ • P = 0 → Affine.Point.map σ.toAlgHom P = P := by
    intro σ hσ
    let σe : Gal(AlgebraicClosure K/K) := σ
    let σ_aut : AddAut T := Multiplicative.toAdd (W.torsionGaloisAction ℓ σe)
    let σ_add : T →+ T := σ_aut.toAddMonoidHom
    let σ_lin : Module.End (ZMod ℓ) T := AddMonoidHom.toZModLinearMap ℓ σ_add
    have hσ_apply : ∀ x : T, (σ_lin x : (W⁄(AlgebraicClosure K)).toAffine.Point) =
        Affine.Point.map σe.toAlgHom x.val := fun x ↦
      (W.torsionGaloisAction_apply_coe ℓ σe x).trans (W.pointGaloisAction_apply σe x.val)
    have hσ_det : LinearMap.det σ_lin = 1 := by
      refine det_eq_of_weilPairing_eq_smul hℓΩ fun S T' ↦ ?_
      rw [one_smul]
      have hwp := W.weilPairing_torsionGaloisAction ℓ hℓΩ σe S T'
      have hS : σ_lin S = Multiplicative.toAdd (W.torsionGaloisAction ℓ σe) S := rfl
      have hT' : σ_lin T' = Multiplicative.toAdd (W.torsionGaloisAction ℓ σe) T' := rfl
      rw [hS, hT', hwp]
      apply Additive.toMul.injective
      apply Subtype.val_injective
      apply Units.val_injective
      rw [toMul_ofMul, restrictRootsOfUnity_coe_apply]
      have hroot :
          (((weilPairing (W⁄(AlgebraicClosure K)).toAffine ℓ hℓΩ S T').toMul :
            (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ^ ℓ = 1 := by
        have hm := ((weilPairing (W⁄(AlgebraicClosure K)).toAffine ℓ hℓΩ S T').toMul).property
        rw [mem_rootsOfUnity] at hm
        rw [← Units.val_pow_eq_pow_val, hm, Units.val_one]
      exact inertia_fixes_rootOfUnity hℓ hℓk hσ hroot
    let M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := LinearMap.toMatrix b b σ_lin
    have hMe₁ : σ_lin (b 0) = b 0 := by
      apply Subtype.ext
      rw [hσ_apply, hb0]
      exact he₁_fix σ hσ
    have hM00 : M 0 0 = 1 := by
      have h := congrArg (b.repr · 0) hMe₁
      simpa [M, LinearMap.toMatrix_apply] using h
    have hM10 : M 1 0 = 0 := by
      have h := congrArg (b.repr · 1) hMe₁
      simpa [M, LinearMap.toMatrix_apply] using h
    have hM11 : M 1 1 = 1 := by
      have hdetM : M.det = 1 := by rw [LinearMap.det_toMatrix, hσ_det]
      rw [Matrix.det_fin_two, hM00, hM10] at hdetM
      linear_combination hdetM
    have hMeq : M = !![1, M 0 1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM10, hM11]
    have hcomm_lin : σ_lin.comp Φ = Φ.comp σ_lin := by
      ext x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hσ_apply]
      dsimp only [Φ, T]
      rw [Hom.torsionLinearMap_apply, Hom.torsionLinearMap_apply, hσ_apply]
      exact (Hom.pointMap_map_algebraMap_map ψ σe.toAlgHom x.val).symm
    have hcomm : !![1, M 0 1; 0, 1] * A = A * !![1, M 0 1; 0, 1] := by
      rw [← hMeq, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
      exact congrArg (LinearMap.toMatrix b b) hcomm_lin
    have hM01 : M 0 1 = 0 := unipotent_eq_one_of_commute_quadratic h2D_ne hcomm hdetA hA_sq
    have hM_one : M = 1 := by
      rw [hMeq, hM01]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hσ_id : σ_lin = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_id]; exact hM_one
    intro P hP
    have hPmem :
        P ∈ AddSubgroup.torsionBy (W⁄(AlgebraicClosure K)).toAffine.Point (ℓ : ℤ) := by
      change (ℓ : ℤ) • P = 0; rw [natCast_zsmul]; exact hP
    have hfix := congrArg
      (fun f : Module.End (ZMod ℓ) T ↦
        (f ⟨P, hPmem⟩ : (W⁄(AlgebraicClosure K)).toAffine.Point)) hσ_id
    simpa [hσ_apply] using hfix
  -- Step D: Conclude `K(E[ℓ])/K` is unramified, contradicting `s.componentCount < ℓ`.
  let M_div := W.divisionField ℓ
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) M_div
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) M_div
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) M_div
  have _ := finiteIntermediateField_valuativeExtension K (SeparableClosure K) M_div
  have hunram_div : IsUnramified K M_div :=
    (W.isUnramified_divisionField_iff_forall_mem_inertiaSubgroup hℓK).2 hinertia_triv
  have hcard :
      Nat.card (AddSubgroup.torsionBy ((C.baseChange K • W)⁄M_div).toAffine.Point ℓ) =
        ℓ ^ 2 := by
    rw [← natCard_torsionBy_of_divisionField_le hℓK (le_refl M_div),
      WeierstrassCurve.baseChange, ← map_variableChange]
    exact Nat.card_congr
      (AddEquiv.torsionByCongr (Affine.Point.addEquivVariableChange _ _) ℓ).toEquiv
  exact hℓ_gt_comp.not_ge
    (le_componentCount_of_natCard_torsionBy_eq (L := M_div) hϖ hs hs₀ hℓk hcard)

/-! ### Part 3: Good reduction over a finite extension -/

/-- **Potential good reduction for CM curves over local fields**: every elliptic curve over a
nonarchimedean local field admitting a quadratic endomorphism of negative discriminant acquires
good reduction (via a `VariableChange` to an integral model with unit discriminant) over a finite
extension `L / K` inside `AlgebraicClosure K`, carrying the quadratic endomorphism along. -/
public theorem exists_finiteExtension_goodReduction_of_cm
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (φ : Hom W.toAffine W.toAffine) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
      let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
      let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
      let _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
      let _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
      ∃ (W' : WeierstrassCurve L) (_ : W'.IsElliptic) (_ : IsMinimal 𝒪[L] W')
        (_ : (integralModel 𝒪[L] W').IsElliptic) (C : VariableChange L),
        C • W⁄L = W' ∧
        ∃ φ' : Hom W'.toAffine W'.toAffine, φ' ^ 2 - b • φ' + c • 1 = 0 := by
  obtain ⟨L, hfin, hnotadd⟩ := exists_finiteExtension_not_hasAdditiveReduction W
  refine ⟨L, hfin, ?_⟩
  dsimp only at hnotadd ⊢
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let W' : WeierstrassCurve L := (W⁄L).minimal 𝒪[L]
  obtain ⟨C, hC⟩ := (W⁄L).exists_smul_eq_minimal 𝒪[L]
  have _ : (W⁄L).IsElliptic := by rw [WeierstrassCurve.baseChange]; infer_instance
  have _ : W'.IsElliptic := by dsimp only [W']; rw [← hC]; infer_instance
  have hφL : (φ.map (algebraMap K L)) ^ 2 - b • (φ.map (algebraMap K L)) + c • 1 = 0 := by
    have h1 := congrArg (·.map (algebraMap K L)) hφ
    simpa only [sq, Hom.mul_def, Hom.map_add, Hom.map_sub, Hom.comp_map, Hom.map_zsmul,
      Hom.one_def, Hom.id_map, Hom.zero_map] using h1
  obtain ⟨φ', hφ'⟩ :=
    exists_hom_quadratic_of_variableChange C hC (φ.map (algebraMap K L)) hφL
  have hnotmult : ¬ W'.HasMultiplicativeReduction 𝒪[L] :=
    not_hasMultiplicativeReduction_of_cm W' hdisc φ' hφ'
  have hgood : W'.HasGoodReduction 𝒪[L] := by
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
        (R := 𝒪[L]) (W := W') with hg | hm | ha
    · exact hg
    · exact (hnotmult hm).elim
    · exact (hnotadd ha).elim
  have hEll : (integralModel 𝒪[L] W').IsElliptic :=
    ⟨(hasGoodReduction_iff_isUnit_integralModel_Δ 𝒪[L] W').1 hgood⟩
  exact ⟨W', inferInstance, inferInstance, hEll, C, hC, φ', hφ'⟩

end TauCeti.PotentialGoodCM

end
