/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Rosati Involution, Rosati Isomorphism, and Product Picard Number Formula

This module develops Riesz representation and Hermitian adjoints with respect to positive-definite
Hermitian forms, the Rosati anti-involution `rosatiInvolution` on the rational endomorphism algebra
`X.RatEnd` of a polarized complex torus, the Rosati isomorphism
`rosatiEquiv : X.RatNeronSeveri ≃ₗ[ℚ] rosatiSymmSubmodule hH₀`, and the product Picard number
formula `(X₁.prod X₂).picardNumber = X₁.picardNumber + X₂.picardNumber + finrank ℤ (X₁.Hom X₂)` for
polarizable complex tori, under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.IsPositiveDef.rieszVec`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.IsPositiveDef.pairAdjoint`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.IsPositiveDef.adjoint`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.hermitianAdjoint`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.hermitianSelfAdjointSubmodule`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.hermitianFormSelfAdjointEquiv`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hermitianSelfAdjoint`: Riesz vectors, Hermitian
  adjoints, equivalence between Hermitian forms and `H₀`-self-adjoint endomorphisms, and real
  dimension `X.dim ^ 2`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.exists_ratHom_of_forall_im_rat`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.ratHomAdjoint`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.rosatiInvolution`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.rosatiSymmSubmodule`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.rosatiEquiv`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_eq_finrank_rosatiSymm`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_prod`: rational homomorphism adjoints,
  Rosati involution, Rosati isomorphism, and the product Picard number formula.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Riesz representation and Hermitian adjoints -/

private lemma imBilinForm_flip_injective {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] {H : HermitianForm V} (hH : H.IsPositiveDef) :
    Injective H.imBilinForm.flip := by
  rw [injective_iff_map_eq_zero]; intro v hv
  exact hH.eq_zero_of_forall_im_eq_zero fun w ↦ by
    have hw : (H w v).im = 0 := LinearMap.congr_fun hv w
    linarith [H.im_symm v w]

/-- Unique Riesz vector `u : V` representing `L : V →ₗ[ℂ] ℂ` via `H v u = L v` for positive-definite
`H`. -/
def HermitianForm.IsPositiveDef.rieszVec {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {H : HermitianForm V} (hH : H.IsPositiveDef)
    (L : V →ₗ[ℂ] ℂ) : V :=
  (H.imBilinForm.flip.linearEquivOfInjective (imBilinForm_flip_injective hH)
    Subspace.dual_finrank_eq.symm).symm
    { toFun v := (L v).im
      map_add' _ _ := by simp
      map_smul' r v := by rw [← algebraMap_smul ℂ r v, map_smul]; simp }

@[simp, grind =] theorem HermitianForm.IsPositiveDef.rieszVec_spec {V : Type u} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {H : HermitianForm V}
    (hH : H.IsPositiveDef) (L : V →ₗ[ℂ] ℂ) (v : V) : H v (hH.rieszVec L) = L v := by
  have him : ∀ x : V, (H x (hH.rieszVec L)).im = (L x).im := fun x ↦ by
    let e := H.imBilinForm.flip.linearEquivOfInjective (imBilinForm_flip_injective hH)
      Subspace.dual_finrank_eq.symm
    exact LinearMap.congr_fun (e.apply_symm_apply _) x
  refine Complex.ext ?_ (him v)
  rw [H.re_eq_im_I_smul, him (Complex.I • v), map_smul]; simp

/-- Adjoint `V₂ →ₗ[ℂ] V₁` of `T : V₁ →ₗ[ℂ] V₂` with respect to `(H₁, H₂)` (`H₁` positive-definite),
characterized by `H₁ v (pairAdjoint h₁ H₂ T w) = H₂ (T v) w`. -/
def HermitianForm.IsPositiveDef.pairAdjoint {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℝ V₁]
    [Module ℂ V₁] [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {H₁ : HermitianForm V₁} (h₁ : H₁.IsPositiveDef) (H₂ : HermitianForm V₂) (T : V₁ →ₗ[ℂ] V₂) :
    V₂ →ₗ[ℂ] V₁ where
  toFun w := h₁.rieszVec ((H₂.toLinearMapLeft w).comp T)
  map_add' w₁ w₂ := sub_eq_zero.mp <| h₁.eq_zero_of_forall_left fun v ↦ by
    rw [H₁.map_sub_right, H₁.map_add_right, h₁.rieszVec_spec, h₁.rieszVec_spec, h₁.rieszVec_spec]
    simp [H₂.map_add_right]
  map_smul' c w := sub_eq_zero.mp <| h₁.eq_zero_of_forall_left fun v ↦ by
    rw [RingHom.id_apply, H₁.map_sub_right, H₁.map_smul_right, h₁.rieszVec_spec, h₁.rieszVec_spec]
    simp [H₂.map_smul_right]

theorem HermitianForm.IsPositiveDef.pairAdjoint_spec {V₁ V₂ : Type u} [AddCommGroup V₁]
    [Module ℝ V₁] [Module ℂ V₁] [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] {H₁ : HermitianForm V₁} (h₁ : H₁.IsPositiveDef) (H₂ : HermitianForm V₂)
    (T : V₁ →ₗ[ℂ] V₂) (v : V₁) (w : V₂) : H₂ (T v) w = H₁ v (h₁.pairAdjoint H₂ T w) :=
  (h₁.rieszVec_spec ((H₂.toLinearMapLeft w).comp T) v).symm

/-- The `H₀`-Hermitian adjoint `Module.End ℂ V →ₗ[ℝ] Module.End ℂ V` for positive-definite `H₀`. -/
def HermitianForm.IsPositiveDef.adjoint {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {H₀ : HermitianForm V} (hH₀ : H₀.IsPositiveDef) :
    Module.End ℂ V →ₗ[ℝ] Module.End ℂ V where
  toFun T := hH₀.pairAdjoint H₀ T
  map_add' T₁ T₂ := LinearMap.ext fun w ↦ sub_eq_zero.mp <| hH₀.eq_zero_of_forall_left fun v ↦ by
    rw [LinearMap.add_apply, H₀.map_sub_right, H₀.map_add_right, ← hH₀.pairAdjoint_spec,
      ← hH₀.pairAdjoint_spec, ← hH₀.pairAdjoint_spec, LinearMap.add_apply, H₀.map_add_left,
      sub_self]
  map_smul' r T := LinearMap.ext fun w ↦ sub_eq_zero.mp <| hH₀.eq_zero_of_forall_left fun v ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply, H₀.map_sub_right, H₀.map_real_smul_right,
      ← hH₀.pairAdjoint_spec, ← hH₀.pairAdjoint_spec, LinearMap.smul_apply, H₀.map_real_smul_left,
      sub_self]

/-- The `H₀`-Hermitian adjoint `Module.End ℂ X.space →ₗ[ℝ] Module.End ℂ X.space` associated to a
polarization `hH₀ : X.IsPolarization H₀`. -/
def hermitianAdjoint {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : Module.End ℂ X.space →ₗ[ℝ] Module.End ℂ X.space :=
  ((isPolarization_iff X H₀).mp hH₀).2.adjoint

theorem hermitianAdjoint_spec {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) (T : Module.End ℂ X.space) (v w : X.space) :
    H₀ (T v) w = H₀ v (hermitianAdjoint hH₀ T w) :=
  ((isPolarization_iff X H₀).mp hH₀).2.pairAdjoint_spec H₀ T v w

theorem eq_hermitianAdjoint_iff {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) {S T : Module.End ℂ X.space} :
    S = hermitianAdjoint hH₀ T ↔ ∀ v w : X.space, H₀ (T v) w = H₀ v (S w) :=
  ⟨fun h ↦ h ▸ hermitianAdjoint_spec hH₀ T, fun h ↦ LinearMap.ext fun w ↦
    sub_eq_zero.mp <| ((isPolarization_iff X H₀).mp hH₀).2.eq_zero_of_forall_left fun v ↦ by
      rw [H₀.map_sub_right, ← h v w, hermitianAdjoint_spec hH₀, sub_self]⟩

@[simp, grind =] theorem hermitianAdjoint_one {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : hermitianAdjoint hH₀ 1 = 1 :=
  ((eq_hermitianAdjoint_iff hH₀).mpr fun _ _ ↦ rfl).symm

@[simp, grind =] theorem hermitianAdjoint_mul {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) (S T : Module.End ℂ X.space) :
    hermitianAdjoint hH₀ (S * T) = hermitianAdjoint hH₀ T * hermitianAdjoint hH₀ S :=
  ((eq_hermitianAdjoint_iff hH₀).mpr fun v w ↦ by
    change H₀ (S (T v)) w = H₀ v (hermitianAdjoint hH₀ T (hermitianAdjoint hH₀ S w))
    rw [hermitianAdjoint_spec hH₀, hermitianAdjoint_spec hH₀]).symm

@[simp, grind =] theorem hermitianAdjoint_hermitianAdjoint {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) (T : Module.End ℂ X.space) :
    hermitianAdjoint hH₀ (hermitianAdjoint hH₀ T) = T :=
  ((eq_hermitianAdjoint_iff hH₀).mpr fun v w ↦ by
    rw [H₀.symm w (hermitianAdjoint hH₀ T v), ← hermitianAdjoint_spec hH₀ T w v, H₀.symm,
      star_star]).symm

theorem hermitianAdjoint_involutive {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : Involutive (hermitianAdjoint hH₀) :=
  hermitianAdjoint_hermitianAdjoint hH₀

/-- The `ℝ`-submodule of `H₀`-self-adjoint `ℂ`-linear endomorphisms of `X.space`. -/
def hermitianSelfAdjointSubmodule {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : Submodule ℝ (Module.End ℂ X.space) :=
  LinearMap.eqLocus (hermitianAdjoint hH₀) LinearMap.id

@[simp, grind =] theorem mem_hermitianSelfAdjointSubmodule_iff {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) {T : Module.End ℂ X.space} :
    T ∈ hermitianSelfAdjointSubmodule hH₀ ↔ hermitianAdjoint hH₀ T = T := Iff.rfl

private def selfAdjointToHermitian {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) :
    hermitianSelfAdjointSubmodule hH₀ →ₗ[ℝ] HermitianForm X.space where
  toFun T := ⟨fun v w ↦ H₀ (T.val v) w, fun _ _ _ ↦ by rw [map_add, H₀.map_add_left],
    fun _ _ _ ↦ by rw [map_smul, H₀.map_smul_left], fun v w ↦ by
      have hT : hermitianAdjoint hH₀ T.val = T.val := T.property
      rw [hermitianAdjoint_spec hH₀, hT, H₀.symm]⟩
  map_add' T₁ T₂ := HermitianForm.ext fun v w ↦ by
    change H₀ ((T₁.val + T₂.val) v) w = H₀ (T₁.val v) w + H₀ (T₂.val v) w
    rw [LinearMap.add_apply, H₀.map_add_left]
  map_smul' r T := HermitianForm.ext fun v w ↦ by
    change H₀ ((r • T.val) v) w = (r : ℂ) * H₀ (T.val v) w
    rw [LinearMap.smul_apply, H₀.map_real_smul_left]

/-- `ℝ`-linear equivalence `HermitianForm X.space ≃ₗ[ℝ] hermitianSelfAdjointSubmodule hH₀`
characterized by `H v w = H₀ (T v) w`. -/
def hermitianFormSelfAdjointEquiv {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : HermitianForm X.space ≃ₗ[ℝ] hermitianSelfAdjointSubmodule hH₀ :=
  (LinearEquiv.ofBijective (selfAdjointToHermitian hH₀)
    ⟨fun T₁ T₂ h ↦ Subtype.ext <| LinearMap.ext fun v ↦ sub_eq_zero.mp <|
      ((isPolarization_iff X H₀).mp hH₀).2.eq_zero_of_forall_right fun w ↦ by
        rw [H₀.map_sub_left]
        exact sub_eq_zero.mpr (congrFun (congrFun (congrArg DFunLike.coe h) v) w),
      fun H ↦ by
        let hpos := ((isPolarization_iff X H₀).mp hH₀).2
        have hspec : ∀ v w : X.space, H₀ (hpos.rieszVec (H.toLinearMapLeft v)) w = H v w :=
          fun v w ↦ by
            rw [H₀.symm w _, hpos.rieszVec_spec, HermitianForm.toLinearMapLeft_apply, H.symm,
              star_star]
        let T : Module.End ℂ X.space :=
          { toFun v := hpos.rieszVec (H.toLinearMapLeft v)
            map_add' v₁ v₂ := sub_eq_zero.mp <| hpos.eq_zero_of_forall_right fun w ↦ by
              rw [H₀.map_sub_left, H₀.map_add_left, hspec, hspec, hspec, H.map_add_left, sub_self]
            map_smul' c v := sub_eq_zero.mp <| hpos.eq_zero_of_forall_right fun w ↦ by
              rw [RingHom.id_apply, H₀.map_sub_left, H₀.map_smul_left, hspec, hspec,
                H.map_smul_left, sub_self] }
        have hT : hermitianAdjoint hH₀ T = T := ((eq_hermitianAdjoint_iff hH₀).mpr fun v w ↦ by
          change H₀ (hpos.rieszVec (H.toLinearMapLeft v)) w =
            H₀ v (hpos.rieszVec (H.toLinearMapLeft w))
          rw [hspec, hpos.rieszVec_spec]; rfl).symm
        exact ⟨⟨T, hT⟩, HermitianForm.ext hspec⟩⟩).symm

@[simp, grind =] theorem hermitianFormSelfAdjointEquiv_symm_apply {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀)
    (T : hermitianSelfAdjointSubmodule hH₀) (v w : X.space) :
    (hermitianFormSelfAdjointEquiv hH₀).symm T v w = H₀ (T.val v) w := by rfl

@[simp, grind =] theorem hermitianFormSelfAdjointEquiv_apply_spec {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) (H : HermitianForm X.space)
    (v w : X.space) : H₀ ((hermitianFormSelfAdjointEquiv hH₀ H).val v) w = H v w := by
  have h := (hermitianFormSelfAdjointEquiv hH₀).symm_apply_apply H
  exact congrFun (congrFun (congrArg DFunLike.coe h) v) w

/-- The real vector space of `H₀`-self-adjoint endomorphisms has dimension `X.dim ^ 2`. -/
theorem finrank_hermitianSelfAdjoint {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) :
    Module.finrank ℝ (hermitianSelfAdjointSubmodule hH₀) = X.dim ^ 2 := by
  rw [← (hermitianFormSelfAdjointEquiv hH₀).finrank_eq, finrank_hermitianForm, X.dim_def]

/-! ### 2. Rosati involution, Rosati isomorphism, and product Picard formula -/

private lemma ratHom_im_rat {X₁ X₂ : ComplexTorus.{u}} {H₂ : HermitianForm X₂.space}
    (h₂ : X₂.IsPolarization H₂) (φ : X₁.RatHom X₂) (x : X₁.lattice) (y : X₂.lattice) :
    ∃ q : ℚ, (H₂ (ratAnalyticRep X₁ X₂ φ x.val) y.val).im = (q : ℝ) := by
  obtain ⟨n, f, hn, hnφ⟩ := exists_nat_smul_eq_toRatHom φ
  have hφ : φ = (n : ℚ)⁻¹ • toRatHom f := by
    rw [← hnφ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  obtain ⟨m, hm⟩ := ((isPolarization_iff X₂ H₂).mp h₂).1 (f.analyticRep x.val)
    (analyticRep_mem_lattice f x.property) y.val y.property
  refine ⟨(n : ℚ)⁻¹ * (m : ℚ), ?_⟩
  rw [hφ, map_smul, ratAnalyticRep_toRatHom, LinearMap.smul_apply,
    ← algebraMap_smul ℂ ((n : ℚ)⁻¹) (f.analyticRep x.val), H₂.map_smul_left]
  simp [hm]

/-- If `H₁` is a polarization on `X₁` and `S : X₂.space →ₗ[ℂ] X₁.space` pairs with `X₁.lattice`
to rational imaginary values under `H₁` on `X₂.lattice`, then `S` is a rational homomorphism. -/
theorem exists_ratHom_of_forall_im_rat {X₁ X₂ : ComplexTorus.{u}} {H₁ : HermitianForm X₁.space}
    (h₁ : X₁.IsPolarization H₁) (S : X₂.space →ₗ[ℂ] X₁.space)
    (hS : ∀ (x : X₁.lattice) (y : X₂.lattice), ∃ q : ℚ, (H₁ x.val (S y.val)).im = (q : ℝ)) :
    ∃ ψ : X₂.RatHom X₁, ratAnalyticRep X₂ X₁ ψ = S := by
  classical
  obtain ⟨hmem₁, hpos₁⟩ := (isPolarization_iff X₁ H₁).mp h₁
  let bZ₁ := Module.Free.chooseBasis ℤ X₁.lattice
  let ι₁ := Module.Free.ChooseBasisIndex ℤ X₁.lattice
  let bR₁ := bZ₁.ofZLatticeBasis ℝ X₁.lattice
  let bZ₂ := Module.Free.chooseBasis ℤ X₂.lattice
  let ι₂ := Module.Free.ChooseBasisIndex ℤ X₂.lattice
  let A : ι₁ → ι₁ → ℚ := fun i k ↦ (neronSeveriIntIm ⟨H₁, hmem₁⟩ (bZ₁ i) (bZ₁ k) : ℚ)
  have hA : ∀ i k : ι₁, (A i k : ℝ) = H₁.imBilinForm (bR₁ i) (bR₁ k) := fun i k ↦ by
    simp [A, bR₁, cast_neronSeveriIntIm]
  have hzero : ∀ u : X₁.space, (∀ i : ι₁, H₁.imBilinForm (bR₁ i) u = 0) → u = 0 := fun u hu ↦
    hpos₁.eq_zero_of_forall_im_eq_zero fun v ↦ by
      have hv : H₁.imBilinForm.flip u v = 0 := by
        rw [← bR₁.sum_repr v, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul]
        change (bR₁.repr v i) • H₁.imBilinForm (bR₁ i) u = 0
        rw [hu i, smul_zero]
      linarith [H₁.im_symm u v, show (H₁ v u).im = 0 from hv]
  let EQ : (ι₁ → ℚ) →ₗ[ℚ] (ι₁ → ℚ) :=
    { toFun d i := ∑ k : ι₁, A i k * d k
      map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' q d := funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hEQ_inj : Injective EQ := by
    rw [injective_iff_map_eq_zero]; intro d hd
    have hu0 : (∑ k : ι₁, (d k : ℝ) • bR₁ k) = 0 := hzero _ fun i ↦ by
      rw [map_sum]; simp only [map_smul, smul_eq_mul, ← hA]
      have hdi : ((EQ d i : ℚ) : ℝ) = 0 := by rw [congrFun hd i]; simp
      simpa [EQ, mul_comm] using hdi
    funext k₀
    exact Rat.cast_eq_zero (α := ℝ).mp <| by
      simpa [bR₁.repr_self, Finsupp.single_apply] using congrArg (fun u ↦ bR₁.repr u k₀) hu0
  have hEQ_surj : Surjective EQ := LinearMap.injective_iff_surjective.mp hEQ_inj
  let d : ι₂ → ι₁ → ℚ := fun j ↦ (hEQ_surj fun i ↦ (hS (bZ₁ i) (bZ₂ j)).choose).choose
  have hd_spec : ∀ (j : ι₂) (i : ι₁), (EQ (d j) i : ℝ) = (H₁ (bZ₁ i).val (S (bZ₂ j).val)).im :=
    fun j i ↦ by
      rw [congrFun (hEQ_surj fun i' ↦ (hS (bZ₁ i') (bZ₂ j)).choose).choose_spec i]
      exact ((hS (bZ₁ i) (bZ₂ j)).choose_spec).symm
  have hS_basis : ∀ j : ι₂, S (bZ₂ j).val = ∑ k : ι₁, (d j k : ℝ) • bR₁ k := fun j ↦
    (sub_eq_zero.mp <| hzero _ fun i ↦ by
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, ← hA, mul_comm (d j _ : ℝ), ← Rat.cast_mul]
      rw [← Rat.cast_sum]
      change (EQ (d j) i : ℝ) - H₁.imBilinForm (bR₁ i) (S (bZ₂ j).val) = 0
      rw [hd_spec j i, bZ₁.ofZLatticeBasis_apply ℝ X₁.lattice i, HermitianForm.imBilinForm_apply,
        sub_self]).symm
  obtain ⟨N, hN_pos, hN_int⟩ :=
    exists_nat_pos_mul_eq_int_of_finite fun p : ι₂ × ι₁ ↦ d p.1 p.2
  have hlat : ∀ v ∈ X₂.lattice, (N • S) v ∈ X₁.lattice := fun v hv ↦ by
    let y : X₂.lattice := ⟨v, hv⟩
    have hy : v = ∑ j : ι₂, bZ₂.repr y j • (bZ₂ j).val := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg (Subtype.val : X₂.lattice → X₂.space) (bZ₂.sum_repr y).symm
    rw [hy, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.map_smul_of_tower]; refine Submodule.smul_mem _ (bZ₂.repr y j) ?_
    change N • S (bZ₂ j).val ∈ X₁.lattice
    rw [hS_basis j, ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨m, hm⟩ := hN_int (j, k)
    have hmR : (N : ℝ) * (d j k : ℝ) = (m : ℝ) := by exact_mod_cast hm
    rw [smul_smul, hmR, Int.cast_smul_eq_zsmul ℝ m (bR₁ k),
      bZ₁.ofZLatticeBasis_apply ℝ X₁.lattice k]
    exact Submodule.smul_mem _ m (bZ₁ k).property
  refine ⟨(N : ℚ)⁻¹ ⊗ₜ[ℤ] Hom.ofAnalytic (N • S) hlat, ?_⟩
  rw [ratAnalyticRep_tmul, analyticRep_ofAnalytic, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_smul]

private lemma exists_ratHom_pairAdjoint {X₁ X₂ : ComplexTorus.{u}} {H₁ : HermitianForm X₁.space}
    {H₂ : HermitianForm X₂.space} (h₁ : X₁.IsPolarization H₁) (h₂ : X₂.IsPolarization H₂)
    (φ : X₁.RatHom X₂) : ∃ ψ : X₂.RatHom X₁, ratAnalyticRep X₂ X₁ ψ =
      ((isPolarization_iff X₁ H₁).mp h₁).2.pairAdjoint H₂ (ratAnalyticRep X₁ X₂ φ) :=
  exists_ratHom_of_forall_im_rat h₁ _ fun x y ↦ by
    rw [← ((isPolarization_iff X₁ H₁).mp h₁).2.pairAdjoint_spec H₂]
    exact ratHom_im_rat h₂ φ x y

/-- Rational `(H₁, H₂)`-adjoint `X₁.RatHom X₂ →ₗ[ℚ] X₂.RatHom X₁` between polarized complex tori. -/
def ratHomAdjoint {X₁ X₂ : ComplexTorus.{u}} {H₁ : HermitianForm X₁.space}
    {H₂ : HermitianForm X₂.space} (h₁ : X₁.IsPolarization H₁) (h₂ : X₂.IsPolarization H₂) :
    X₁.RatHom X₂ →ₗ[ℚ] X₂.RatHom X₁ where
  toFun φ := (exists_ratHom_pairAdjoint h₁ h₂ φ).choose
  map_add' φ₁ φ₂ := ratAnalyticRep_injective X₂ X₁ <| by
    rw [(exists_ratHom_pairAdjoint h₁ h₂ (φ₁ + φ₂)).choose_spec, map_add (ratAnalyticRep X₂ X₁),
      (exists_ratHom_pairAdjoint h₁ h₂ φ₁).choose_spec,
      (exists_ratHom_pairAdjoint h₁ h₂ φ₂).choose_spec]
    refine LinearMap.ext fun w ↦ sub_eq_zero.mp <|
      ((isPolarization_iff X₁ H₁).mp h₁).2.eq_zero_of_forall_left fun v ↦ ?_
    rw [LinearMap.add_apply, H₁.map_sub_right, H₁.map_add_right,
      ← HermitianForm.IsPositiveDef.pairAdjoint_spec,
      ← HermitianForm.IsPositiveDef.pairAdjoint_spec,
      ← HermitianForm.IsPositiveDef.pairAdjoint_spec, map_add, LinearMap.add_apply,
      H₂.map_add_left, sub_self]
  map_smul' q φ := ratAnalyticRep_injective X₂ X₁ <| by
    rw [RingHom.id_apply, (exists_ratHom_pairAdjoint h₁ h₂ (q • φ)).choose_spec,
      map_smul (ratAnalyticRep X₂ X₁), (exists_ratHom_pairAdjoint h₁ h₂ φ).choose_spec]
    refine LinearMap.ext fun w ↦ sub_eq_zero.mp <|
      ((isPolarization_iff X₁ H₁).mp h₁).2.eq_zero_of_forall_left fun v ↦ ?_
    let adj := ((isPolarization_iff X₁ H₁).mp h₁).2.pairAdjoint H₂
    rw [LinearMap.smul_apply, H₁.map_sub_right,
      ← algebraMap_smul ℂ q (adj (ratAnalyticRep X₁ X₂ φ) w), H₁.map_smul_right,
      ← HermitianForm.IsPositiveDef.pairAdjoint_spec,
      ← HermitianForm.IsPositiveDef.pairAdjoint_spec, map_smul, LinearMap.smul_apply,
      ← algebraMap_smul ℂ q (ratAnalyticRep X₁ X₂ φ v), H₂.map_smul_left]; simp

theorem ratAnalyticRep_ratHomAdjoint {X₁ X₂ : ComplexTorus.{u}} {H₁ : HermitianForm X₁.space}
    {H₂ : HermitianForm X₂.space} (h₁ : X₁.IsPolarization H₁) (h₂ : X₂.IsPolarization H₂)
    (φ : X₁.RatHom X₂) : ratAnalyticRep X₂ X₁ (ratHomAdjoint h₁ h₂ φ) =
      ((isPolarization_iff X₁ H₁).mp h₁).2.pairAdjoint H₂ (ratAnalyticRep X₁ X₂ φ) :=
  (exists_ratHom_pairAdjoint h₁ h₂ φ).choose_spec

/-- The **Rosati involution** `X.RatEnd →ₗ[ℚ] X.RatEnd` induced by a polarization `hH₀`. -/
def rosatiInvolution {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : X.RatEnd →ₗ[ℚ] X.RatEnd := ratHomAdjoint hH₀ hH₀

@[simp, grind =] theorem ratEndAnalyticAlgHom_rosatiInvolution {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) (φ : X.RatEnd) :
    ratEndAnalyticAlgHom X (rosatiInvolution hH₀ φ) =
      hermitianAdjoint hH₀ (ratEndAnalyticAlgHom X φ) := by
  rw [ratEndAnalyticAlgHom_eq_ratAnalyticRep, ratEndAnalyticAlgHom_eq_ratAnalyticRep]
  exact ratAnalyticRep_ratHomAdjoint hH₀ hH₀ φ

@[simp, grind =] theorem rosatiInvolution_one {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : rosatiInvolution hH₀ 1 = 1 :=
  ratEndAnalyticAlgHom_injective X <| by simp

@[simp, grind =] theorem rosatiInvolution_mul {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) (φ ψ : X.RatEnd) :
    rosatiInvolution hH₀ (φ * ψ) = rosatiInvolution hH₀ ψ * rosatiInvolution hH₀ φ :=
  ratEndAnalyticAlgHom_injective X <| by simp

@[simp, grind =] theorem rosatiInvolution_rosatiInvolution {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) (φ : X.RatEnd) :
    rosatiInvolution hH₀ (rosatiInvolution hH₀ φ) = φ :=
  ratEndAnalyticAlgHom_injective X <| by simp

theorem rosatiInvolution_involutive {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : Involutive (rosatiInvolution hH₀) :=
  rosatiInvolution_rosatiInvolution hH₀

/-- The `ℚ`-submodule of Rosati-symmetric rational endomorphisms `{φ : X.RatEnd | φ† = φ}`. -/
def rosatiSymmSubmodule {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : Submodule ℚ X.RatEnd :=
  LinearMap.eqLocus (rosatiInvolution hH₀) LinearMap.id

@[simp, grind =] theorem mem_rosatiSymmSubmodule_iff {X : ComplexTorus.{u}}
    {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) {φ : X.RatEnd} :
    φ ∈ rosatiSymmSubmodule hH₀ ↔ rosatiInvolution hH₀ φ = φ := Iff.rfl

private def rosatiSymmToRatNS {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) : rosatiSymmSubmodule hH₀ →ₗ[ℚ] X.RatNeronSeveri where
  toFun φ := (ratNeronSeveriEquiv X).symm
    ⟨(hermitianFormSelfAdjointEquiv hH₀).symm ⟨ratEndAnalyticAlgHom X φ.val, by
        have hφ : rosatiInvolution hH₀ φ.val = φ.val := φ.property
        rw [mem_hermitianSelfAdjointSubmodule_iff, ← ratEndAnalyticAlgHom_rosatiInvolution, hφ]⟩,
      fun v hv w hw ↦ by
        change ∃ q : ℚ, (H₀ (ratEndAnalyticAlgHom X φ.val v) w).im = (q : ℝ)
        rw [ratEndAnalyticAlgHom_eq_ratAnalyticRep]
        exact ratHom_im_rat hH₀ φ.val ⟨v, hv⟩ ⟨w, hw⟩⟩
  map_add' φ₁ φ₂ := ratNeronSeveriToHermitian_injective X <| HermitianForm.ext fun v w ↦ by
    simp [← coe_ratNeronSeveriEquiv_apply, H₀.map_add_left]
  map_smul' q φ := ratNeronSeveriToHermitian_injective X <| HermitianForm.ext fun v w ↦ by
    simp [← coe_ratNeronSeveriEquiv_apply, ← algebraMap_smul ℂ q, H₀.map_smul_left]

/-- **Rosati isomorphism**: `ℚ`-linear equivalence `X.RatNeronSeveri ≃ₗ[ℚ] rosatiSymmSubmodule hH₀`
characterized by `ratNeronSeveriToHermitian X α v w = H₀ (ratEndAnalyticAlgHom X φ v) w`. -/
def rosatiEquiv {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space} (hH₀ : X.IsPolarization H₀) :
    X.RatNeronSeveri ≃ₗ[ℚ] rosatiSymmSubmodule hH₀ :=
  (LinearEquiv.ofBijective (rosatiSymmToRatNS hH₀)
    ⟨fun φ₁ φ₂ h ↦ by
        dsimp only [rosatiSymmToRatNS, LinearMap.coe_mk, AddHom.coe_mk] at h
        have h1 := congrArg Subtype.val ((ratNeronSeveriEquiv X).symm.injective h)
        have h2 := congrArg Subtype.val ((hermitianFormSelfAdjointEquiv hH₀).symm.injective h1)
        exact Subtype.ext (ratEndAnalyticAlgHom_injective X h2),
      fun α ↦ by
        let T := hermitianFormSelfAdjointEquiv hH₀ (ratNeronSeveriToHermitian X α)
        obtain ⟨φ, hφ⟩ := exists_ratHom_of_forall_im_rat hH₀ T.val fun x y ↦ by
          obtain ⟨q, hq⟩ := ratNeronSeveriToHermitian_mem X α y.val y.property x.val x.property
          refine ⟨-q, ?_⟩
          rw [H₀.im_symm (T.val y.val) x.val, hermitianFormSelfAdjointEquiv_apply_spec, hq,
              Rat.cast_neg]
        have hφ_end : ratEndAnalyticAlgHom X φ = T.val := by
          rwa [ratEndAnalyticAlgHom_eq_ratAnalyticRep]
        have hsym : φ ∈ rosatiSymmSubmodule hH₀ := (mem_rosatiSymmSubmodule_iff hH₀).mpr <|
          ratEndAnalyticAlgHom_injective X <| by
            rw [ratEndAnalyticAlgHom_rosatiInvolution, hφ_end]; exact T.property
        refine ⟨⟨φ, hsym⟩, (ratNeronSeveriEquiv X).injective <| Subtype.ext ?_⟩
        dsimp only [rosatiSymmToRatNS, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearEquiv.apply_symm_apply, coe_ratNeronSeveriEquiv_apply]
        exact HermitianForm.ext fun v w ↦ by
          rw [hermitianFormSelfAdjointEquiv_symm_apply]
          change H₀ (ratEndAnalyticAlgHom X φ v) w = ratNeronSeveriToHermitian X α v w
          rw [hφ_end, hermitianFormSelfAdjointEquiv_apply_spec]⟩).symm

@[simp, grind =] theorem rosatiEquiv_apply_spec {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) (α : X.RatNeronSeveri) (v w : X.space) :
    H₀ (ratEndAnalyticAlgHom X (rosatiEquiv hH₀ α).val v) w =
        ratNeronSeveriToHermitian X α v w := by
  have h1 : rosatiSymmToRatNS hH₀ (rosatiEquiv hH₀ α) = α :=
    (rosatiEquiv hH₀).symm_apply_apply α
  have h2 := congrArg (Subtype.val ∘ ratNeronSeveriEquiv X) h1
  simp only [Function.comp_apply, rosatiSymmToRatNS, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, coe_ratNeronSeveriEquiv_apply] at h2
  have h3 := congrFun (congrFun (congrArg DFunLike.coe h2) v) w
  rwa [hermitianFormSelfAdjointEquiv_symm_apply] at h3

/-- The Picard number of a polarized complex torus equals the `ℚ`-dimension of its Rosati-symmetric
rational endomorphisms. -/
theorem picardNumber_eq_finrank_rosatiSymm {X : ComplexTorus.{u}} {H₀ : HermitianForm X.space}
    (hH₀ : X.IsPolarization H₀) :
    X.picardNumber = Module.finrank ℚ (rosatiSymmSubmodule hH₀) := by
  rw [← finrank_ratNeronSeveri, (rosatiEquiv hH₀).finrank_eq]

private lemma hermitianForm_prod_block {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (H₁ : HermitianForm V₁) (H₂ : HermitianForm V₂)
    (HP : (V₁ × V₂) → (V₁ × V₂) → ℂ) (hHP : ∀ x y : V₁ × V₂, HP x y = H₁ x.1 y.1 + H₂ x.2 y.2)
    (A₁ : V₁ →ₗ[ℂ] V₁) (B₁ : V₂ →ₗ[ℂ] V₁) (C₁ : V₁ →ₗ[ℂ] V₂) (D₁ : V₂ →ₗ[ℂ] V₂)
    (hA : ∀ x y : V₁, H₁ (A₁ x) y = H₁ x (A₁ y))
    (hD : ∀ x y : V₂, H₂ (D₁ x) y = H₂ x (D₁ y))
    (hBC : ∀ (x : V₁) (y : V₂), H₂ (C₁ x) y = H₁ x (B₁ y)) (v w : V₁ × V₂) :
    HP ((LinearMap.inl ℂ V₁ V₂ ∘ₗ A₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
          LinearMap.inl ℂ V₁ V₂ ∘ₗ B₁ ∘ₗ LinearMap.snd ℂ V₁ V₂ +
          LinearMap.inr ℂ V₁ V₂ ∘ₗ C₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
          LinearMap.inr ℂ V₁ V₂ ∘ₗ D₁ ∘ₗ LinearMap.snd ℂ V₁ V₂) v) w =
      HP v ((LinearMap.inl ℂ V₁ V₂ ∘ₗ A₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
          LinearMap.inl ℂ V₁ V₂ ∘ₗ B₁ ∘ₗ LinearMap.snd ℂ V₁ V₂ +
          LinearMap.inr ℂ V₁ V₂ ∘ₗ C₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
          LinearMap.inr ℂ V₁ V₂ ∘ₗ D₁ ∘ₗ LinearMap.snd ℂ V₁ V₂) w) := by
  rw [hHP, hHP]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
    H₁.map_add_left, H₁.map_add_right, H₂.map_add_left, H₂.map_add_right]
  have hCB : H₁ (B₁ v.2) w.1 = H₂ v.2 (C₁ w.1) := by
    rw [H₁.symm w.1 _, ← hBC w.1 v.2, H₂.symm, star_star]
  linear_combination hA v.1 w.1 + hD v.2 w.2 + hBC v.1 w.2 + hCB

private lemma linearMap_prod_block_apply {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (A₁ : V₁ →ₗ[ℂ] V₁) (B₁ : V₂ →ₗ[ℂ] V₁)
    (C₁ : V₁ →ₗ[ℂ] V₂) (D₁ : V₂ →ₗ[ℂ] V₂) (v : V₁ × V₂) :
    (LinearMap.inl ℂ V₁ V₂ ∘ₗ A₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
        LinearMap.inl ℂ V₁ V₂ ∘ₗ B₁ ∘ₗ LinearMap.snd ℂ V₁ V₂ +
        LinearMap.inr ℂ V₁ V₂ ∘ₗ C₁ ∘ₗ LinearMap.fst ℂ V₁ V₂ +
        LinearMap.inr ℂ V₁ V₂ ∘ₗ D₁ ∘ₗ LinearMap.snd ℂ V₁ V₂) v =
      (A₁ v.1 + B₁ v.2, C₁ v.1 + D₁ v.2) := by
  ext <;> simp

private lemma linearMap_prod_reconstruct {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (F : V₁ × V₂ →ₗ[ℂ] V₁ × V₂) (v : V₁ × V₂) :
    (LinearMap.inl ℂ V₁ V₂ ∘ₗ (LinearMap.fst ℂ V₁ V₂ ∘ₗ F ∘ₗ LinearMap.inl ℂ V₁ V₂) ∘ₗ
          LinearMap.fst ℂ V₁ V₂ +
        LinearMap.inl ℂ V₁ V₂ ∘ₗ (LinearMap.fst ℂ V₁ V₂ ∘ₗ F ∘ₗ LinearMap.inr ℂ V₁ V₂) ∘ₗ
          LinearMap.snd ℂ V₁ V₂ +
        LinearMap.inr ℂ V₁ V₂ ∘ₗ (LinearMap.snd ℂ V₁ V₂ ∘ₗ F ∘ₗ LinearMap.inl ℂ V₁ V₂) ∘ₗ
          LinearMap.fst ℂ V₁ V₂ +
        LinearMap.inr ℂ V₁ V₂ ∘ₗ (LinearMap.snd ℂ V₁ V₂ ∘ₗ F ∘ₗ LinearMap.inr ℂ V₁ V₂) ∘ₗ
          LinearMap.snd ℂ V₁ V₂) v = F v := by
  have hv : ((v.1, (0 : V₂)) : V₁ × V₂) + ((0 : V₁), v.2) = v := by ext <;> simp
  rw [linearMap_prod_block_apply]
  conv_rhs => rw [← hv, map_add]
  ext <;> simp

private def prodLiftBlock {X₁ X₂ A B : ComplexTorus.{u}}
    (u : B.RatHom (X₁.prod X₂)) (v : (X₁.prod X₂).RatHom A) :
    A.RatHom B →ₗ[ℚ] (X₁.prod X₂).RatEnd :=
  (RatHom.comp (X₁.prod X₂) B (X₁.prod X₂) u).comp
    (LinearMap.flip (RatHom.comp (X₁.prod X₂) A B) v)

private lemma prodLiftBlock_rep {X₁ X₂ A B : ComplexTorus.{u}}
    (u : B.RatHom (X₁.prod X₂)) (v : (X₁.prod X₂).RatHom A) (ψ : A.RatHom B) :
    ratEndAnalyticAlgHom (X₁.prod X₂) (prodLiftBlock u v ψ) =
      (ratAnalyticRep B (X₁.prod X₂) u).comp
        ((ratAnalyticRep A B ψ).comp (ratAnalyticRep (X₁.prod X₂) A v)) := by
  rw [prodLiftBlock, LinearMap.comp_apply, LinearMap.flip_apply,
    ratEndAnalyticAlgHom_eq_ratAnalyticRep, ratAnalyticRep_comp, ratAnalyticRep_comp]

private def prodSandwich {X₁ X₂ A B : ComplexTorus.{u}}
    (u : (X₁.prod X₂).RatHom B) (v : A.RatHom (X₁.prod X₂)) :
    (X₁.prod X₂).RatEnd →ₗ[ℚ] A.RatHom B :=
  (RatHom.comp A (X₁.prod X₂) B u).comp
    (LinearMap.flip (RatHom.comp A (X₁.prod X₂) (X₁.prod X₂)) v)

private lemma prodSandwich_rep {X₁ X₂ A B : ComplexTorus.{u}}
    (u : (X₁.prod X₂).RatHom B) (v : A.RatHom (X₁.prod X₂)) (Φ : (X₁.prod X₂).RatEnd) :
    ratAnalyticRep A B (prodSandwich u v Φ) =
      (ratAnalyticRep (X₁.prod X₂) B u).comp
        ((ratEndAnalyticAlgHom (X₁.prod X₂) Φ).comp (ratAnalyticRep A (X₁.prod X₂) v)) := by
  rw [prodSandwich, LinearMap.comp_apply, LinearMap.flip_apply, ratAnalyticRep_comp,
    ratAnalyticRep_comp, ← ratEndAnalyticAlgHom_eq_ratAnalyticRep]

private lemma prod_block_mem_rosatiSymm {X₁ X₂ : ComplexTorus.{u}}
    {H₁ : HermitianForm X₁.space} {H₂ : HermitianForm X₂.space}
    {HP : HermitianForm (X₁.prod X₂).space}
    (hHP_apply : ∀ x y : X₁.space × X₂.space, HP x y = H₁ x.1 y.1 + H₂ x.2 y.2)
    (hH₁ : X₁.IsPolarization H₁) (hH₂ : X₂.IsPolarization H₂)
    (hH : (X₁.prod X₂).IsPolarization HP)
    (α : rosatiSymmSubmodule hH₁) (δ : rosatiSymmSubmodule hH₂) (γ : X₁.RatHom X₂) :
    prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (fst X₁ X₂)) α.val +
      prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (snd X₁ X₂)) (ratHomAdjoint hH₁ hH₂ γ) +
      prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (fst X₁ X₂)) γ +
      prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (snd X₁ X₂)) δ.val ∈
      rosatiSymmSubmodule hH := by
  rw [mem_rosatiSymmSubmodule_iff]; refine ratEndAnalyticAlgHom_injective (X₁.prod X₂) ?_
  rw [ratEndAnalyticAlgHom_rosatiInvolution]; symm; rw [eq_hermitianAdjoint_iff hH]
  intro v w
  have hα : hermitianAdjoint hH₁ (ratEndAnalyticAlgHom X₁ α.val) =
      ratEndAnalyticAlgHom X₁ α.val := by
    rw [← ratEndAnalyticAlgHom_rosatiInvolution, (mem_rosatiSymmSubmodule_iff hH₁).mp α.property]
  have hδ : hermitianAdjoint hH₂ (ratEndAnalyticAlgHom X₂ δ.val) =
      ratEndAnalyticAlgHom X₂ δ.val := by
    rw [← ratEndAnalyticAlgHom_rosatiInvolution, (mem_rosatiSymmSubmodule_iff hH₂).mp δ.property]
  have hγ := ((isPolarization_iff X₁ H₁).mp hH₁).2.pairAdjoint_spec H₂ (ratAnalyticRep X₁ X₂ γ)
  have hβ := ratAnalyticRep_ratHomAdjoint hH₁ hH₂ γ
  simp only [map_add, prodLiftBlock_rep, ratAnalyticRep_toRatHom, analyticRep_inl,
    analyticRep_inr, analyticRep_fst, analyticRep_snd, ← ratEndAnalyticAlgHom_eq_ratAnalyticRep]
  exact hermitianForm_prod_block H₁ H₂ (fun x y ↦ HP x y) hHP_apply
    (ratEndAnalyticAlgHom X₁ α.val) (ratAnalyticRep X₂ X₁ (ratHomAdjoint hH₁ hH₂ γ))
    (ratAnalyticRep X₁ X₂ γ) (ratEndAnalyticAlgHom X₂ δ.val)
    (fun x y ↦ by rw [hermitianAdjoint_spec hH₁, hα])
    (fun x y ↦ by rw [hermitianAdjoint_spec hH₂, hδ])
    (fun x y ↦ by rw [hβ, hγ]) v w

private def rosatiSymmProdLinearMap {X₁ X₂ : ComplexTorus.{u}}
    {H₁ : HermitianForm X₁.space} {H₂ : HermitianForm X₂.space}
    {HP : HermitianForm (X₁.prod X₂).space}
    (hHP_apply : ∀ x y : X₁.space × X₂.space, HP x y = H₁ x.1 y.1 + H₂ x.2 y.2)
    (hH₁ : X₁.IsPolarization H₁) (hH₂ : X₂.IsPolarization H₂)
    (hH : (X₁.prod X₂).IsPolarization HP) :
    (rosatiSymmSubmodule hH₁ × rosatiSymmSubmodule hH₂ × X₁.RatHom X₂) →ₗ[ℚ]
      rosatiSymmSubmodule hH where
  toFun t :=
    ⟨prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (fst X₁ X₂)) t.1.val +
      prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (snd X₁ X₂)) (ratHomAdjoint hH₁ hH₂ t.2.2) +
      prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (fst X₁ X₂)) t.2.2 +
      prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (snd X₁ X₂)) t.2.1.val,
      prod_block_mem_rosatiSymm hHP_apply hH₁ hH₂ hH t.1 t.2.1 t.2.2⟩
  map_add' a b := Subtype.ext <| by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' q a := Subtype.ext <| by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Submodule.coe_smul, map_smul,
      smul_add]

private lemma prodLiftBlock_sum_apply {X₁ X₂ : ComplexTorus.{u}}
    (α : X₁.RatEnd) (β : X₂.RatHom X₁) (γ : X₁.RatHom X₂) (δ : X₂.RatEnd)
    (v : X₁.space × X₂.space) :
    ratEndAnalyticAlgHom (X₁.prod X₂)
        (prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (fst X₁ X₂)) α +
          prodLiftBlock (toRatHom (inl X₁ X₂)) (toRatHom (snd X₁ X₂)) β +
          prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (fst X₁ X₂)) γ +
          prodLiftBlock (toRatHom (inr X₁ X₂)) (toRatHom (snd X₁ X₂)) δ) v =
      (ratEndAnalyticAlgHom X₁ α v.1 + ratAnalyticRep X₂ X₁ β v.2,
        ratAnalyticRep X₁ X₂ γ v.1 + ratEndAnalyticAlgHom X₂ δ v.2) := by
  simp only [map_add, prodLiftBlock_rep, ratAnalyticRep_toRatHom, analyticRep_inl,
    analyticRep_inr, analyticRep_fst, analyticRep_snd, ← ratEndAnalyticAlgHom_eq_ratAnalyticRep]
  exact linearMap_prod_block_apply (ratEndAnalyticAlgHom X₁ α) (ratAnalyticRep X₂ X₁ β)
    (ratAnalyticRep X₁ X₂ γ) (ratEndAnalyticAlgHom X₂ δ) v

/-- **Product Picard number formula**: for polarizable complex tori `X₁` and `X₂`,
`(X₁.prod X₂).picardNumber = X₁.picardNumber + X₂.picardNumber + finrank ℤ (X₁.Hom X₂)`. -/
theorem picardNumber_prod {X₁ X₂ : ComplexTorus.{u}} (h₁ : X₁.IsPolarizable)
    (h₂ : X₂.IsPolarizable) :
    (X₁.prod X₂).picardNumber =
      X₁.picardNumber + X₂.picardNumber + Module.finrank ℤ (X₁.Hom X₂) := by
  obtain ⟨H₁, hH₁⟩ := h₁; obtain ⟨H₂, hH₂⟩ := h₂
  let HP : HermitianForm (X₁.prod X₂).space := H₁.prod H₂
  have hHP_apply : ∀ x y : (X₁.prod X₂).space, HP x y = H₁ x.1 y.1 + H₂ x.2 y.2 := fun _ _ ↦ rfl
  have hH : (X₁.prod X₂).IsPolarization HP := hH₁.prod hH₂
  let e : (rosatiSymmSubmodule hH₁ × rosatiSymmSubmodule hH₂ × X₁.RatHom X₂) ≃ₗ[ℚ]
      rosatiSymmSubmodule hH := LinearEquiv.ofBijective
    (rosatiSymmProdLinearMap hHP_apply hH₁ hH₂ hH)
    ⟨fun a b hab ↦ by
        have hT := congrArg (ratEndAnalyticAlgHom (X₁.prod X₂) ∘ Subtype.val) hab
        dsimp only [Function.comp_apply, rosatiSymmProdLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk] at hT
        have hpt : ∀ v : X₁.space × X₂.space,
            (ratEndAnalyticAlgHom X₁ a.1.val v.1 +
                ratAnalyticRep X₂ X₁ (ratHomAdjoint hH₁ hH₂ a.2.2) v.2,
              ratAnalyticRep X₁ X₂ a.2.2 v.1 + ratEndAnalyticAlgHom X₂ a.2.1.val v.2) =
            (ratEndAnalyticAlgHom X₁ b.1.val v.1 +
                ratAnalyticRep X₂ X₁ (ratHomAdjoint hH₁ hH₂ b.2.2) v.2,
              ratAnalyticRep X₁ X₂ b.2.2 v.1 + ratEndAnalyticAlgHom X₂ b.2.1.val v.2) := fun v ↦ by
          have hv := LinearMap.congr_fun hT v
          rwa [prodLiftBlock_sum_apply, prodLiftBlock_sum_apply] at hv
        have h1 : a.1 = b.1 := Subtype.ext <| ratEndAnalyticAlgHom_injective X₁ <|
          LinearMap.ext fun v₁ ↦ by
            have := congrArg Prod.fst (hpt (v₁, 0)); simp only [map_zero, add_zero] at this
            exact this
        have h2 : a.2.1 = b.2.1 := Subtype.ext <| ratEndAnalyticAlgHom_injective X₂ <|
          LinearMap.ext fun v₂ ↦ by
            have := congrArg Prod.snd (hpt (0, v₂)); simp only [map_zero, zero_add] at this
            exact this
        have h3 : a.2.2 = b.2.2 := ratAnalyticRep_injective X₁ X₂ <| LinearMap.ext fun v₁ ↦ by
          have := congrArg Prod.snd (hpt (v₁, 0)); simp only [map_zero, add_zero] at this
          exact this
        exact Prod.ext h1 (Prod.ext h2 h3),
      fun Ψ ↦ by
        let i₁ := toRatHom (inl X₁ X₂); let i₂ := toRatHom (inr X₁ X₂)
        let p₁ := toRatHom (fst X₁ X₂); let p₂ := toRatHom (snd X₁ X₂)
        let F : (X₁.prod X₂).space →ₗ[ℂ] (X₁.prod X₂).space :=
          ratEndAnalyticAlgHom (X₁.prod X₂) Ψ.val
        let α₀ : X₁.RatEnd := prodSandwich p₁ i₁ Ψ.val
        let δ₀ : X₂.RatEnd := prodSandwich p₂ i₂ Ψ.val
        let γ₀ : X₁.RatHom X₂ := prodSandwich p₂ i₁ Ψ.val
        let β₀ : X₂.RatHom X₁ := prodSandwich p₁ i₂ Ψ.val
        have hα_rep : ratEndAnalyticAlgHom X₁ α₀ =
            LinearMap.fst ℂ X₁.space X₂.space ∘ₗ F ∘ₗ LinearMap.inl ℂ X₁.space X₂.space := by
          simp only [α₀, ratEndAnalyticAlgHom_eq_ratAnalyticRep, prodSandwich_rep, i₁, p₁,
            ratAnalyticRep_toRatHom, analyticRep_inl, analyticRep_fst]; rfl
        have hδ_rep : ratEndAnalyticAlgHom X₂ δ₀ =
            LinearMap.snd ℂ X₁.space X₂.space ∘ₗ F ∘ₗ LinearMap.inr ℂ X₁.space X₂.space := by
          simp only [δ₀, ratEndAnalyticAlgHom_eq_ratAnalyticRep, prodSandwich_rep, i₂, p₂,
            ratAnalyticRep_toRatHom, analyticRep_inr, analyticRep_snd]; rfl
        have hγ_rep : ratAnalyticRep X₁ X₂ γ₀ =
            LinearMap.snd ℂ X₁.space X₂.space ∘ₗ F ∘ₗ LinearMap.inl ℂ X₁.space X₂.space := by
          simp only [γ₀, prodSandwich_rep, i₁, p₂, ratAnalyticRep_toRatHom, analyticRep_inl,
            analyticRep_snd]; rfl
        have hβ_rep : ratAnalyticRep X₂ X₁ β₀ =
            LinearMap.fst ℂ X₁.space X₂.space ∘ₗ F ∘ₗ LinearMap.inr ℂ X₁.space X₂.space := by
          simp only [β₀, prodSandwich_rep, i₂, p₁, ratAnalyticRep_toRatHom, analyticRep_inr,
            analyticRep_fst]; rfl
        have hS : hermitianAdjoint hH F = F := by
          change hermitianAdjoint hH (ratEndAnalyticAlgHom (X₁.prod X₂) Ψ.val) = _
          rw [← ratEndAnalyticAlgHom_rosatiInvolution,
              (mem_rosatiSymmSubmodule_iff hH).mp Ψ.property]
        have hpair : ∀ v w : X₁.space × X₂.space,
            H₁ (F v).1 w.1 + H₂ (F v).2 w.2 = H₁ v.1 (F w).1 + H₂ v.2 (F w).2 :=
          fun v w ↦ by
            let v' : (X₁.prod X₂).space := v; let w' : (X₁.prod X₂).space := w
            change HP (F v') w' = HP v' (F w')
            rw [hermitianAdjoint_spec hH, hS]
        have hα_sym : α₀ ∈ rosatiSymmSubmodule hH₁ := by
          rw [mem_rosatiSymmSubmodule_iff]; refine ratEndAnalyticAlgHom_injective X₁ ?_
          rw [ratEndAnalyticAlgHom_rosatiInvolution]; symm; rw [eq_hermitianAdjoint_iff hH₁]
          intro v₁ w₁
          have hp := hpair (v₁, 0) (w₁, 0)
          rw [H₂.map_zero_right, H₂.map_zero_left, add_zero, add_zero] at hp
          rw [hα_rep]; exact hp
        have hδ_sym : δ₀ ∈ rosatiSymmSubmodule hH₂ := by
          rw [mem_rosatiSymmSubmodule_iff]; refine ratEndAnalyticAlgHom_injective X₂ ?_
          rw [ratEndAnalyticAlgHom_rosatiInvolution]; symm; rw [eq_hermitianAdjoint_iff hH₂]
          intro v₂ w₂
          have hp := hpair (0, v₂) (0, w₂)
          rw [H₁.map_zero_right, H₁.map_zero_left, zero_add, zero_add] at hp
          rw [hδ_rep]; exact hp
        have hβ_eq : β₀ = ratHomAdjoint hH₁ hH₂ γ₀ := ratAnalyticRep_injective X₂ X₁ <| by
          rw [ratAnalyticRep_ratHomAdjoint]
          refine LinearMap.ext fun w₂ ↦ sub_eq_zero.mp <|
            ((isPolarization_iff X₁ H₁).mp hH₁).2.eq_zero_of_forall_left fun v₁ ↦ ?_
          rw [H₁.map_sub_right, ← HermitianForm.IsPositiveDef.pairAdjoint_spec]
          have hcross := hpair (v₁, 0) (0, w₂)
          rw [H₁.map_zero_right, H₂.map_zero_left, zero_add, add_zero] at hcross
          have h1 : H₂ (ratAnalyticRep X₁ X₂ γ₀ v₁) w₂ = H₂ (F (v₁, 0)).2 w₂ := by
            rw [hγ_rep]; rfl
          have h2 : H₁ v₁ (ratAnalyticRep X₂ X₁ β₀ w₂) = H₁ v₁ (F (0, w₂)).1 := by
            rw [hβ_rep]; rfl
          rw [h1, h2, ← hcross, sub_self]
        refine ⟨(⟨α₀, hα_sym⟩, ⟨δ₀, hδ_sym⟩, γ₀), Subtype.ext <|
          ratEndAnalyticAlgHom_injective (X₁.prod X₂) <| LinearMap.ext fun v ↦ ?_⟩
        dsimp only [rosatiSymmProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← hβ_eq]
        simp only [map_add, prodLiftBlock_rep, ratAnalyticRep_toRatHom,
          analyticRep_inl, analyticRep_inr, analyticRep_fst, analyticRep_snd,
          ← ratEndAnalyticAlgHom_eq_ratAnalyticRep, hα_rep, hβ_rep, hγ_rep, hδ_rep]
        exact linearMap_prod_reconstruct F v⟩
  rw [picardNumber_eq_finrank_rosatiSymm hH, picardNumber_eq_finrank_rosatiSymm hH₁,
    picardNumber_eq_finrank_rosatiSymm hH₂, ← finrank_ratHom X₁ X₂, ← e.finrank_eq,
    Module.finrank_prod, Module.finrank_prod, add_assoc]

end ComplexTorus

end PaperLib.AlgebraicGeometry
