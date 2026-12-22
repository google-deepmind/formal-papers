/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Automorphisms of `SL(2, k)` and `PSL(2, k)`

This module establishes Steinberg's classification of automorphisms of `SL(2, k)` and `PSL(2, k)`
over a finite field `k` of odd characteristic: every group automorphism is the composition of
conjugation by a matrix in `GL(2, k)` and entrywise application of a field automorphism of `k`
(which for a finite field is a power of the Frobenius endomorphism). Moreover, every automorphism
of `PSL(2, k)` lifts to such an automorphism of `SL(2, k)`.

## Main declarations

* `Matrix.SpecialLinearGroup.conjGL`: conjugation of `SL(2, R)` by an element of `GL(2, R)` as a
  group automorphism.
* `Matrix.ProjectiveSpecialLinearGroup.conjGL`, `Matrix.ProjectiveSpecialLinearGroup.mapEquiv`:
  the induced automorphisms on `PSL(2, R)`.
* `FiniteField.exists_forall_apply_eq_pow_char`: every ring automorphism of a finite field `k` is a
  power of the prime Frobenius map `x ↦ x ^ (ringChar k) ^ i`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_conjGL_comp_mapEquiv_of_mulEquiv`: Steinberg's
  automorphism theorem for `PSL(2, k)` over a finite field `k` of odd characteristic.
* `Matrix.SpecialLinearGroup.exists_conjGL_comp_mapEquiv_of_mulEquiv`: Steinberg's automorphism
  theorem for `SL(2, k)` over a finite field `k` of odd characteristic.
* `Matrix.ProjectiveSpecialLinearGroup.exists_lift_of_mulEquiv`: every automorphism of `PSL(2, k)`
  lifts to an automorphism of `SL(2, k)` of the form `conjGL P ∘ mapEquiv σ`.
-/

public section

open scoped MatrixGroups
open OnePoint

/-! ### 1. Conjugation by `GL(2, R)` and entrywise field automorphisms -/

namespace Matrix.SpecialLinearGroup

section AutomorphismConstructors

variable {R : Type*} [CommRing R]

private def conjGLFun (P : GL (Fin 2) R) (M : SL(2, R)) : SL(2, R) :=
  ⟨(P : Matrix (Fin 2) (Fin 2) R) * (M : Matrix (Fin 2) (Fin 2) R) *
      ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R), by
    rw [Matrix.det_mul, Matrix.det_mul, M.det_coe, mul_one, ← Matrix.det_mul]
    have hmul : (P : Matrix (Fin 2) (Fin 2) R) *
        ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := Units.mul_inv P
    rw [hmul, Matrix.det_one]⟩

/-- Conjugation of `SL(2, R)` by an element `P ∈ GL(2, R)` as a group automorphism
`M ↦ P * M * P⁻¹`. -/
def conjGL (P : GL (Fin 2) R) : SL(2, R) ≃* SL(2, R) where
  toFun := conjGLFun P
  invFun := conjGLFun P⁻¹
  left_inv M := by
    apply Subtype.ext
    dsimp only [conjGLFun]
    have h1 : ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        (P : Matrix (Fin 2) (Fin 2) R) = 1 := Units.inv_mul P
    rw [inv_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.mul_assoc, h1, Matrix.mul_one]
  right_inv M := by
    apply Subtype.ext
    dsimp only [conjGLFun]
    have h1 : (P : Matrix (Fin 2) (Fin 2) R) *
        ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := Units.mul_inv P
    rw [inv_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.mul_assoc, h1, Matrix.mul_one]
  map_mul' A B := by
    apply Subtype.ext
    change (conjGLFun P (A * B) : Matrix (Fin 2) (Fin 2) R) =
      (conjGLFun P A : Matrix (Fin 2) (Fin 2) R) * (conjGLFun P B : Matrix (Fin 2) (Fin 2) R)
    dsimp only [conjGLFun]
    rw [coe_mul]
    have h1 : ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        (P : Matrix (Fin 2) (Fin 2) R) = 1 := Units.inv_mul P
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      (P : Matrix (Fin 2) (Fin 2) R), h1, Matrix.one_mul]

/-- Underlying matrix of `Matrix.SpecialLinearGroup.conjGL`. -/
@[simp]
theorem coe_conjGL (P : GL (Fin 2) R) (M : SL(2, R)) :
    (conjGL P M : Matrix (Fin 2) (Fin 2) R) =
      (P : Matrix (Fin 2) (Fin 2) R) * (M : Matrix (Fin 2) (Fin 2) R) *
        ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
  rfl

/-- Inverse of `conjGL P` is `conjGL P⁻¹`. -/
@[simp]
theorem conjGL_symm (P : GL (Fin 2) R) : (conjGL P).symm = conjGL P⁻¹ := by
  ext M : 1; rfl

/-- `conjGL` is multiplicative in `P`. -/
@[simp]
theorem conjGL_mul (P Q : GL (Fin 2) R) (M : SL(2, R)) :
    conjGL (P * Q) M = conjGL P (conjGL Q M) := by
  apply Subtype.ext
  have hinv : (((P * Q)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ((Q⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
        ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
    rw [_root_.mul_inv_rev]; rfl
  simp only [coe_conjGL, Units.val_mul, hinv, Matrix.mul_assoc]

/-- Conjugation by `toGL g` agrees with inner conjugation `MulAut.conj g`. -/
@[simp]
theorem conjGL_toGL (g M : SL(2, R)) :
    conjGL (toGL g) M = g * M * g⁻¹ := by
  apply Subtype.ext
  have hinv : (((toGL g)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
    rw [← map_inv]; rfl
  simp only [coe_conjGL, coe_mul, coe_GL_coe_matrix, hinv]

/-- `mapEquiv (Fin 2) σ` maps transvections entrywise. -/
@[simp]
theorem mapEquiv_transvection (σ : R ≃+* R) {i j : Fin 2} (hij : i ≠ j) (x : R) :
    mapEquiv (Fin 2) σ (transvection hij x) = transvection hij (σ x) := by
  apply Subtype.ext; ext a b
  simp only [coe_mapEquiv_apply, RingEquiv.mapMatrix_apply, Matrix.map_apply, transvection_coe,
    Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

end AutomorphismConstructors

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

section AutomorphismConstructors

variable {R : Type*} [CommRing R]

private theorem center_map_eq {G : Type*} [Group G] (e : G ≃* G) :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center G := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ g
    obtain ⟨z, rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, hy z]
  · intro hx
    refine ⟨e.symm x, fun g ↦ ?_, e.apply_symm_apply x⟩
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply, hx (e g)]

/-- Descent of any group automorphism of `SL(2, R)` to an automorphism of `PSL(2, R)`. -/
def ofSLAut (e : SL(2, R) ≃* SL(2, R)) : PSL(2, R) ≃* PSL(2, R) :=
  QuotientGroup.congr (Subgroup.center SL(2, R)) (Subgroup.center SL(2, R)) e (center_map_eq e)

/-- Action of `ofSLAut e` on coset classes. -/
@[simp]
theorem ofSLAut_mk (e : SL(2, R) ≃* SL(2, R)) (M : SL(2, R)) :
    ofSLAut e (M : PSL(2, R)) = (e M : PSL(2, R)) := by
  rfl

/-- Conjugation of `PSL(2, R)` by `P ∈ GL(2, R)` as a group automorphism. -/
def conjGL (P : GL (Fin 2) R) : PSL(2, R) ≃* PSL(2, R) :=
  ofSLAut (Matrix.SpecialLinearGroup.conjGL P)

/-- Action of `Matrix.ProjectiveSpecialLinearGroup.conjGL` on coset classes. -/
@[simp]
theorem conjGL_mk (P : GL (Fin 2) R) (M : SL(2, R)) :
    conjGL P (M : PSL(2, R)) = (Matrix.SpecialLinearGroup.conjGL P M : PSL(2, R)) := by
  rfl

/-- `conjGL` is multiplicative in `P`. -/
@[simp]
theorem conjGL_mul (P Q : GL (Fin 2) R) (g : PSL(2, R)) :
    conjGL (P * Q) g = conjGL P (conjGL Q g) := by
  induction g using QuotientGroup.induction_on with
  | H M => simp

/-- Conjugation by `toGL M` agrees with inner conjugation in `PSL(2, R)`. -/
@[simp]
theorem conjGL_toGL (M : SL(2, R)) (g : PSL(2, R)) :
    conjGL (Matrix.SpecialLinearGroup.toGL M) g = (M : PSL(2, R)) * g * (M : PSL(2, R))⁻¹ := by
  induction g using QuotientGroup.induction_on with
  | H N =>
    change ((Matrix.SpecialLinearGroup.conjGL (Matrix.SpecialLinearGroup.toGL M) N : SL(2, R)) :
      PSL(2, R)) = (M : PSL(2, R)) * (N : PSL(2, R)) * (M : PSL(2, R))⁻¹
    rw [Matrix.SpecialLinearGroup.conjGL_toGL]
    rfl

/-- Entrywise application of a ring automorphism `σ : R ≃+* R` as an automorphism of
`PSL(2, R)`. -/
def mapEquiv (σ : R ≃+* R) : PSL(2, R) ≃* PSL(2, R) :=
  ofSLAut (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) σ)

/-- Action of `Matrix.ProjectiveSpecialLinearGroup.mapEquiv` on coset classes. -/
@[simp]
theorem mapEquiv_mk (σ : R ≃+* R) (M : SL(2, R)) :
    mapEquiv σ (M : PSL(2, R)) =
      (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) σ M : PSL(2, R)) := by
  rfl

/-- `mapEquiv σ` acts on `upperRightHom x` by applying `σ` to `x`. -/
@[simp]
theorem mapEquiv_upperRightHom (σ : R ≃+* R) (x : R) :
    mapEquiv σ (upperRightHom x) = upperRightHom (σ x) := by
  simp [upperRightHom_apply]

end AutomorphismConstructors

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 2. Frobenius characterization of finite-field automorphisms -/

namespace FiniteField

/-- Every ring automorphism of a finite field `k` is a power of the prime Frobenius map
`x ↦ x ^ (ringChar k) ^ i`. -/
theorem exists_forall_apply_eq_pow_char {k : Type*} [Field k] [Finite k] (σ : k ≃+* k) :
    ∃ i : ℕ, ∀ x : k, σ x = x ^ (ringChar k) ^ i := by
  set p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP k p := ringChar.charP k
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hcomm : ∀ r : ZMod p, σ (algebraMap (ZMod p) k r) = algebraMap (ZMod p) k r := by
    intro r
    have hcast : ∀ n : ℕ, σ (algebraMap (ZMod p) k (n : ZMod p)) =
        algebraMap (ZMod p) k (n : ZMod p) := fun n ↦ by
      simp [map_natCast]
    simpa [ZMod.natCast_zmod_val] using hcast r.val
  let σAlg : k ≃ₐ[ZMod p] k := AlgEquiv.ofCommutes σ hcomm
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (k := ZMod p) (p := p) k σAlg
  refine ⟨i, fun x ↦ ?_⟩
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa [σAlg, hcard] using hi x

end FiniteField

/-! ### 3. Steinberg's automorphism theorem for `PSL(2, k)` and `SL(2, k)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section SteinbergTheorem

private theorem lowerLeftHom_injective {R : Type*} [CommRing R] :
    Function.Injective (lowerLeftHom (R := R)) := by
  intro x y h
  rw [lowerLeftHom_apply, lowerLeftHom_apply] at h
  rwa [QuotientGroup.eq, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add,
    Matrix.SpecialLinearGroup.transvection_mem_center_iff, neg_add_eq_zero] at h

private theorem lowerLeftHom_neg {R : Type*} [CommRing R] (y : R) :
    lowerLeftHom (-y) = (lowerLeftHom y)⁻¹ := by
  rw [lowerLeftHom_apply, lowerLeftHom_apply, ← Matrix.SpecialLinearGroup.transvection_inv,
    QuotientGroup.mk_inv]

private theorem upperRightHom_add {R : Type*} [CommRing R] (x y : R) :
    upperRightHom (x + y) = upperRightHom x * upperRightHom y :=
  AddChar.map_add_eq_mul upperRightHom x y

private theorem upperRightHom_zero {R : Type*} [CommRing R] :
    upperRightHom (0 : R) = 1 :=
  AddChar.map_zero_eq_one upperRightHom

private theorem weylSL_eq {k : Type*} [Field k] {t : k} (ht : t ≠ 0) :
    Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) t *
      Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-t⁻¹) *
      Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) t =
    ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => t | 1, 0 => -t⁻¹ | 1, 1 => 0, by
      rw [Matrix.det_fin_two]; simp [ht]⟩ := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, ht]

private theorem weyl_conj_upperRight {k : Type*} [Field k] {t : k} (ht : t ≠ 0) (x : k) :
    (upperRightHom t * lowerLeftHom (-t⁻¹) * upperRightHom t) * upperRightHom x *
      (upperRightHom t * lowerLeftHom (-t⁻¹) * upperRightHom t)⁻¹ =
    lowerLeftHom (-(t ^ 2)⁻¹ * x) := by
  let w : SL(2, k) :=
    Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) t *
      Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-t⁻¹) *
      Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) t
  have hw_mk : upperRightHom t * lowerLeftHom (-t⁻¹) * upperRightHom t = (w : PSL(2, k)) := by
    simp [w, upperRightHom_apply, lowerLeftHom_apply, QuotientGroup.mk_mul]
  rw [hw_mk, upperRightHom_apply, lowerLeftHom_apply]
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  have hw : (w : Matrix (Fin 2) (Fin 2) k) = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => t | 1, 0 => -t⁻¹ | 1, 1 => 0 :=
    congrArg Subtype.val (weylSL_eq ht)
  rw [hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one];
      norm_num) <;> field_simp [ht]

private theorem isParabolic_lowerLeftHom {k : Type*} [Field k]
    {y : k} (hy : y ≠ 0) :
    IsParabolic (lowerLeftHom y) := by
  classical
  have hconj := weyl_conj_upperRight (k := k) one_ne_zero (-y)
  simp only [one_pow, inv_one, neg_mul, one_mul, neg_neg] at hconj
  rw [← hconj]
  refine (isParabolic_conj_iff _ _).mpr ?_
  have hne : -y ≠ 0 := neg_ne_zero.mpr hy
  exact (isParabolic_iff_exists_eq_upperRightHom (upperRightHom_smul_infty (-y))).mpr
    ⟨-y, hne, rfl⟩

private theorem parabolicFixedPoint_lowerLeftHom {k : Type*} [Field k] [NeZero (2 : k)]
    [DecidableEq k] {y : k} (hy : y ≠ 0) :
    parabolicFixedPoint (lowerLeftHom y) = ((0 : k) : OnePoint k) :=
  ((isParabolic_lowerLeftHom hy).smul_eq_self_iff.mp (lowerLeftHom_smul_zero y)).symm

private theorem exists_ringEquiv_of_preserves_unipotent {k : Type*} [Field k] [NeZero (2 : k)]
    (ψ : PSL(2, k) ≃* PSL(2, k))
    (hU : upperUnipotent k = (upperUnipotent k).map ψ.toMonoidHom)
    (hL : lowerUnipotent k = (lowerUnipotent k).map ψ.toMonoidHom)
    (h1 : ψ (upperRightHom 1) = upperRightHom 1) :
    ∃ σ : k ≃+* k, ψ = mapEquiv σ := by
  classical
  have hα_ex : ∀ x : k, ∃ a : k, ψ (upperRightHom x) = upperRightHom a := by
    intro x
    have hmem : ψ (upperRightHom x) ∈ upperUnipotent k := by
      rw [hU]; exact Subgroup.mem_map_of_mem _ (mem_upperUnipotent_iff.mpr ⟨x, rfl⟩)
    obtain ⟨a, ha⟩ := mem_upperUnipotent_iff.mp hmem
    exact ⟨a, ha.symm⟩
  have hβ_ex : ∀ y : k, ∃ b : k, ψ (lowerLeftHom y) = lowerLeftHom b := by
    intro y
    have hmem : ψ (lowerLeftHom y) ∈ lowerUnipotent k := by
      rw [hL]
      exact Subgroup.mem_map_of_mem _
        (mem_lowerUnipotent_iff.mpr ⟨y, (lowerLeftHom_apply y).symm⟩)
    obtain ⟨b, hb⟩ := mem_lowerUnipotent_iff.mp hmem
    exact ⟨b, hb.symm.trans (lowerLeftHom_apply b).symm⟩
  choose α hα using hα_ex
  choose β hβ using hβ_ex
  have hα_add : ∀ x y : k, α (x + y) = α x + α y := fun x y ↦ upperRightHom_injective <| by
    rw [upperRightHom_add, ← hα, ← hα, ← hα, ← map_mul, ← upperRightHom_add]
  have hα_zero : α 0 = 0 := upperRightHom_injective <| by
    rw [← hα, upperRightHom_zero, map_one]
  have hα_one : α 1 = 1 := upperRightHom_injective <| by rw [← hα, h1]
  have hα_inj : Function.Injective α := fun x y hxy ↦ upperRightHom_injective <|
    ψ.injective (by rw [hα, hα, hxy])
  have hα_surj : Function.Surjective α := by
    intro a
    have hmem : upperRightHom a ∈ (upperUnipotent k).map ψ.toMonoidHom := by
      rw [← hU]; exact mem_upperUnipotent_iff.mpr ⟨a, rfl⟩
    obtain ⟨g, hgU, hga⟩ := Subgroup.mem_map.mp hmem
    obtain ⟨x, rfl⟩ := mem_upperUnipotent_iff.mp hgU
    change ψ (upperRightHom x) = upperRightHom a at hga
    exact ⟨x, upperRightHom_injective (by rw [← hα, hga])⟩
  have hβ_neg : ∀ y : k, β (-y) = -β y := fun y ↦ lowerLeftHom_injective <| by
    rw [lowerLeftHom_neg, ← hβ, ← hβ, ← map_inv, ← lowerLeftHom_neg]
  have hβ_zero : β 0 = 0 := lowerLeftHom_injective <| by
    rw [← hβ, AddChar.map_zero_eq_one, map_one]
  have hβ_inj : Function.Injective β := fun x y hxy ↦ lowerLeftHom_injective <|
    ψ.injective (by rw [hβ, hβ, hxy])
  have hβ_inv : ∀ t : k, t ≠ 0 → β t⁻¹ = (α t)⁻¹ := by
    intro t ht
    let w : PSL(2, k) := upperRightHom t * lowerLeftHom (-t⁻¹) * upperRightHom t
    have hconj1 : ψ w * upperRightHom 1 * (ψ w)⁻¹ = lowerLeftHom (β (-(t ^ 2)⁻¹)) := by
      have h := congrArg ψ (weyl_conj_upperRight ht 1)
      change ψ (w * upperRightHom 1 * w⁻¹) = ψ (lowerLeftHom (-(t ^ 2)⁻¹ * 1)) at h
      rw [mul_one, map_mul, map_mul, map_inv, h1, hβ] at h
      exact h
    have hpar_u1 : IsParabolic (upperRightHom (1 : k)) :=
      (isParabolic_iff_exists_eq_upperRightHom (upperRightHom_smul_infty 1)).mpr
        ⟨1, one_ne_zero, rfl⟩
    have hne_rhs : β (-(t ^ 2)⁻¹) ≠ 0 := by
      intro h0
      have : -(t ^ 2)⁻¹ = 0 := hβ_inj (h0.trans hβ_zero.symm)
      exact inv_ne_zero (pow_ne_zero 2 ht) (neg_eq_zero.mp this)
    have hfp : ψ w • (∞ : OnePoint k) = ((0 : k) : OnePoint k) := by
      have hfp1 := hpar_u1.parabolicFixedPoint_conj (ψ w)
      rw [hconj1, parabolicFixedPoint_upperRightHom,
        parabolicFixedPoint_lowerLeftHom hne_rhs] at hfp1
      exact hfp1.symm
    let M : SL(2, k) :=
      Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (α t) *
        Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-β t⁻¹) *
        Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (α t)
    have hψw_eq : ψ w = (M : PSL(2, k)) := by
      simp only [w, map_mul, hα, hβ, hβ_neg]
      simp only [M, upperRightHom_apply, lowerLeftHom_apply, QuotientGroup.mk_mul]
    rw [hψw_eq, mk_smul_infty_eq_coe_iff] at hfp
    have h00 : (M : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 - α t * β t⁻¹ := by
      simp only [M, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      norm_num
      ring
    have h00_zero : 1 - α t * β t⁻¹ = 0 := by rw [← h00, hfp.2, zero_mul]
    have hprod : α t * β t⁻¹ = 1 := (sub_eq_zero.mp h00_zero).symm
    exact eq_inv_of_mul_eq_one_right hprod
  have hrel : ∀ t : k, t ≠ 0 → ∀ x : k, β ((t ^ 2)⁻¹ * x) = (α t ^ 2)⁻¹ * α x := by
    intro t ht x
    have hαt : α t ≠ 0 := fun h ↦ ht (hα_inj (h.trans hα_zero.symm))
    let w : PSL(2, k) := upperRightHom t * lowerLeftHom (-t⁻¹) * upperRightHom t
    have hψw : ψ w = upperRightHom (α t) * lowerLeftHom (-(α t)⁻¹) * upperRightHom (α t) := by
      simp only [w, map_mul, hα, hβ, hβ_neg, hβ_inv t ht]
    have h1 := congrArg ψ (weyl_conj_upperRight ht x)
    change ψ (w * upperRightHom x * w⁻¹) = ψ (lowerLeftHom (-(t ^ 2)⁻¹ * x)) at h1
    rw [map_mul, map_mul, map_inv, hψw, hα, hβ, weyl_conj_upperRight hαt (α x)] at h1
    have h2 := lowerLeftHom_injective h1
    have hneg : β (-(t ^ 2)⁻¹ * x) = -β ((t ^ 2)⁻¹ * x) := by rw [neg_mul, hβ_neg]
    rw [hneg, neg_mul] at h2
    exact (neg_inj.mp h2).symm
  have hβα : ∀ x : k, β x = α x := by
    intro x
    have h := hrel 1 one_ne_zero x
    simpa [hα_one] using h
  have hα_sq_mul : ∀ t y : k, α (t ^ 2 * y) = α t ^ 2 * α y := by
    intro t y
    by_cases ht : t = 0
    · subst ht; simp [hα_zero]
    · have hαt : α t ≠ 0 := fun h ↦ ht (hα_inj (h.trans hα_zero.symm))
      have h := hrel t ht (t ^ 2 * y)
      rw [hβα, inv_mul_cancel_left₀ (pow_ne_zero 2 ht)] at h
      exact ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hαt)).mp h).symm
  have hα_sq : ∀ t : k, α (t ^ 2) = α t ^ 2 := fun t ↦ by
    simpa [hα_one] using hα_sq_mul t 1
  have hα_mul : ∀ a b : k, α (a * b) = α a * α b := by
    intro a b
    have hpol := hα_sq (a + b)
    have hlhs : α ((a + b) ^ 2) = α (a ^ 2) + (α (a * b) + α (a * b)) + α (b ^ 2) := by
      have : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      rw [this, hα_add, hα_add, hα_add]
    rw [hlhs, hα_sq a, hα_sq b, hα_add] at hpol
    have h2eq : (2 : k) * α (a * b) = (2 : k) * (α a * α b) := by linear_combination hpol
    exact mul_left_cancel₀ (NeZero.ne (2 : k)) h2eq
  let σHom : k →+* k :=
    { toFun := α
      map_one' := hα_one
      map_mul' := hα_mul
      map_zero' := hα_zero
      map_add' := hα_add }
  let σ : k ≃+* k := RingEquiv.ofBijective σHom ⟨hα_inj, hα_surj⟩
  refine ⟨σ, ?_⟩
  ext g
  induction g using QuotientGroup.induction_on with
  | H M =>
    induction M using Matrix.SL2.transvection_induction with
    | htransvec a b hab t =>
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · rw [← upperRightHom_apply, hα, mapEquiv_upperRightHom]; rfl
      · rw [← lowerLeftHom_apply, hβ, hβα, lowerLeftHom_apply, lowerLeftHom_apply, mapEquiv_mk,
          Matrix.SpecialLinearGroup.mapEquiv_transvection]; rfl
      · exact (hab rfl).elim
    | hmul g₁ g₂ ih₁ ih₂ =>
      simp only [QuotientGroup.mk_mul, map_mul, ih₁, ih₂]

private theorem upperUnipotent_conj_eq_self_of_smul_infty {k : Type*} [Field k] [DecidableEq k]
    {g : PSL(2, k)} (hg : g • (∞ : OnePoint k) = ∞) :
    (upperUnipotent k).map (MulAut.conj g).toMonoidHom = upperUnipotent k := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [mk_smul_infty_eq_infty_iff] at hg
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
    have ha0 : (A : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hconj_u : ∀ x : k,
        (A : PSL(2, k)) * upperRightHom x * (A : PSL(2, k))⁻¹ =
          upperRightHom ((A : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 * x) := by
      intro x
      rw [upperRightHom_apply, upperRightHom_apply]
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, hg];
          norm_num)
      · exact hdet
      · ring
      · linear_combination hdet
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mem_upperUnipotent_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(A : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2 * x, (hconj_u x).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨upperRightHom (((A : Matrix (Fin 2) (Fin 2) k) 0 0 ^ 2)⁻¹ * z), ⟨_, rfl⟩, ?_⟩
      rw [hconj_u, mul_inv_cancel_left₀ (pow_ne_zero 2 ha0)]

private theorem disjoint_upperUnipotent_lowerUnipotent {k : Type*} [Field k] [NeZero (2 : k)] :
    Disjoint (upperUnipotent k) (lowerUnipotent k) := by
  classical
  rw [Subgroup.disjoint_def]
  rintro g hgU hgL
  obtain ⟨x, rfl⟩ := mem_upperUnipotent_iff.mp hgU
  obtain ⟨y, hy⟩ := mem_lowerUnipotent_iff.mp hgL
  rw [← lowerLeftHom_apply] at hy
  by_contra hne
  have hy0 : y ≠ 0 := by
    intro h0; subst h0
    rw [AddChar.map_zero_eq_one] at hy
    exact hne hy.symm
  have hfpL := parabolicFixedPoint_lowerLeftHom hy0
  have hfp_eq : parabolicFixedPoint (lowerLeftHom y) = parabolicFixedPoint (upperRightHom x) :=
    congrArg parabolicFixedPoint hy
  rw [hfpL, parabolicFixedPoint_upperRightHom] at hfp_eq
  exact OnePoint.coe_ne_infty (0 : k) hfp_eq

private theorem isPGroup_upperUnipotent {k : Type*} [Field k] [Finite k]
    (p : ℕ) [CharP k p] :
    IsPGroup p (upperUnipotent k) := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  refine IsPGroup.of_card (n := n) ?_
  rw [natCard_upperUnipotent, Nat.card_eq_fintype_card, hn]

private theorem isPGroup_lowerUnipotent {k : Type*} [Field k] [Finite k]
    (p : ℕ) [CharP k p] :
    IsPGroup p (lowerUnipotent k) := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  refine IsPGroup.of_card (n := n) ?_
  rw [natCard_lowerUnipotent, Nat.card_eq_fintype_card, hn]

private def diagGL {k : Type*} [Field k] {a : k} (ha : a ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
    (by rw [Matrix.det_fin_two]; simp [ha])

private theorem diagGL_inv_coe {k : Type*} [Field k] {a : k} (ha : a ≠ 0) :
    (((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
  have hmul : (diagGL ha : Matrix (Fin 2) (Fin 2) k) *
      (Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1) = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, ha]
  have h1 : (((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
      (diagGL ha : Matrix (Fin 2) (Fin 2) k) = 1 := Units.inv_mul (diagGL ha)
  calc (((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
      = (((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * 1 := (Matrix.mul_one _).symm
    _ = (((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
        ((diagGL ha : Matrix (Fin 2) (Fin 2) k) * _) := by rw [hmul]
    _ = ((((diagGL ha)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
        (diagGL ha : Matrix (Fin 2) (Fin 2) k)) * _ := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [h1, Matrix.one_mul]

private theorem conjGL_diagGL_upperRight {k : Type*} [Field k] {a : k} (ha : a ≠ 0) (x : k) :
    conjGL (diagGL ha) (upperRightHom x) = upperRightHom (a⁻¹ * x) := by
  rw [upperRightHom_apply, upperRightHom_apply, conjGL_mk]
  congr 1
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_conjGL, diagGL_inv_coe ha]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      ha]

private theorem conjGL_diagGL_lowerLeft {k : Type*} [Field k] {a : k} (ha : a ≠ 0) (y : k) :
    conjGL (diagGL ha) (lowerLeftHom y) = lowerLeftHom (a * y) := by
  rw [lowerLeftHom_apply, lowerLeftHom_apply, conjGL_mk]
  congr 1
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_conjGL, diagGL_inv_coe ha]
  fin_cases i <;> fin_cases j <;>
    simp [diagGL, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      ha]
  ring

private theorem map_conj_eq_of_inv_eq {G : Type*} [Group G] {H K : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g⁻¹).toMonoidHom = K) :
    H = K.map (MulAut.conj g).toMonoidHom := by
  rw [← h, Subgroup.map_map]
  ext x
  simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply, inv_inv]
  exact ⟨fun hx ↦ ⟨x, hx, by group⟩, fun ⟨y, hy, hyx⟩ ↦ by
    have : y = x := by rw [← hyx]; group
    exact this ▸ hy⟩

/-- **Steinberg's automorphism theorem for `PSL(2, k)`**: over any finite field `k` of odd
characteristic, every group automorphism `φ : PSL(2, k) ≃* PSL(2, k)` is the composition of
entrywise application of a field automorphism `σ : k ≃+* k` followed by conjugation by a matrix
`P ∈ GL(2, k)`. -/
theorem exists_conjGL_comp_mapEquiv_of_mulEquiv {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (φ : PSL(2, k) ≃* PSL(2, k)) :
    ∃ (P : GL (Fin 2) k) (σ : k ≃+* k), φ = (mapEquiv σ).trans (conjGL P) := by
  classical
  set p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP k p := ringChar.charP k
  have hφU_p : IsPGroup p ((upperUnipotent k).map φ.toMonoidHom) :=
    (isPGroup_upperUnipotent p).map φ.toMonoidHom
  have hφL_p : IsPGroup p ((lowerUnipotent k).map φ.toMonoidHom) :=
    (isPGroup_lowerUnipotent p).map φ.toMonoidHom
  have hcard_map : ∀ H : Subgroup PSL(2, k), Nat.card (H.map φ.toMonoidHom) = Nat.card H := fun H ↦
    (Nat.card_congr (Equiv.ofBijective
      (fun x : H ↦ (⟨φ x.val, Subgroup.mem_map_of_mem _ x.property⟩ : H.map φ.toMonoidHom))
      ⟨fun _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩⟩)).symm
  obtain ⟨σ₁, hσ₁⟩ := exists_conj_eq_upperUnipotent_of_natCard p hφU_p
    (by rw [hcard_map, natCard_upperUnipotent])
  obtain ⟨σ₂, hσ₂⟩ := exists_conj_eq_upperUnipotent_of_natCard p hφL_p
    (by rw [hcard_map, natCard_lowerUnipotent])
  have hφU_eq : (upperUnipotent k).map φ.toMonoidHom =
      (upperUnipotent k).map (MulAut.conj σ₁).toMonoidHom := map_conj_eq_of_inv_eq hσ₁
  have hφL_eq : (lowerUnipotent k).map φ.toMonoidHom =
      (upperUnipotent k).map (MulAut.conj σ₂).toMonoidHom := map_conj_eq_of_inv_eq hσ₂
  have hx_ne : σ₂ • (∞ : OnePoint k) ≠ σ₁ • (∞ : OnePoint k) := by
    intro heq
    have hfix : (σ₁⁻¹ * σ₂) • (∞ : OnePoint k) = ∞ := by
      rw [mul_smul, heq, inv_smul_smul]
    have hnorm := upperUnipotent_conj_eq_self_of_smul_infty hfix
    have hEq_sub : (upperUnipotent k).map φ.toMonoidHom = (lowerUnipotent k).map φ.toMonoidHom := by
      rw [hφU_eq, hφL_eq]
      calc (upperUnipotent k).map (MulAut.conj σ₁).toMonoidHom
          = ((upperUnipotent k).map (MulAut.conj (σ₁⁻¹ * σ₂)).toMonoidHom).map
              (MulAut.conj σ₁).toMonoidHom := by rw [hnorm]
        _ = (upperUnipotent k).map (MulAut.conj σ₂).toMonoidHom := by
            rw [Subgroup.map_map]; ext y; simp [MulAut.conj_apply, mul_assoc]
    have h1mem : φ (upperRightHom (1 : k)) ∈ (upperUnipotent k).map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ (mem_upperUnipotent_iff.mpr ⟨1, rfl⟩)
    rw [hEq_sub] at h1mem
    obtain ⟨g, hgL, hgf⟩ := Subgroup.mem_map.mp h1mem
    have hg_eq : g = upperRightHom (1 : k) := φ.injective hgf
    rw [hg_eq] at hgL
    have hbot : upperRightHom (1 : k) = 1 :=
      (Subgroup.disjoint_def.mp (disjoint_upperUnipotent_lowerUnipotent (k := k)))
        (mem_upperUnipotent_iff.mpr ⟨1, rfl⟩) hgL
    exact one_ne_zero (upperRightHom_injective (hbot.trans upperRightHom_zero.symm))
  obtain ⟨τGL, hτdet, hτ0, hτinf⟩ := OnePoint.exists_smul_zero_infty_eq hx_ne
  let τSL : SL(2, k) := ⟨(τGL : Matrix (Fin 2) (Fin 2) k), hτdet⟩
  let τ : PSL(2, k) := (τSL : PSL(2, k))
  have hτ_toGL : Matrix.SpecialLinearGroup.toGL τSL = τGL := Units.ext rfl
  have hτ_smul_0 : τ • ((0 : k) : OnePoint k) = σ₂ • (∞ : OnePoint k) := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, pslMk_smul, hτ_toGL]; exact hτ0
  have hτ_smul_inf : τ • (∞ : OnePoint k) = σ₁ • (∞ : OnePoint k) := by
    rw [show τ = (τSL : PSL(2, k)) from rfl, pslMk_smul, hτ_toGL]; exact hτinf
  let φ₁ : PSL(2, k) ≃* PSL(2, k) := φ.trans (MulAut.conj τ⁻¹)
  have hφ₁U : (upperUnipotent k).map φ₁.toMonoidHom = upperUnipotent k := by
    have hfix : (τ⁻¹ * σ₁) • (∞ : OnePoint k) = ∞ := by
      rw [mul_smul, ← hτ_smul_inf, inv_smul_smul]
    calc (upperUnipotent k).map φ₁.toMonoidHom
        = ((upperUnipotent k).map φ.toMonoidHom).map (MulAut.conj τ⁻¹).toMonoidHom := by
          rw [Subgroup.map_map]; rfl
      _ = (upperUnipotent k).map (MulAut.conj (τ⁻¹ * σ₁)).toMonoidHom := by
          rw [hφU_eq, Subgroup.map_map]; ext y; simp [MulAut.conj_apply, mul_assoc]
      _ = upperUnipotent k := upperUnipotent_conj_eq_self_of_smul_infty hfix
  let w₁ : PSL(2, k) := upperRightHom 1 * lowerLeftHom (-1) * upperRightHom 1
  have hw₁_smul : w₁ • (∞ : OnePoint k) = ((0 : k) : OnePoint k) := by
    have hpar : IsParabolic (upperRightHom (1 : k)) :=
      (isParabolic_iff_exists_eq_upperRightHom (upperRightHom_smul_infty 1)).mpr
        ⟨1, one_ne_zero, rfl⟩
    have hconj := weyl_conj_upperRight (k := k) one_ne_zero 1
    simp only [one_pow, inv_one, mul_one] at hconj
    have hfp := hpar.parabolicFixedPoint_conj w₁
    rw [hconj, parabolicFixedPoint_upperRightHom,
      parabolicFixedPoint_lowerLeftHom (neg_ne_zero.mpr one_ne_zero)] at hfp
    exact hfp.symm
  have hw₁_conj_U : (upperUnipotent k).map (MulAut.conj w₁).toMonoidHom = lowerUnipotent k := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mem_upperUnipotent_iff, mem_lowerUnipotent_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      have hconj := weyl_conj_upperRight (k := k) one_ne_zero x
      simp only [one_pow, inv_one, neg_mul, one_mul] at hconj
      exact ⟨-x, (lowerLeftHom_apply (-x)).symm.trans hconj.symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨upperRightHom (-z), ⟨-z, rfl⟩, ?_⟩
      have hconj := weyl_conj_upperRight (k := k) one_ne_zero (-z)
      simp only [one_pow, inv_one, neg_mul, one_mul, neg_neg] at hconj
      exact hconj.trans (lowerLeftHom_apply z)
  have hφ₁L : (lowerUnipotent k).map φ₁.toMonoidHom = lowerUnipotent k := by
    have hfix : (w₁⁻¹ * (τ⁻¹ * σ₂)) • (∞ : OnePoint k) = ∞ := by
      rw [mul_smul, mul_smul, ← hτ_smul_0, inv_smul_smul, ← hw₁_smul, inv_smul_smul]
    calc (lowerUnipotent k).map φ₁.toMonoidHom
        = ((lowerUnipotent k).map φ.toMonoidHom).map (MulAut.conj τ⁻¹).toMonoidHom := by
          rw [Subgroup.map_map]; rfl
      _ = ((upperUnipotent k).map (MulAut.conj (w₁⁻¹ * (τ⁻¹ * σ₂))).toMonoidHom).map
            (MulAut.conj w₁).toMonoidHom := by
          rw [hφL_eq, Subgroup.map_map, Subgroup.map_map]
          ext y; simp [MulAut.conj_apply, mul_assoc]
      _ = lowerUnipotent k := by
          rw [upperUnipotent_conj_eq_self_of_smul_infty hfix, hw₁_conj_U]
  have hmem1 : φ₁ (upperRightHom 1) ∈ upperUnipotent k := by
    rw [← hφ₁U]; exact Subgroup.mem_map_of_mem _ (mem_upperUnipotent_iff.mpr ⟨1, rfl⟩)
  obtain ⟨a₀, ha₀_eq⟩ := mem_upperUnipotent_iff.mp hmem1
  have ha₀ : a₀ ≠ 0 := by
    intro h0; subst h0
    rw [upperRightHom_zero] at ha₀_eq
    have : upperRightHom (1 : k) = 1 := φ₁.injective (ha₀_eq.symm.trans (map_one φ₁).symm)
    exact one_ne_zero (upperRightHom_injective (this.trans upperRightHom_zero.symm))
  let D : GL (Fin 2) k := diagGL ha₀
  let ψ : PSL(2, k) ≃* PSL(2, k) := φ₁.trans (conjGL D)
  have hψU : upperUnipotent k = (upperUnipotent k).map ψ.toMonoidHom := by
    have hDU : (upperUnipotent k).map (conjGL D).toMonoidHom = upperUnipotent k := by
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_upperUnipotent_iff]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨a₀⁻¹ * x, (conjGL_diagGL_upperRight ha₀ x).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨upperRightHom (a₀ * z), ⟨_, rfl⟩, by
          rw [conjGL_diagGL_upperRight, inv_mul_cancel_left₀ ha₀]⟩
    symm
    calc (upperUnipotent k).map ψ.toMonoidHom
        = ((upperUnipotent k).map φ₁.toMonoidHom).map (conjGL D).toMonoidHom := by
          rw [Subgroup.map_map]; rfl
      _ = upperUnipotent k := by rw [hφ₁U, hDU]
  have hψL : lowerUnipotent k = (lowerUnipotent k).map ψ.toMonoidHom := by
    have hDL : (lowerUnipotent k).map (conjGL D).toMonoidHom = lowerUnipotent k := by
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_lowerUnipotent_iff]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨a₀ * x, ?_⟩
        rw [← lowerLeftHom_apply, ← lowerLeftHom_apply]
        exact (conjGL_diagGL_lowerLeft ha₀ x).symm
      · rintro ⟨z, rfl⟩
        exact ⟨lowerLeftHom (a₀⁻¹ * z), ⟨_, (lowerLeftHom_apply _).symm⟩, by
          rw [conjGL_diagGL_lowerLeft, mul_inv_cancel_left₀ ha₀, lowerLeftHom_apply]⟩
    symm
    calc (lowerUnipotent k).map ψ.toMonoidHom
        = ((lowerUnipotent k).map φ₁.toMonoidHom).map (conjGL D).toMonoidHom := by
          rw [Subgroup.map_map]; rfl
      _ = lowerUnipotent k := by rw [hφ₁L, hDL]
  have hψ1 : ψ (upperRightHom 1) = upperRightHom 1 := by
    change conjGL D (φ₁ (upperRightHom 1)) = upperRightHom 1
    rw [← ha₀_eq, conjGL_diagGL_upperRight, inv_mul_cancel₀ ha₀]
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_preserves_unipotent ψ hψU hψL hψ1
  refine ⟨Matrix.SpecialLinearGroup.toGL τSL * D⁻¹, σ, ?_⟩
  ext g
  have hg := DFunLike.congr_fun hσ g
  simp only [ψ, φ₁, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv] at hg
  calc φ g = τ * (τ⁻¹ * φ g * τ) * τ⁻¹ := by group
    _ = conjGL (Matrix.SpecialLinearGroup.toGL τSL) (τ⁻¹ * φ g * τ) := (conjGL_toGL τSL _).symm
    _ = conjGL (Matrix.SpecialLinearGroup.toGL τSL) (conjGL (D⁻¹ * D) (τ⁻¹ * φ g * τ)) := by
          rw [inv_mul_cancel]
          congr 1
          induction (τ⁻¹ * φ g * τ) using QuotientGroup.induction_on with
          | H M =>
            change (M : PSL(2, k)) = (Matrix.SpecialLinearGroup.conjGL 1 M : PSL(2, k))
            congr 1; apply Subtype.ext; simp
    _ = conjGL (Matrix.SpecialLinearGroup.toGL τSL * D⁻¹) (mapEquiv σ g) := by
          rw [conjGL_mul D⁻¹ D, hg, conjGL_mul]

/-- **Steinberg's automorphism theorem for `PSL(2, k)` (Frobenius form)**: over any finite field
`k` of odd characteristic `p = ringChar k`, every automorphism of `PSL(2, k)` is the composition
of entrywise `p ^ i`-th powering followed by `GL(2, k)`-conjugation. -/
theorem exists_conjGL_frob_of_mulEquiv {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (φ : PSL(2, k) ≃* PSL(2, k)) :
    ∃ (P : GL (Fin 2) k) (σ : k ≃+* k) (i : ℕ),
      (∀ x : k, σ x = x ^ (ringChar k) ^ i) ∧ φ = (mapEquiv σ).trans (conjGL P) := by
  obtain ⟨P, σ, hφ⟩ := exists_conjGL_comp_mapEquiv_of_mulEquiv φ
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow_char σ
  exact ⟨P, σ, i, hi, hφ⟩

/-- Every automorphism of `PSL(2, k)` over a finite field `k` of odd characteristic lifts to an
automorphism of `SL(2, k)` of the form `conjGL P ∘ mapEquiv (Fin 2) σ`. -/
theorem exists_lift_of_mulEquiv {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (φ : PSL(2, k) ≃* PSL(2, k)) :
    ∃ (ψ : SL(2, k) ≃* SL(2, k)),
      ofSLAut ψ = φ ∧
      ∃ (P : GL (Fin 2) k) (σ : k ≃+* k),
        ψ = (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) σ).trans
          (Matrix.SpecialLinearGroup.conjGL P) := by
  obtain ⟨P, σ, hφ⟩ := exists_conjGL_comp_mapEquiv_of_mulEquiv φ
  let ψ : SL(2, k) ≃* SL(2, k) :=
    (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) σ).trans (Matrix.SpecialLinearGroup.conjGL P)
  refine ⟨ψ, ?_, P, σ, rfl⟩
  ext g
  induction g using QuotientGroup.induction_on with
  | H M =>
    rw [hφ]
    rfl

end SteinbergTheorem

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.SpecialLinearGroup

section SteinbergTheorem

/-- **Steinberg's automorphism theorem for `SL(2, k)`**: over any finite field `k` of odd
characteristic, every group automorphism `φ : SL(2, k) ≃* SL(2, k)` is the composition of entrywise
application of a field automorphism `σ : k ≃+* k` followed by conjugation by a matrix
`P ∈ GL(2, k)`. -/
theorem exists_conjGL_comp_mapEquiv_of_mulEquiv {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (φ : SL(2, k) ≃* SL(2, k)) :
    ∃ (P : GL (Fin 2) k) (σ : k ≃+* k), φ = (mapEquiv (Fin 2) σ).trans (conjGL P) := by
  set p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP k p := ringChar.charP k
  have hp_ne2 : p ≠ 2 := fun h ↦ by
    have h20 : (2 : k) = 0 := by simpa [h] using CharP.cast_eq_zero k p
    exact NeZero.ne (2 : k) h20
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)
  let φbar : PSL(2, k) ≃* PSL(2, k) := Matrix.ProjectiveSpecialLinearGroup.ofSLAut φ
  obtain ⟨P, σ, hφbar⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.exists_conjGL_comp_mapEquiv_of_mulEquiv φbar
  let ψ₀ : SL(2, k) ≃* SL(2, k) := (mapEquiv (Fin 2) σ).trans (conjGL P)
  let η : SL(2, k) ≃* SL(2, k) := φ.trans ψ₀.symm
  have hη_cent : ∀ g : SL(2, k), η g * g⁻¹ ∈ Subgroup.center SL(2, k) := by
    intro g
    have hmk : (φ g : PSL(2, k)) = (ψ₀ g : PSL(2, k)) := DFunLike.congr_fun hφbar (g : PSL(2, k))
    have hηmk : (η g : PSL(2, k)) = (g : PSL(2, k)) := by
      have h1 : (ψ₀ (η g) : PSL(2, k)) = (ψ₀ g : PSL(2, k)) := by simpa [η] using hmk
      have h3 : (Matrix.ProjectiveSpecialLinearGroup.ofSLAut ψ₀) (η g : PSL(2, k)) =
          (Matrix.ProjectiveSpecialLinearGroup.ofSLAut ψ₀) (g : PSL(2, k)) := h1
      exact (Matrix.ProjectiveSpecialLinearGroup.ofSLAut ψ₀).injective h3
    rw [QuotientGroup.eq, mem_center_iff_eq_one_or_eq_neg_one] at hηmk
    rw [mem_center_iff_eq_one_or_eq_neg_one]
    rcases hηmk with h1 | hneg
    · left; rw [inv_mul_eq_one.mp h1, mul_inv_cancel]
    · right
      have h2 : g⁻¹ * η g = -1 := by
        have := congrArg Inv.inv hneg
        simpa [_root_.mul_inv_rev] using this
      calc η g * g⁻¹ = η g * (g⁻¹ * η g) * (η g)⁻¹ := by group
        _ = η g * (-1) * (η g)⁻¹ := by rw [h2]
        _ = -1 := by simp
  have hη_eq : ∀ g : SL(2, k), η g = g := by
    have hη_mul : ∀ g h : SL(2, k), (η (g * h)) * (g * h)⁻¹ = (η g * g⁻¹) * (η h * h⁻¹) := by
      intro g h
      have hhc : η h * h⁻¹ ∈ Subgroup.center SL(2, k) := hη_cent h
      have hcomm : g * (η h * h⁻¹) = (η h * h⁻¹) * g := Subgroup.mem_center_iff.mp hhc g
      rw [map_mul, _root_.mul_inv_rev]
      calc η g * η h * (h⁻¹ * g⁻¹)
          = η g * (η h * h⁻¹) * g⁻¹ := by group
        _ = (η g * g⁻¹) * (g * (η h * h⁻¹)) * g⁻¹ := by group
        _ = (η g * g⁻¹) * ((η h * h⁻¹) * g) * g⁻¹ := by rw [hcomm]
        _ = (η g * g⁻¹) * (η h * h⁻¹) := by group
    have htriv_trans : ∀ {a b : Fin 2} (hab : a ≠ b) (t : k), η (transvection hab t) =
        transvection hab t := by
      intro a b hab t
      set u := transvection hab t
      have hu_pow : u ^ p = 1 := by
        have hpow : ∀ n : ℕ, u ^ n = transvection hab ((n : k) * t) := by
          intro n
          induction n with
          | zero => simp [transvection_coeff_zero]
          | succ n ih =>
            rw [pow_succ, ih, ← transvection_add]
            congr 1; push_cast; ring
        rw [hpow p, CharP.cast_eq_zero k p, zero_mul, transvection_coeff_zero]
      have hχ_pow : ∀ n : ℕ, (η u * u⁻¹) ^ n = η (u ^ n) * (u ^ n)⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← hη_mul, pow_succ]
      have hχ_p : (η u * u⁻¹) ^ p = 1 := by rw [hχ_pow p, hu_pow, map_one, inv_one, mul_one]
      have hχ_sq : (η u * u⁻¹) ^ 2 = 1 := by
        rcases mem_center_iff_eq_one_or_eq_neg_one.mp (hη_cent u) with h1 | hneg
        · rw [h1, one_pow]
        · rw [hneg]; simp [sq]
      obtain ⟨m, hm⟩ := hp_odd
      have hχ1 : η u * u⁻¹ = 1 := by
        rw [hm, pow_succ, pow_mul, hχ_sq, one_pow, one_mul] at hχ_p
        exact hχ_p
      exact mul_inv_eq_one.mp hχ1
    intro g
    induction g using Matrix.SL2.transvection_induction with
    | htransvec a b hab t => exact htriv_trans hab t
    | hmul g₁ g₂ ih₁ ih₂ => rw [map_mul, ih₁, ih₂]
  refine ⟨P, σ, ?_⟩
  ext g : 1
  have h := hη_eq g
  change ψ₀.symm (φ g) = g at h
  exact ψ₀.symm_apply_eq.mp h

/-- **Steinberg's automorphism theorem for `SL(2, k)` (Frobenius form)**: over any finite field
`k` of odd characteristic `p = ringChar k`, every automorphism of `SL(2, k)` is the composition
of entrywise `p ^ i`-th powering followed by `GL(2, k)`-conjugation. -/
theorem exists_conjGL_frob_of_mulEquiv {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (φ : SL(2, k) ≃* SL(2, k)) :
    ∃ (P : GL (Fin 2) k) (σ : k ≃+* k) (i : ℕ),
      (∀ x : k, σ x = x ^ (ringChar k) ^ i) ∧ φ = (mapEquiv (Fin 2) σ).trans (conjGL P) := by
  obtain ⟨P, σ, hφ⟩ := exists_conjGL_comp_mapEquiv_of_mulEquiv φ
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow_char σ
  exact ⟨P, σ, i, hi, hφ⟩

end SteinbergTheorem

end Matrix.SpecialLinearGroup
