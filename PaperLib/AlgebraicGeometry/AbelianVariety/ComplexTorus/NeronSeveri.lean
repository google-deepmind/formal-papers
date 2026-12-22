/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Hermitian Forms, Appell–Humbert Néron–Severi Groups, and Polarizations

This module develops Hermitian forms and their Riemann alternating correspondence on complex vector
spaces, the Appell–Humbert Néron–Severi group `X.NeronSeveri` and Picard number `X.picardNumber`
of a complex torus `X` (`X.picardNumber ≤ X.dim ^ 2`), and polarizations and complex abelian
varieties (`IsPolarization`, `IsPolarizable`), including polarizability of elliptic curves and
`ρ`-maximal complex tori (`IsRhoMaximal.isPolarizable`), under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.toSesqForm`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HermitianForm.equivSesqForm`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.hermitianAltEquiv`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hermitianForm`: Hermitian forms on complex vector
  spaces, equivalence with conjugate-symmetric sesquilinear forms and `J`-invariant real alternating
  bilinear forms, and real dimension `g ^ 2`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.NeronSeveri`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.RatNeronSeveri`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_le`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsRhoMaximal`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.AreIsogenous.picardNumber_eq`: Appell–Humbert
  Néron–Severi group, Picard number bound `ρ(X) ≤ dim(X) ^ 2`, `ρ`-maximality, and isogeny
  invariance.
- `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarization`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPolarizable`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsEllipticCurve.picardNumber_eq_one`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsEllipticCurve.isPolarizable`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsRhoMaximal.isPolarizable`: polarizations, closure
  properties, elliptic curves, and polarizability of `ρ`-maximal complex tori.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped TensorProduct

universe u v w

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Hermitian forms and the Riemann alternating correspondence -/

/-- A **Hermitian form** on a complex module `V` is a map `H : V → V → ℂ` that is `ℂ`-linear in its
first argument and satisfies conjugate symmetry `H w v = star (H v w)`. -/
structure HermitianForm (V : Type u) [AddCommGroup V] [Module ℂ V] where
  /-- Underlying two-variable complex-valued pairing. -/
  toFun : V → V → ℂ
  /-- Additivity in the first argument. -/
  map_add_left' : ∀ v₁ v₂ w : V, toFun (v₁ + v₂) w = toFun v₁ w + toFun v₂ w
  /-- Complex homogeneity in the first argument. -/
  map_smul_left' : ∀ (c : ℂ) (v w : V), toFun (c • v) w = c * toFun v w
  /-- Conjugate symmetry `H w v = star (H v w)`. -/
  symm' : ∀ v w : V, toFun w v = star (toFun v w)

namespace HermitianForm

/-- The `ℝ`-submodule of conjugate-symmetric sesquilinear forms `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
@[expose] def sesqSubmodule (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℝ (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) where
  carrier := { B | ∀ v w : V, B v w = star (B w v) }
  zero_mem' _ _ := by simp
  add_mem' {B₁ B₂} h₁ h₂ v w := by simp [h₁ v w, h₂ v w]
  smul_mem' r {B} h v w := by
    change r • B v w = star (r • B w v)
    rw [Complex.real_smul, Complex.real_smul, star_mul', ← h v w, Complex.star_def,
      Complex.conj_ofReal, mul_comm]

section Module

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- `FunLike` instance on `HermitianForm V`. -/
instance instFunLike : FunLike (HermitianForm V) V (V → ℂ) where
  coe H := H.toFun
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[simp, grind =] theorem toFun_eq_coe (H : HermitianForm V) : H.toFun = H := rfl

@[ext] theorem ext {H₁ H₂ : HermitianForm V} (h : ∀ v w : V, H₁ v w = H₂ v w) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ fun v ↦ funext (h v)

theorem map_add_left (H : HermitianForm V) (v₁ v₂ w : V) :
    H (v₁ + v₂) w = H v₁ w + H v₂ w := H.map_add_left' v₁ v₂ w

theorem map_smul_left (H : HermitianForm V) (c : ℂ) (v w : V) :
    H (c • v) w = c * H v w := H.map_smul_left' c v w

theorem symm (H : HermitianForm V) (v w : V) : H w v = star (H v w) := H.symm' v w

@[simp, grind =] theorem map_zero_left (H : HermitianForm V) (w : V) : H 0 w = 0 := by
  simpa using H.map_smul_left 0 0 w

@[simp, grind =] theorem map_zero_right (H : HermitianForm V) (v : V) : H v 0 = 0 := by
  rw [H.symm, H.map_zero_left, star_zero]

theorem map_add_right (H : HermitianForm V) (v w₁ w₂ : V) :
    H v (w₁ + w₂) = H v w₁ + H v w₂ := by rw [H.symm, H.map_add_left, star_add, ← H.symm, ← H.symm]

theorem map_smul_right (H : HermitianForm V) (c : ℂ) (v w : V) :
    H v (c • w) = star c * H v w := by rw [H.symm, H.map_smul_left, star_mul', ← H.symm, mul_comm]

@[simp, grind =] theorem map_neg_left (H : HermitianForm V) (v w : V) : H (-v) w = -H v w := by
  simpa using H.map_smul_left (-1) v w

@[simp, grind =] theorem map_neg_right (H : HermitianForm V) (v w : V) : H v (-w) = -H v w := by
  simpa using H.map_smul_right (-1) v w

theorem map_sub_left (H : HermitianForm V) (v₁ v₂ w : V) : H (v₁ - v₂) w = H v₁ w - H v₂ w := by
  rw [sub_eq_add_neg, H.map_add_left, H.map_neg_left, ← sub_eq_add_neg]

theorem map_sub_right (H : HermitianForm V) (v w₁ w₂ : V) : H v (w₁ - w₂) = H v w₁ - H v w₂ := by
  rw [sub_eq_add_neg, H.map_add_right, H.map_neg_right, ← sub_eq_add_neg]

theorem map_zsmul_left (H : HermitianForm V) (n : ℤ) (v w : V) :
    H (n • v) w = (n : ℂ) * H v w := by rw [← Int.cast_smul_eq_zsmul ℂ n v, H.map_smul_left]

theorem map_zsmul_right (H : HermitianForm V) (n : ℤ) (v w : V) :
    H v (n • w) = (n : ℂ) * H v w := by
  rw [← Int.cast_smul_eq_zsmul ℂ n w, H.map_smul_right, star_intCast]

theorem map_nsmul_left (H : HermitianForm V) (n : ℕ) (v w : V) :
    H (n • v) w = (n : ℂ) * H v w := by rw [← Nat.cast_smul_eq_nsmul ℂ n v, H.map_smul_left]

theorem map_nsmul_right (H : HermitianForm V) (n : ℕ) (v w : V) :
    H v (n • w) = (n : ℂ) * H v w := by
  rw [← Nat.cast_smul_eq_nsmul ℂ n w, H.map_smul_right, star_natCast]

/-- The first-argument `ℂ`-linear map `v ↦ H v w` for fixed `w : V`. -/
@[expose] def toLinearMapLeft (H : HermitianForm V) (w : V) : V →ₗ[ℂ] ℂ :=
  ⟨⟨fun v ↦ H v w, fun v₁ v₂ ↦ H.map_add_left v₁ v₂ w⟩, fun c v ↦ H.map_smul_left c v w⟩

@[simp, grind =] theorem toLinearMapLeft_apply (H : HermitianForm V) (w v : V) :
    H.toLinearMapLeft w v = H v w := rfl

theorem map_sum_left {ι : Type*} (H : HermitianForm V) (s : Finset ι) (f : ι → V) (w : V) :
    H (∑ i ∈ s, f i) w = ∑ i ∈ s, H (f i) w := map_sum (H.toLinearMapLeft w) f s

theorem map_sum_right {ι : Type*} (H : HermitianForm V) (v : V) (s : Finset ι) (f : ι → V) :
    H v (∑ i ∈ s, f i) = ∑ i ∈ s, H v (f i) := by
  rw [H.symm, H.map_sum_left, star_sum]; exact Finset.sum_congr rfl fun i _ ↦ (H.symm (f i) v).symm

/-- Diagonal values `H v v` of a Hermitian form have zero imaginary part. -/
@[simp, grind =] theorem im_self (H : HermitianForm V) (v : V) : (H v v).im = 0 := by
  have h := congrArg Complex.im (H.symm v v); simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem im_symm (H : HermitianForm V) (v w : V) : (H w v).im = -(H v w).im := by
  simpa using congrArg Complex.im (H.symm v w)

theorem re_symm (H : HermitianForm V) (v w : V) : (H w v).re = (H v w).re := by
  simpa using congrArg Complex.re (H.symm v w)

theorem re_eq_im_I_smul (H : HermitianForm V) (v w : V) :
    (H v w).re = (H (Complex.I • v) w).im := by rw [H.map_smul_left]; simp

theorem eq_im_I_smul_add_im (H : HermitianForm V) (v w : V) :
    H v w = ((H (Complex.I • v) w).im : ℂ) + Complex.I * ((H v w).im : ℂ) := by
  rw [← H.re_eq_im_I_smul]; exact Complex.ext (by simp) (by simp)

/-- Two Hermitian forms are equal if and only if their imaginary parts agree everywhere. -/
theorem ext_im {H₁ H₂ : HermitianForm V} (h : ∀ v w : V, (H₁ v w).im = (H₂ v w).im) : H₁ = H₂ :=
  ext fun v w ↦ Complex.ext (by rw [H₁.re_eq_im_I_smul, H₂.re_eq_im_I_smul, h]) (h v w)

/-- Zero Hermitian form. -/
instance instZero : Zero (HermitianForm V) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

@[simp, grind =] theorem zero_apply (v w : V) : (0 : HermitianForm V) v w = 0 := rfl

/-- Pointwise sum of Hermitian forms. -/
instance instAdd : Add (HermitianForm V) :=
  ⟨fun H₁ H₂ ↦ ⟨fun v w ↦ H₁ v w + H₂ v w,
    fun _ _ _ ↦ by rw [H₁.map_add_left, H₂.map_add_left]; ring,
    fun _ _ _ ↦ by rw [H₁.map_smul_left, H₂.map_smul_left]; ring,
    fun _ _ ↦ by rw [H₁.symm, H₂.symm, star_add]⟩⟩

@[simp, grind =] theorem add_apply (H₁ H₂ : HermitianForm V) (v w : V) :
    (H₁ + H₂) v w = H₁ v w + H₂ v w := rfl

/-- Pointwise negation of a Hermitian form. -/
instance instNeg : Neg (HermitianForm V) :=
  ⟨fun H ↦ ⟨fun v w ↦ -H v w, fun _ _ _ ↦ by rw [H.map_add_left]; ring,
    fun _ _ _ ↦ by rw [H.map_smul_left]; ring, fun _ _ ↦ by rw [H.symm, star_neg]⟩⟩

@[simp, grind =] theorem neg_apply (H : HermitianForm V) (v w : V) : (-H) v w = -H v w := rfl

/-- Pointwise difference of Hermitian forms. -/
instance instSub : Sub (HermitianForm V) :=
  ⟨fun H₁ H₂ ↦ ⟨fun v w ↦ H₁ v w - H₂ v w,
    fun _ _ _ ↦ by rw [H₁.map_add_left, H₂.map_add_left]; ring,
    fun _ _ _ ↦ by rw [H₁.map_smul_left, H₂.map_smul_left]; ring,
    fun _ _ ↦ by rw [H₁.symm, H₂.symm, star_sub]⟩⟩

@[simp, grind =] theorem sub_apply (H₁ H₂ : HermitianForm V) (v w : V) :
    (H₁ - H₂) v w = H₁ v w - H₂ v w := rfl

/-- Natural-number scalar multiplication on `HermitianForm V`. -/
instance instSMulNat : SMul ℕ (HermitianForm V) :=
  ⟨fun n H ↦ ⟨fun v w ↦ n • H v w, fun _ _ _ ↦ by rw [H.map_add_left, smul_add],
    fun _ _ _ ↦ by simp [H.map_smul_left, nsmul_eq_mul, mul_left_comm],
    fun _ _ ↦ by rw [H.symm, star_nsmul]⟩⟩

@[simp, grind =] theorem nsmul_apply (n : ℕ) (H : HermitianForm V) (v w : V) :
    (n • H) v w = n • H v w := rfl

/-- Integer scalar multiplication on `HermitianForm V`. -/
instance instSMulInt : SMul ℤ (HermitianForm V) :=
  ⟨fun n H ↦ ⟨fun v w ↦ n • H v w, fun _ _ _ ↦ by rw [H.map_add_left, smul_add],
    fun _ _ _ ↦ by simp [H.map_smul_left, zsmul_eq_mul, mul_left_comm],
    fun _ _ ↦ by rw [H.symm, star_zsmul]⟩⟩

@[simp, grind =] theorem zsmul_apply (n : ℤ) (H : HermitianForm V) (v w : V) :
    (n • H) v w = n • H v w := rfl

/-- Additive commutative group structure on `HermitianForm V`. -/
instance instAddCommGroup : AddCommGroup (HermitianForm V) :=
  Function.Injective.addCommGroup (fun H : HermitianForm V ↦ (H : V → V → ℂ)) DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real scalar multiplication `(r • H) v w = (r : ℂ) * H v w` on `HermitianForm V`. -/
instance instSMulReal : SMul ℝ (HermitianForm V) :=
  ⟨fun r H ↦ ⟨fun v w ↦ (r : ℂ) * H v w, fun _ _ _ ↦ by rw [H.map_add_left]; ring,
    fun _ _ _ ↦ by rw [H.map_smul_left]; ring, fun _ _ ↦ by rw [H.symm]; simp⟩⟩

@[simp, grind =] theorem smul_apply (r : ℝ) (H : HermitianForm V) (v w : V) :
    (r • H) v w = (r : ℂ) * H v w := rfl

/-- Real vector space structure on `HermitianForm V`. -/
instance instModuleReal : Module ℝ (HermitianForm V) :=
  { one_smul _ := ext fun _ _ ↦ by simp, mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc],
    smul_zero _ := ext fun _ _ ↦ by simp, smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add],
    add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul], zero_smul _ := ext fun _ _ ↦ by simp }

/-- Rational scalar multiplication `(q • H) v w = (q : ℂ) * H v w` on `HermitianForm V`. -/
instance instSMulRat : SMul ℚ (HermitianForm V) := ⟨fun q H ↦ (q : ℝ) • H⟩

@[simp, grind =] theorem rat_smul_apply (q : ℚ) (H : HermitianForm V) (v w : V) :
    (q • H) v w = (q : ℂ) * H v w := by change ((q : ℝ) : ℂ) * H v w = _; simp

/-- Rational vector space structure on `HermitianForm V`. -/
instance instModuleRat : Module ℚ (HermitianForm V) :=
  { one_smul _ := ext fun _ _ ↦ by simp, mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc],
    smul_zero _ := ext fun _ _ ↦ by simp, smul_add _ _ _ := ext fun _ _ ↦ by simp [mul_add],
    add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul], zero_smul _ := ext fun _ _ ↦ by simp }

/-- Scalar tower `ℚ → ℝ → HermitianForm V`. -/
instance instIsScalarTowerRatReal : IsScalarTower ℚ ℝ (HermitianForm V) where
  smul_assoc q r H := ext fun _ _ ↦ by
    change (((q • r : ℝ) : ℂ) * H _ _) = (q : ℂ) * ((r : ℂ) * H _ _)
    rw [Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_assoc]

/-- Pullback `H.comp f` of a Hermitian form along a `ℂ`-linear map `f : W →ₗ[ℂ] V`. -/
@[expose] def comp {W : Type*} [AddCommGroup W] [Module ℂ W] (H : HermitianForm V) (f : W →ₗ[ℂ] V) :
    HermitianForm W :=
  ⟨fun w₁ w₂ ↦ H (f w₁) (f w₂), fun _ _ _ ↦ by rw [map_add, H.map_add_left],
    fun _ _ _ ↦ by rw [map_smul, H.map_smul_left], fun w₁ w₂ ↦ H.symm (f w₁) (f w₂)⟩

@[simp, grind =] theorem comp_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (H : HermitianForm V)
    (f : W →ₗ[ℂ] V) (w₁ w₂ : W) : H.comp f w₁ w₂ = H (f w₁) (f w₂) := rfl

/-- Orthogonal direct sum `H₁.prod H₂` of Hermitian forms on `V₁ × V₂`. -/
@[expose] def prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (H₁ : HermitianForm V₁) (H₂ : HermitianForm V₂) : HermitianForm (V₁ × V₂) :=
  ⟨fun v w ↦ H₁ v.1 w.1 + H₂ v.2 w.2,
    fun _ _ _ ↦ by simp [H₁.map_add_left, H₂.map_add_left]; ring,
    fun _ _ _ ↦ by simp [H₁.map_smul_left, H₂.map_smul_left]; ring,
    fun _ _ ↦ by rw [H₁.symm, H₂.symm, star_add]⟩

@[simp, grind =] theorem prod_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (H₁ : HermitianForm V₁) (H₂ : HermitianForm V₂)
    (v w : V₁ × V₂) : H₁.prod H₂ v w = H₁ v.1 w.1 + H₂ v.2 w.2 := rfl

/-- Orthogonal direct sum of a finite family of Hermitian forms on `∀ i : I, V i`. -/
@[expose]
def pi {I : Type v} [Fintype I] {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (H : ∀ i : I, HermitianForm (V i)) : HermitianForm (∀ i : I, V i) :=
  ⟨fun v w ↦ ∑ i : I, H i (v i) (w i), fun _ _ _ ↦ by simp [map_add_left, Finset.sum_add_distrib],
    fun _ _ _ ↦ by simp [map_smul_left, Finset.mul_sum],
    fun v w ↦ by rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ (H i).symm (v i) (w i)⟩

@[simp, grind =] theorem pi_apply {I : Type v} [Fintype I] {V : I → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (H : ∀ i : I, HermitianForm (V i))
    (v w : ∀ i : I, V i) : HermitianForm.pi H v w = ∑ i : I, H i (v i) (w i) := rfl

theorem basis_repr_eq {ι : Type*} [Fintype ι] (H : HermitianForm V) (b : Module.Basis ι ℂ V)
    (v w : V) : H v w = ∑ i : ι, ∑ j : ι, b.repr v i * star (b.repr w j) * H (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  rw [H.map_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [H.map_smul_left, H.map_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [H.map_smul_right]; ring

/-- Construct a `HermitianForm V` from a Hermitian matrix `A` in a finite `ℂ`-basis `b`. -/
@[expose] def ofMatrix {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (A : ι → ι → ℂ)
    (hA : ∀ i j : ι, A j i = star (A i j)) : HermitianForm V where
  toFun v w := ∑ i : ι, ∑ j : ι, b.repr v i * star (b.repr w j) * A i j
  map_add_left' _ _ _ := by simp only [map_add, _root_.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul_left' _ _ _ := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  symm' _ _ := by
    simp only [star_sum, star_mul', star_star]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA j i]; ring

@[simp, grind =] theorem ofMatrix_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (A : ι → ι → ℂ) (hA : ∀ i j : ι, A j i = star (A i j)) (v w : V) :
    ofMatrix b A hA v w = ∑ i : ι, ∑ j : ι, b.repr v i * star (b.repr w j) * A i j := rfl

theorem ofMatrix_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (A : ι → ι → ℂ)
    (hA : ∀ i j : ι, A j i = star (A i j)) (i₀ j₀ : ι) :
    ofMatrix b A hA (b i₀) (b j₀) = A i₀ j₀ := by
  classical
  rw [ofMatrix_apply, b.repr_self, b.repr_self, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · exact fun _ _ hj ↦ by simp [Finsupp.single_eq_of_ne hj]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · exact fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Finsupp.single_eq_of_ne hi]
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h

/-- A Hermitian form `H` is **positive-definite** if `(H v v).re > 0` for all `v ≠ 0`. -/
@[expose] def IsPositiveDef (H : HermitianForm V) : Prop := ∀ v : V, v ≠ 0 → 0 < (H v v).re

theorem isPositiveDef_def (H : HermitianForm V) :
    H.IsPositiveDef = (∀ v : V, v ≠ 0 → 0 < (H v v).re) := rfl

@[grind =] theorem isPositiveDef_iff (H : HermitianForm V) :
    H.IsPositiveDef ↔ ∀ v : V, v ≠ 0 → 0 < (H v v).re := Iff.rfl

theorem IsPositiveDef.re_nonneg {H : HermitianForm V} (hH : H.IsPositiveDef) (v : V) :
    0 ≤ (H v v).re := (em (v = 0)).elim (fun hv ↦ by simp [hv]) fun hv ↦ (hH v hv).le

theorem IsPositiveDef.eq_zero_iff {H : HermitianForm V} (hH : H.IsPositiveDef) (v : V) :
    (H v v).re = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by_contra fun hv ↦ (hH v hv).ne' h0, fun hv ↦ by subst hv; simp⟩

theorem IsPositiveDef.comp_of_injective {W : Type*} [AddCommGroup W] [Module ℂ W]
    {H : HermitianForm V} (hH : H.IsPositiveDef) {f : W →ₗ[ℂ] V} (hf : Injective f) :
    (H.comp f).IsPositiveDef := fun w hw ↦ hH (f w) fun h0 ↦ hw (hf (h0.trans f.map_zero.symm))

theorem IsPositiveDef.smul {H : HermitianForm V} (hH : H.IsPositiveDef) {r : ℝ} (hr : 0 < r) :
    (r • H).IsPositiveDef := fun v hv ↦ by simpa using mul_pos hr (hH v hv)

theorem IsPositiveDef.nsmul {H : HermitianForm V} (hH : H.IsPositiveDef) {n : ℕ} (hn : 0 < n) :
    (n • H).IsPositiveDef := fun v hv ↦ by simpa using mul_pos (Nat.cast_pos.mpr hn) (hH v hv)

theorem IsPositiveDef.prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] {H₁ : HermitianForm V₁} {H₂ : HermitianForm V₂}
    (h₁ : H₁.IsPositiveDef) (h₂ : H₂.IsPositiveDef) : (H₁.prod H₂).IsPositiveDef := fun v hv ↦ by
  simp only [prod_apply, Complex.add_re]
  by_cases hv1 : v.1 = 0
  · linarith [h₁.re_nonneg v.1, h₂ v.2 fun hv2 ↦ hv (Prod.ext hv1 hv2)]
  · linarith [h₁ v.1 hv1, h₂.re_nonneg v.2]

theorem IsPositiveDef.pi {I : Type v} [Fintype I] {V : I → Type u} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {H : ∀ i : I, HermitianForm (V i)}
    (h : ∀ i : I, (H i).IsPositiveDef) : (HermitianForm.pi H).IsPositiveDef := fun v hv ↦ by
  obtain ⟨i₀, hi₀⟩ : ∃ i : I, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  rw [pi_apply, Complex.re_sum]
  exact Finset.sum_pos' (fun i _ ↦ (h i).re_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, h i₀ (v i₀) hi₀⟩

theorem IsPositiveDef.eq_zero_of_forall_right {H : HermitianForm V} (hH : H.IsPositiveDef) {v : V}
    (h : ∀ w : V, H v w = 0) : v = 0 := (hH.eq_zero_iff v).mp (by simp [h v])

theorem IsPositiveDef.eq_zero_of_forall_left {H : HermitianForm V} (hH : H.IsPositiveDef) {w : V}
    (h : ∀ v : V, H v w = 0) : w = 0 := (hH.eq_zero_iff w).mp (by simp [h w])

theorem IsPositiveDef.eq_zero_of_forall_im_eq_zero {H : HermitianForm V} (hH : H.IsPositiveDef)
    {v : V} (h : ∀ w : V, (H v w).im = 0) : v = 0 :=
  (hH.eq_zero_iff v).mp <| by
    have hsym := H.im_symm (Complex.I • v) v
    rw [H.map_smul_left] at hsym; simp at hsym; linarith [h (Complex.I • v)]

/-- Additive commutative group structure on conjugate-symmetric sesquilinear forms. -/
scoped instance instAddCommGroupSesqSubtype :
    AddCommGroup { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
  let _ : Zero { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨⟨0, (sesqSubmodule V).zero_mem⟩⟩
  let _ : Add { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun B₁ B₂ ↦ ⟨B₁.val + B₂.val, (sesqSubmodule V).add_mem B₁.property B₂.property⟩⟩
  let _ : Neg { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun B ↦ ⟨-B.val, (sesqSubmodule V).neg_mem B.property⟩⟩
  let _ : Sub { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun B₁ B₂ ↦ ⟨B₁.val - B₂.val, (sesqSubmodule V).sub_mem B₁.property B₂.property⟩⟩
  let _ : SMul ℕ { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun n B ↦ ⟨n • B.val, (sesqSubmodule V).nsmul_mem B.property n⟩⟩
  let _ : SMul ℤ { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun n B ↦ ⟨n • B.val, by
      rw [← Int.cast_smul_eq_zsmul ℝ]; exact (sesqSubmodule V).smul_mem _ B.property⟩⟩
  Subtype.val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on conjugate-symmetric sesquilinear forms. -/
scoped instance instModuleRealSesqSubtype :
    Module ℝ { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
  let _ : SMul ℝ { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w : V, B v w = star (B w v) } :=
    ⟨fun r B ↦ ⟨r • B.val, (sesqSubmodule V).smul_mem r B.property⟩⟩
  Subtype.val_injective.module ℝ
    { toFun := Subtype.val, map_add' _ _ := rfl, map_zero' := rfl } fun _ _ ↦ rfl

/-- Canonical `ℝ`-linear embedding of `HermitianForm V` into Mathlib's sesquilinear forms
`V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
@[expose] def toSesqForm : HermitianForm V →ₗ[ℝ] (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) where
  toFun H :=
    { toFun v :=
        { toFun w := H v w
          map_add' w₁ w₂ := H.map_add_right v w₁ w₂
          map_smul' c w := by
            change H v (c • w) = starRingEnd ℂ c • H v w
            rw [H.map_smul_right, smul_eq_mul, Complex.star_def] }
      map_add' v₁ v₂ := LinearMap.ext fun w ↦ H.map_add_left v₁ v₂ w
      map_smul' c v := LinearMap.ext fun w ↦ H.map_smul_left c v w }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' r H := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change (r • H) v w = r • H v w
    rw [smul_apply, Complex.real_smul]

@[simp, grind =] theorem toSesqForm_apply (H : HermitianForm V) (v w : V) :
    H.toSesqForm v w = H v w := rfl

theorem toSesqForm_injective : Injective (toSesqForm (V := V)) := fun _ _ h ↦
  ext fun v w ↦ by simpa [toSesqForm_apply] using LinearMap.congr_fun (LinearMap.congr_fun h v) w

/-- Canonical `ℝ`-linear equivalence identifying `HermitianForm V` with conjugate-symmetric
Mathlib sesquilinear forms `{ B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w, B v w = star (B w v) }`. -/
@[expose] def equivSesqForm :
    HermitianForm V ≃ₗ[ℝ] { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w, B v w = star (B w v) } where
  toFun H := ⟨H.toSesqForm, fun v w ↦ H.symm w v⟩
  invFun B :=
    { toFun v w := B.val v w
      map_add_left' v₁ v₂ w := by rw [map_add, LinearMap.add_apply]
      map_smul_left' c v w := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      symm' v w := B.property w v }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem coe_equivSesqForm_apply (H : HermitianForm V) :
    (equivSesqForm H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) = H.toSesqForm := rfl

@[simp, grind =] theorem equivSesqForm_symm_apply
    (B : { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ // ∀ v w, B v w = star (B w v) }) (v w : V) :
    equivSesqForm.symm B v w = B.val v w := rfl

end Module

section RealTower

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

theorem map_real_smul_left (H : HermitianForm V) (r : ℝ) (v w : V) :
    H (r • v) w = (r : ℂ) * H v w := by rw [← algebraMap_smul ℂ r v, H.map_smul_left]; rfl

theorem map_real_smul_right (H : HermitianForm V) (r : ℝ) (v w : V) :
    H v (r • w) = (r : ℂ) * H v w := by rw [← algebraMap_smul ℂ r w, H.map_smul_right]; simp

/-- The imaginary part `(v, w) ↦ (H v w).im` of `H : HermitianForm V` as a real bilinear form. -/
@[expose] def imBilinForm (H : HermitianForm V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w ↦ (H v w).im) (fun _ _ _ ↦ by rw [H.map_add_left, Complex.add_im])
    (fun _ _ _ ↦ by rw [H.map_real_smul_left]; simp)
    (fun _ _ _ ↦ by rw [H.map_add_right, Complex.add_im])
    (fun _ _ _ ↦ by rw [H.map_real_smul_right]; simp)

@[simp, grind =] theorem imBilinForm_apply (H : HermitianForm V) (v w : V) :
    H.imBilinForm v w = (H v w).im := rfl

end RealTower

end HermitianForm

/-- The `ℝ`-submodule of `J`-invariant real alternating bilinear forms on `V`. -/
@[expose] def riemannAltSubmodule (V : Type u) [AddCommGroup V] [Module ℝ V] [Module ℂ V] :
    Submodule ℝ (LinearMap.BilinForm ℝ V) where
  carrier := { E | (∀ v : V, E v v = 0) ∧ ∀ v w : V, E (Complex.I • v) (Complex.I • w) = E v w }
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {E₁ E₂} h₁ h₂ := ⟨fun v ↦ by simp [h₁.1 v, h₂.1 v],
    fun v w ↦ by simp [h₁.2 v w, h₂.2 v w]⟩
  smul_mem' r {E} h := ⟨fun v ↦ by simp [h.1 v], fun v w ↦ by simp [h.2 v w]⟩

@[grind =] theorem mem_riemannAltSubmodule_iff {V : Type u} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] {E : LinearMap.BilinForm ℝ V} :
    E ∈ riemannAltSubmodule V ↔
      (∀ v : V, E v v = 0) ∧ ∀ v w : V, E (Complex.I • v) (Complex.I • w) = E v w := Iff.rfl

private lemma bilinForm_skew_of_alt {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {E : M →ₗ[R] M →ₗ[R] R} (halt : ∀ x : M, E x x = 0) (x y : M) : E y x = -E x y := by
  have h0 := halt (x + y); simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma complex_smul_decomp {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (Complex.I • v) ∧
      Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v), smul_smul, ← add_smul]
    exact congrArg (· • v) (Complex.re_add_im c).symm
  refine ⟨hc, ?_⟩
  rw [hc, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, smul_smul,
    Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul, add_comm]

/-- The `ℝ`-linear equivalence between `HermitianForm V` and `J`-invariant real alternating
bilinear forms `riemannAltSubmodule V`, sending `H ↦ (fun v w ↦ (H v w).im)` with inverse
`E ↦ (fun v w ↦ E (I • v) w + I * E v w)`. -/
@[expose] def hermitianAltEquiv (V : Type u) [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] : HermitianForm V ≃ₗ[ℝ] riemannAltSubmodule V where
  toFun H := ⟨H.imBilinForm, H.im_self, fun v w ↦ by
    simp [HermitianForm.imBilinForm_apply, H.map_smul_left, H.map_smul_right]⟩
  invFun E :=
    { toFun v w := (E.val (Complex.I • v) w : ℂ) + Complex.I * (E.val v w : ℂ)
      map_add_left' _ _ _ := by
        simp only [smul_add, map_add, LinearMap.add_apply, Complex.ofReal_add]; ring
      map_smul_left' c v w := by
        obtain ⟨hc, hIc⟩ := complex_smul_decomp c v
        conv_lhs => rw [hIc, hc]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
        conv_rhs => rw [← Complex.re_add_im c]
        linear_combination -(c.im : ℂ) * (E.val v w : ℂ) * Complex.I_sq
      symm' v w := by
        have hskew := bilinForm_skew_of_alt E.property.1
        have hJI : E.val (Complex.I • w) v = E.val (Complex.I • v) w := by
          rw [← E.property.2 (Complex.I • w) v, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
            LinearMap.neg_apply, hskew (Complex.I • v) w, neg_neg]
        rw [hJI, hskew v w]; simp }
  left_inv H := HermitianForm.ext fun v w ↦ (H.eq_im_I_smul_add_im v w).symm
  right_inv E := Subtype.ext <| LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change ((E.val (Complex.I • v) w : ℂ) + Complex.I * (E.val v w : ℂ)).im = E.val v w; simp
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem coe_hermitianAltEquiv_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (H : HermitianForm V) (v w : V) :
    (hermitianAltEquiv V H : LinearMap.BilinForm ℝ V) v w = (H v w).im := rfl

@[simp, grind =] theorem hermitianAltEquiv_symm_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (E : riemannAltSubmodule V) (v w : V) :
    (hermitianAltEquiv V).symm E v w =
      ((E : LinearMap.BilinForm ℝ V) (Complex.I • v) w : ℂ) +
        Complex.I * ((E : LinearMap.BilinForm ℝ V) v w : ℂ) := rfl

private def hermitianFormCoordEquiv (V : Type u) [AddCommGroup V] [Module ℂ V] {g : ℕ}
    (b : Module.Basis (Fin g) ℂ V) :
    HermitianForm V ≃ₗ[ℝ] (Fin g → ℝ) × ({ p : Fin g × Fin g // p.1 < p.2 } → ℂ) where
  toFun H := (fun i ↦ (H (b i) (b i)).re, fun p ↦ H (b p.val.1) (b p.val.2))
  invFun du := HermitianForm.ofMatrix b
    (fun i j ↦ if h₁ : i < j then du.2 ⟨(i, j), h₁⟩
      else if h₂ : j < i then star (du.2 ⟨(j, i), h₂⟩) else (du.1 i : ℂ))
    (fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, asymm hij]
      · simp
      · simp [hji, asymm hji])
  left_inv H := HermitianForm.ext fun v w ↦ by
    rw [H.basis_repr_eq b v w, HermitianForm.ofMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp only [lt_irrefl, ↓reduceDIte]; exact Complex.ext (by simp) (by simp [H.im_self])
    · simp only [asymm hji, hji, ↓reduceDIte]; rw [H.symm (b i) (b j), star_star]
  right_inv du := Prod.ext
    (funext fun i ↦ by
      change (HermitianForm.ofMatrix b _ _ (b i) (b i)).re = du.1 i
      rw [HermitianForm.ofMatrix_basis]; simp)
    (funext fun p ↦ by
      change HermitianForm.ofMatrix b _ _ (b p.val.1) (b p.val.2) = du.2 p
      rw [HermitianForm.ofMatrix_basis]; simp [p.property])
  map_add' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp [Complex.real_smul])

/-- On a finite-dimensional complex vector space `V`, `HermitianForm V` is finite-dimensional over
`ℝ`. -/
instance instFiniteDimensionalRealHermitianForm (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℝ (HermitianForm V) :=
  Module.Finite.equiv (hermitianFormCoordEquiv V (Module.finBasis ℂ V)).symm

/-- The real dimension of `HermitianForm V` equals `(finrank ℂ V) ^ 2`. -/
theorem finrank_hermitianForm (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℝ (HermitianForm V) = (Module.finrank ℂ V) ^ 2 := by
  let g := Module.finrank ℂ V; let U := { p : Fin g × Fin g // p.1 < p.2 }
  have hcard : g + (Fintype.card U + Fintype.card U) = g * g := by
    let e : Fin g ⊕ (U ⊕ U) ≃ Fin g × Fin g :=
      { toFun := Sum.elim (fun i ↦ (i, i)) (Sum.elim Subtype.val fun p ↦ (p.val.2, p.val.1))
        invFun pq := if h₁ : pq.1 < pq.2 then Sum.inr (Sum.inl ⟨pq, h₁⟩)
          else if h₂ : pq.2 < pq.1 then Sum.inr (Sum.inr ⟨(pq.2, pq.1), h₂⟩) else Sum.inl pq.1
        left_inv := by
          rintro (i | (p | p))
          · simp
          · simp [p.property]
          · simp [p.property, asymm p.property]
        right_inv := fun ⟨i, j⟩ ↦ by
          rcases lt_trichotomy i j with hij | rfl | hji
          · simp [hij]
          · simp
          · simp [hji, asymm hji] }
    simpa [Fintype.card_sum, Fintype.card_prod] using Fintype.card_congr e
  have hC : Module.finrank ℝ ℂ = 2 := by simpa using Module.finrank_eq_card_basis Complex.basisOneI
  rw [(hermitianFormCoordEquiv V (Module.finBasis ℂ V)).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, hC]
  change g + Fintype.card U * 2 = g ^ 2; rw [sq]; omega

/-! ### 2. Appell–Humbert Néron–Severi group, Picard number, and `IsRhoMaximal` -/

/-- The **Appell–Humbert Néron–Severi group** `NS(X)` of a complex torus `X`, realized as the
`ℤ`-submodule of Hermitian forms on `X.space` whose imaginary part takes integer values on
`X.lattice × X.lattice`. -/
@[expose] def NeronSeveri (X : ComplexTorus.{u}) : Submodule ℤ (HermitianForm X.space) where
  carrier := { H | ∀ v ∈ X.lattice, ∀ w ∈ X.lattice, ∃ n : ℤ, (H v w).im = (n : ℝ) }
  zero_mem' _ _ _ _ := ⟨0, by simp⟩
  add_mem' {H₁ H₂} h₁ h₂ v hv w hw :=
    let ⟨n₁, hn₁⟩ := h₁ v hv w hw; let ⟨n₂, hn₂⟩ := h₂ v hv w hw; ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
  smul_mem' k {H} h v hv w hw := let ⟨n, hn⟩ := h v hv w hw
    ⟨k * n, by
      rw [HermitianForm.zsmul_apply, ← Int.cast_smul_eq_zsmul ℂ k (H v w), smul_eq_mul]; simp [hn]⟩

@[grind =] theorem mem_neronSeveri_iff {X : ComplexTorus.{u}} {H : HermitianForm X.space} :
    H ∈ X.NeronSeveri ↔ ∀ v ∈ X.lattice, ∀ w ∈ X.lattice, ∃ n : ℤ, (H v w).im = (n : ℝ) := Iff.rfl

/-- Canonical `ℝ`-bilinear extension of `X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ` to `X.space`. -/
@[expose] def extendLatticeBilin (X : ComplexTorus.{u}) :
    (X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ) →ₗ[ℤ] LinearMap.BilinForm ℝ X.space :=
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let bR := bZ.ofZLatticeBasis ℝ X.lattice
  { toFun E := bR.constr ℝ fun i ↦ bR.constr ℝ fun j ↦ ((E (bZ i) (bZ j) : ℤ) : ℝ)
    map_add' _ _ := bR.ext fun _ ↦ bR.ext fun _ ↦ by simp
    map_smul' _ _ := bR.ext fun _ ↦ bR.ext fun _ ↦ by simp }

private lemma extendLatticeBilin_basis (X : ComplexTorus.{u})
    (E : X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ) (i j : Module.Free.ChooseBasisIndex ℤ X.lattice) :
    let bZ := Module.Free.chooseBasis ℤ X.lattice
    extendLatticeBilin X E (bZ.ofZLatticeBasis ℝ X.lattice i)
      (bZ.ofZLatticeBasis ℝ X.lattice j) = (E (bZ i) (bZ j) : ℝ) := by
  intro bZ
  change ((bZ.ofZLatticeBasis ℝ X.lattice).constr ℝ
    (fun i' ↦ (bZ.ofZLatticeBasis ℝ X.lattice).constr ℝ
      fun j' ↦ ((E (bZ i') (bZ j') : ℤ) : ℝ)) (bZ.ofZLatticeBasis ℝ X.lattice i))
    (bZ.ofZLatticeBasis ℝ X.lattice j) = _
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]

@[simp, grind =] theorem extendLatticeBilin_lattice (X : ComplexTorus.{u})
    (E : X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ) (x y : X.lattice) :
    extendLatticeBilin X E x.val y.val = (E x y : ℝ) := by
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let bR := bZ.ofZLatticeBasis ℝ X.lattice
  have hval : ∀ z : X.lattice, (z : X.space) = ∑ i, (bZ.repr z i : ℝ) • bR i := fun z ↦ by
    conv_lhs => rw [← bR.sum_repr (z : X.space)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [bZ.ofZLatticeBasis_repr_apply ℝ X.lattice z i]
  conv_lhs => rw [hval x, hval y]
  conv_rhs => rw [← bZ.sum_repr x, ← bZ.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    by rw [extendLatticeBilin_basis X E j i]

theorem eq_extendLatticeBilin_of_lattice_eq {X : ComplexTorus.{u}}
    {B : LinearMap.BilinForm ℝ X.space} {E : X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ}
    (h : ∀ x y : X.lattice, B x.val y.val = (E x y : ℝ)) : B = extendLatticeBilin X E := by
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  exact (bZ.ofZLatticeBasis ℝ X.lattice).ext fun i ↦ (bZ.ofZLatticeBasis ℝ X.lattice).ext fun j ↦ by
    rw [Module.Basis.ofZLatticeBasis_apply, Module.Basis.ofZLatticeBasis_apply, h (bZ i) (bZ j),
      extendLatticeBilin_lattice]

/-- The `ℤ`-submodule of `ℤ`-valued alternating forms on `X.lattice` whose `ℝ`-bilinear extension
is `J`-invariant on `X.space`. -/
@[expose] def riemannLatticeForms (X : ComplexTorus.{u}) :
    Submodule ℤ (X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ) where
  carrier := { E | (∀ x : X.lattice, E x x = 0) ∧ ∀ v w : X.space,
    extendLatticeBilin X E (Complex.I • v) (Complex.I • w) = extendLatticeBilin X E v w }
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' {E₁ E₂} h₁ h₂ := ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x],
    fun v w ↦ by simp [map_add, h₁.2 v w, h₂.2 v w]⟩
  smul_mem' n {E} h := ⟨fun x ↦ by simp [h.1 x],
    fun v w ↦ by rw [map_zsmul (extendLatticeBilin X) n E]; simp [h.2 v w]⟩

theorem extendLatticeBilin_self_eq_zero {X : ComplexTorus.{u}}
    {E : X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ} (halt : ∀ x : X.lattice, E x x = 0) (v : X.space) :
    extendLatticeBilin X E v v = 0 := by
  let bZ := Module.Free.chooseBasis ℤ X.lattice; let bR := bZ.ofZLatticeBasis ℝ X.lattice
  have hskew := bilinForm_skew_of_alt halt
  have heq : (extendLatticeBilin X E).flip = -extendLatticeBilin X E := bR.ext fun i ↦
    bR.ext fun j ↦ by
      change extendLatticeBilin X E (bR j) (bR i) = -extendLatticeBilin X E (bR i) (bR j)
      rw [extendLatticeBilin_basis X E j i, extendLatticeBilin_basis X E i j, hskew, Int.cast_neg]
  have hvv := LinearMap.congr_fun (LinearMap.congr_fun heq v) v
  change extendLatticeBilin X E v v = -extendLatticeBilin X E v v at hvv; linarith

/-- Integer-valued imaginary part of `H : X.NeronSeveri` on `X.lattice × X.lattice`. -/
@[expose] def neronSeveriIntIm {X : ComplexTorus.{u}} (H : X.NeronSeveri) :
    X.lattice →ₗ[ℤ] X.lattice →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ (H.property x.val x.property y.val y.property).choose)
    (fun x₁ x₂ y ↦ Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_add, ← (H.property (x₁ + x₂).val (x₁ +
          x₂).property y.val y.property).choose_spec,
        ← (H.property x₁.val x₁.property y.val y.property).choose_spec, ←
            (H.property x₂.val x₂.property y.val y.property).choose_spec]
      exact H.val.imBilinForm.map_add₂ x₁.val x₂.val y.val)
    (fun n x y ↦ Int.cast_injective (α := ℝ) <| by
      simp only [smul_eq_mul, Int.cast_mul, ← (H.property (n • x).val
          (n • x).property y.val y.property).choose_spec,
        ← (H.property x.val x.property y.val y.property).choose_spec]
      change (H.val (n • x.val) y.val).im = _; rw [H.val.map_zsmul_left]; simp)
    (fun x y₁ y₂ ↦ Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_add, ← (H.property x.val x.property (y₁ + y₂).val (y₁ +
          y₂).property).choose_spec,
        ← (H.property x.val x.property y₁.val y₁.property).choose_spec, ←
            (H.property x.val x.property y₂.val y₂.property).choose_spec]
      exact map_add (H.val.imBilinForm x.val) y₁.val y₂.val)
    (fun n x y ↦ Int.cast_injective (α := ℝ) <| by
      simp only [smul_eq_mul, Int.cast_mul, ← (H.property x.val x.property (n • y).val
          (n • y).property).choose_spec,
        ← (H.property x.val x.property y.val y.property).choose_spec]
      change (H.val x.val (n • y.val)).im = _; rw [H.val.map_zsmul_right]; simp)

@[simp, grind =] theorem cast_neronSeveriIntIm {X : ComplexTorus.{u}} (H : X.NeronSeveri)
    (x y : X.lattice) : ((neronSeveriIntIm H x y : ℤ) : ℝ) = (H.val x.val y.val).im :=
  (H.property x.val x.property y.val y.property).choose_spec.symm

/-- Appell–Humbert `ℤ`-linear equivalence identifying `X.NeronSeveri` with Riemann alternating
`ℤ`-bilinear forms `X.riemannLatticeForms` on `X.lattice`. -/
@[expose] def neronSeveriLatticeAltEquiv (X : ComplexTorus.{u}) :
    X.NeronSeveri ≃ₗ[ℤ] X.riemannLatticeForms where
  toFun H := ⟨neronSeveriIntIm H, ⟨fun x ↦ Int.cast_injective (α := ℝ)
      (by rw [cast_neronSeveriIntIm, H.val.im_self, Int.cast_zero]), fun v w ↦ by
    rw [← eq_extendLatticeBilin_of_lattice_eq (B := H.val.imBilinForm)
      fun x y ↦ (cast_neronSeveriIntIm H x y).symm]
    exact (hermitianAltEquiv X.space H.val).property.2 v w⟩⟩
  invFun E := ⟨(hermitianAltEquiv X.space).symm
      ⟨extendLatticeBilin X E.val, extendLatticeBilin_self_eq_zero E.property.1, E.property.2⟩,
    fun v hv w hw ↦ ⟨E.val ⟨v, hv⟩ ⟨w, hw⟩, by
      rw [hermitianAltEquiv_symm_apply]
      change (((extendLatticeBilin X E.val) (Complex.I • v) w : ℂ) +
        Complex.I * ((extendLatticeBilin X E.val) v w : ℂ)).im = (E.val ⟨v, hv⟩ ⟨w, hw⟩ : ℝ)
      simp [extendLatticeBilin_lattice X E.val ⟨v, hv⟩ ⟨w, hw⟩]⟩⟩
  left_inv H := Subtype.ext <| HermitianForm.ext_im fun v w ↦ by
    have hB := eq_extendLatticeBilin_of_lattice_eq (B := H.val.imBilinForm)
      fun x y ↦ (cast_neronSeveriIntIm H x y).symm
    change (((extendLatticeBilin X (neronSeveriIntIm H)) (Complex.I • v) w : ℂ) +
      Complex.I * ((extendLatticeBilin X (neronSeveriIntIm H)) v w : ℂ)).im = (H.val v w).im
    simp [← hB]
  right_inv E := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    Int.cast_injective (α := ℝ) <| by
      rw [cast_neronSeveriIntIm]
      change (((extendLatticeBilin X E.val) (Complex.I • x.val) y.val : ℂ) +
        Complex.I * ((extendLatticeBilin X E.val) x.val y.val : ℂ)).im = (E.val x y : ℝ); simp
  map_add' H₁ H₂ := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    Int.cast_injective (α := ℝ) <| by
      change ((neronSeveriIntIm (H₁ + H₂) x y : ℤ) : ℝ) =
        ((neronSeveriIntIm H₁ x y + neronSeveriIntIm H₂ x y : ℤ) : ℝ)
      rw [Int.cast_add, cast_neronSeveriIntIm, cast_neronSeveriIntIm, cast_neronSeveriIntIm]; simp
  map_smul' n H := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    Int.cast_injective (α := ℝ) <| by
      change ((neronSeveriIntIm (n • H) x y : ℤ) : ℝ) = ((n * neronSeveriIntIm H x y : ℤ) : ℝ)
      rw [Int.cast_mul, cast_neronSeveriIntIm, cast_neronSeveriIntIm]
      change ((n • H.val) x.val y.val).im = (n : ℝ) * (H.val x.val y.val).im
      rw [HermitianForm.zsmul_apply, ← Int.cast_smul_eq_zsmul ℂ n
          (H.val x.val y.val), smul_eq_mul]; simp

private def neronSeveriCoordMap (X : ComplexTorus.{u}) :
    X.NeronSeveri →ₗ[ℤ]
      (Module.Free.ChooseBasisIndex ℤ X.lattice ×
        Module.Free.ChooseBasisIndex ℤ X.lattice → ℤ) :=
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  { toFun H p := (neronSeveriLatticeAltEquiv X H).val (bZ p.1) (bZ p.2)
    map_add' H₁ H₂ := funext fun p ↦ by simp [map_add (neronSeveriLatticeAltEquiv X) H₁ H₂]
    map_smul' n H := funext fun p ↦ by simp [map_smul (neronSeveriLatticeAltEquiv X) n H] }

private lemma neronSeveriCoordMap_injective (X : ComplexTorus.{u}) :
    Injective (neronSeveriCoordMap X) := by
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  rw [injective_iff_map_eq_zero]; intro H hH
  exact (neronSeveriLatticeAltEquiv X).injective <| by
    rw [map_zero]; exact Subtype.ext (bZ.ext fun i ↦ bZ.ext fun j ↦ congrFun hH (i, j))

/-- `X.NeronSeveri` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteNeronSeveri (X : ComplexTorus.{u}) : Module.Finite ℤ X.NeronSeveri :=
  Module.Finite.of_injective (neronSeveriCoordMap X) (neronSeveriCoordMap_injective X)

/-- `X.NeronSeveri` is a free `ℤ`-module. -/
instance instModuleFreeNeronSeveri (X : ComplexTorus.{u}) : Module.Free ℤ X.NeronSeveri :=
  Module.Free.of_equiv
    (LinearEquiv.ofInjective (neronSeveriCoordMap X) (neronSeveriCoordMap_injective X)).symm

/-- The rational Néron–Severi vector space `NS_ℚ(X) = ℚ ⊗[ℤ] NS(X)`. -/
abbrev RatNeronSeveri (X : ComplexTorus.{u}) : Type u := ℚ ⊗[ℤ] X.NeronSeveri

/-- `X.RatNeronSeveri` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalRatNeronSeveri (X : ComplexTorus.{u}) :
    FiniteDimensional ℚ X.RatNeronSeveri :=
  Module.Finite.of_basis ((Module.Free.chooseBasis ℤ X.NeronSeveri).baseChange ℚ)

/-- The **Picard number** `ρ(X) = rank_ℤ NS(X)` of a complex torus `X`. -/
@[expose] def picardNumber (X : ComplexTorus.{u}) : ℕ := Module.finrank ℤ X.NeronSeveri

theorem picardNumber_def (X : ComplexTorus.{u}) :
    X.picardNumber = Module.finrank ℤ X.NeronSeveri := rfl

theorem finrank_ratNeronSeveri (X : ComplexTorus.{u}) :
    Module.finrank ℚ X.RatNeronSeveri = X.picardNumber := by
  let b := Module.Free.chooseBasis ℤ X.NeronSeveri
  rw [picardNumber_def, Module.finrank_eq_card_basis b,
    Module.finrank_eq_card_basis (b.baseChange ℚ)]

/-- Canonical `ℤ`-linear embedding `H ↦ 1 ⊗ₜ H` of `X.NeronSeveri` into `X.RatNeronSeveri`. -/
@[expose] def toRatNeronSeveri (X : ComplexTorus.{u}) : X.NeronSeveri →ₗ[ℤ] X.RatNeronSeveri :=
  TensorProduct.mk ℤ ℚ X.NeronSeveri 1

@[simp, grind =] theorem toRatNeronSeveri_apply (X : ComplexTorus.{u}) (H : X.NeronSeveri) :
    toRatNeronSeveri X H = (1 : ℚ) ⊗ₜ[ℤ] H := rfl

theorem exists_nat_smul_eq_toRatNeronSeveri {X : ComplexTorus.{u}} (α : X.RatNeronSeveri) :
    ∃ (n : ℕ) (H : X.NeronSeveri), 0 < n ∧ (n : ℚ) • α = toRatNeronSeveri X H := by
  induction α using TensorProduct.inductionOn with
  | tmul q H =>
    refine ⟨q.den, q.num • H, q.den_pos, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, Rat.mul_den_eq_num,
      toRatNeronSeveri_apply, ← TensorProduct.smul_tmul, zsmul_one]
  | add α₁ α₂ ih₁ ih₂ =>
    obtain ⟨n₁, H₁, hn₁, h₁⟩ := ih₁; obtain ⟨n₂, H₂, hn₂, h₂⟩ := ih₂
    have t1 : ((n₁ * n₂ : ℕ) : ℚ) • α₁ = toRatNeronSeveri X (n₂ • H₁) := by
      rw [Nat.cast_mul, mul_comm, mul_smul, h₁, map_nsmul, Nat.cast_smul_eq_nsmul]
    have t2 : ((n₁ * n₂ : ℕ) : ℚ) • α₂ = toRatNeronSeveri X (n₁ • H₂) := by
      rw [Nat.cast_mul, mul_smul, h₂, map_nsmul, Nat.cast_smul_eq_nsmul]
    exact ⟨n₁ * n₂, n₂ • H₁ + n₁ • H₂, Nat.mul_pos hn₁ hn₂, by rw [smul_add, t1, t2, map_add]⟩

/-- Canonical `ℚ`-linear realization `X.RatNeronSeveri →ₗ[ℚ] HermitianForm X.space`. -/
@[expose] def ratNeronSeveriToHermitian (X : ComplexTorus.{u}) :
    X.RatNeronSeveri →ₗ[ℚ] HermitianForm X.space :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun q := ⟨⟨fun H ↦ q • H.val, fun _ _ ↦ by simp [smul_add]⟩, fun n H ↦ HermitianForm.ext
        fun v w ↦ by
          change (q • (n • H.val)) v w = (n • (q • H.val)) v w; simp [zsmul_eq_mul, mul_left_comm]⟩
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_smul] }

@[simp, grind =] theorem ratNeronSeveriToHermitian_tmul (X : ComplexTorus.{u}) (q : ℚ)
    (H : X.NeronSeveri) : ratNeronSeveriToHermitian X (q ⊗ₜ[ℤ] H) = q • H.val := by
  simp [ratNeronSeveriToHermitian]

theorem ratNeronSeveriToHermitian_toRatNeronSeveri (X : ComplexTorus.{u})
    (H : X.NeronSeveri) : ratNeronSeveriToHermitian X (toRatNeronSeveri X H) = H.val := by
  simp [toRatNeronSeveri_apply]

theorem toRatNeronSeveri_injective (X : ComplexTorus.{u}) : Injective (toRatNeronSeveri X) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg (ratNeronSeveriToHermitian X) h)

theorem ratNeronSeveriToHermitian_injective (X : ComplexTorus.{u}) :
    Injective (ratNeronSeveriToHermitian X) := by
  rw [injective_iff_map_eq_zero]; intro α hα
  obtain ⟨n, H, hn, hnα⟩ := exists_nat_smul_eq_toRatNeronSeveri α
  have hH0 : H = 0 := Subtype.ext <| by
    rw [← ratNeronSeveriToHermitian_toRatNeronSeveri, ← hnα, map_smul, hα, smul_zero]; rfl
  exact (smul_eq_zero.mp (by rw [hnα, hH0, map_zero] : (n : ℚ) • α = 0)).resolve_left
    (Nat.cast_ne_zero.mpr hn.ne')

/-- The `ℚ`-submodule of Hermitian forms on `X.space` whose imaginary part takes rational values on
`X.lattice × X.lattice`. -/
@[expose]
def ratNeronSeveriSubmodule (X : ComplexTorus.{u}) : Submodule ℚ (HermitianForm X.space) where
  carrier := { H | ∀ v ∈ X.lattice, ∀ w ∈ X.lattice, ∃ q : ℚ, (H v w).im = (q : ℝ) }
  zero_mem' _ _ _ _ := ⟨0, by simp⟩
  add_mem' {H₁ H₂} h₁ h₂ v hv w hw :=
    let ⟨q₁, hq₁⟩ := h₁ v hv w hw; let ⟨q₂, hq₂⟩ := h₂ v hv w hw; ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
  smul_mem' c {H} h v hv w hw := let ⟨q, hq⟩ := h v hv w hw; ⟨c * q, by simp [hq]⟩

@[grind =] theorem mem_ratNeronSeveriSubmodule_iff {X : ComplexTorus.{u}}
    {H : HermitianForm X.space} :
    H ∈ X.ratNeronSeveriSubmodule ↔
      ∀ v ∈ X.lattice, ∀ w ∈ X.lattice, ∃ q : ℚ, (H v w).im = (q : ℝ) := Iff.rfl

theorem ratNeronSeveriToHermitian_mem (X : ComplexTorus.{u}) (α : X.RatNeronSeveri) :
    ratNeronSeveriToHermitian X α ∈ X.ratNeronSeveriSubmodule := by
  obtain ⟨n, H, hn, hnα⟩ := exists_nat_smul_eq_toRatNeronSeveri α
  have hα : α = (n : ℚ)⁻¹ • toRatNeronSeveri X H := by
    rw [← hnα, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  rw [hα, map_smul, ratNeronSeveriToHermitian_toRatNeronSeveri]
  exact X.ratNeronSeveriSubmodule.smul_mem (n : ℚ)⁻¹ fun v hv w hw ↦
    let ⟨k, hk⟩ := H.property v hv w hw; ⟨k, by simpa using hk⟩

/-- Common positive denominator clearing a `Finite`-indexed family of rationals `q : ι → ℚ`
into integers. -/
theorem exists_nat_pos_mul_eq_int_of_finite {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ι, ∃ m : ℤ, (N : ℚ) * q p = (m : ℚ) := by
  let _ := Fintype.ofFinite ι
  refine ⟨∏ r : ι, (q r).den, Finset.prod_pos fun r _ ↦ (q r).den_pos, fun p ↦ ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ι ↦ (q r).den) (Finset.mem_univ p)
  refine ⟨(k : ℤ) * (q p).num, ?_⟩
  rw [hk, Nat.cast_mul, mul_right_comm, mul_comm ((q p).den : ℚ), Rat.mul_den_eq_num]; push_cast
  ring

/-- Canonical `ℚ`-linear equivalence between `X.RatNeronSeveri` and `X.ratNeronSeveriSubmodule`. -/
@[expose] def ratNeronSeveriEquiv (X : ComplexTorus.{u}) :
    X.RatNeronSeveri ≃ₗ[ℚ] X.ratNeronSeveriSubmodule := by
  classical
  refine LinearEquiv.ofBijective
    ⟨⟨fun α ↦ ⟨ratNeronSeveriToHermitian X α, ratNeronSeveriToHermitian_mem X α⟩,
      fun α₁ α₂ ↦ Subtype.ext (map_add _ α₁ α₂)⟩, fun q α ↦ Subtype.ext (map_smul _ q α)⟩
    ⟨fun _ _ h ↦ ratNeronSeveriToHermitian_injective X (congrArg Subtype.val h), fun ⟨H, hH⟩ ↦ ?_⟩
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let idx := Module.Free.ChooseBasisIndex ℤ X.lattice × Module.Free.ChooseBasisIndex ℤ X.lattice
  let q : idx → ℚ :=
      fun p ↦ (hH (bZ p.1).val (bZ p.1).property (bZ p.2).val (bZ p.2).property).choose
  have hq : ∀ p : idx, (H (bZ p.1).val (bZ p.2).val).im = (q p : ℝ) :=
    fun p ↦ (hH (bZ p.1).val (bZ p.1).property (bZ p.2).val (bZ p.2).property).choose_spec
  obtain ⟨N, hN_pos, hN_int⟩ := exists_nat_pos_mul_eq_int_of_finite q
  have hNH_mem : (N : ℚ) • H ∈ X.NeronSeveri := fun v hv w hw ↦ by
    let x : X.lattice := ⟨v, hv⟩; let y : X.lattice := ⟨w, hw⟩
    have hexp : ∀ z : X.lattice, z.val = ∑ i, bZ.repr z i • (bZ i).val := fun z ↦ by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg (Subtype.val : X.lattice → X.space) (bZ.sum_repr z).symm
    refine ⟨∑ i, ∑ j, bZ.repr x i * bZ.repr y j * (hN_int (i, j)).choose, ?_⟩
    rw [HermitianForm.rat_smul_apply,
      show ((((N : ℚ) : ℂ) * H v w)).im = (N : ℝ) * (H x.val y.val).im by simp [x, y]]
    conv_lhs => rw [hexp x, hexp y, H.map_sum_left]
    rw [Complex.im_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [H.map_zsmul_left, H.map_sum_right, show (((bZ.repr x i : ℂ) *
        ∑ j, H (bZ i).val (bZ.repr y j • (bZ j).val)).im) =
        (bZ.repr x i : ℝ) * ∑ j, (bZ.repr y j : ℝ) * (H (bZ i).val (bZ j).val).im by
      simp [H.map_zsmul_right, Complex.im_sum], mul_left_comm, Finset.mul_sum, Finset.mul_sum,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (N : ℝ) * (H (bZ i).val (bZ j).val).im = (((hN_int (i, j)).choose : ℤ) : ℝ) := by
      rw [hq (i, j)]; exact_mod_cast (hN_int (i, j)).choose_spec
    rw [Int.cast_mul, Int.cast_mul, ← hm]; ring
  refine ⟨(N : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨(N : ℚ) • H, hNH_mem⟩, Subtype.ext ?_⟩
  change ratNeronSeveriToHermitian X ((N : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨(N : ℚ) • H, hNH_mem⟩) = H
  rw [ratNeronSeveriToHermitian_tmul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'),
    one_smul]

@[simp, grind =] theorem coe_ratNeronSeveriEquiv_apply (X : ComplexTorus.{u})
    (α : X.RatNeronSeveri) :
    (ratNeronSeveriEquiv X α : HermitianForm X.space) = ratNeronSeveriToHermitian X α := rfl

/-- Real scalar extension `ℝ ⊗[ℚ] X.RatNeronSeveri →ₗ[ℝ] HermitianForm X.space`. -/
@[expose] def realRatNeronSeveri (X : ComplexTorus.{u}) :
    ℝ ⊗[ℚ] X.RatNeronSeveri →ₗ[ℝ] HermitianForm X.space :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun r := ⟨⟨fun α ↦ r • ratNeronSeveriToHermitian X α, fun _ _ ↦ by simp [smul_add]⟩,
        fun q _ ↦ by simp [smul_comm r q]⟩
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_smul] }

@[simp, grind =] theorem realRatNeronSeveri_tmul (X : ComplexTorus.{u}) (r : ℝ)
    (α : X.RatNeronSeveri) :
    realRatNeronSeveri X (r ⊗ₜ[ℚ] α) = r • ratNeronSeveriToHermitian X α := by
  simp [realRatNeronSeveri]

/-- `realRatNeronSeveri X` is injective, as evaluating imaginary parts on a `ℤ`-basis of `X.lattice`
embeds `X.RatNeronSeveri` over `ℚ` and commutes with base change to `ℝ`. -/
theorem realRatNeronSeveri_injective (X : ComplexTorus.{u}) :
    Injective (realRatNeronSeveri X) := by
  classical
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let idx := Module.Free.ChooseBasisIndex ℤ X.lattice × Module.Free.ChooseBasisIndex ℤ X.lattice
  let U₀ : X.NeronSeveri →ₗ[ℤ] (idx → ℚ) :=
    { toFun H p := (neronSeveriIntIm H (bZ p.1) (bZ p.2) : ℚ)
      map_add' H₁ H₂ := funext fun p ↦ by
        simp only [Pi.add_apply]; exact_mod_cast congrFun (map_add (neronSeveriCoordMap X) H₁ H₂) p
      map_smul' n H := funext fun p ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul]
        exact_mod_cast congrFun (map_smul (neronSeveriCoordMap X) n H) p }
  let U : X.RatNeronSeveri →ₗ[ℚ] (idx → ℚ) := TensorProduct.AlgebraTensorModule.lift
    { toFun q := q • U₀
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_smul] }
  have hU_im : ∀ (α : X.RatNeronSeveri) (p : idx),
      (U α p : ℝ) = (ratNeronSeveriToHermitian X α (bZ p.1).val (bZ p.2).val).im := fun α p ↦ by
    induction α using TensorProduct.inductionOn with
    | tmul q H =>
      change ((q * (neronSeveriIntIm H (bZ p.1) (bZ p.2) : ℚ) : ℚ) : ℝ) =
        ((q • H.val) (bZ p.1).val (bZ p.2).val).im
      simp [cast_neronSeveriIntIm]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have hU_inj : Injective U := by
    rw [injective_iff_map_eq_zero]; intro α hα
    obtain ⟨n, H, hn, hnα⟩ := exists_nat_smul_eq_toRatNeronSeveri α
    have hUH : U (toRatNeronSeveri X H) = 0 := by rw [← hnα, map_smul, hα, smul_zero]
    have hH0 : H = 0 := (injective_iff_map_eq_zero _).mp (neronSeveriCoordMap_injective X) H
      (funext fun p ↦ by
        simpa [U, U₀, toRatNeronSeveri_apply, neronSeveriCoordMap, neronSeveriLatticeAltEquiv] using
          congrFun hUH p)
    exact (smul_eq_zero.mp (by rw [hnα, hH0, map_zero] : (n : ℚ) • α = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨L, hLU⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hU_inj)
  let ret : HermitianForm X.space → (ℝ ⊗[ℚ] X.RatNeronSeveri) := fun H ↦
    ∑ p : idx, (H (bZ p.1).val (bZ p.2).val).im ⊗ₜ[ℚ] L (Pi.single p (1 : ℚ))
  refine LeftInverse.injective (g := ret) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul r α =>
    have hα : (∑ p : idx, U α p • Pi.single p (1 : ℚ)) = U α := funext fun p ↦ by
      simp [Pi.single_apply]
    calc ret (realRatNeronSeveri X (r ⊗ₜ[ℚ] α))
        = ∑ p : idx, r ⊗ₜ[ℚ] L (U α p • Pi.single p (1 : ℚ)) := Finset.sum_congr rfl fun p _ ↦ by
            change ((r • ratNeronSeveriToHermitian X α) (bZ p.1).val (bZ p.2).val).im ⊗ₜ[ℚ] _ = _
            rw [HermitianForm.smul_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, ← hU_im α p,
              show r * (U α p : ℝ) = U α p • r by rw [Rat.smul_def, mul_comm],
              TensorProduct.smul_tmul, map_smul]
      _ = r ⊗ₜ[ℚ] L (U α) := by rw [← TensorProduct.tmul_sum, ← map_sum, hα]
      _ = r ⊗ₜ[ℚ] α := by rw [← LinearMap.comp_apply, LinearMap.congr_fun hLU α, LinearMap.id_apply]
  | add x y ihx ihy =>
    simp only [map_add, ret, HermitianForm.add_apply, Complex.add_im, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ihx ihy

private lemma finrank_real_baseChange_ratNeronSeveri (X : ComplexTorus.{u}) :
    Module.finrank ℝ (ℝ ⊗[ℚ] X.RatNeronSeveri) = X.picardNumber := by
  let b := Module.Free.chooseBasis ℚ X.RatNeronSeveri
  rw [← finrank_ratNeronSeveri, Module.finrank_eq_card_basis b,
    Module.finrank_eq_card_basis (b.baseChange ℝ)]

/-- **Picard number upper bound**: for every complex torus `X`, `ρ(X) ≤ dim(X) ^ 2`. -/
theorem picardNumber_le (X : ComplexTorus.{u}) : X.picardNumber ≤ X.dim ^ 2 := by
  have _ : FiniteDimensional ℝ (ℝ ⊗[ℚ] X.RatNeronSeveri) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℚ X.RatNeronSeveri).baseChange ℝ)
  calc X.picardNumber
      = Module.finrank ℝ (ℝ ⊗[ℚ] X.RatNeronSeveri) :=
          (finrank_real_baseChange_ratNeronSeveri X).symm
    _ ≤ Module.finrank ℝ (HermitianForm X.space) :=
          LinearMap.finrank_le_finrank_of_injective (realRatNeronSeveri_injective X)
    _ = X.dim ^ 2 := finrank_hermitianForm X.space

/-- A complex torus `X` is **`ρ`-maximal** if its Picard number attains the upper bound
`X.picardNumber = X.dim ^ 2`. -/
@[expose] def IsRhoMaximal (X : ComplexTorus.{u}) : Prop := X.picardNumber = X.dim ^ 2

theorem isRhoMaximal_def (X : ComplexTorus.{u}) :
    X.IsRhoMaximal = (X.picardNumber = X.dim ^ 2) := rfl

@[simp, grind =] theorem isRhoMaximal_iff (X : ComplexTorus.{u}) :
    X.IsRhoMaximal ↔ X.picardNumber = X.dim ^ 2 := Iff.rfl

/-- Contravariant Néron–Severi pullback `f* : NS(Y) →ₗ[ℤ] NS(X)` along `f : X.Hom Y`. -/
@[expose] def Hom.nsPullback {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    Y.NeronSeveri →ₗ[ℤ] X.NeronSeveri where
  toFun H := ⟨H.val.comp f.analyticRep, fun v hv w hw ↦
    H.property (f.analyticRep v) (analyticRep_mem_lattice f hv)
      (f.analyticRep w) (analyticRep_mem_lattice f hw)⟩
  map_add' _ _ := Subtype.ext <| HermitianForm.ext fun _ _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| HermitianForm.ext fun _ _ ↦ rfl

@[simp, grind =] theorem Hom.coe_nsPullback_apply {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) (H : Y.NeronSeveri) (v w : X.space) :
    (f.nsPullback H : HermitianForm X.space) v w = H.val (f.analyticRep v) (f.analyticRep w) := rfl

@[simp, grind =] theorem Hom.nsPullback_id (X : ComplexTorus.{u}) :
    (Hom.id X).nsPullback = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext <| HermitianForm.ext fun _ _ ↦ by simp

@[simp, grind =] theorem Hom.nsPullback_comp {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {Z : ComplexTorus.{w}} (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).nsPullback = f.nsPullback.comp g.nsPullback :=
  LinearMap.ext fun _ ↦ Subtype.ext <| HermitianForm.ext fun _ _ ↦ by simp

theorem Hom.nsPullback_nsmul {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (n : ℕ)
    (f : X.Hom Y) : (n • f).nsPullback = (n ^ 2) • f.nsPullback :=
  LinearMap.ext fun H ↦ Subtype.ext <| HermitianForm.ext fun v w ↦ by
    change H.val ((n • f).analyticRep v) ((n • f).analyticRep w) =
      (n ^ 2) • H.val (f.analyticRep v) (f.analyticRep w)
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, H.val.map_nsmul_left,
      H.val.map_nsmul_right, nsmul_eq_mul]; push_cast; ring

/-- Rationalized Néron–Severi pullback `Y.RatNeronSeveri →ₗ[ℚ] X.RatNeronSeveri`. -/
@[expose] def Hom.ratNsPullback {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (f : X.Hom Y) :
    Y.RatNeronSeveri →ₗ[ℚ] X.RatNeronSeveri := f.nsPullback.baseChange ℚ

@[simp, grind =] theorem Hom.ratNsPullback_tmul {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (f : X.Hom Y) (q : ℚ) (H : Y.NeronSeveri) :
    f.ratNsPullback (q ⊗ₜ[ℤ] H) = q ⊗ₜ[ℤ] f.nsPullback H := rfl

private lemma ratNsPullback_comp_eq_id {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} {g : Y.Hom X} {d : ℕ} (hd : 0 < d) (hcomp : g.comp f = d • Hom.id X) :
    ((d : ℚ) ^ 2)⁻¹ • (f.ratNsPullback.comp g.ratNsPullback) = LinearMap.id := by
  have hd2 : ((d : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd.ne')
  have hZ : f.nsPullback.comp g.nsPullback = (d ^ 2) • LinearMap.id := by
    rw [← Hom.nsPullback_comp, hcomp, Hom.nsPullback_nsmul, Hom.nsPullback_id]
  refine LinearMap.ext fun α ↦ ?_
  induction α using TensorProduct.inductionOn with
  | tmul q H =>
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Hom.ratNsPullback_tmul,
      LinearMap.id_apply]
    rw [← LinearMap.comp_apply, LinearMap.congr_fun hZ H, LinearMap.smul_apply,
      LinearMap.id_apply, ← TensorProduct.smul_tmul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow,
      TensorProduct.smul_tmul', smul_smul, inv_mul_cancel₀ hd2, one_smul]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

/-- An isogeny `f : X.Hom Y` induces a `ℚ`-linear isomorphism
`Y.RatNeronSeveri ≃ₗ[ℚ] X.RatNeronSeveri` with inverse `deg(f)⁻² • f̂*`. -/
@[expose] def Hom.IsIsogeny.ratNeronSeveriEquiv {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : Y.RatNeronSeveri ≃ₗ[ℚ] X.RatNeronSeveri :=
  LinearEquiv.ofLinearMap f.ratNsPullback (((f.isogenyDegree : ℚ) ^ 2)⁻¹ • hf.dual.ratNsPullback)
    (by simpa [LinearMap.comp_smul] using
      ratNsPullback_comp_eq_id hf.isogenyDegree_pos hf.dual_comp)
    (by exact ratNsPullback_comp_eq_id hf.isogenyDegree_pos hf.comp_dual)

theorem Hom.IsIsogeny.picardNumber_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : X.picardNumber = Y.picardNumber := by
  rw [← finrank_ratNeronSeveri, ← finrank_ratNeronSeveri]
  exact hf.ratNeronSeveriEquiv.symm.finrank_eq

/-- Isogenous complex tori have the same Picard number. -/
theorem AreIsogenous.picardNumber_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : X.picardNumber = Y.picardNumber :=
  let ⟨_, hf⟩ := h; hf.picardNumber_eq

theorem Iso.picardNumber_eq {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.picardNumber = Y.picardNumber := e.areIsogenous.picardNumber_eq

/-- Being `ρ`-maximal is invariant under isogeny. -/
theorem AreIsogenous.isRhoMaximal_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : X.IsRhoMaximal ↔ Y.IsRhoMaximal := by
  simp [IsRhoMaximal, h.picardNumber_eq, h.dim_eq]

theorem Iso.isRhoMaximal_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.IsRhoMaximal ↔ Y.IsRhoMaximal := e.areIsogenous.isRhoMaximal_iff

/-! ### 3. Polarizations, complex abelian varieties, elliptic curves, and `IsRhoMaximal` -/

/-- A **polarization** on a complex torus `X` is a positive-definite Hermitian form on `X.space`
belonging to `X.NeronSeveri`. -/
@[expose] def IsPolarization (X : ComplexTorus.{u}) (H : HermitianForm X.space) : Prop :=
  H ∈ X.NeronSeveri ∧ H.IsPositiveDef

theorem isPolarization_def (X : ComplexTorus.{u}) (H : HermitianForm X.space) :
    X.IsPolarization H = (H ∈ X.NeronSeveri ∧ H.IsPositiveDef) := rfl

@[simp, grind =] theorem isPolarization_iff (X : ComplexTorus.{u}) (H : HermitianForm X.space) :
    X.IsPolarization H ↔ H ∈ X.NeronSeveri ∧ H.IsPositiveDef := Iff.rfl

/-- A complex torus `X` is **polarizable** (a complex abelian variety) if it admits a
polarization. -/
@[expose] def IsPolarizable (X : ComplexTorus.{u}) : Prop :=
  ∃ H : HermitianForm X.space, X.IsPolarization H

theorem isPolarizable_def (X : ComplexTorus.{u}) :
    X.IsPolarizable = (∃ H : HermitianForm X.space, X.IsPolarization H) := rfl

@[grind =] theorem isPolarizable_iff (X : ComplexTorus.{u}) :
    X.IsPolarizable ↔ ∃ H : HermitianForm X.space, X.IsPolarization H := Iff.rfl

theorem IsPolarization.nsPullback_of_injective {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {H : HermitianForm Y.space} (hH : Y.IsPolarization H) {f : X.Hom Y}
    (hf : Injective f.analyticRep) : X.IsPolarization (f.nsPullback ⟨H, hH.1⟩).val :=
  ⟨(f.nsPullback ⟨H, hH.1⟩).property, hH.2.comp_of_injective hf⟩

private lemma isPolarizable_of_isIsogeny {A : ComplexTorus.{u}} {B : ComplexTorus.{v}}
    (g : A.Hom B) (hg : g.IsIsogeny) : B.IsPolarizable → A.IsPolarizable := fun ⟨_, hH⟩ ↦
  ⟨_, hH.nsPullback_of_injective ((Hom.isIsogeny_iff_bijective_analyticRep g).mp hg).1⟩

theorem Hom.IsIsogeny.isPolarizable_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    {f : X.Hom Y} (hf : f.IsIsogeny) : X.IsPolarizable ↔ Y.IsPolarizable :=
  ⟨isPolarizable_of_isIsogeny hf.dual hf.dual_isIsogeny, isPolarizable_of_isIsogeny f hf⟩

/-- Polarizability is invariant under isogeny. -/
theorem AreIsogenous.isPolarizable_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}}
    (h : X.AreIsogenous Y) : X.IsPolarizable ↔ Y.IsPolarizable :=
  let ⟨_, hf⟩ := h; hf.isPolarizable_iff

theorem Iso.isPolarizable_iff {X : ComplexTorus.{u}} {Y : ComplexTorus.{v}} (e : X.Iso Y) :
    X.IsPolarizable ↔ Y.IsPolarizable := e.areIsogenous.isPolarizable_iff

theorem IsPolarization.prod {X₁ : ComplexTorus.{u}} {X₂ : ComplexTorus.{v}}
    {H₁ : HermitianForm X₁.space} {H₂ : HermitianForm X₂.space}
    (h₁ : X₁.IsPolarization H₁) (h₂ : X₂.IsPolarization H₂) :
    (X₁.prod X₂).IsPolarization (H₁.prod H₂) :=
  ⟨fun v hv w hw ↦ by
      let v' : X₁.space × X₂.space := v; let w' : X₁.space × X₂.space := w
      obtain ⟨n₁, hn₁⟩ := h₁.1 v'.1 hv.1 w'.1 hw.1; obtain ⟨n₂, hn₂⟩ := h₂.1 v'.2 hv.2 w'.2 hw.2
      exact ⟨n₁ + n₂, by
        change (H₁ v'.1 w'.1 + H₂ v'.2 w'.2).im = ((n₁ + n₂ : ℤ) : ℝ); simp [hn₁, hn₂]⟩,
    h₁.2.prod h₂.2⟩

/-- Binary products of polarizable complex tori are polarizable. -/
theorem IsPolarizable.prod {X₁ : ComplexTorus.{u}} {X₂ : ComplexTorus.{v}} (h₁ : X₁.IsPolarizable)
    (h₂ : X₂.IsPolarizable) : (X₁.prod X₂).IsPolarizable :=
  let ⟨H₁, hH₁⟩ := h₁; let ⟨H₂, hH₂⟩ := h₂; ⟨H₁.prod H₂, hH₁.prod hH₂⟩

theorem IsPolarization.finPi {I : Type v} [Fintype I] {X : I → ComplexTorus.{u}}
    {H : ∀ i : I, HermitianForm (X i).space} (h : ∀ i : I, (X i).IsPolarization (H i)) :
    (finPi X).IsPolarization (HermitianForm.pi H) :=
  ⟨fun v hv w hw ↦ ⟨∑ i : I, ((h i).1 (v i) (hv i trivial) (w i) (hw i trivial)).choose, by
      change (∑ i : I, H i (v i) (w i)).im = _; rw [Complex.im_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        ((h i).1 (v i) (hv i trivial) (w i) (hw i trivial)).choose_spec⟩,
    HermitianForm.IsPositiveDef.pi fun i ↦ (h i).2⟩

/-- Finite indexed products of polarizable complex tori are polarizable. -/
theorem IsPolarizable.finPi {I : Type v} [Fintype I] {X : I → ComplexTorus.{u}}
    (h : ∀ i : I, (X i).IsPolarizable) : (finPi X).IsPolarizable :=
  ⟨HermitianForm.pi fun i ↦ (h i).choose, IsPolarization.finPi fun i ↦ (h i).choose_spec⟩

/-- Powers of polarizable complex tori are polarizable. -/
theorem IsPolarizable.pow {X : ComplexTorus.{u}} (h : X.IsPolarizable) (k : ℕ) :
    (X.pow k).IsPolarizable := IsPolarizable.finPi fun _ : Fin k ↦ h

theorem IsPolarization.subtorus {X : ComplexTorus.{u}} {H : HermitianForm X.space}
    (hH : X.IsPolarization H) (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) :
    (X.subtorus W hW).IsPolarization (H.comp W.subtype) := by
  have hp := hH.nsPullback_of_injective (f := X.subtorusIncl W hW)
    (by rw [analyticRep_subtorusIncl]; exact Subtype.val_injective)
  have heq : ((X.subtorusIncl W hW).nsPullback ⟨H, hH.1⟩).val = H.comp W.subtype :=
    HermitianForm.ext fun v w ↦ by
      change H ((X.subtorusIncl W hW).analyticRep v) ((X.subtorusIncl W hW).analyticRep w) = _
      rw [analyticRep_subtorusIncl]; rfl
  rwa [heq] at hp

/-- Every complex subtorus of a polarizable complex torus is polarizable. -/
theorem IsPolarizable.subtorus {X : ComplexTorus.{u}} (hX : X.IsPolarizable)
    (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W) : (X.subtorus W hW).IsPolarizable :=
  let ⟨H, hH⟩ := hX; ⟨H.comp W.subtype, hH.subtorus W hW⟩

theorem picardNumber_eq_zero_of_dim_eq_zero {X : ComplexTorus.{u}} (h : X.dim = 0) :
    X.picardNumber = 0 := Nat.eq_zero_of_le_zero (by simpa [h] using X.picardNumber_le)

theorem isPolarizable_of_dim_eq_zero {X : ComplexTorus.{u}} (h : X.dim = 0) : X.IsPolarizable :=
  have _ : Subsingleton X.space := finrank_zero_iff.mp h
  ⟨0, X.NeronSeveri.zero_mem, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩

private lemma alt_bilinForm_I_invariant_of_finrank_eq_one {V : Type u} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (h1 : Module.finrank ℂ V = 1) {B : LinearMap.BilinForm ℝ V} (halt : ∀ v : V, B v v = 0)
    (x y : V) : B (Complex.I • x) (Complex.I • y) = B x y := by
  let bC : Module.Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V h1
  let v₀ : V := bC 0
  have hz : ∀ z : V, z = (bC.repr z 0) • v₀ := fun z ↦ by simpa using (bC.sum_repr z).symm
  obtain ⟨hx, hIx⟩ := complex_smul_decomp (bC.repr x 0) v₀
  obtain ⟨hy, hIy⟩ := complex_smul_decomp (bC.repr y 0) v₀
  have hskew := bilinForm_skew_of_alt halt
  conv_lhs => rw [hz x, hz y, hIx, hIy]
  conv_rhs => rw [hz x, hz y, hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    halt v₀, halt (Complex.I • v₀), hskew v₀ (Complex.I • v₀)]; ring

/-- Every elliptic curve `E` (`dim E = 1`) has Picard number `1`. -/
theorem IsEllipticCurve.picardNumber_eq_one {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) :
    E.picardNumber = 1 := by
  have hdim : Module.finrank ℂ E.space = 1 := hE
  have hlat_rank : Module.finrank ℤ E.lattice = 2 := by rw [E.finrank_lattice, E.dim_def, hdim]
  let bZ : Module.Basis (Fin 2) ℤ E.lattice := Module.finBasisOfFinrankEq ℤ E.lattice hlat_rank
  let formOfInt : ℤ → E.lattice →ₗ[ℤ] E.lattice →ₗ[ℤ] ℤ := fun n ↦
    LinearMap.mk₂ ℤ (fun x y ↦ n * (bZ.repr x 0 * bZ.repr y 1 - bZ.repr x 1 * bZ.repr y 0))
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have halt_form : ∀ (n : ℤ) (x : E.lattice), formOfInt n x x = 0 := fun n x ↦ by
    change n * (bZ.repr x 0 * bZ.repr x 1 - bZ.repr x 1 * bZ.repr x 0) = 0; ring
  let equivZ : E.riemannLatticeForms ≃ₗ[ℤ] ℤ :=
    { toFun F := F.val (bZ 0) (bZ 1)
      invFun n := ⟨formOfInt n, halt_form n, fun v w ↦
        alt_bilinForm_I_invariant_of_finrank_eq_one hdim
          (extendLatticeBilin_self_eq_zero (halt_form n)) v w⟩
      left_inv F := Subtype.ext <| bZ.ext fun i ↦ bZ.ext fun j ↦ by
        have hskew := bilinForm_skew_of_alt F.property.1
        fin_cases i <;> fin_cases j <;> simp [formOfInt, bZ.repr_self, F.property.1, hskew (bZ 0)
            (bZ 1)]
      right_inv n := by simp [formOfInt, bZ.repr_self]
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [picardNumber_def, ((neronSeveriLatticeAltEquiv E).trans equivZ).finrank_eq,
    Module.finrank_self]

/-- Every elliptic curve is `ρ`-maximal (`1 = 1 ^ 2`). -/
theorem IsEllipticCurve.isRhoMaximal {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) :
    E.IsRhoMaximal := by
  rw [isRhoMaximal_iff, hE.picardNumber_eq_one, E.isEllipticCurve_iff.mp hE]; rfl

/-- **Polarizability of `ρ`-maximal complex tori**: every complex torus satisfying
`X.picardNumber = X.dim ^ 2` admits a polarization. -/
theorem IsRhoMaximal.isPolarizable {X : ComplexTorus.{u}} (h : X.IsRhoMaximal) :
    X.IsPolarizable := by
  classical
  let bQ := Module.Free.chooseBasis ℚ X.RatNeronSeveri
  let ι := Module.Free.ChooseBasisIndex ℚ X.RatNeronSeveri
  let bR := bQ.baseChange ℝ
  have _ : FiniteDimensional ℝ (ℝ ⊗[ℚ] X.RatNeronSeveri) := Module.Finite.of_basis bR
  have hfin_eq : Module.finrank ℝ (ℝ ⊗[ℚ] X.RatNeronSeveri) =
      Module.finrank ℝ (HermitianForm X.space) := by
    rw [finrank_real_baseChange_ratNeronSeveri, h, finrank_hermitianForm, X.dim_def]
  let bC : Module.Basis (Fin X.dim) ℂ X.space := Module.finBasis ℂ X.space
  let Hstd : HermitianForm X.space :=
    HermitianForm.ofMatrix bC (fun i j ↦ if i = j then 1 else 0) fun i j ↦ by split_ifs <;> simp_all
  have hHstd_diag : ∀ v : X.space, (Hstd v v).re = ∑ i : Fin X.dim, ‖bC.repr v i‖ ^ 2 := fun v ↦ by
    rw [HermitianForm.ofMatrix_apply, show (∑ i : Fin X.dim, ∑ j : Fin X.dim,
        bC.repr v i * star (bC.repr v j) * (if i = j then (1 : ℂ) else 0)) =
        ∑ i : Fin X.dim, (((‖bC.repr v i‖ ^ 2 : ℝ)) : ℂ) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i]
        · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro j _ hji; simp [hji.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hHstd_pos : Hstd.IsPositiveDef := fun v hv ↦ by
    rw [hHstd_diag]
    obtain ⟨i₀, hi₀⟩ : ∃ i, bC.repr v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (bC.repr.injective (Finsupp.ext fun i ↦ by simp [hall i]))
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 2⟩
  obtain ⟨z, hz⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
    (realRatNeronSeveri_injective X)) Hstd
  let Hk : ι → HermitianForm X.space := fun k ↦ ratNeronSeveriToHermitian X (bQ k)
  let r : ι → ℝ := fun k ↦ bR.repr z k
  have hHstd_decomp : Hstd = ∑ k : ι, r k • Hk k := by
    rw [← hz]; conv_lhs => rw [← bR.sum_repr z]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, Module.Basis.baseChange_apply, realRatNeronSeveri_tmul, one_smul]
  let C : ι → ℝ := fun k ↦ ∑ i : Fin X.dim, ∑ j : Fin X.dim, ‖Hk k (bC i) (bC j)‖
  have hC_nonneg : ∀ k : ι, 0 ≤ C k :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_le : ∀ (k : ι) (v : X.space), |((Hk k) v v).re| ≤ C k * (Hstd v v).re := fun k v ↦ by
    have hsq : ∀ i : Fin X.dim, ‖bC.repr v i‖ ^ 2 ≤ (Hstd v v).re := fun i ↦ by
      rw [hHstd_diag]; exact Finset.single_le_sum (f := fun j ↦ ‖bC.repr v j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hpr : ∀ i j : Fin X.dim, ‖bC.repr v i‖ * ‖bC.repr v j‖ ≤ (Hstd v v).re := fun i j ↦ by
      linarith [sq_nonneg (‖bC.repr v i‖ - ‖bC.repr v j‖), hsq i, hsq j]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [(Hk k).basis_repr_eq bC v v, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star, mul_comm ‖Hk k (bC i) (bC j)‖]
    exact mul_le_mul_of_nonneg_right (hpr i j) (norm_nonneg _)
  let m : ℝ := Fintype.card ι
  let δ : ι → ℝ := fun k ↦ 1 / (2 * (m + 1) * (C k + 1))
  have hδ_pos : ∀ k : ι, 0 < δ k := fun k ↦ by
    have : 0 < C k + 1 := by linarith [hC_nonneg k]
    have : 0 ≤ m := Nat.cast_nonneg _
    positivity
  have hq_ex : ∀ k : ι, ∃ q : ℚ, |(q : ℝ) - r k| < δ k := fun k ↦ by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r k - δ k < r k + δ k by linarith [hδ_pos k])
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  let q : ι → ℚ := fun k ↦ (hq_ex k).choose
  obtain ⟨N, HN, hN_pos, hNα⟩ := exists_nat_smul_eq_toRatNeronSeveri (∑ k : ι, q k • bQ k)
  refine ⟨HN.val, HN.property, ?_⟩
  have hHN_eq : HN.val = (N : ℝ) • ∑ k : ι, (q k : ℝ) • Hk k := by
    have h1 : HN.val = ratNeronSeveriToHermitian X ((N : ℚ) • ∑ k : ι, q k • bQ k) := by
      rw [hNα, ratNeronSeveriToHermitian_toRatNeronSeveri]
    rw [h1, map_smul, map_sum]; refine HermitianForm.ext fun v w ↦ ?_
    simp only [Hk, HermitianForm.rat_smul_apply, HermitianForm.smul_apply, map_smul]
    change (N : ℂ) * ((∑ k : ι, q k • Hk k) v w) = (N : ℂ) * ((∑ k : ι, (q k : ℝ) • Hk k) v w)
    congr 1
  rw [hHN_eq]; refine HermitianForm.IsPositiveDef.smul (fun v hv ↦ ?_) (Nat.cast_pos.mpr hN_pos)
  have hstd_pos : 0 < (Hstd v v).re := hHstd_pos v hv
  let evRe : HermitianForm X.space →+ ℝ := AddMonoidHom.mk' (fun H ↦ (H v v).re) fun _ _ ↦ by simp
  have hdiff : ((∑ k : ι, (q k : ℝ) • Hk k) v v).re - (Hstd v v).re =
      ∑ k : ι, ((q k : ℝ) - r k) * ((Hk k) v v).re := by
    change evRe (∑ k : ι, (q k : ℝ) • Hk k) - evRe Hstd = _
    rw [hHstd_decomp, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [evRe, sub_mul]
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hterm : ∀ k : ι,
      |((q k : ℝ) - r k) * ((Hk k) v v).re| ≤ (1 / (2 * (m + 1))) * (Hstd v v).re := fun k ↦ by
    rw [abs_mul]
    have hle1 := mul_le_mul (hq_ex k).choose_spec.le (hC_le k v) (abs_nonneg _) (hδ_pos k).le
    have hC1 : 0 < C k + 1 := by linarith [hC_nonneg k]
    have hm1 : 0 < 2 * (m + 1) := by positivity
    have hδC : δ k * C k ≤ 1 / (2 * (m + 1)) := by
      dsimp [δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hm1 hC1) hm1]; nlinarith
    exact hle1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδC hstd_pos.le)
  have hsum : |∑ k : ι, ((q k : ℝ) - r k) * ((Hk k) v v).re| ≤ (1 / 2) * (Hstd v v).re := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hfrac : m * (1 / (2 * (m + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfrac hstd_pos.le)
  linarith [(abs_le.mp hsum).1, hdiff]

/-- Every elliptic curve is polarizable (hence a complex abelian variety). -/
theorem IsEllipticCurve.isPolarizable {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) :
    E.IsPolarizable := hE.isRhoMaximal.isPolarizable

end ComplexTorus

end PaperLib.AlgebraicGeometry
