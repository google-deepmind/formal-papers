/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.SymplecticClassification

import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Low-Dimensional Symplectic Jacobi–Jordan Algebras

This module formalizes the Baklouti–Benayadi classification of low-dimensional symplectic
Jacobi–Jordan algebras over fields `K` of characteristic different from `2` and `3`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dimension `2`**: every `2`-dimensional symplectic Jacobi–Jordan algebra is abelian
   (`JacobiJordan.finrank_eq_two_mul_eq_zero`).
2. **The `4`-dimensional standard model**: `JacobiJordan.H4`, a `4`-dimensional non-abelian
   symplectic Jacobi–Jordan algebra with basis `{e₀, e₁, e₂, e₃}`, nonzero products
   `e₀ * e₀ = e₁` and `e₀ * e₂ = e₂ * e₀ = e₃`, and canonical symplectic form
   `JacobiJordan.H4.symplecticForm`.
3. **Dimension `4` classification**: every non-abelian `4`-dimensional symplectic Jacobi–Jordan
   algebra is symplectically isomorphic to `JacobiJordan.H4`
   (`JacobiJordan.exists_symplecticEquiv_H4_of_finrank_eq_four`).

## Main definitions

* `JacobiJordan.H4`: the `4`-dimensional standard non-abelian symplectic Jacobi–Jordan algebra
  realized on `Fin 4 → K`.
* `JacobiJordan.H4.ofTuple`, `JacobiJordan.H4.toTuple`, `JacobiJordan.H4.toLinearEquiv`:
  canonical coordinate and `K`-linear equivalences between `H4 K` and `Fin 4 → K`.
* `JacobiJordan.H4.eVec`: canonical basis vectors `eᵢ` (`i : Fin 4`) of `H4 K`.
* `JacobiJordan.H4.symplecticForm`: canonical symplectic bilinear form on `H4 K`.

## Main results

* `JacobiJordan.finrank_eq_two_mul_eq_zero`: every `2`-dimensional symplectic Jacobi–Jordan
  algebra over a field of characteristic not `2` or `3` is abelian.
* `JacobiJordan.H4.finrank_eq_four`, `JacobiJordan.H4.nonabelian`,
  `JacobiJordan.H4.isSymplectic_symplecticForm`: dimension, non-abelianity, and symplecticity of
  the standard `4`-dimensional model `H4 K`.
* `JacobiJordan.exists_symplecticEquiv_H4_of_finrank_eq_four`: every non-abelian `4`-dimensional
  symplectic Jacobi–Jordan algebra over a field of characteristic not `2` or `3` is symplectically
  isomorphic to `H4 K`.

## References

* A. Baklouti and S. Benayadi, *Symplectic Jacobi–Jordan algebras*, Linear and Multilinear
  Algebra (2019), `doi:10.1080/03081087.2019.1626334`.
* D. Burde and A. Fialowski, *Jacobi–Jordan algebras*, Linear Algebra and its Applications
  (2014), `doi:10.1016/j.laa.2014.07.034`.
* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  vol. 22, Academic Press, New York, 1966.
* S. Lang, *Algebra*, 3rd ed., Springer, New York, 2002, `doi:10.1007/978-1-4613-0041-0`.
* S. El bourkadi, M. W. Mansouri, *Cosymplectic Jacobi-Jordan Algebras*, arXiv:2405.15785 (2024)
  (source licensed under CC0 1.0).

## Tags

Jacobi–Jordan algebra, symplectic algebra, low-dimensional classification, double extension
-/

public section

namespace JacobiJordan

open Module

/-! ### 1. Two-dimensional symplectic Jacobi–Jordan algebras -/

section DimTwo

/-- Every `2`-dimensional symplectic Jacobi–Jordan algebra over a field `K` of characteristic
different from `2` and `3` is abelian (`x * y = 0` for all `x, y`). -/
theorem finrank_eq_two_mul_eq_zero {K A : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsJacobiJordan A] [FiniteDimensional K A]
    (hdim : Module.finrank K A = 2) {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) :
    ∀ x y : A, x * y = 0 := by
  have : Nontrivial A := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨H, _, _, _, _, _, _, ω_H, φ, a, _, _, hdimH, ⟨eqv⟩⟩ :=
    exists_symplecticEquiv_symplecticDoubleExt h2 h3 hω
  have hH0 : Module.finrank K H = 0 := by omega
  have hsub : Subsingleton H := Module.finrank_zero_iff.mp hH0
  have hmul_zero : ∀ u v : SymplecticDoubleExt K H ω_H φ a, u * v = 0 := fun u v ↦ by
    apply SymplecticDoubleExt.ext
    refine Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) ?_)
    have hφ : ∀ z : H, φ z = 0 := fun z ↦ Subsingleton.elim _ _
    have ha : a = 0 := Subsingleton.elim _ _
    simp [hφ, ha]
  intro x y
  apply EquivLike.injective eqv
  rw [map_mul, hmul_zero, map_zero]

end DimTwo

/-! ### 2. The four-dimensional symplectic model `H4` -/

/-- The standard `4`-dimensional non-abelian symplectic Jacobi–Jordan algebra over `K`, realized on
`Fin 4 → K` with basis `{e₀, e₁, e₂, e₃}` and nonzero products `e₀ * e₀ = e₁` and
`e₀ * e₂ = e₂ * e₀ = e₃`. -/
@[expose] def H4 (K : Type*) : Type _ :=
  Fin 4 → K

namespace H4

/-- Canonical equivalence `(Fin 4 → K) ≃ H4 K`. -/
@[expose] def ofTuple {K : Type*} : (Fin 4 → K) ≃ H4 K :=
  Equiv.refl (Fin 4 → K)

/-- Canonical equivalence `H4 K ≃ (Fin 4 → K)`. -/
@[expose] def toTuple {K : Type*} : H4 K ≃ (Fin 4 → K) :=
  ofTuple.symm

@[simp, grind =]
theorem toTuple_ofTuple {K : Type*} (v : Fin 4 → K) :
    toTuple (ofTuple v) = v :=
  rfl

@[simp, grind =]
theorem ofTuple_toTuple {K : Type*} (u : H4 K) :
    ofTuple (toTuple u) = u :=
  rfl

/-- Extensionality for `JacobiJordan.H4`. -/
@[ext]
theorem ext {K : Type*} {u v : H4 K} (h : ∀ i : Fin 4, u.toTuple i = v.toTuple i) : u = v :=
  toTuple.injective (funext h)

section Basic

variable {K : Type*} [CommRing K]

instance instAddCommGroup : AddCommGroup (H4 K) :=
  inferInstanceAs (AddCommGroup (Fin 4 → K))

instance instModule : Module K (H4 K) :=
  inferInstanceAs (Module K (Fin 4 → K))

instance instMul : Mul (H4 K) where
  mul u v :=
    let a := u.toTuple
    let b := v.toTuple
    ofTuple ![0, a 0 * b 0, 0, a 0 * b 2 + a 2 * b 0]

@[simp, grind =]
theorem toTuple_zero : (0 : H4 K).toTuple = 0 :=
  rfl

@[simp, grind =]
theorem toTuple_neg (u : H4 K) : (-u).toTuple = -u.toTuple :=
  rfl

@[simp, grind =]
theorem toTuple_add (u v : H4 K) : (u + v).toTuple = u.toTuple + v.toTuple :=
  rfl

@[simp, grind =]
theorem toTuple_sub (u v : H4 K) : (u - v).toTuple = u.toTuple - v.toTuple :=
  rfl

@[simp, grind =]
theorem toTuple_smul (r : K) (u : H4 K) : (r • u).toTuple = r • u.toTuple :=
  rfl

@[simp, grind =]
theorem toTuple_mul (u v : H4 K) :
    (u * v).toTuple =
      ![0, u.toTuple 0 * v.toTuple 0, 0, u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0] :=
  rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (H4 K) where
  left_distrib u v w := by
    ext i
    simp only [toTuple_mul, toTuple_add, Pi.add_apply]
    fin_cases i <;> dsimp <;> ring
  right_distrib u v w := by
    ext i
    simp only [toTuple_mul, toTuple_add, Pi.add_apply]
    fin_cases i <;> dsimp <;> ring
  zero_mul u := by
    ext i
    fin_cases i <;> simp
  mul_zero u := by
    ext i
    fin_cases i <;> simp
  mul_comm u v := by
    ext i
    simp only [toTuple_mul]
    fin_cases i <;> dsimp <;> ring

instance instIsScalarTower : IsScalarTower K (H4 K) (H4 K) where
  smul_assoc r u v := by
    ext i
    simp only [toTuple_mul, toTuple_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> ring

instance instSMulCommClass : SMulCommClass K (H4 K) (H4 K) where
  smul_comm r u v := by
    ext i
    simp only [toTuple_mul, toTuple_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> ring

instance instIsJacobiJordan : IsJacobiJordan (H4 K) where
  jacobi u v w := by
    have htriple : ∀ a b c : H4 K, (a * b) * c = 0 := fun a b c ↦ by
      ext i
      fin_cases i <;> simp
    rw [htriple u v w, htriple v w u, htriple w u v, add_zero, add_zero]

end Basic

/-- Canonical `K`-linear equivalence `H4 K ≃ₗ[K] (Fin 4 → K)`. -/
def toLinearEquiv (K : Type*) [CommRing K] : H4 K ≃ₗ[K] (Fin 4 → K) where
  toEquiv := toTuple
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section LinearEquiv

variable {K : Type*} [CommRing K]

@[simp, grind =]
theorem toLinearEquiv_apply (u : H4 K) : toLinearEquiv K u = u.toTuple := by
  rfl

@[simp, grind =]
theorem toLinearEquiv_symm_apply (v : Fin 4 → K) : (toLinearEquiv K).symm v = ofTuple v := by
  rfl

instance instFiniteDimensional : Module.Finite K (H4 K) :=
  Module.Finite.of_surjective (toLinearEquiv K).symm.toLinearMap (toLinearEquiv K).symm.surjective

/-- `H4 K` has dimension `4` over `K`. -/
theorem finrank_eq_four [StrongRankCondition K] : Module.finrank K (H4 K) = 4 := by
  rw [(toLinearEquiv K).finrank_eq, Module.finrank_fin_fun]

end LinearEquiv

/-- Canonical basis vector `eᵢ` (`i : Fin 4`) of `H4 K`. -/
def eVec {K : Type*} [Zero K] [One K] (i : Fin 4) : H4 K :=
  ofTuple (Pi.single i 1)

/-- Unfolding characterization of `JacobiJordan.H4.eVec`. -/
theorem eVec_def {K : Type*} [Zero K] [One K] (i : Fin 4) :
    (eVec i : H4 K) = ofTuple (Pi.single i 1) := by
  rfl

@[simp, grind =]
theorem toTuple_eVec {K : Type*} [Zero K] [One K] (i : Fin 4) :
    (eVec i : H4 K).toTuple = Pi.single i 1 := by
  rfl

section BasisAndForm

variable {K : Type*} [CommRing K]

@[simp, grind =]
theorem eVec_zero_mul_zero : (eVec 0 : H4 K) * eVec 0 = eVec 1 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem eVec_zero_mul_two : (eVec 0 : H4 K) * eVec 2 = eVec 3 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem eVec_two_mul_zero : (eVec 2 : H4 K) * eVec 0 = eVec 3 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem eVec_one_mul (u : H4 K) : (eVec 1 : H4 K) * u = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem mul_eVec_one (u : H4 K) : u * (eVec 1 : H4 K) = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem eVec_two_mul_two : (eVec 2 : H4 K) * eVec 2 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem eVec_three_mul (u : H4 K) : (eVec 3 : H4 K) * u = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem mul_eVec_three (u : H4 K) : u * (eVec 3 : H4 K) = 0 := by
  ext i
  fin_cases i <;> simp

/-- Coordinate decomposition of an element of `H4 K` in the basis `{e₀, e₁, e₂, e₃}`. -/
theorem decompose (u : H4 K) :
    u = u.toTuple 0 • eVec 0 + u.toTuple 1 • eVec 1 + u.toTuple 2 • eVec 2 +
      u.toTuple 3 • eVec 3 := by
  ext i
  fin_cases i <;> simp

/-- Multiplication formula in `H4 K` expressed in the basis `{e₀, e₁, e₂, e₃}`. -/
theorem mul_eq_smul_eVec (u v : H4 K) :
    u * v =
      (u.toTuple 0 * v.toTuple 0) • eVec 1 +
        (u.toTuple 0 * v.toTuple 2 + u.toTuple 2 * v.toTuple 0) • eVec 3 := by
  ext i
  fin_cases i <;> simp

/-- Over any nontrivial commutative ring `K`, `H4 K` is non-abelian. -/
theorem nonabelian [Nontrivial K] : (eVec 0 : H4 K) * eVec 0 ≠ 0 := by
  rw [eVec_zero_mul_zero]
  intro h
  have h1 := congrArg (fun u : H4 K ↦ u.toTuple 1) h
  simp at h1

end BasisAndForm

/-- Canonical symplectic bilinear form on `H4 K` defined by
`ω u v = (u 0 * v 3 - u 3 * v 0) + 2 * (u 1 * v 2 - u 2 * v 1)`. -/
def symplecticForm (K : Type*) [Field K] : LinearMap.BilinForm K (H4 K) :=
  LinearMap.mk₂ K
    (fun u v ↦ (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
      2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1))
    (fun u₁ u₂ v ↦ by simp only [toTuple_add, Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [toTuple_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [toTuple_add, Pi.add_apply]; ring)
    (fun r u v ↦ by simp only [toTuple_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation formula for `JacobiJordan.H4.symplecticForm`. -/
@[simp, grind =]
theorem symplecticForm_apply {K : Type*} [Field K] (u v : H4 K) :
    symplecticForm K u v =
      (u.toTuple 0 * v.toTuple 3 - u.toTuple 3 * v.toTuple 0) +
        2 * (u.toTuple 1 * v.toTuple 2 - u.toTuple 2 * v.toTuple 1) := by
  rfl

/-- Whenever `(2 : K) ≠ 0`, `H4.symplecticForm K` is a symplectic structure on `H4 K`. -/
theorem isSymplectic_symplecticForm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSymplectic (symplecticForm K) := by
  have halt : (symplecticForm K).IsAlt := fun u ↦ by
    simp only [symplecticForm_apply]
    ring
  have hleft : ∀ u : H4 K, (∀ v : H4 K, symplecticForm K u v = 0) → u = 0 := fun u hu ↦ by
    have h0 : u.toTuple 0 = 0 := by simpa [Pi.single_apply] using hu (eVec 3)
    have h3 : u.toTuple 3 = 0 :=
      neg_eq_zero.mp (by simpa [Pi.single_apply] using hu (eVec 0))
    have h1' : (2 : K) * u.toTuple 1 = 0 := by simpa [Pi.single_apply] using hu (eVec 2)
    have h2' : (2 : K) * (-u.toTuple 2) = 0 := by simpa [Pi.single_apply] using hu (eVec 1)
    have h1 : u.toTuple 1 = 0 := (mul_eq_zero.mp h1').resolve_left h2
    have h2'' : u.toTuple 2 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left h2)
    ext i
    fin_cases i <;> assumption
  have hright : ∀ u : H4 K, (∀ v : H4 K, symplecticForm K v u = 0) → u = 0 := fun u hu ↦
    hleft u fun v ↦ by rw [← halt.neg_eq, hu v, neg_zero]
  refine ⟨halt, ⟨hleft, hright⟩, fun u v w ↦ ?_⟩
  simp only [symplecticForm_apply, toTuple_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

end H4

/-! ### 3. Classification of four-dimensional symplectic Jacobi–Jordan algebras -/

section DimFour

private lemma exists_symplecticEquiv_H4_of_vectors {K B : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B]
    [SMulCommClass K B B] (hdim : Module.finrank K B = 4) {ω_B : LinearMap.BilinForm K B}
    (hω_B : ω_B.IsAlt) (f : Fin 4 → B)
    (hmul00 : f 0 * f 0 = f 1) (hmul02 : f 0 * f 2 = f 3)
    (hmul01 : f 0 * f 1 = 0) (hmul03 : f 0 * f 3 = 0)
    (hmul11 : f 1 * f 1 = 0) (hmul12 : f 1 * f 2 = 0) (hmul13 : f 1 * f 3 = 0)
    (hmul22 : f 2 * f 2 = 0) (hmul23 : f 2 * f 3 = 0) (hmul33 : f 3 * f 3 = 0)
    (hbil01 : ω_B (f 0) (f 1) = 0) (hbil02 : ω_B (f 0) (f 2) = 0)
    (hbil03 : ω_B (f 0) (f 3) = 1) (hbil12 : ω_B (f 1) (f 2) = 2)
    (hbil13 : ω_B (f 1) (f 3) = 0) (hbil23 : ω_B (f 2) (f 3) = 0) :
    Nonempty (SymplecticEquiv (H4.symplecticForm K) ω_B) := by
  -- Step 1: Complete the skew-symmetric Gram matrix and show its determinant is `4 ≠ 0`.
  have hbil00 : ω_B (f 0) (f 0) = 0 := hω_B (f 0)
  have hbil11 : ω_B (f 1) (f 1) = 0 := hω_B (f 1)
  have hbil22 : ω_B (f 2) (f 2) = 0 := hω_B (f 2)
  have hbil33 : ω_B (f 3) (f 3) = 0 := hω_B (f 3)
  have hbil10 : ω_B (f 1) (f 0) = 0 := by rw [← hω_B.neg_eq, hbil01, neg_zero]
  have hbil20 : ω_B (f 2) (f 0) = 0 := by rw [← hω_B.neg_eq, hbil02, neg_zero]
  have hbil30 : ω_B (f 3) (f 0) = -1 := by rw [← hω_B.neg_eq, hbil03]
  have hbil21 : ω_B (f 2) (f 1) = -2 := by rw [← hω_B.neg_eq, hbil12]
  have hbil31 : ω_B (f 3) (f 1) = 0 := by rw [← hω_B.neg_eq, hbil13, neg_zero]
  have hbil32 : ω_B (f 3) (f 2) = 0 := by rw [← hω_B.neg_eq, hbil23, neg_zero]
  have hdet_eq : (Matrix.of fun i j ↦ ω_B (f i) (f j)).det = 4 := by
    rw [Matrix.det_fin_four]
    simp only [Matrix.of_apply, hbil00, hbil01, hbil02, hbil03, hbil10, hbil11, hbil12, hbil13,
      hbil20, hbil21, hbil22, hbil23, hbil30, hbil31, hbil32, hbil33]
    ring
  have hdet : (Matrix.of fun i j ↦ ω_B (f i) (f j)).det ≠ 0 := by
    rw [hdet_eq, show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  -- Step 2: Promote `f` to a basis `b` of `B` and form the linear isomorphism `H4 K ≃ₗ[K] B`.
  have hli : LinearIndependent K f := ω_B.linearIndependent_of_det_ne_zero hdet
  have hspan : Submodule.span K (Set.range f) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
  let b : Module.Basis (Fin 4) K B := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hb : ∀ i : Fin 4, b i = f i := fun i ↦ Module.Basis.mk_apply hli _ i
  let eLin : H4 K ≃ₗ[K] B := (H4.toLinearEquiv K).trans b.equivFun.symm
  have he : ∀ i : Fin 4, eLin (H4.eVec i) = f i := fun i ↦ by
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (Pi.single i 1)) = b.equivFun (f i)
    rw [LinearEquiv.apply_symm_apply, ← hb i]
    ext j
    rw [b.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  have heLin_eq : ∀ z : H4 K,
      eLin z = z.toTuple 0 • f 0 + z.toTuple 1 • f 1 + z.toTuple 2 • f 2 +
        z.toTuple 3 • f 3 := fun z ↦ by
    conv_lhs => rw [H4.decompose z]
    simp only [map_add, map_smul, he]
  -- Step 3: Verify multiplication and symplectic form preservation on basis expansions.
  have hmul10 : f 1 * f 0 = 0 := by rw [mul_comm, hmul01]
  have hmul20 : f 2 * f 0 = f 3 := by rw [mul_comm, hmul02]
  have hmul21 : f 2 * f 1 = 0 := by rw [mul_comm, hmul12]
  have hmul30 : f 3 * f 0 = 0 := by rw [mul_comm, hmul03]
  have hmul31 : f 3 * f 1 = 0 := by rw [mul_comm, hmul13]
  have hmul32 : f 3 * f 2 = 0 := by rw [mul_comm, hmul23]
  refine ⟨{
    toLinearEquiv := eLin
    map_mul' := fun x y ↦ by
      change eLin (x * y) = eLin x * eLin y
      have hxy : eLin (x * y) = (x.toTuple 0 * y.toTuple 0) • f 1 +
          (x.toTuple 0 * y.toTuple 2 + x.toTuple 2 * y.toTuple 0) • f 3 := by
        rw [H4.mul_eq_smul_eVec, map_add, map_smul, map_smul, he, he]
      rw [hxy, heLin_eq x, heLin_eq y]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hmul00, hmul01, hmul02, hmul03,
        hmul10, hmul11, hmul12, hmul13, hmul20, hmul21, hmul22, hmul23, hmul30, hmul31, hmul32,
        hmul33, smul_zero, add_zero]
      module
    map_bilin' := fun x y ↦ by
      change ω_B (eLin x) (eLin y) = H4.symplecticForm K x y
      rw [heLin_eq x, heLin_eq y]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hbil00, hbil01, hbil02, hbil03, hbil10, hbil11, hbil12, hbil13, hbil20, hbil21, hbil22,
        hbil23, hbil30, hbil31, hbil32, hbil33, H4.symplecticForm_apply]
      ring }⟩

private lemma exists_symplecticEquiv_H4_of_phi_eq_zero {K H : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [NonUnitalNonAssocCommRing H] [Module K H] [IsScalarTower K H H]
    [SMulCommClass K H H] {ω_H : LinearMap.BilinForm K H} (hω_H : IsSymplectic ω_H)
    {φ : H →ₗ[K] H} {a : H} (hH_abel : ∀ x y : H, x * y = 0)
    (hdim_B : Module.finrank K (SymplecticDoubleExt K H ω_H φ a) = 4)
    (hφ0 : φ = 0) (ha0 : a ≠ 0) :
    Nonempty (SymplecticEquiv (H4.symplecticForm K)
      (SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a)) := by
  let ω_B := SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a
  have hω_B : IsSymplectic ω_B := SymplecticDoubleExt.isSymplectic_symplecticDoubleExtForm h2 hω_H
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : H, ω_H a v₀ ≠ 0 := by
    by_contra! h
    exact ha0 (hω_H.nondegenerate.1 a h)
  let v : H := (2 * (ω_H a v₀)⁻¹) • v₀
  have hav : ω_H a v = 2 := by
    simp [v, map_smul, mul_assoc, inv_mul_cancel₀ hv₀]
  let f : Fin 4 → SymplecticDoubleExt K H ω_H φ a :=
    ![SymplecticDoubleExt.dVec, SymplecticDoubleExt.inl a, SymplecticDoubleExt.inl v,
      SymplecticDoubleExt.eVec]
  exact exists_symplecticEquiv_H4_of_vectors h2 hdim_B hω_B.isAlt f
    (by simp [f])
    (by simp [f, hφ0, hav, inv_mul_cancel₀ h2])
    (by simp [f, hφ0, hω_H.isAlt.self_eq_zero])
    (by simp [f])
    (by simp [f, hH_abel, hφ0])
    (by simp [f, hH_abel, hφ0])
    (by simp [f])
    (by simp [f, hH_abel, hφ0])
    (by simp [f])
    (by simp [f])
    (by simp [f])
    (by simp [f])
    (by simp [f])
    (by simp [f, hav])
    (by simp [f])
    (by simp [f])

private lemma exists_symplecticEquiv_H4_of_phi_ne_zero {K H : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [NonUnitalNonAssocCommRing H] [Module K H] [IsScalarTower K H H]
    [SMulCommClass K H H] {ω_H : LinearMap.BilinForm K H}
    (hω_H : IsSymplectic ω_H) {φ : H →ₗ[K] H} {a : H} (hdimH2 : Module.finrank K H = 2)
    (hH_abel : ∀ x y : H, x * y = 0) (hφa : φ a = 0) (hφ2 : ∀ x : H, φ (φ x) = 0)
    (hdim_B : Module.finrank K (SymplecticDoubleExt K H ω_H φ a) = 4) (hφ0 : φ ≠ 0) :
    Nonempty (SymplecticEquiv (H4.symplecticForm K)
      (SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a)) := by
  let ω_B := SymplecticDoubleExt.symplecticDoubleExtForm ω_H φ a
  have hω_B : IsSymplectic ω_B := SymplecticDoubleExt.isSymplectic_symplecticDoubleExtForm h2 hω_H
  -- Step 1: Choose `v ∈ H` with `u := φ v ≠ 0`; then `{u, v}` spans `H`, `ω_H u v ≠ 0`, and
  -- `a = c • u`.
  obtain ⟨v, hv⟩ : ∃ v : H, φ v ≠ 0 := by
    by_contra! h
    exact hφ0 (LinearMap.ext h)
  let u : H := φ v
  have hu0 : u ≠ 0 := hv
  have hφu : φ u = 0 := hφ2 v
  have huv_li : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro α β h
    have hφ_app := congrArg φ h
    simp only [map_add, map_smul, hφu, smul_zero, zero_add, map_zero,
      show φ v = u from rfl] at hφ_app
    have hβ : β = 0 := (smul_eq_zero.mp hφ_app).resolve_right hu0
    subst hβ
    simp only [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right hu0, rfl⟩
  have huv_span : Submodule.span K {u, v} = ⊤ := by
    rw [← Matrix.range_cons_cons_empty u v ![]]
    exact huv_li.span_eq_top_of_card_eq_finrank (by simp [hdimH2])
  let s : K := ω_H u v
  have hs0 : s ≠ 0 := by
    intro hs
    have hs' : ω_H u v = 0 := hs
    refine hu0 (hω_H.nondegenerate.1 u fun x ↦ ?_)
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp (huv_span ▸ Submodule.mem_top :
      x ∈ Submodule.span K {u, v})
    simp [map_add, map_smul, hω_H.isAlt.self_eq_zero, hs']
  obtain ⟨c, hc⟩ : ∃ c : K, a = c • u := by
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp (huv_span ▸ Submodule.mem_top :
      a ∈ Submodule.span K {u, v})
    have hφ_a := congrArg φ hc.symm
    rw [hφa, map_add, map_smul, map_smul, hφu, smul_zero, zero_add] at hφ_a
    have hc₂ : c₂ = 0 := (smul_eq_zero.mp hφ_a.symm).resolve_right hu0
    refine ⟨c₁, ?_⟩
    rw [← hc, hc₂, zero_smul, add_zero]
  -- Step 2: Record the basic products among `dVec`, `inl u`, `inl v`, and `eVec`.
  let t : K := -((2 * s)⁻¹)
  have hvu_om : ω_H v u = -s := by rw [← hω_H.isAlt.neg_eq u v]
  have h_vv : (SymplecticDoubleExt.inl v : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.inl v = (2 * s) • SymplecticDoubleExt.eVec := by
    rw [SymplecticDoubleExt.inl_mul_inl, hH_abel v v, map_zero, zero_add]
    change (ω_H u v + ω_H u v) • SymplecticDoubleExt.eVec = (2 * s) • SymplecticDoubleExt.eVec
    rw [show ω_H u v + ω_H u v = 2 * s by ring]
  have h_vu : (SymplecticDoubleExt.inl v : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.inl u = 0 := by
    rw [SymplecticDoubleExt.inl_mul_inl, hH_abel v u, map_zero, zero_add]
    change (ω_H u u + ω_H (φ u) v) • SymplecticDoubleExt.eVec = 0
    rw [hω_H.isAlt.self_eq_zero, hφu, map_zero, LinearMap.zero_apply, add_zero, zero_smul]
  have h_uu : (SymplecticDoubleExt.inl u : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.inl u = 0 := by
    rw [SymplecticDoubleExt.inl_mul_inl, hH_abel u u, hφu, map_zero, zero_add]
    simp
  have h_dv : (SymplecticDoubleExt.dVec : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.inl v =
      SymplecticDoubleExt.inl u + ((2 : K)⁻¹ * (c * s)) • SymplecticDoubleExt.eVec := by
    rw [SymplecticDoubleExt.dVec_mul_inl]
    simp [u, hc, map_smul, s]
  have h_du : (SymplecticDoubleExt.dVec : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.inl u = 0 := by
    rw [SymplecticDoubleExt.dVec_mul_inl, hφu, hc]
    simp [hω_H.isAlt.self_eq_zero]
  have h_dd : (SymplecticDoubleExt.dVec : SymplecticDoubleExt K H ω_H φ a) *
      SymplecticDoubleExt.dVec = c • SymplecticDoubleExt.inl u := by
    rw [SymplecticDoubleExt.dVec_mul_dVec, hc, map_smul]
  have hmul_eVec_left : ∀ w : SymplecticDoubleExt K H ω_H φ a,
      ((2 * s) • SymplecticDoubleExt.eVec) * w = 0 := fun w ↦ by
    rw [smul_mul_assoc, SymplecticDoubleExt.eVec_mul, smul_zero]
  -- Step 3: Verify the standard `H4` multiplication and symplectic pairing table on `f`.
  let f : Fin 4 → SymplecticDoubleExt K H ω_H φ a :=
    ![SymplecticDoubleExt.inl v,
      (2 * s) • SymplecticDoubleExt.eVec,
      t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v),
      t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)]
  exact exists_symplecticEquiv_H4_of_vectors h2 hdim_B hω_B.isAlt f
    (by simpa [f] using h_vv)
    (by
      change SymplecticDoubleExt.inl v *
          (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v)) =
        t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)
      rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm,
        mul_comm (SymplecticDoubleExt.inl v) SymplecticDoubleExt.dVec, h_dv, h_vv]
      apply SymplecticDoubleExt.ext
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
        SymplecticDoubleExt.toProd_add, SymplecticDoubleExt.toProd_inl,
        SymplecticDoubleExt.toProd_eVec, Prod.smul_snd, Prod.snd_sub, Prod.snd_add, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      field_simp [h2]
      ring)
    (by
      change SymplecticDoubleExt.inl v * ((2 * s) • SymplecticDoubleExt.eVec) = 0
      rw [mul_smul_comm, SymplecticDoubleExt.mul_eVec, smul_zero])
    (by
      change SymplecticDoubleExt.inl v *
          (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) = 0
      rw [mul_smul_comm, mul_sub, mul_smul_comm, h_vu, mul_smul_comm,
        SymplecticDoubleExt.mul_eVec, smul_zero, smul_zero, sub_self, smul_zero])
    (hmul_eVec_left _)
    (hmul_eVec_left _)
    (hmul_eVec_left _)
    (by
      change (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v)) *
          (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v)) = 0
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_sub, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, h_dd,
        mul_comm (SymplecticDoubleExt.inl v) SymplecticDoubleExt.dVec, h_dv, h_vv]
      apply SymplecticDoubleExt.ext
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp only [SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
          SymplecticDoubleExt.toProd_add, SymplecticDoubleExt.toProd_inl,
          SymplecticDoubleExt.toProd_eVec, SymplecticDoubleExt.toProd_zero, Prod.smul_snd,
          Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add, Prod.snd_zero,
          Prod.fst_zero, smul_zero, add_zero, sub_zero, smul_smul]
        module
      · simp only [SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
          SymplecticDoubleExt.toProd_add, SymplecticDoubleExt.toProd_inl,
          SymplecticDoubleExt.toProd_eVec, SymplecticDoubleExt.toProd_zero, Prod.smul_snd,
          Prod.snd_sub, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add, mul_one]
        field_simp [h2]
        ring)
    (by
      change (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v)) *
          (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) = 0
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h_du, h_vu,
        SymplecticDoubleExt.mul_eVec, smul_zero, sub_self])
    (by
      change (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) *
          (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) = 0
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h_uu,
        SymplecticDoubleExt.mul_eVec, SymplecticDoubleExt.eVec_mul, smul_zero, sub_self])
    (by simp [f])
    (by simp [f, hω_H.isAlt.self_eq_zero])
    (by
      change ω_B (SymplecticDoubleExt.inl v)
          (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) = 1
      simp only [ω_B, SymplecticDoubleExt.symplecticDoubleExtForm_apply,
        SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
        SymplecticDoubleExt.toProd_inl, SymplecticDoubleExt.toProd_eVec, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, smul_zero, sub_zero, map_smul,
        hvu_om, zero_mul, add_zero, t]
      field_simp [h2, hs0]
      ring)
    (by
      change ω_B ((2 * s) • SymplecticDoubleExt.eVec)
          (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v)) = 2
      simp only [ω_B, SymplecticDoubleExt.symplecticDoubleExtForm_apply,
        SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
        SymplecticDoubleExt.toProd_dVec, SymplecticDoubleExt.toProd_inl,
        SymplecticDoubleExt.toProd_eVec, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul, smul_zero, map_zero, LinearMap.zero_apply, zero_add, mul_zero, sub_zero,
        mul_one, zero_sub, t]
      field_simp [h2, hs0])
    (by simp [f])
    (by
      change ω_B (t • ((2 : K) • SymplecticDoubleExt.dVec - c • SymplecticDoubleExt.inl v))
          (t • ((2 : K) • SymplecticDoubleExt.inl u - (c * s) • SymplecticDoubleExt.eVec)) = 0
      simp only [ω_B, SymplecticDoubleExt.symplecticDoubleExtForm_apply,
        SymplecticDoubleExt.toProd_smul, SymplecticDoubleExt.toProd_sub,
        SymplecticDoubleExt.toProd_dVec, SymplecticDoubleExt.toProd_inl,
        SymplecticDoubleExt.toProd_eVec, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul, smul_zero, zero_sub, sub_zero, mul_zero, mul_one, map_smul, map_neg,
        LinearMap.smul_apply, LinearMap.neg_apply, hvu_om]
      ring)

/-- **Baklouti–Benayadi dimension-`4` classification**: every non-abelian `4`-dimensional
symplectic Jacobi–Jordan algebra over a field `K` of characteristic different from `2` and `3`
is symplectically isomorphic to the standard model `H4 K`. -/
theorem exists_symplecticEquiv_H4_of_finrank_eq_four {K A : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsJacobiJordan A] [FiniteDimensional K A]
    (hdim : Module.finrank K A = 4) (hnonab : ∃ x y : A, x * y ≠ 0)
    {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω) :
    Nonempty (SymplecticEquiv ω (H4.symplecticForm K)) := by
  -- Step 1: Decompose `(A, ω)` as a symplectic double extension of a `2`-dimensional abelian `H`.
  have : Nontrivial A := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨H, _, _, _, _, _, _, ω_H, φ, a, hω_H, hadm, hdimH, ⟨eqv⟩⟩ :=
    exists_symplecticEquiv_symplecticDoubleExt h2 h3 hω
  have hdimH2 : Module.finrank K H = 2 := by omega
  have hH_abel : ∀ x y : H, x * y = 0 := finrank_eq_two_mul_eq_zero h2 h3 hdimH2 hω_H
  obtain ⟨_, hφa, hφ2_aux⟩ := (isAdmissiblePair_iff_of_two_ne_zero h2 φ a).mp hadm
  have hφ2 : ∀ x : H, φ (φ x) = 0 := fun x ↦ by
    rw [hφ2_aux x, hH_abel a x, smul_zero, neg_zero]
  have hdim_B : Module.finrank K (SymplecticDoubleExt K H ω_H φ a) = 4 := by
    rw [← eqv.toLinearEquiv.finrank_eq, hdim]
  -- Step 2: Non-abelianity of `A` rules out `(φ, a) = (0, 0)`.
  have hnot_zero : ¬(φ = 0 ∧ a = 0) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨x, y, hxy⟩ := hnonab
    apply hxy
    apply EquivLike.injective eqv
    rw [map_mul, map_zero]
    apply SymplecticDoubleExt.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [hH_abel]
    · simp
  -- Step 3: Split on `φ = 0` vs `φ ≠ 0` and compose with the double-extension equivalence.
  by_cases hφ0 : φ = 0
  · obtain ⟨eqv4⟩ := exists_symplecticEquiv_H4_of_phi_eq_zero h2 hω_H hH_abel hdim_B hφ0
      (fun ha ↦ hnot_zero ⟨hφ0, ha⟩)
    exact ⟨eqv.trans eqv4.symm⟩
  · obtain ⟨eqv4⟩ := exists_symplecticEquiv_H4_of_phi_ne_zero h2 hω_H hdimH2 hH_abel hφa hφ2
      hdim_B hφ0
    exact ⟨eqv.trans eqv4.symm⟩

end DimFour

end JacobiJordan
