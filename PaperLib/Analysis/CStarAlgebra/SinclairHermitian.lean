module

public import PaperLib.Analysis.Normed.HermitianOperator
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.Mul

import PaperLib.Analysis.CStarAlgebra.JordanIsometry
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Sinclair's Theorem for Hermitian Operators and Matrix Jordan Automorphisms

This module proves (under standard Lean axioms) Kadison's unital Jordan-isometry extension on
unital complex $C^*$-algebras, the Herstein–Brešar theorem showing that continuous Jordan
$*$-derivations on $C^*$-algebras are $*$-derivations, Sinclair's characterization of Hermitian
operators `NormedSpace.IsHermitianOperator T` on a unital complex $C^*$-algebra $A$ as sums
`a ↦ h * a + i D a` with `IsSelfAdjoint h` and a continuous $*$-derivation `D : A →L[ℂ] A`,
and the unitary conjugation-or-transpose classification of unital surjective complex linear
isometries on finite matrix $C^*$-algebras `CStarMatrix (Fin n) (Fin n) ℂ` and
`Matrix (Fin n) (Fin n) ℂ`.

## Main declarations

* `CStarAlgebra.IsStarDerivation`, `CStarAlgebra.isStarDerivation_def`,
  `CStarAlgebra.isStarDerivation_iff`, `CStarAlgebra.IsStarDerivation.map_mul`,
  `CStarAlgebra.IsStarDerivation.map_star`, `CStarAlgebra.IsStarDerivation.map_one`:
  continuous $*$-derivations on complex $*$-algebras.
* `CStarAlgebra.isJordanStarHom_of_linearIsometryEquiv_of_map_one`: Kadison's unital
  Jordan-isometry extension on unital complex $C^*$-algebras.
* `CStarAlgebra.IsStarDerivation.of_map_sq`,
  `CStarAlgebra.IsStarDerivation.of_map_sq_of_isSelfAdjoint`: Herstein–Brešar theorem on
  $C^*$-algebras via semiprimality and Brešar's semiprime sandwich lemma.
* `CStarAlgebra.IsStarDerivation.isHermitianOperator_I_smul`,
  `CStarAlgebra.isHermitianOperator_mul_of_isSelfAdjoint`,
  `CStarAlgebra.isHermitianOperator_iff_exists_isStarDerivation`: Sinclair's theorem
  characterizing Hermitian operators on unital $C^*$-algebras.
* `CStarAlgebra.exists_unitary_conj_or_transpose_of_matrix_linearIsometryEquiv`,
  `CStarAlgebra.exists_unitary_conj_or_transpose_of_linearIsometryEquiv`: unitary conjugation or
  transpose classification of unital linear isometries on finite matrix $C^*$-algebras.
* `CStarAlgebra.innerStarDerivation`, `CStarAlgebra.innerStarDerivation_def`,
  `CStarAlgebra.innerStarDerivation_apply`, `CStarAlgebra.isStarDerivation_innerStarDerivation`,
  `CStarAlgebra.isHermitianOperator_I_smul_innerStarDerivation_matrixTwo`,
  `CStarAlgebra.cstarMatrixTwoTransposeEquiv`, `CStarAlgebra.cstarMatrixTwoTransposeEquiv_def`,
  `CStarAlgebra.cstarMatrixTwoTransposeEquiv_apply`,
  `CStarAlgebra.cstarMatrixTwoTransposeEquiv_symm_apply`,
  `CStarAlgebra.cstarMatrixTwoTranspose_unitary_or_transpose_witness`: concrete non-degenerate
  witnesses.

## References

* Shiho Oi, *ISOMETRIES AND HERMITIAN OPERATORS ON SPACES OF VECTOR-VALUED LIPSCHITZ MAPS*,
  arXiv:2106.11546 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ComplexOrder ComplexStarModule Matrix

namespace CStarAlgebra

/-! ### Section 1: Continuous $*$-Derivations -/

section StarDerivation

/-- A continuous $\mathbb{C}$-linear endomorphism `D : A →L[ℂ] A` on a complex $*$-algebra is a
**continuous $*$-derivation** if it satisfies the Leibniz rule `D (a * b) = D a * b + a * D b` and
preserves adjoints `D (star a) = star (D a)`. -/
def IsStarDerivation {A : Type*} [Mul A] [AddCommMonoid A] [Star A] [TopologicalSpace A]
    [Module ℂ A] (D : A →L[ℂ] A) : Prop :=
  (∀ a b : A, D (a * b) = D a * b + a * D b) ∧ (∀ a : A, D (star a) = star (D a))

/-- Definitional unfolding of `CStarAlgebra.IsStarDerivation`. -/
theorem isStarDerivation_def {A : Type*} [Mul A] [AddCommMonoid A] [Star A] [TopologicalSpace A]
    [Module ℂ A] (D : A →L[ℂ] A) :
    IsStarDerivation D =
      ((∀ a b : A, D (a * b) = D a * b + a * D b) ∧ (∀ a : A, D (star a) = star (D a))) := by
  rfl

/-- Characterization of `CStarAlgebra.IsStarDerivation`. -/
@[simp, grind =]
theorem isStarDerivation_iff {A : Type*} [Mul A] [AddCommMonoid A] [Star A] [TopologicalSpace A]
    [Module ℂ A] (D : A →L[ℂ] A) :
    IsStarDerivation D ↔
      (∀ a b : A, D (a * b) = D a * b + a * D b) ∧ (∀ a : A, D (star a) = star (D a)) :=
  Iff.rfl

/-- Leibniz rule for a continuous $*$-derivation. -/
theorem IsStarDerivation.map_mul {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
    [TopologicalSpace A] [Module ℂ A] {D : A →L[ℂ] A} (hD : IsStarDerivation D) (a b : A) :
    D (a * b) = D a * b + a * D b :=
  hD.1 a b

/-- Adjoint preservation for a continuous $*$-derivation. -/
theorem IsStarDerivation.map_star {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
    [TopologicalSpace A] [Module ℂ A] {D : A →L[ℂ] A} (hD : IsStarDerivation D) (a : A) :
    D (star a) = star (D a) :=
  hD.2 a

/-- Every continuous $*$-derivation on a unital $*$-ring annihilates `1`. -/
theorem IsStarDerivation.map_one {A : Type*} [Ring A] [Star A] [TopologicalSpace A] [Module ℂ A]
    {D : A →L[ℂ] A} (hD : IsStarDerivation D) : D 1 = 0 := by
  have h := hD.map_mul 1 1
  rw [one_mul, mul_one] at h
  exact add_left_cancel (by simpa [add_zero] using h.symm : D 1 + D 1 = D 1 + 0)

end StarDerivation

/-! ### Section 2: Kadison's Unital Jordan-Isometry Extension -/

section KadisonExtension

/-- **Kadison's unital Jordan-isometry extension:** every unital surjective $\mathbb{C}$-linear
isometry `J : A ≃ₗᵢ[ℂ] B` between unital complex $C^*$-algebras is a Jordan $*$-homomorphism. -/
theorem isJordanStarHom_of_linearIsometryEquiv_of_map_one {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (J : A ≃ₗᵢ[ℂ] B) (hJ1 : J 1 = 1) :
    VonNeumannAlgebra.IsJordanStarHom J.toLinearMap := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have hB : Subsingleton B :=
      ⟨fun x y ↦ by
        rw [← J.apply_symm_apply x, ← J.apply_symm_apply y,
          Subsingleton.elim (J.symm x) (J.symm y)]⟩
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · have hB : Nontrivial B :=
      ⟨J 1, J 0, fun h ↦ one_ne_zero (J.injective (by simp at h))⟩
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    have hJ_sa : ∀ a : selfAdjoint A, IsSelfAdjoint (J (a : A)) := fun a ↦ by
      rw [TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero]
      intro ψ hψ
      rw [← NormedSpace.algStateSpace_eq_cstarStateSpace B] at hψ
      have hJ_norm : ‖(J : A →L[ℂ] B)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      have hφ_mem :
          StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp (J : A →L[ℂ] B)) ∈
            NormedSpace.algStateSpace ℂ A :=
        NormedSpace.comp_mem_algStateSpace_of_norm_le_one hJ1 hJ_norm hψ
      rw [NormedSpace.algStateSpace_eq_cstarStateSpace A] at hφ_mem
      have him :=
        (TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp a.property) _ hφ_mem
      simpa using him
    have hJsymm1 : J.symm 1 = 1 := by rw [← hJ1, J.symm_apply_apply]
    have hJsymm_sa : ∀ b : selfAdjoint B, IsSelfAdjoint (J.symm (b : B)) := fun b ↦ by
      rw [TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero]
      intro φ hφ
      rw [← NormedSpace.algStateSpace_eq_cstarStateSpace A] at hφ
      have hJs_norm : ‖(J.symm : B →L[ℂ] A)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
      have hψ_mem :
          StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (J.symm : B →L[ℂ] A)) ∈
            NormedSpace.algStateSpace ℂ B :=
        NormedSpace.comp_mem_algStateSpace_of_norm_le_one hJsymm1 hJs_norm hφ
      rw [NormedSpace.algStateSpace_eq_cstarStateSpace B] at hψ_mem
      have him :=
        (TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp b.property) _ hψ_mem
      simpa using him
    let L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B :=
      { toFun := fun a ↦ ⟨J (a : A), hJ_sa a⟩
        invFun := fun b ↦ ⟨J.symm (b : B), hJsymm_sa b⟩
        left_inv := fun a ↦ Subtype.ext (J.symm_apply_apply (a : A))
        right_inv := fun b ↦ Subtype.ext (J.apply_symm_apply (b : B))
        map_add' := fun a₁ a₂ ↦ Subtype.ext (J.map_add (a₁ : A) (a₂ : A))
        map_smul' := fun r a ↦ Subtype.ext <| by
          change J ((r : ℝ) • (a : A)) = (r : ℝ) • J (a : A)
          rw [← Complex.coe_smul, J.map_smul, Complex.coe_smul]
        norm_map' := fun a ↦ J.norm_map (a : A) }
    have hL1 : L 1 = 1 := Subtype.ext hJ1
    have hL_iso : selfAdjoint.IsJordanIso L.toLinearMap :=
      isJordanIso_of_linearIsometryEquiv_of_map_one L hL1
    have hcomplex :
        VonNeumannAlgebra.IsJordanStarHom (selfAdjoint.complexify L.toLinearMap) :=
      (selfAdjoint.isJordanStarHom_complexify_iff L.toLinearMap).mpr hL_iso.1
    have heq : J.toLinearMap = selfAdjoint.complexify L.toLinearMap :=
      selfAdjoint.eq_complexify_of_coe_eq fun _ ↦ rfl
    rwa [heq]

end KadisonExtension

/-! ### Section 3: Herstein–Brešar Theorem on Semiprime Rings and $C^*$-Algebras -/

section HersteinBresar

private lemma cstarAlgebra_isSemiprimeRing {A : Type*} [CStarAlgebra A] : IsSemiprimeRing A := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have hsq : star (star a * a) * (star a * a) = 0 := by
    rw [star_mul, star_star]
    calc
      (star a * a) * (star a * a) = star a * (a * star a * a) := by
          simp only [mul_assoc]
      _ = star a * 0 := by rw [ha (star a)]
      _ = 0 := mul_zero _
  have h1 : star a * a = 0 := star_mul_self_eq_zero.mp hsq
  exact star_mul_self_eq_zero.mp h1

private lemma bresar_semiprime_sandwich_eq_zero {R : Type*} [Ring R] [IsSemiprimeRing R]
    (h2 : ∀ z : R, (2 : ℤ) • z = 0 → z = 0) {u v : R}
    (h : ∀ x : R, u * x * v + v * x * u = 0) (x : R) : u * x * v = 0 := by
  have hflip : ∀ t : R, v * t * u = -(u * t * v) := fun t ↦
    eq_neg_of_add_eq_zero_right (h t)
  have huv_right : ∀ a b : R, u * a * v * b * v = 0 := fun a b ↦ by
    have hsum := h (a * v * b)
    have hrew : v * (a * v * b) * u = u * a * v * b * v := by
      calc
        v * (a * v * b) * u = v * a * (v * b * u) := by simp only [mul_assoc]
        _ = v * a * (-(u * b * v)) := by rw [hflip b]
        _ = -((v * a * u) * b * v) := by simp only [mul_neg, mul_assoc]
        _ = -((-(u * a * v)) * b * v) := by rw [hflip a]
        _ = u * a * v * b * v := by simp only [neg_mul, neg_neg, mul_assoc]
    simp only [mul_assoc] at hsum hrew
    rw [hrew] at hsum
    have hdouble : (2 : ℤ) • (u * a * v * b * v) = 0 := by
      rw [two_zsmul]
      simpa only [mul_assoc] using hsum
    exact h2 _ hdouble
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) (u * x * v) fun r ↦ ?_
  calc
    (u * x * v) * r * (u * x * v) = (u * x * v) * r * (-(v * x * u)) := by
        rw [eq_neg_of_add_eq_zero_left (h x)]
    _ = -((u * x * v * r * v) * x * u) := by simp only [mul_neg, mul_assoc]
    _ = 0 := by rw [huv_right x r, zero_mul, zero_mul, neg_zero]

private lemma herstein_bresar_derivation {R : Type*} [Ring R] [IsSemiprimeRing R]
    (h2 : ∀ z : R, (2 : ℤ) • z = 0 → z = 0) (d : R →+ R)
    (hsq : ∀ a : R, d (a * a) = d a * a + a * d a) (a b : R) :
    d (a * b) = d a * b + a * d b := by
  let phi : R → R → R := fun x y ↦ d (x * y) - d x * y - x * d y
  let comm : R → R → R := fun x y ↦ x * y - y * x
  have hanti : ∀ x y : R, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x := by
    intro x y
    have hxy := hsq (x + y)
    simp only [map_add, add_mul, mul_add] at hxy
    rw [map_add]
    calc
      d (x * y) + d (y * x)
          = (d (x * x) + d (y * x) + (d (x * y) + d (y * y))) -
              d (x * x) - d (y * y) := by abel
      _ = ((d x * x + d y * x + (d x * y + d y * y)) +
              (x * d x + y * d x + (x * d y + y * d y))) -
              (d x * x + x * d x) - (d y * y + y * d y) := by
            rw [hxy, hsq x, hsq y]
      _ = d x * y + x * d y + d y * x + y * d x := by abel
  have hphi_skew : ∀ x y : R, phi y x = -phi x y := fun x y ↦ by
    have h := hanti x y
    dsimp [phi]
    rw [map_add] at h
    calc
      d (y * x) - d y * x - y * d x
          = (d (x * y) + d (y * x)) - d (x * y) - d y * x - y * d x := by abel
      _ = -(d (x * y) - d x * y - x * d y) := by rw [h]; abel
  have hphi_add_left : ∀ x₁ x₂ y : R, phi (x₁ + x₂) y = phi x₁ y + phi x₂ y := by
    intro x₁ x₂ y
    dsimp [phi]
    simp only [add_mul, map_add]
    abel
  have hphi_add_right : ∀ x y₁ y₂ : R, phi x (y₁ + y₂) = phi x y₁ + phi x y₂ := by
    intro x y₁ y₂
    dsimp [phi]
    simp only [mul_add, map_add]
    abel
  have hcomm_add_left : ∀ x₁ x₂ y : R, comm (x₁ + x₂) y = comm x₁ y + comm x₂ y := by
    intro x₁ x₂ y
    dsimp [comm]
    simp only [add_mul, mul_add]
    abel
  have hcomm_add_right : ∀ x y₁ y₂ : R, comm x (y₁ + y₂) = comm x y₁ + comm x y₂ := by
    intro x y₁ y₂
    dsimp [comm]
    simp only [mul_add, add_mul]
    abel
  have hd_aba : ∀ x y : R, d (x * y * x) = d x * y * x + x * d y * x + x * y * d x := by
    intro x y
    have h1 := hanti x (x * y + y * x)
    have h2' := hanti (x * x) y
    have hs : d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x := hanti x y
    have hsqx : d (x * x) = d x * x + x * d x := hsq x
    have hid : x * (x * y + y * x) + (x * y + y * x) * x - (x * x * y + y * (x * x)) =
        (2 : ℤ) • (x * y * x) := by
      rw [two_zsmul]
      simp only [mul_add, add_mul, mul_assoc]
      abel
    have hdiff : (2 : ℤ) • d (x * y * x) =
        (2 : ℤ) • (d x * y * x + x * d y * x + x * y * d x) := by
      have hm := congrArg d hid
      rw [map_zsmul, map_sub] at hm
      rw [h1, h2', hs, hsqx] at hm
      rw [← hm, two_zsmul]
      simp only [mul_add, add_mul, mul_assoc]
      abel
    have hzero : (2 : ℤ) • (d (x * y * x) - (d x * y * x + x * d y * x + x * y * d x)) = 0 := by
      rw [zsmul_sub, hdiff, sub_self]
    exact sub_eq_zero.mp (h2 _ hzero)
  have hd_abc_cba : ∀ x y z : R,
      d (x * y * z + z * y * x) =
        d x * y * z + x * d y * z + x * y * d z +
          d z * y * x + z * d y * x + z * y * d x := by
    intro x y z
    have hsum : d (x * y * x) + d (z * y * x) + (d (x * y * z) + d (z * y * z)) =
        (d x + d z) * y * (x + z) + (x + z) * d y * (x + z) +
          (x + z) * y * (d x + d z) := by
      simpa only [map_add, add_mul, mul_add] using hd_aba (x + z) y
    rw [hd_aba x y, hd_aba z y] at hsum
    rw [map_add]
    calc
      d (x * y * z) + d (z * y * x)
          = (d x * y * x + x * d y * x + x * y * d x + d (z * y * x) +
              (d (x * y * z) + (d z * y * z + z * d y * z + z * y * d z))) -
              (d x * y * x + x * d y * x + x * y * d x) -
              (d z * y * z + z * d y * z + z * y * d z) := by abel
      _ = ((d x + d z) * y * (x + z) + (x + z) * d y * (x + z) +
              (x + z) * y * (d x + d z)) -
              (d x * y * x + x * d y * x + x * y * d x) -
              (d z * y * z + z * d y * z + z * y * d z) := by rw [hsum]
      _ = d x * y * z + x * d y * z + x * y * d z +
            d z * y * x + z * d y * x + z * y * d x := by
            simp only [add_mul, mul_add]
            abel
  have hdiag_anti : ∀ p q x : R,
      phi p q * x * comm p q + comm p q * x * phi p q = 0 := by
    intro p q x
    have h1 : d (p * (q * x * q) * p + q * (p * x * p) * q) =
        (d p * q + p * d q) * x * (q * p) + p * q * d x * q * p +
          p * q * x * (d q * p + q * d p) +
          (d q * p + q * d p) * x * (p * q) + q * p * d x * p * q +
          q * p * x * (d p * q + p * d q) := by
      rw [map_add, hd_aba p (q * x * q), hd_aba q (p * x * p), hd_aba q x, hd_aba p x]
      simp only [mul_add, add_mul, mul_assoc]
      abel
    have h2' : d ((p * q) * x * (q * p) + (q * p) * x * (p * q)) =
        d (p * q) * x * (q * p) + p * q * d x * (q * p) + p * q * x * d (q * p) +
          d (q * p) * x * (p * q) + q * p * d x * (p * q) + q * p * x * d (p * q) :=
      hd_abc_cba (p * q) x (q * p)
    have hsame : p * (q * x * q) * p + q * (p * x * p) * q =
        (p * q) * x * (q * p) + (q * p) * x * (p * q) := by
      simp only [mul_assoc]
    have hsub := h1.symm.trans ((congrArg d hsame).trans h2')
    have hcomb :
        phi p q * x * (q * p) + p * q * x * phi q p +
          phi q p * x * (p * q) + q * p * x * phi p q = 0 := by
      dsimp [phi]
      have h0 :
          (d (p * q) * x * (q * p) + p * q * d x * (q * p) + p * q * x * d (q * p) +
            d (q * p) * x * (p * q) + q * p * d x * (p * q) + q * p * x * d (p * q)) -
          ((d p * q + p * d q) * x * (q * p) + p * q * d x * q * p +
            p * q * x * (d q * p + q * d p) +
            (d q * p + q * d p) * x * (p * q) + q * p * d x * p * q +
            q * p * x * (d p * q + p * d q)) = 0 := sub_eq_zero.mpr hsub.symm
      rw [← h0]
      simp only [sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
      abel
    rw [hphi_skew p q] at hcomb
    dsimp [comm]
    calc
      phi p q * x * (p * q - q * p) + (p * q - q * p) * x * phi p q
          = -(phi p q * x * (q * p) + p * q * x * (-phi p q) +
              (-phi p q) * x * (p * q) + q * p * x * phi p q) := by
            simp only [mul_sub, sub_mul, mul_neg, neg_mul]
            abel
      _ = 0 := by rw [hcomb, neg_zero]
  have hdiag : ∀ p q x : R, phi p q * x * comm p q = 0 := fun p q x ↦
    bresar_semiprime_sandwich_eq_zero h2 (hdiag_anti p q) x
  have hdiag_rev : ∀ p q x : R, comm p q * x * phi p q = 0 := fun p q x ↦
    bresar_semiprime_sandwich_eq_zero h2
      (fun y ↦ (add_comm _ _).trans (hdiag_anti p q y)) x
  have hpol1 : ∀ p₁ p₂ q x : R, phi p₁ q * x * comm p₂ q = 0 := fun p₁ p₂ q x ↦ by
    have hsum : phi p₁ q * x * comm p₂ q + phi p₂ q * x * comm p₁ q = 0 := by
      have h0 := hdiag (p₁ + p₂) q x
      rw [hphi_add_left, hcomm_add_left] at h0
      simp only [add_mul, mul_add, hdiag p₁ q x, hdiag p₂ q x, zero_add, add_zero] at h0
      exact (add_comm _ _).trans h0
    have heq : phi p₁ q * x * comm p₂ q = -(phi p₂ q * x * comm p₁ q) :=
      eq_neg_of_add_eq_zero_left hsum
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance)
      (phi p₁ q * x * comm p₂ q) fun y ↦ ?_
    calc
      (phi p₁ q * x * comm p₂ q) * y * (phi p₁ q * x * comm p₂ q)
          = (phi p₁ q * x * comm p₂ q) * y * (-(phi p₂ q * x * comm p₁ q)) := by
              nth_rw 2 [heq]
      _ = -(phi p₁ q * x * (comm p₂ q * y * phi p₂ q) * x * comm p₁ q) := by
              simp only [mul_neg, mul_assoc]
      _ = 0 := by rw [hdiag_rev p₂ q y, mul_zero, zero_mul, zero_mul, neg_zero]
  have hpol1_rev : ∀ p₁ p₂ q x : R, comm p₂ q * x * phi p₁ q = 0 := fun p₁ p₂ q x ↦ by
    have hsum : comm p₂ q * x * phi p₁ q + comm p₁ q * x * phi p₂ q = 0 := by
      have h0 := hdiag_rev (p₁ + p₂) q x
      rw [hphi_add_left, hcomm_add_left] at h0
      simp only [add_mul, mul_add, hdiag_rev p₁ q x, hdiag_rev p₂ q x, zero_add, add_zero] at h0
      exact h0
    have heq : comm p₂ q * x * phi p₁ q = -(comm p₁ q * x * phi p₂ q) :=
      eq_neg_of_add_eq_zero_left hsum
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance)
      (comm p₂ q * x * phi p₁ q) fun y ↦ ?_
    calc
      (comm p₂ q * x * phi p₁ q) * y * (comm p₂ q * x * phi p₁ q)
          = (comm p₂ q * x * phi p₁ q) * y * (-(comm p₁ q * x * phi p₂ q)) := by
              nth_rw 2 [heq]
      _ = -(comm p₂ q * x * (phi p₁ q * y * comm p₁ q) * x * phi p₂ q) := by
              simp only [mul_neg, mul_assoc]
      _ = 0 := by rw [hdiag p₁ q y, mul_zero, zero_mul, zero_mul, neg_zero]
  have hpol2 : ∀ p₁ q₁ p₂ q₂ x : R, phi p₁ q₁ * x * comm p₂ q₂ = 0 := fun p₁ q₁ p₂ q₂ x ↦ by
    have hsum : phi p₁ q₁ * x * comm p₂ q₂ + phi p₁ q₂ * x * comm p₂ q₁ = 0 := by
      have h0 := hpol1 p₁ p₂ (q₁ + q₂) x
      rw [hphi_add_right, hcomm_add_right] at h0
      simp only [add_mul, mul_add, hpol1 p₁ p₂ q₁ x, hpol1 p₁ p₂ q₂ x, zero_add, add_zero] at h0
      exact (add_comm _ _).trans h0
    have heq : phi p₁ q₁ * x * comm p₂ q₂ = -(phi p₁ q₂ * x * comm p₂ q₁) :=
      eq_neg_of_add_eq_zero_left hsum
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance)
      (phi p₁ q₁ * x * comm p₂ q₂) fun y ↦ ?_
    calc
      (phi p₁ q₁ * x * comm p₂ q₂) * y * (phi p₁ q₁ * x * comm p₂ q₂)
          = (phi p₁ q₁ * x * comm p₂ q₂) * y * (-(phi p₁ q₂ * x * comm p₂ q₁)) := by
              nth_rw 2 [heq]
      _ = -(phi p₁ q₁ * x * (comm p₂ q₂ * y * phi p₁ q₂) * x * comm p₂ q₁) := by
              simp only [mul_neg, mul_assoc]
      _ = 0 := by rw [hpol1_rev p₁ p₂ q₂ y, mul_zero, zero_mul, zero_mul, neg_zero]
  let u : R := phi a b
  let v : R := comm a b
  have huv_sand : ∀ x : R, u * x * v = 0 := fun x ↦ hpol2 a b a b x
  have hu_comm : ∀ c d : R, u * comm c d = 0 := fun c d ↦ by
    simpa only [mul_one] using hpol2 a b c d 1
  have huv : u * v = 0 := hu_comm a b
  have hvu : v * u = 0 := by
    have h := hdiag_rev a b 1
    simpa only [mul_one] using h
  have hd_uv : d (u * v + v * u) = 0 := by rw [huv, hvu, add_zero, map_zero]
  rw [hanti u v] at hd_uv
  have hmul_u := congrArg (u * ·) hd_uv
  rw [mul_zero, mul_add, mul_add, mul_add] at hmul_u
  have ht1 : u * (d u * v) = 0 := by
    rw [← mul_assoc]
    exact huv_sand (d u)
  have ht4 : u * (v * d u) = 0 := by rw [← mul_assoc, huv, zero_mul]
  rw [ht1, ht4, zero_add, add_zero] at hmul_u
  have hdv : d v = comm (d a) b + comm a (d b) + (2 : ℤ) • u := by
    dsimp [v, comm, u]
    rw [map_sub]
    have hphi_ba : d (b * a) = d b * a + b * d a - phi a b := by
      have := hphi_skew a b
      dsimp [phi] at this
      calc
        d (b * a) = (d (b * a) - d b * a - b * d a) + d b * a + b * d a := by abel
        _ = d b * a + b * d a - (d (a * b) - d a * b - a * d b) := by rw [this]; abel
    have hphi_ab : d (a * b) = d a * b + a * d b + phi a b := by
      dsimp [phi]; abel
    rw [hphi_ab, hphi_ba, two_zsmul]
    abel
  have hudv : u * d v = (2 : ℤ) • (u * u) := by
    rw [hdv, mul_add, mul_add, hu_comm (d a) b, hu_comm a (d b), add_zero, zero_add,
      two_zsmul, two_zsmul, mul_add]
  have hu3_four : (4 : ℤ) • (u * u * u) = 0 := by
    calc
      (4 : ℤ) • (u * u * u) = (2 : ℤ) • ((2 : ℤ) • (u * u * u)) := by
          rw [← mul_zsmul]; norm_num
      _ = u * (u * d v) + (u * d v) * u := by
          rw [hudv, two_zsmul, two_zsmul, two_zsmul, mul_add, add_mul, mul_assoc]
      _ = 0 := by simpa only [mul_assoc] using hmul_u
  have hu3_two : (2 : ℤ) • (u * u * u) = 0 := h2 _ (by
    rw [← mul_zsmul]
    simpa only [show (2 : ℤ) * 2 = 4 by norm_num] using hu3_four)
  have hu3 : u * u * u = 0 := h2 _ hu3_two
  have hu_sq_comm : ∀ x : R, u * u * x = u * x * u := fun x ↦
    sub_eq_zero.mp (by
      have := hu_comm u x
      dsimp [comm] at this
      rwa [mul_sub, ← mul_assoc, ← mul_assoc] at this)
  have huxu : ∀ x : R, u * x * u = 0 := fun x ↦ by
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) (u * x * u) fun y ↦ ?_
    calc
      (u * x * u) * y * (u * x * u) = (u * u * x) * y * (u * x * u) := by rw [hu_sq_comm x]
      _ = u * (u * (x * y * u * x) * u) := by simp only [mul_assoc]
      _ = u * (u * u * (x * y * u * x)) := by rw [hu_sq_comm (x * y * u * x)]
      _ = (u * u * u) * (x * y * u * x) := by simp only [mul_assoc]
      _ = 0 := by rw [hu3, zero_mul]
  have hu0 : u = 0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance) u huxu
  dsimp [u, phi] at hu0
  calc
    d (a * b) = (d (a * b) - d a * b - a * d b) + (d a * b + a * d b) := by abel
    _ = d a * b + a * d b := by rw [hu0, zero_add]

/-- **Herstein–Brešar theorem on $C^*$-algebras:** any continuous $\mathbb{C}$-linear
$*$-preserving map `D : A →L[ℂ] A` satisfying `D (a * a) = D a * a + a * D a` for all `a : A` is
a continuous $*$-derivation. -/
theorem IsStarDerivation.of_map_sq {A : Type*} [CStarAlgebra A] {D : A →L[ℂ] A}
    (hstar : ∀ a : A, D (star a) = star (D a))
    (hsq : ∀ a : A, D (a * a) = D a * a + a * D a) : IsStarDerivation D := by
  let _ : IsSemiprimeRing A := cstarAlgebra_isSemiprimeRing
  have h2 : ∀ z : A, (2 : ℤ) • z = 0 → z = 0 := fun z hz ↦ by
    have h' : (2 : ℂ) • z = 0 := by
      simpa only [← Int.cast_smul_eq_zsmul ℂ (2 : ℤ) z, Int.cast_ofNat] using hz
    exact (smul_eq_zero.mp h').resolve_left (by norm_num)
  exact ⟨herstein_bresar_derivation h2 D.toAddMonoidHom hsq, hstar⟩

/-- **Herstein–Brešar theorem on $C^*$-algebras (self-adjoint form):** any continuous
$\mathbb{C}$-linear $*$-preserving map `D : A →L[ℂ] A` satisfying
`D (a * a) = D a * a + a * D a` on `IsSelfAdjoint` elements is a continuous $*$-derivation. -/
theorem IsStarDerivation.of_map_sq_of_isSelfAdjoint {A : Type*} [CStarAlgebra A] {D : A →L[ℂ] A}
    (hstar : ∀ a : A, D (star a) = star (D a))
    (hsa : ∀ a : A, IsSelfAdjoint a → D (a * a) = D a * a + a * D a) : IsStarDerivation D := by
  refine IsStarDerivation.of_map_sq hstar fun a ↦ ?_
  let h₁ : A := (ℜ a : A)
  let h₂ : A := (ℑ a : A)
  have hh₁ : IsSelfAdjoint h₁ := (ℜ a).property
  have hh₂ : IsSelfAdjoint h₂ := (ℑ a).property
  have ha_eq : a = h₁ + Complex.I • h₂ := (realPart_add_I_smul_imaginaryPart a).symm
  have h12 : D (h₁ * h₂ + h₂ * h₁) = D h₁ * h₂ + h₁ * D h₂ + D h₂ * h₁ + h₂ * D h₁ := by
    have hsum := hsa (h₁ + h₂) (hh₁.add hh₂)
    simp only [add_mul, mul_add, map_add] at hsum
    calc
      D (h₁ * h₂ + h₂ * h₁)
          = (D (h₁ * h₁) + D (h₂ * h₁) + (D (h₁ * h₂) + D (h₂ * h₂))) -
              D (h₁ * h₁) - D (h₂ * h₂) := by rw [map_add]; abel
      _ = (D h₁ * h₁ + D h₂ * h₁ + (D h₁ * h₂ + D h₂ * h₂) +
              (h₁ * D h₁ + h₂ * D h₁ + (h₁ * D h₂ + h₂ * D h₂))) -
              (D h₁ * h₁ + h₁ * D h₁) - (D h₂ * h₂ + h₂ * D h₂) := by
            rw [hsum, hsa h₁ hh₁, hsa h₂ hh₂]
      _ = D h₁ * h₂ + h₁ * D h₂ + D h₂ * h₁ + h₂ * D h₁ := by abel
  have ha2 : a * a = h₁ * h₁ - h₂ * h₂ + Complex.I • (h₁ * h₂ + h₂ * h₁) := by
    rw [ha_eq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, smul_add]
    abel
  rw [ha2, map_add, map_sub, map_smul, hsa h₁ hh₁, hsa h₂ hh₂, h12]
  conv_rhs => rw [ha_eq, map_add, map_smul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, smul_add]
  abel

end HersteinBresar

/-! ### Section 4: Sinclair's Theorem for Hermitian Operators on $C^*$-Algebras -/

section SinclairTheorem

private lemma exp_map_star_of_map_star {A : Type*} [CStarAlgebra A] (E : A →L[ℂ] A)
    (hE : ∀ a : A, E (star a) = star (E a)) (a : A) :
    NormedSpace.exp E (star a) = star (NormedSpace.exp E a) := by
  let _ : NormedAlgebra ℝ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℝ ℂ _
  have hpow : ∀ n : ℕ, (E ^ n) (star a) = star ((E ^ n) a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hE]
      rfl
  let ev (x : A) : (A →L[ℂ] A) →L[ℝ] A := (ContinuousLinearMap.apply ℂ A x).restrictScalars ℝ
  have hsumL :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (E ^ n) (star a)))
        (NormedSpace.exp E (star a)) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) E).mapL (ev (star a))
    simpa [ev, smul_apply] using h0
  have hsumR :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (E ^ n) (star a)))
        (star (NormedSpace.exp E a)) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) E).mapL (ev a)
    have hstar :
        HasSum (fun n : ℕ ↦ star (((n.factorial : ℝ)⁻¹ • (E ^ n) a)))
          (star (NormedSpace.exp E a)) :=
      h0.map (AddMonoidHom.mk' star star_add) continuous_star
    refine hstar.congr_fun fun n ↦ ?_
    simp [star_smul, star_trivial, hpow n]
  exact hsumL.unique hsumR

private lemma exp_mul_eq_mul_exp {A : Type*} [CStarAlgebra A] (a : A) :
    NormedSpace.exp (ContinuousLinearMap.mul ℂ A a) =
      ContinuousLinearMap.mul ℂ A (NormedSpace.exp a) := by
  let L : A →L[ℂ] (A →L[ℂ] A) := ContinuousLinearMap.mul ℂ A
  have hpow : ∀ n : ℕ, L (a ^ n) = (L a) ^ n := fun n ↦ by
    induction n with
    | zero =>
      ext x
      simp [L]
    | succ n ih =>
      ext x
      rw [pow_succ, pow_succ, ← ih]
      simp [L, mul_assoc]
  have hsumL :
      HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (L a) ^ n) (NormedSpace.exp (L a)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (L a)
  have hsumR :
      HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (L a) ^ n) (L (NormedSpace.exp a)) := by
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mapL L
    refine h0.congr_fun fun n ↦ ?_
    rw [L.map_smul, hpow n]
  exact hsumL.unique hsumR

/-- If `D : A →L[ℂ] A` is a continuous $*$-derivation on a unital complex $C^*$-algebra `A`, then
`Complex.I • D` is a Hermitian operator on `A`. -/
theorem IsStarDerivation.isHermitianOperator_I_smul {A : Type*} [CStarAlgebra A]
    {D : A →L[ℂ] A} (hD : IsStarDerivation D) :
    NormedSpace.IsHermitianOperator (Complex.I • D) := by
  rw [NormedSpace.isHermitianOperator_iff_norm_exp_le_one]
  intro t
  let Dr : A →L[ℂ] A := (-t) • D
  have hsmul : (Complex.I * (t : ℂ)) • (Complex.I • D) = Dr := by
    ext a
    simp only [Dr, smul_apply, smul_smul]
    rw [← Complex.coe_smul]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hsmul]
  have hDr_mul : ∀ x y : A, Dr (x * y) = x * Dr y + Dr x * y := fun x y ↦ by
    dsimp [Dr]
    simp only [smul_apply, ← Complex.coe_smul, hD.map_mul, smul_add,
      smul_mul_assoc, mul_smul_comm]
    abel
  have hDr_star : ∀ x : A, Dr (star x) = star (Dr x) := fun x ↦ by
    dsimp [Dr]
    simp only [smul_apply, ← Complex.coe_smul, hD.map_star, star_smul,
      Complex.star_def, Complex.conj_ofReal]
  have hexp_hom :
      VonNeumannAlgebra.IsNonUnitalStarHom (NormedSpace.exp Dr).toLinearMap := by
    refine ⟨fun x ↦ exp_map_star_of_map_star Dr hDr_star x, fun x y ↦ ?_⟩
    exact ContinuousLinearMap.exp_apply_mul_of_derivation Dr hDr_mul x y
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [ContinuousLinearMap.coe_coe, one_mul] using hexp_hom.norm_map_le x

/-- Left multiplication by a self-adjoint element `h` of a unital complex $C^*$-algebra `A` is a
Hermitian operator on `A`. -/
theorem isHermitianOperator_mul_of_isSelfAdjoint {A : Type*} [CStarAlgebra A] {h : A}
    (hh : IsSelfAdjoint h) :
    NormedSpace.IsHermitianOperator (ContinuousLinearMap.mul ℂ A h) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [NormedSpace.isHermitianOperator_iff_norm_exp_le_one]
  intro t
  have hsmul :
      (Complex.I * (t : ℂ)) • ContinuousLinearMap.mul ℂ A h =
        ContinuousLinearMap.mul ℂ A ((Complex.I * (t : ℂ)) • h) := by
    ext x
    simp
  rw [hsmul, exp_mul_eq_mul_exp]
  have hskew : (Complex.I * (t : ℂ)) • h ∈ skewAdjoint A := by
    rw [skewAdjoint.mem_iff, star_smul, hh.star_eq]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul]
  have hu : NormedSpace.exp ((Complex.I * (t : ℂ)) • h) ∈ unitary A :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  have hu_norm : ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • h)‖ ≤ 1 := by
    have h1 : ‖(1 : A)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial A with _ | _
      · simp [Subsingleton.elim (1 : A) 0]
      · simp
    have hsq :
        ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • h)‖ *
            ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • h)‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem hu]
      exact h1
    nlinarith [norm_nonneg (NormedSpace.exp ((Complex.I * (t : ℂ)) • h))]
  exact (ContinuousLinearMap.opNorm_mul_apply_le ℂ A _).trans hu_norm

/-- **Sinclair's theorem (1970):** a continuous $\mathbb{C}$-linear operator `T : A →L[ℂ] A` on a
unital complex $C^*$-algebra `A` is Hermitian if and only if `T = mul ℂ A h + Complex.I • D` for
some self-adjoint `h : A` and some continuous $*$-derivation `D : A →L[ℂ] A`. -/
theorem isHermitianOperator_iff_exists_isStarDerivation {A : Type*} [CStarAlgebra A]
    {T : A →L[ℂ] A} :
    NormedSpace.IsHermitianOperator T ↔
      ∃ (h : A) (D : A →L[ℂ] A),
        IsSelfAdjoint h ∧ IsStarDerivation D ∧
          T = ContinuousLinearMap.mul ℂ A h + Complex.I • D := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases subsingleton_or_nontrivial A with hsub | hnt
    · refine ⟨0, 0, .zero A, ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩
      ext x
      exact Subsingleton.elim _ _
    · let _ : PartialOrder A := CStarAlgebra.spectralOrder A
      let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      let h : A := T 1
      have hh : IsSelfAdjoint h := by
        rw [TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero]
        intro φ hφ
        rw [← NormedSpace.algStateSpace_eq_cstarStateSpace A,
          ← NormedSpace.toStrongDual_mem_dualitySet_one_iff] at hφ
        have hz : φ h ∈ NormedSpace.spatialNumericalRange ℂ T :=
          NormedSpace.mem_spatialNumericalRange_iff.mpr
            ⟨1, norm_one, WeakDual.toStrongDual φ, hφ, rfl⟩
        exact NormedSpace.isHermitianOperator_iff.mp hT _ hz
      let T₀ : A →L[ℂ] A := T - ContinuousLinearMap.mul ℂ A h
      have hT₀ : NormedSpace.IsHermitianOperator T₀ :=
        hT.sub (isHermitianOperator_mul_of_isSelfAdjoint hh)
      have hT₀1 : T₀ 1 = 0 := by
        simp [T₀, h]
      let D : A →L[ℂ] A := (-Complex.I) • T₀
      have hT_eq : T = ContinuousLinearMap.mul ℂ A h + Complex.I • D := by
        ext x
        simp [D, T₀, smul_smul]
      let U : ℝ → (A ≃ₗᵢ[ℂ] A) := fun t ↦ hT₀.exp_linearIsometryEquiv t
      have hU1 : ∀ t : ℝ, U t 1 = 1 := fun t ↦ by
        simp only [U, NormedSpace.IsHermitianOperator.exp_linearIsometryEquiv_apply]
        refine ContinuousLinearMap.exp_apply_of_apply_eq_zero ?_
        simp [hT₀1]
      have hU_jordan : ∀ t : ℝ, VonNeumannAlgebra.IsJordanStarHom (U t).toLinearMap := fun t ↦
        isJordanStarHom_of_linearIsometryEquiv_of_map_one (U t) (hU1 t)
      have hU_eq : ∀ t : ℝ, (U t : A →L[ℂ] A) = NormedSpace.exp (t • (-D)) := fun t ↦ by
        ext x
        change hT₀.exp_linearIsometryEquiv t x = NormedSpace.exp (t • (-D)) x
        rw [NormedSpace.IsHermitianOperator.exp_linearIsometryEquiv_apply]
        have hsmul : (Complex.I * (t : ℂ)) • T₀ = t • (-D) := by
          calc
            (Complex.I * (t : ℂ)) • T₀ = ((t : ℂ) * Complex.I) • T₀ := by rw [mul_comm]
            _ = (t : ℂ) • (Complex.I • T₀) := by rw [smul_smul]
            _ = t • (Complex.I • T₀) := (Complex.coe_smul (t : ℝ) (Complex.I • T₀)).symm
            _ = t • (-D) := by simp [D]
        rw [hsmul]
      let _ : NormedAlgebra ℝ (A →L[ℂ] A) := NormedAlgebra.restrictScalars ℝ ℂ _
      have hU_deriv : ∀ a : A, HasDerivAt (fun t : ℝ ↦ U t a) (-D a) 0 := fun a ↦ by
        let ev : (A →L[ℂ] A) →L[ℝ] A := (ContinuousLinearMap.apply ℂ A a).restrictScalars ℝ
        have hderiv :
            HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-D)) a) (-D a) 0 := by
          simpa [ev, Function.comp_def] using
            ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const (-D) (0 : ℝ))
        refine hderiv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        change (U t : A →L[ℂ] A) a = NormedSpace.exp (t • (-D)) a
        rw [hU_eq t]
      let starR : A →L[ℝ] A :=
        { toLinearMap :=
            { toFun := star
              map_add' := star_add
              map_smul' := fun r x ↦ by simp }
          cont := continuous_star }
      have hD_star : ∀ a : A, D (star a) = star (D a) := fun a ↦ by
        have hL : HasDerivAt (fun t : ℝ ↦ U t (star a)) (-D (star a)) 0 := hU_deriv (star a)
        have hR : HasDerivAt (fun t : ℝ ↦ star (U t a)) (star (-D a)) 0 :=
          starR.hasFDerivAt.comp_hasDerivAt 0 (hU_deriv a)
        have hfun : (fun t : ℝ ↦ U t (star a)) = (fun t : ℝ ↦ star (U t a)) :=
          funext fun t ↦ (hU_jordan t).1 a
        rw [hfun] at hL
        have heq := hL.unique hR
        rw [star_neg] at heq
        exact neg_inj.mp heq
      have hD_sq : ∀ a : A, D (a * a) = D a * a + a * D a := fun a ↦ by
        have hL : HasDerivAt (fun t : ℝ ↦ U t (a * a)) (-D (a * a)) 0 := hU_deriv (a * a)
        have hR :
            HasDerivAt (fun t : ℝ ↦ U t a * U t a) ((-D a) * U 0 a + U 0 a * (-D a)) 0 :=
          (hU_deriv a).mul (hU_deriv a)
        have hU0 : U 0 a = a := by
          change (U 0 : A →L[ℂ] A) a = a
          rw [hU_eq 0]
          simp
        rw [hU0] at hR
        have hfun : (fun t : ℝ ↦ U t (a * a)) = (fun t : ℝ ↦ U t a * U t a) :=
          funext fun t ↦ (hU_jordan t).map_mul_self a
        rw [hfun] at hL
        have heq := hL.unique hR
        have hneg : -D (a * a) = -(D a * a + a * D a) := by
          simpa [neg_mul, mul_neg, neg_add, add_comm] using heq
        exact neg_inj.mp hneg
      exact ⟨h, D, hh, IsStarDerivation.of_map_sq hD_star hD_sq, hT_eq⟩
  · rintro ⟨h, D, hh, hD, rfl⟩
    exact (isHermitianOperator_mul_of_isSelfAdjoint hh).add hD.isHermitianOperator_I_smul

end SinclairTheorem

/-! ### Section 5: Unitary Classification of Matrix Jordan $*$-Automorphisms -/

section MatrixUnitaryClassification

section MatrixL2

open scoped Matrix.Norms.L2Operator

private lemma exists_unitary_conj_of_starAlgEquiv {n : ℕ} [NeZero n]
    (e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (he_star : ∀ X, e (star X) = star (e X)) :
    ∃ V ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ X, e X = V * X * star V := by
  obtain ⟨W, hW⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ e
  have hcomm :
      ∀ Y : Matrix (Fin n) (Fin n) ℂ,
        (star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) * Y =
          Y * (star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) := by
    intro Y
    have hconj :
        (W : Matrix (Fin n) (Fin n) ℂ) * Y * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
          star (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Y * star (W : Matrix (Fin n) (Fin n) ℂ) := by
      have h1 : star (e Y) =
          (W : Matrix (Fin n) (Fin n) ℂ) * star Y * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) :=
        (he_star Y).symm.trans (hW (star Y))
      have hW_symm := congrArg star h1
      rw [star_star, star_mul, star_mul, star_star, ← mul_assoc] at hW_symm
      rw [hW Y] at hW_symm
      exact hW_symm
    have hL := congrArg
      (fun Z : Matrix (Fin n) (Fin n) ℂ ↦
        star (W : Matrix (Fin n) (Fin n) ℂ) * Z * (W : Matrix (Fin n) (Fin n) ℂ)) hconj
    have hWW1 : (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      exact_mod_cast W.inv_mul
    have hsWW :
        star (W : Matrix (Fin n) (Fin n) ℂ) * star (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← star_mul, hWW1, star_one]
    calc
      (star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) * Y
          = star (W : Matrix (Fin n) (Fin n) ℂ) *
              ((W : Matrix (Fin n) (Fin n) ℂ) * Y * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *
              (W : Matrix (Fin n) (Fin n) ℂ) := by
                simp only [mul_assoc, hWW1, mul_one]
      _ = star (W : Matrix (Fin n) (Fin n) ℂ) *
            (star (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Y * star (W : Matrix (Fin n) (Fin n) ℂ)) *
            (W : Matrix (Fin n) (Fin n) ℂ) := hL
      _ = Y * (star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) := by
            simp only [mul_assoc]
            rw [← mul_assoc (star (W : Matrix (Fin n) (Fin n) ℂ)), hsWW, one_mul]
  have hcenter :
      star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) ∈
        Subring.center (Matrix (Fin n) (Fin n) ℂ) :=
    Subring.mem_center_iff.mpr fun Y ↦ (hcomm Y).symm
  rw [Matrix.subringCenter_eq_scalar_map] at hcenter
  obtain ⟨r, -, hr_eq⟩ := hcenter
  have hr_sum :
      r = ∑ i : Fin n, ((‖(W : Matrix (Fin n) (Fin n) ℂ) i 0‖ ^ 2 : ℝ) : ℂ) := by
    have h00 := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z 0 0) hr_eq
    simp only [Matrix.scalar_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h00
    simpa [Complex.normSq_eq_norm_sq] using h00
  have hr_re : 0 ≤ r.re := by
    rw [hr_sum]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hr_real : (r.re : ℂ) = r := by
    rw [hr_sum]
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.ofReal_sum]
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hW0 : star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      rw [← hr_eq, hr0, map_zero]
    have hW_zero : (W : Matrix (Fin n) (Fin n) ℂ) = 0 := star_mul_self_eq_zero.mp hW0
    have h10 : (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      have hmul : (W : Matrix (Fin n) (Fin n) ℂ) * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        exact_mod_cast W.mul_inv
      rw [hW_zero, zero_mul] at hmul
      exact hmul.symm
    have h00 := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z 0 0) h10
    simp at h00
  have hr_pos : 0 < r.re := lt_of_le_of_ne hr_re fun h0 ↦ hr_ne0 (by rw [← hr_real, ← h0]; simp)
  let s : ℝ := Real.sqrt r.re
  have hs_sq : s * s = r.re := Real.mul_self_sqrt hr_pos.le
  have hWW_eq :
      star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) =
        r.re • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hr_eq, ← hr_real]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply, Complex.real_smul]
    · simp [Matrix.scalar_apply, hij]
  let V : Matrix (Fin n) (Fin n) ℂ := (s⁻¹ : ℝ) • (W : Matrix (Fin n) (Fin n) ℂ)
  have hV_star : star V = (s⁻¹ : ℝ) • star (W : Matrix (Fin n) (Fin n) ℂ) := by
    simp [V, star_smul]
  have hstar_W_inv :
      star (W : Matrix (Fin n) (Fin n) ℂ) = r.re • (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 :
        (star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)) *
            (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) = star (W : Matrix (Fin n) (Fin n) ℂ) := by
      have hWW : (W : Matrix (Fin n) (Fin n) ℂ) * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        exact_mod_cast W.mul_inv
      rw [mul_assoc, hWW, mul_one]
    rw [← h1, hWW_eq, smul_mul_assoc, one_mul]
  have hcoef : s⁻¹ * s⁻¹ * r.re = 1 := by
    calc
      s⁻¹ * s⁻¹ * r.re = (s * s)⁻¹ * r.re := by ring
      _ = r.re⁻¹ * r.re := by rw [hs_sq]
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  refine ⟨V, Matrix.mem_unitaryGroup_iff'.mpr ?_, fun X ↦ ?_⟩
  · rw [hV_star]
    dsimp [V]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hWW_eq, smul_smul, hcoef, one_smul]
  · rw [hV_star, hstar_W_inv]
    dsimp [V]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      hcoef, one_smul, ← hW X]

/-- **Matrix Jordan unitary classification (`Matrix` with `L2Operator` norm):** every unital
surjective $\mathbb{C}$-linear isometry `ψ` on `Matrix (Fin n) (Fin n) ℂ` (`n ≥ 1`) is either
unitary conjugation `X ↦ V * X * star V` or unitary transpose conjugation
`X ↦ V * Xᵀ * star V` for some `V ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_unitary_conj_or_transpose_of_matrix_linearIsometryEquiv {n : ℕ} [NeZero n]
    (ψ : Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hψ1 : ψ 1 = 1) :
    ∃ V ∈ Matrix.unitaryGroup (Fin n) ℂ,
      (∀ X, ψ X = V * X * star V) ∨ (∀ X, ψ X = V * Xᵀ * star V) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, OneMemClass.one_mem _, Or.inl fun X ↦ ?_⟩
    have hX : X = (X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp
    calc
      ψ X = ψ ((X 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by conv_lhs => rw [hX]
      _ = (X 0 0) • ψ 1 := ψ.map_smul _ _
      _ = (X 0 0) • 1 := by rw [hψ1]
      _ = X := hX.symm
      _ = 1 * X * star 1 := by simp
  · have hn2 : 2 ≤ n := by have hne := NeZero.ne n; omega
    have hψ_jordan : VonNeumannAlgebra.IsJordanStarHom ψ.toLinearMap :=
      isJordanStarHom_of_linearIsometryEquiv_of_map_one ψ hψ1
    let e : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j ↦ Matrix.single i j (1 : ℂ)
    have he : VonNeumannAlgebra.IsMatrixUnitSystem e := by
      refine ⟨fun i j ↦ ?_, fun i j k l ↦ ?_, ?_⟩
      · ext r s
        simp only [e, Matrix.star_apply, Matrix.single_apply]
        split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
      · ext r s
        by_cases hj : j = k
        · subst hj
          simp only [↓reduceIte, e]
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · by_cases h1 : i = r <;> by_cases h2 : l = s <;> simp [h1, h2]
          · intro b _ hb
            simp [hb.symm]
          · simp
        · simp only [hj, ↓reduceIte, e, Matrix.zero_apply]
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hjb : j = b <;> by_cases hkb : k = b
          · exact False.elim (hj (hjb.trans hkb.symm))
          · simp [Matrix.single_apply, hkb]
          · simp [Matrix.single_apply, hjb]
          · simp [Matrix.single_apply, hjb]
      · ext r s
        simp only [e, Matrix.sum_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single r]
        · by_cases hrs : r = s <;> simp [hrs]
        · intro b _ hb
          simp [hb]
        · simp
    obtain ⟨E₁, E₂, σ₁, σ₂, hE1, -, -, -, hE_sum, -, -, hE1c, -, hσ1, hσ2, h1, h2, hsum⟩ :=
      hψ_jordan.exists_central_splitting_of_matrixUnits hn2 he
    have hE1_center : E₁ ∈ Subring.center (Matrix (Fin n) (Fin n) ℂ) := by
      rw [Subring.mem_center_iff]
      intro Y
      obtain ⟨X, rfl⟩ := ψ.surjective Y
      exact (hE1c X).symm
    rw [Matrix.subringCenter_eq_scalar_map] at hE1_center
    obtain ⟨c, -, hc_eq⟩ := hE1_center
    have hc_idem : c * c = c := by
      have hsq := hE1.isIdempotentElem.eq
      rw [← hc_eq] at hsq
      have h00 := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z 0 0) hsq
      simpa [Matrix.scalar_apply] using h00
    have hc01 : c = 0 ∨ c = 1 := by
      have hmul0 : c * (c - 1) = 0 := by linear_combination hc_idem
      exact (mul_eq_zero.mp hmul0).imp_right sub_eq_zero.mp
    rcases hc01 with rfl | rfl
    · have hE1_zero : E₁ = 0 := by rw [← hc_eq]; simp
      have hψ_anti :
          ∀ X Y : Matrix (Fin n) (Fin n) ℂ, ψ (X * Y) = ψ Y * ψ X := fun X Y ↦ by
        have hψ_eq : ∀ Z : Matrix (Fin n) (Fin n) ℂ, ψ Z = σ₂ Z := fun Z ↦ by
          change ψ.toLinearMap Z = σ₂ Z
          rw [hsum Z, h1 Z, hE1_zero, mul_zero, zero_add]
        rw [hψ_eq, hψ_eq, hψ_eq, hσ2.2]
      let eφ : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
        { toFun := fun X ↦ ψ (Xᵀ)
          invFun := fun Y ↦ (ψ.symm Y)ᵀ
          left_inv := fun X ↦ by simp
          right_inv := fun Y ↦ by simp
          map_mul' := fun X Y ↦ by simp only [Matrix.transpose_mul, hψ_anti]
          map_add' := fun X Y ↦ by simp [Matrix.transpose_add]
          map_smul' := fun z X ↦ by simp [Matrix.transpose_smul, ψ.map_smul] }
      have heφ_star : ∀ X : Matrix (Fin n) (Fin n) ℂ, eφ (star X) = star (eφ X) := fun X ↦ by
        change ψ ((star X)ᵀ) = star (ψ (Xᵀ))
        have hst : (star X)ᵀ = star (Xᵀ) := by
          ext i j
          simp [Matrix.star_apply]
        rw [hst]
        exact hψ_jordan.1 (Xᵀ)
      obtain ⟨V, hV, hV_conj⟩ := exists_unitary_conj_of_starAlgEquiv eφ heφ_star
      refine ⟨V, hV, Or.inr fun X ↦ ?_⟩
      simpa [eφ] using hV_conj (Xᵀ)
    · have hE1_one : E₁ = 1 := by rw [← hc_eq]; simp
      have hE2_zero : E₂ = 0 := by
        have h := hE_sum
        change E₁ + E₂ = ψ 1 at h
        rw [hE1_one, hψ1] at h
        exact add_left_cancel
          (by simpa [add_zero] using h : (1 : Matrix (Fin n) (Fin n) ℂ) + E₂ = 1 + 0)
      have hψ_hom :
          ∀ X Y : Matrix (Fin n) (Fin n) ℂ, ψ (X * Y) = ψ X * ψ Y := fun X Y ↦ by
        have hψ_eq : ∀ Z : Matrix (Fin n) (Fin n) ℂ, ψ Z = σ₁ Z := fun Z ↦ by
          change ψ.toLinearMap Z = σ₁ Z
          rw [hsum Z, h2 Z, hE2_zero, mul_zero, add_zero]
        rw [hψ_eq, hψ_eq, hψ_eq, hσ1.2]
      let eψ : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
        { ψ.toLinearEquiv with
          map_mul' := hψ_hom }
      obtain ⟨V, hV, hV_conj⟩ := exists_unitary_conj_of_starAlgEquiv eψ hψ_jordan.1
      exact ⟨V, hV, Or.inl hV_conj⟩

end MatrixL2

/-- **Matrix Jordan unitary classification (`CStarMatrix`):** every unital surjective
$\mathbb{C}$-linear isometry `ψ` on `CStarMatrix (Fin n) (Fin n) ℂ` (`n ≥ 1`) is either unitary
conjugation `X ↦ V * X * star V` or unitary transpose conjugation `X ↦ V * X.transpose * star V`
for some `V ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ)`. -/
theorem exists_unitary_conj_or_transpose_of_linearIsometryEquiv {n : ℕ} [NeZero n]
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
    (hψ1 : ψ 1 = 1) :
    ∃ V ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ),
      (∀ X, ψ X = V * X * star V) ∨ (∀ X, ψ X = V * X.transpose * star V) := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.instL2OpNormedAlgebra
  let _ : CStarRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.instCStarRing
  let _ : CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := Matrix.instCStarAlgebra
  let e : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrixStarAlgEquiv
  let eLin : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := e
      map_add' := fun x y ↦ map_add e x y
      map_smul' := fun c x ↦ map_smul e c x }
  have he_hom : VonNeumannAlgebra.IsNonUnitalStarHom eLin :=
    ⟨fun X ↦ map_star e X, fun X Y ↦ map_mul e X Y⟩
  have he_norm : ∀ X : Matrix (Fin n) (Fin n) ℂ, ‖e X‖ = ‖X‖ :=
    he_hom.norm_map_eq e.injective
  let eLIE : Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := fun x y ↦ map_add e x y
      map_smul' := fun c x ↦ map_smul e c x
      norm_map' := he_norm }
  let ψ₀ : Matrix (Fin n) (Fin n) ℂ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (eLIE.trans ψ).trans eLIE.symm
  have hψ₀1 : ψ₀ 1 = 1 := by
    change eLIE.symm (ψ (e 1)) = 1
    rw [map_one e, hψ1]
    exact e.symm_apply_apply 1
  obtain ⟨V₀, hV₀, hcases⟩ :=
    exists_unitary_conj_or_transpose_of_matrix_linearIsometryEquiv ψ₀ hψ₀1
  let V : CStarMatrix (Fin n) (Fin n) ℂ := e V₀
  have hV : V ∈ unitary (CStarMatrix (Fin n) (Fin n) ℂ) := by
    rw [Unitary.mem_iff, ← map_star e, ← map_mul e, ← map_mul e,
      Unitary.star_mul_self_of_mem hV₀, Unitary.mul_star_self_of_mem hV₀, map_one e, and_self]
  refine ⟨V, hV, ?_⟩
  rcases hcases with hconj | htrans
  · refine Or.inl fun X ↦ ?_
    have hX := congrArg e (hconj (e.symm X))
    have hψ_step : e (ψ₀ (e.symm X)) = ψ X := by
      change eLIE (eLIE.symm (ψ (eLIE (eLIE.symm X)))) = ψ X
      simp
    have he_conj : e (V₀ * e.symm X * star V₀) = V * X * star V := by
      simp [V, map_mul, map_star]
    exact hψ_step.symm.trans (hX.trans he_conj)
  · refine Or.inr fun X ↦ ?_
    have hX := congrArg e (htrans (e.symm X))
    have hψ_step : e (ψ₀ (e.symm X)) = ψ X := by
      change eLIE (eLIE.symm (ψ (eLIE (eLIE.symm X)))) = ψ X
      simp
    have he_tr : e (V₀ * (e.symm X)ᵀ * star V₀) = V * X.transpose * star V := by
      simp [V, map_mul, map_star]
      rfl
    exact hψ_step.symm.trans (hX.trans he_tr)

end MatrixUnitaryClassification

/-! ### Section 6: Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- The inner derivation `a ↦ b * a - a * b` associated with an element `b` of a unital complex
$C^*$-algebra `A`. -/
noncomputable def innerStarDerivation {A : Type*} [CStarAlgebra A] (b : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A b - (ContinuousLinearMap.mul ℂ A).flip b

/-- Definitional unfolding of `CStarAlgebra.innerStarDerivation`. -/
theorem innerStarDerivation_def {A : Type*} [CStarAlgebra A] (b : A) :
    innerStarDerivation b =
      ContinuousLinearMap.mul ℂ A b - (ContinuousLinearMap.mul ℂ A).flip b := by
  rfl

/-- Pointwise evaluation formula for `CStarAlgebra.innerStarDerivation`. -/
@[simp, grind =]
theorem innerStarDerivation_apply {A : Type*} [CStarAlgebra A] (b a : A) :
    innerStarDerivation b a = b * a - a * b := by
  rfl

/-- If `b` is skew-adjoint (`star b = -b`), then `innerStarDerivation b` is a continuous
$*$-derivation. -/
theorem isStarDerivation_innerStarDerivation {A : Type*} [CStarAlgebra A] {b : A}
    (hb : star b = -b) : IsStarDerivation (innerStarDerivation b) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [innerStarDerivation_apply]
    noncomm_ring
  · simp only [innerStarDerivation_apply, star_sub, star_mul, hb]
    noncomm_ring

/-- Concrete non-degenerate witness on `CStarMatrix (Fin 2) (Fin 2) ℂ`: the inner $*$-derivation
induced by the skew-adjoint matrix `!![0, 1; -1, 0]` is nonzero, satisfies `IsStarDerivation`,
and yields a Hermitian operator `Complex.I • innerStarDerivation b`. -/
theorem isHermitianOperator_I_smul_innerStarDerivation_matrixTwo :
    let b : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix !![0, (1 : ℂ); -1, 0]
    innerStarDerivation b ≠ 0 ∧
      IsStarDerivation (innerStarDerivation b) ∧
      NormedSpace.IsHermitianOperator (Complex.I • innerStarDerivation b) := by
  let b : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![0, (1 : ℂ); -1, 0]
  have hb_skew : star b = -b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, CStarMatrix.star_apply]
  have hD : IsStarDerivation (innerStarDerivation b) :=
    isStarDerivation_innerStarDerivation hb_skew
  have hne : innerStarDerivation b ≠ 0 := by
    intro h0
    let e00 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : ℂ))
    have hval := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
      (DFunLike.congr_fun h0 e00)
    simp [b, e00, CStarMatrix.mul_apply, Matrix.single_apply] at hval
  exact ⟨hne, hD, hD.isHermitianOperator_I_smul⟩

/-- Matrix transposition on `CStarMatrix (Fin 2) (Fin 2) ℂ` bundled as a surjective
$\mathbb{C}$-linear isometry. -/
noncomputable def cstarMatrixTwoTransposeEquiv :
    CStarMatrix (Fin 2) (Fin 2) ℂ ≃ₗᵢ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  let trLin : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun := CStarMatrix.transpose
      map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl }
  have htr_anti : VonNeumannAlgebra.IsNonUnitalStarAntiHom trLin := by
    refine ⟨fun X ↦ ?_, fun X Y ↦ ?_⟩
    · ext i j
      simp [trLin, CStarMatrix.star_apply]
    · ext i j
      simp [trLin, CStarMatrix.mul_apply, mul_comm]
  { toFun := CStarMatrix.transpose
    invFun := CStarMatrix.transpose
    left_inv := fun X ↦ CStarMatrix.ext fun _ _ ↦ rfl
    right_inv := fun X ↦ CStarMatrix.ext fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
    norm_map' := fun X ↦ htr_anti.norm_map_eq (fun _ _ h ↦ CStarMatrix.ext fun i j ↦
      congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M j i) h) X }

/-- Definitional unfolding of `CStarAlgebra.cstarMatrixTwoTransposeEquiv`. -/
theorem cstarMatrixTwoTransposeEquiv_def :
    (cstarMatrixTwoTransposeEquiv :
      CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ) =
      CStarMatrix.transpose := by
  rfl

/-- Pointwise evaluation of `CStarAlgebra.cstarMatrixTwoTransposeEquiv`. -/
@[simp, grind =]
theorem cstarMatrixTwoTransposeEquiv_apply (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    cstarMatrixTwoTransposeEquiv X = X.transpose := by
  rfl

/-- Pointwise evaluation of `CStarAlgebra.cstarMatrixTwoTransposeEquiv.symm`. -/
@[simp, grind =]
theorem cstarMatrixTwoTransposeEquiv_symm_apply (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    cstarMatrixTwoTransposeEquiv.symm X = X.transpose := by
  rfl

/-- Concrete matrix Jordan witness: `cstarMatrixTwoTransposeEquiv` is a unital surjective
$\mathbb{C}$-linear isometry on `CStarMatrix (Fin 2) (Fin 2) ℂ` that admits a unitary transpose
conjugation representation (`V = 1`) and cannot be represented by unitary conjugation
`V * X * star V`. -/
theorem cstarMatrixTwoTranspose_unitary_or_transpose_witness :
    cstarMatrixTwoTransposeEquiv 1 = 1 ∧
      (∃ V ∈ unitary (CStarMatrix (Fin 2) (Fin 2) ℂ),
        ∀ X, cstarMatrixTwoTransposeEquiv X = V * X.transpose * star V) ∧
      ¬ ∃ V ∈ unitary (CStarMatrix (Fin 2) (Fin 2) ℂ),
        ∀ X, cstarMatrixTwoTransposeEquiv X = V * X * star V := by
  refine ⟨CStarMatrix.ext fun i j ↦ by simp [CStarMatrix.one_apply, eq_comm],
    ⟨1, OneMemClass.one_mem _, fun X ↦ by simp⟩, ?_⟩
  rintro ⟨V, hV, hconj⟩
  let e01 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single 0 1 (1 : ℂ))
  let e10 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single 1 0 (1 : ℂ))
  have hmul : (e01 * e10).transpose = e01.transpose * e10.transpose := by
    calc
      (e01 * e10).transpose = cstarMatrixTwoTransposeEquiv (e01 * e10) := rfl
      _ = V * (e01 * e10) * star V := hconj (e01 * e10)
      _ = (V * e01 * star V) * (V * e10 * star V) := by
          have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hV
          calc
            V * (e01 * e10) * star V
                = V * e01 * (star V * V) * e10 * star V := by
                    simp only [hVV, mul_one, mul_assoc]
            _ = (V * e01 * star V) * (V * e10 * star V) := by
                    simp only [mul_assoc]
      _ = e01.transpose * e10.transpose := by rw [← hconj e01, ← hconj e10]; rfl
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmul
  simp [e01, e10, CStarMatrix.mul_apply, Matrix.single_apply] at h00

end Witnesses

end CStarAlgebra
