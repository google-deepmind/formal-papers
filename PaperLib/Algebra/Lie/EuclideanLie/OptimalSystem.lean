module

public import PaperLib.Algebra.Lie.EuclideanLie.Basic
public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.InnerAutomorphism

/-!
# Euclidean Lie Algebra Automorphisms, 2D Structure, and Optimal Systems

Building on `PaperLib.Algebra.Lie.EuclideanLie.Basic` (`PaperLib.LieAlgebra.Euclidean ι R`), this
module develops functorial `SO(ι)` conjugation and nilpotent-translation inner automorphisms,
specializes completely to the three-dimensional planar Euclidean Lie algebra
`PaperLib.LieAlgebra.Euclidean (Fin 2) R`, and establishes Ovsiannikov's optimal one-dimensional
system `{rotGen ℝ, p0 ℝ}` for `PaperLib.LieAlgebra.Euclidean (Fin 2) ℝ`:

1. **Functorial `SO(ι)` conjugation and nilpotent-translation inner automorphisms**:
   - `PaperLib.LieAlgebra.Euclidean.orthEquiv Q`: functorial Lie algebra automorphism induced by
     `Q ∈ SO(ι, R)`, acting by `(Q.1 *ᵥ x.left, Q.1 * x.right.1 * Q.1ᵀ)`.
   - `PaperLib.LieAlgebra.Euclidean.sq_ad_inl_eq_zero`,
     `PaperLib.LieAlgebra.Euclidean.isNilpotent_ad_inl`, and
     `PaperLib.LieAlgebra.Euclidean.expAdInl`: nilpotent-translation inner automorphisms
     `exp (ad (inl v))` and their semidirect commutation with `orthEquiv Q`.
2. **Two-dimensional Euclidean specialization (`PaperLib.LieAlgebra.Euclidean (Fin 2) R`)**:
   - Standard skew matrix `PaperLib.LieAlgebra.Euclidean.jMat`, translation generators
     `PaperLib.LieAlgebra.Euclidean.p0`, `PaperLib.LieAlgebra.Euclidean.p1`, and rotation
     generator `PaperLib.LieAlgebra.Euclidean.rotGen`, with exact bracket table over any
     commutative ring `R`, `PaperLib.LieAlgebra.Euclidean.center_fin_two_eq_bot`,
     `PaperLib.LieAlgebra.Euclidean.not_isLieAbelian_fin_two`,
     `PaperLib.LieAlgebra.Euclidean.derivedSeries_three_fin_two_eq_bot`, and
     `PaperLib.LieAlgebra.Euclidean.instIsSolvableFinTwo`.
   - Under `[NoZeroDivisors R] [NeZero (2 : R)]`: `PaperLib.LieAlgebra.Euclidean.so2Equiv`,
     `PaperLib.LieAlgebra.Euclidean.isLieAbelian_so_fin_two`,
     `PaperLib.LieAlgebra.Euclidean.instIsLieAbelianRotationSubalgebraFinTwo`,
     `PaperLib.LieAlgebra.Euclidean.basisFin2`,
     `PaperLib.LieAlgebra.Euclidean.finrank_euclidean_fin_two`,
     `PaperLib.LieAlgebra.Euclidean.derivedSeries_one_fin_two_eq_translationIdeal`,
     `PaperLib.LieAlgebra.Euclidean.derivedSeries_two_fin_two_eq_bot`,
     `PaperLib.LieAlgebra.Euclidean.killingForm_fin_two_apply`,
     `PaperLib.LieAlgebra.Euclidean.toMatrix_killingForm_fin_two` (`diag(0, 0, -2)`), and
     `PaperLib.LieAlgebra.Euclidean.not_isKilling_fin_two`, together with characteristic-2
     sharpness.
3. **Inner automorphisms and optimal 1D system for `PaperLib.LieAlgebra.Euclidean (Fin 2) ℝ`**:
   - Explicit formulas and `s = 0` derivatives for `expAdInl (s • ![1, 0])`,
     `expAdInl (s • ![0, 1])`, and the planar rotation `PaperLib.LieAlgebra.Euclidean.rot2 θ`.
   - `PaperLib.LieAlgebra.Euclidean.euclidean2InnerAutSet`,
     `PaperLib.LieAlgebra.Euclidean.isAutSubgroup_euclidean2InnerAutSet`,
     `PaperLib.LieAlgebra.Euclidean.isOptimalOneDimSystem_euclidean2` for `{rotGen ℝ, p0 ℝ}`,
     `PaperLib.LieAlgebra.Euclidean.isOptimalSubalgebraSystem_euclidean2`, and positive/negative
     sharpness witnesses.

## Main definitions

* `PaperLib.LieAlgebra.Euclidean.orthEquiv`, `PaperLib.LieAlgebra.Euclidean.expAdInl`,
* `PaperLib.LieAlgebra.Euclidean.jMat`, `PaperLib.LieAlgebra.Euclidean.so2Equiv`,
  `PaperLib.LieAlgebra.Euclidean.p0`, `PaperLib.LieAlgebra.Euclidean.p1`,
  `PaperLib.LieAlgebra.Euclidean.rotGen`, `PaperLib.LieAlgebra.Euclidean.toFin3Equiv`,
  `PaperLib.LieAlgebra.Euclidean.basisFin2`,
* `PaperLib.LieAlgebra.Euclidean.rot2`, `PaperLib.LieAlgebra.Euclidean.euclidean2InnerAutSet`.

## Main results

* `PaperLib.LieAlgebra.Euclidean.isNilpotent_ad_inl`,
  `PaperLib.LieAlgebra.Euclidean.orthEquiv_trans_expAdInl`,
* `PaperLib.LieAlgebra.Euclidean.isLieAbelian_so_fin_two`,
  `PaperLib.LieAlgebra.Euclidean.instIsLieAbelianRotationSubalgebraFinTwo`,
  `PaperLib.LieAlgebra.Euclidean.finrank_euclidean_fin_two`,
  `PaperLib.LieAlgebra.Euclidean.derivedSeries_one_fin_two_eq_translationIdeal`,
  `PaperLib.LieAlgebra.Euclidean.derivedSeries_two_fin_two_eq_bot`,
  `PaperLib.LieAlgebra.Euclidean.instIsSolvableFinTwo`,
  `PaperLib.LieAlgebra.Euclidean.not_isLieAbelian_fin_two`,
  `PaperLib.LieAlgebra.Euclidean.center_fin_two_eq_bot`,
  `PaperLib.LieAlgebra.Euclidean.killingForm_fin_two_apply`,
  `PaperLib.LieAlgebra.Euclidean.toMatrix_killingForm_fin_two`,
  `PaperLib.LieAlgebra.Euclidean.not_isKilling_fin_two`,
* `PaperLib.LieAlgebra.Euclidean.hasDerivAt_orthEquiv_rot2_zero`,
  `PaperLib.LieAlgebra.Euclidean.isAutSubgroup_euclidean2InnerAutSet`,
  `PaperLib.LieAlgebra.Euclidean.expAdInl_mem_euclidean2InnerAutSet`,
  `PaperLib.LieAlgebra.Euclidean.orthEquiv_rot2_mem_euclidean2InnerAutSet`,
  `PaperLib.LieAlgebra.Euclidean.isOptimalOneDimSystem_euclidean2`,
  `PaperLib.LieAlgebra.Euclidean.isOptimalSubalgebraSystem_euclidean2`,
  `PaperLib.LieAlgebra.Euclidean.not_isOptimalOneDimSystem_euclidean2_three`.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, Springer, 1993.
  ISBN 978-0-387-95000-6, DOI: 10.1007/978-1-4612-4350-2.
* L. V. Ovsiannikov, *Group Analysis of Differential Equations*, Academic Press, 1982.
  ISBN 0-12-531680-1, DOI: 10.1016/c2013-0-07470-1.
* J. Patera, P. Winternitz, and H. J. Zassenhaus, *Continuous subgroups of the fundamental groups
  of physics. I. General method and the Poincaré group*, Journal of Mathematical Physics **16**
  (1975), no. 8, 1597–1614. DOI: 10.1063/1.522729.
* Yadollah AryaNejad, Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie
  groups*, arXiv:2110.06849 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.LieAlgebra

open Matrix
open _root_.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Euclidean

private theorem pi_lie_eq_zero {ι R : Type*} [CommRing R] (x y : ι → R) : ⁅x, y⁆ = 0 := by
  ext i
  change x i * y i - y i * x i = 0
  ring

/-! ### 1. Functorial `SO(ι)` conjugation and nilpotent-translation inner automorphisms -/

section OrthEquiv

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private theorem inv_val_eq_transpose (Q : Matrix.specialOrthogonalGroup ι R) :
    (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val = Q.valᵀ := by
  have hmul : Q.val * (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel Q)
  have hQTQ : Q.valᵀ * Q.val = 1 := Q.property.1.1
  calc
    (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val
        = 1 * (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val := (Matrix.one_mul _).symm
    _ = (Q.valᵀ * Q.val) * (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val := by rw [hQTQ]
    _ = Q.valᵀ * (Q.val * (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val) := Matrix.mul_assoc _ _ _
    _ = Q.valᵀ := by rw [hmul, Matrix.mul_one]

/-- Functorial Lie algebra automorphism of `Euclidean ι R` induced by
`Q ∈ Matrix.specialOrthogonalGroup ι R`, acting by `(v, A) ↦ (Q v, Q A Qᵀ)`. -/
def orthEquiv (Q : Matrix.specialOrthogonalGroup ι R) :
    Euclidean ι R ≃ₗ⁅R⁆ Euclidean ι R where
  toFun x := ⟨Q.val *ᵥ x.left, ⟨Q.val * x.right.val * Q.valᵀ, by
    have hA := (Orthogonal.mem_so ι R x.right.val).mp x.right.property
    rw [Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩⟩
  invFun x := ⟨Q.valᵀ *ᵥ x.left, ⟨Q.valᵀ * x.right.val * Q.val, by
    have hA := (Orthogonal.mem_so ι R x.right.val).mp x.right.property
    rw [Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩⟩
  left_inv x := by
    have hQTQ : Q.valᵀ * Q.val = 1 := Q.property.1.1
    ext1
    · simp [Matrix.mulVec_mulVec, hQTQ]
    · apply Subtype.ext
      change Q.valᵀ * (Q.val * x.right.val * Q.valᵀ) * Q.val = x.right.val
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.valᵀ, hQTQ, Matrix.one_mul, Matrix.mul_one]
  right_inv x := by
    have hQQT : Q.val * Q.valᵀ = 1 := Q.property.1.2
    ext1
    · simp [Matrix.mulVec_mulVec, hQQT]
    · apply Subtype.ext
      change Q.val * (Q.valᵀ * x.right.val * Q.val) * Q.valᵀ = x.right.val
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.val, hQQT, Matrix.one_mul, Matrix.mul_one]
  map_add' x y := by
    ext1
    · simp [Matrix.mulVec_add]
    · apply Subtype.ext
      change Q.val * (x.right.val + y.right.val) * Q.valᵀ =
        Q.val * x.right.val * Q.valᵀ + Q.val * y.right.val * Q.valᵀ
      simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    ext1
    · simp [Matrix.mulVec_smul]
    · apply Subtype.ext
      change Q.val * (c • x.right.val) * Q.valᵀ = c • (Q.val * x.right.val * Q.valᵀ)
      simp only [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {x y} := by
    have hQTQ : Q.valᵀ * Q.val = 1 := Q.property.1.1
    have hterm (A : Orthogonal.so ι R) (v : ι → R) :
        (Q.val * A.val * Q.valᵀ) *ᵥ (Q.val *ᵥ v) = Q.val *ᵥ (A.val *ᵥ v) := by
      calc
        (Q.val * A.val * Q.valᵀ) *ᵥ (Q.val *ᵥ v)
            = (Q.val * A.val) *ᵥ ((Q.valᵀ * Q.val) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q.val *ᵥ (A.val *ᵥ v) := by rw [hQTQ, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hmul (A B : Orthogonal.so ι R) :
        (Q.val * A.val * Q.valᵀ) * (Q.val * B.val * Q.valᵀ) = Q.val * (A.val * B.val) * Q.valᵀ := by
      calc
        (Q.val * A.val * Q.valᵀ) * (Q.val * B.val * Q.valᵀ)
            = Q.val * A.val * (Q.valᵀ * Q.val) * B.val * Q.valᵀ := by simp only [Matrix.mul_assoc]
        _ = Q.val * (A.val * B.val) * Q.valᵀ := by
          rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    ext1
    · dsimp only
      rw [bracket_eq, bracket_eq, Matrix.mulVec_sub, hterm x.right y.left, hterm y.right x.left]
    · apply Subtype.ext
      change Q.val * (x.right.val * y.right.val - y.right.val * x.right.val) * Q.valᵀ =
        (Q.val * x.right.val * Q.valᵀ) * (Q.val * y.right.val * Q.valᵀ) -
          (Q.val * y.right.val * Q.valᵀ) * (Q.val * x.right.val * Q.valᵀ)
      rw [hmul x.right y.right, hmul y.right x.right, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =]
theorem orthEquiv_left (Q : Matrix.specialOrthogonalGroup ι R) (x : Euclidean ι R) :
    (orthEquiv Q x).left = Q.val *ᵥ x.left := by rfl

@[simp, grind =]
theorem orthEquiv_right (Q : Matrix.specialOrthogonalGroup ι R) (x : Euclidean ι R) :
    ((orthEquiv Q x).right : Matrix ι ι R) = Q.val * x.right.val * Q.valᵀ := by rfl

@[simp, grind =]
theorem orthEquiv_one :
    orthEquiv (1 : Matrix.specialOrthogonalGroup ι R) = LieEquiv.refl := by
  apply LieEquiv.ext; intro x; ext1 <;> [simp; exact Subtype.ext (by simp)]

@[simp, grind =]
theorem orthEquiv_symm (Q : Matrix.specialOrthogonalGroup ι R) :
    (orthEquiv Q).symm = orthEquiv Q⁻¹ := by
  have hinv := inv_val_eq_transpose Q
  apply LieEquiv.ext; intro x; ext1
  · exact congrArg (· *ᵥ x.left) hinv.symm
  · apply Subtype.ext
    change Q.valᵀ * x.right.val * Q.val =
      (Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val * x.right.val *
        ((Q⁻¹ : Matrix.specialOrthogonalGroup ι R).val)ᵀ
    rw [hinv, Matrix.transpose_transpose]

@[simp, grind =]
theorem orthEquiv_mul (Q₁ Q₂ : Matrix.specialOrthogonalGroup ι R) :
    orthEquiv (Q₁ * Q₂) = (orthEquiv Q₂).trans (orthEquiv Q₁) := by
  apply LieEquiv.ext; intro x; ext1
  · simp [Matrix.mulVec_mulVec]
  · apply Subtype.ext; simp [Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem orthEquiv_inl (Q : Matrix.specialOrthogonalGroup ι R) (v : ι → R) :
    orthEquiv Q (inl ι R v) = inl ι R (Q.val *ᵥ v) := by
  ext1 <;> [simp; exact Subtype.ext (by simp)]

end OrthEquiv

section TranslationInnerAut

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Every translation element `inl ι R v` has square-zero adjoint endomorphism. -/
theorem sq_ad_inl_eq_zero (v : ι → R) :
    (_root_.LieAlgebra.ad R (Euclidean ι R) (inl ι R v)) ^ 2 = 0 := by
  ext1 y
  rw [sq, mul_apply_eq_comp, _root_.LieAlgebra.ad_apply, _root_.LieAlgebra.ad_apply,
    LinearMap.zero_apply]
  have h1 : ⁅inl ι R v, y⁆ = inl ι R (-(y.right.val *ᵥ v)) := by
    rw [bracket_eq]; ext1 <;> simp
  rw [h1, lie_inl_inl]

/-- Every translation element `inl ι R v` is `ad`-nilpotent. -/
theorem isNilpotent_ad_inl (v : ι → R) :
    IsNilpotent (_root_.LieAlgebra.ad R (Euclidean ι R) (inl ι R v)) :=
  ⟨2, sq_ad_inl_eq_zero v⟩

section RatAlgebra

variable [Algebra ℚ R]

/-- Inner Lie automorphism `exp (ad (inl ι R v))` of `Euclidean ι R` for a `ℚ`-algebra `R`. -/
noncomputable def expAdInl (v : ι → R) : Euclidean ι R ≃ₗ⁅R⁆ Euclidean ι R :=
  let _ : _root_.LieAlgebra ℚ (Euclidean ι R) := TauCeti.ratLieAlgebra R (Euclidean ι R)
  TauCeti.expAd (inl ι R v) (isNilpotent_ad_inl v).exists_pow_apply_eq_zero

/-- Explicit formula for `expAdInl v x` using the two-term truncation of `TauCeti.expAd`. -/
theorem expAdInl_apply (v : ι → R) (x : Euclidean ι R) :
    expAdInl v x = x + ⁅inl ι R v, x⁆ := by
  let _ : _root_.LieAlgebra ℚ (Euclidean ι R) := TauCeti.ratLieAlgebra R (Euclidean ι R)
  have h2 : ⁅inl ι R v, ⁅inl ι R v, x⁆⁆ = 0 := by
    have hsq := LinearMap.congr_fun (sq_ad_inl_eq_zero (R := R) v) x
    simpa [sq, mul_apply_eq_comp, LinearMap.comp_apply, _root_.LieAlgebra.ad_apply] using hsq
  exact TauCeti.expAd_apply_of_lie_lie_eq_zero
    (isNilpotent_ad_inl v).exists_pow_apply_eq_zero h2

@[simp, grind =]
theorem expAdInl_left (v : ι → R) (x : Euclidean ι R) :
    (expAdInl v x).left = x.left - x.right.val *ᵥ v := by
  rw [expAdInl_apply]
  simp [pi_lie_eq_zero, sub_eq_add_neg]

@[simp, grind =]
theorem expAdInl_right (v : ι → R) (x : Euclidean ι R) :
    (expAdInl v x).right = x.right := by
  rw [expAdInl_apply]; simp

@[simp]
theorem expAdInl_zero : expAdInl (0 : ι → R) = LieEquiv.refl := by
  apply LieEquiv.ext; intro x; ext1 <;> simp

@[simp]
theorem expAdInl_symm (v : ι → R) : (expAdInl v).symm = expAdInl (-v) := by
  apply LieEquiv.ext; intro x
  rw [LieEquiv.symm_apply_eq]
  ext1 <;> simp [Matrix.mulVec_neg]

@[simp]
theorem expAdInl_trans (u v : ι → R) :
    (expAdInl u).trans (expAdInl v) = expAdInl (u + v) := by
  apply LieEquiv.ext; intro x; ext1
  · simp [Matrix.mulVec_add]; abel
  · simp

/-- Semidirect commutation relation between `orthEquiv Q` and `expAdInl v`:
`(orthEquiv Q).trans (expAdInl v) = (expAdInl (Q.valᵀ *ᵥ v)).trans (orthEquiv Q)`. -/
theorem orthEquiv_trans_expAdInl (Q : Matrix.specialOrthogonalGroup ι R) (v : ι → R) :
    (orthEquiv Q).trans (expAdInl v) = (expAdInl (Q.valᵀ *ᵥ v)).trans (orthEquiv Q) := by
  apply LieEquiv.ext; intro x; ext1
  · simp only [LieEquiv.trans_apply, expAdInl_left, orthEquiv_left, orthEquiv_right,
      Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · exact Subtype.ext (by simp)

@[simp]
theorem expAdInl_apply_inl (v w : ι → R) :
    expAdInl v (inl ι R w) = inl ι R w := by
  ext1 <;> simp

theorem expAdInl_apply_inr (v : ι → R) (A : Orthogonal.so ι R) :
    expAdInl v (inr ι R A) = inr ι R A - inl ι R (A.val *ᵥ v) := by
  ext1 <;> simp

end RatAlgebra

end TranslationInnerAut

/-! ### 3. Canonical 2D specialization `Euclidean (Fin 2) R` -/

section FinTwoBase

variable (R : Type*) [CommRing R]

/-- Standard skew-symmetric `2 × 2` generator matrix `![![0, 1], ![-1, 0]]` in
`Orthogonal.so (Fin 2) R`. -/
def jMat : Orthogonal.so (Fin 2) R :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by
    rw [Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩

@[simp, grind =] theorem jMat_val : (jMat R).val = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

/-- Standard first translation generator $p_0 = (e_0, 0) \in \mathfrak{iso}_2(R)$. -/
def p0 : Euclidean (Fin 2) R := inl (Fin 2) R ![1, 0]

/-- Standard second translation generator $p_1 = (e_1, 0) \in \mathfrak{iso}_2(R)$. -/
def p1 : Euclidean (Fin 2) R := inl (Fin 2) R ![0, 1]

/-- Standard planar rotation generator $r = (0, J) \in \mathfrak{iso}_2(R)$. -/
def rotGen : Euclidean (Fin 2) R := inr (Fin 2) R (jMat R)

@[simp, grind =] theorem p0_left : (p0 R).left = ![1, 0] := by rfl

@[simp, grind =] theorem p0_right : (p0 R).right = 0 := by rfl

@[simp, grind =] theorem p1_left : (p1 R).left = ![0, 1] := by rfl

@[simp, grind =] theorem p1_right : (p1 R).right = 0 := by rfl

@[simp, grind =] theorem rotGen_left : (rotGen R).left = 0 := by rfl

@[simp, grind =] theorem rotGen_right : (rotGen R).right = jMat R := by rfl

/-- `⁅rotGen R, p0 R⁆ = -p1 R`. -/
theorem lie_rotGen_p0 : ⁅rotGen R, p0 R⁆ = -p1 R := by
  rw [rotGen, p0, lie_inr_inl]
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

/-- `⁅rotGen R, p1 R⁆ = p0 R`. -/
theorem lie_rotGen_p1 : ⁅rotGen R, p1 R⁆ = p0 R := by
  rw [rotGen, p1, lie_inr_inl]
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

/-- `⁅p0 R, rotGen R⁆ = p1 R`. -/
theorem lie_p0_rotGen : ⁅p0 R, rotGen R⁆ = p1 R := by
  rw [← lie_skew, lie_rotGen_p0, neg_neg]

/-- `⁅p1 R, rotGen R⁆ = -p0 R`. -/
theorem lie_p1_rotGen : ⁅p1 R, rotGen R⁆ = -p0 R := by
  rw [← lie_skew, lie_rotGen_p1]

/-- `⁅p0 R, p1 R⁆ = 0`. -/
theorem lie_p0_p1 : ⁅p0 R, p1 R⁆ = 0 := lie_inl_inl _ _

/-- `⁅rotGen R, rotGen R⁆ = 0`. -/
theorem lie_rotGen_rotGen : ⁅rotGen R, rotGen R⁆ = 0 := lie_self _

/-- Over any commutative ring `R`, `translationIdeal (Fin 2) R` is contained in the first derived
ideal of `Euclidean (Fin 2) R`. -/
theorem translationIdeal_le_derivedSeries_one_fin_two :
    translationIdeal (Fin 2) R ≤ _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 := by
  intro x hx
  rw [mem_translationIdeal_iff] at hx
  have hx_eq : x = x.left 0 • p0 R + x.left 1 • p1 R := by
    ext1 <;> [ext i; simp [hx]]
    fin_cases i <;> simp
  have hp0 : p0 R ∈ _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 := by
    rw [← lie_rotGen_p1 R, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hp1 : p1 R ∈ _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 := by
    rw [← neg_neg (p1 R), ← lie_rotGen_p0 R]
    refine Submodule.neg_mem _ ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp0) (Submodule.smul_mem _ _ hp1)

private theorem diag_bracket_so_fin_two_eq_zero (A B : Orthogonal.so (Fin 2) R) :
    ⁅A, B⁆.val 0 0 = 0 ∧ ⁅A, B⁆.val 1 1 = 0 := by
  have hA := (Orthogonal.mem_so (Fin 2) R A.val).mp A.property
  have hB := (Orthogonal.mem_so (Fin 2) R B.val).mp B.property
  have hA10 : A.val 1 0 = -A.val 0 1 := by simpa using congrFun (congrFun hA 0) 1
  have hB10 : B.val 1 0 = -B.val 0 1 := by simpa using congrFun (congrFun hB 0) 1
  have hA01 : A.val 0 1 = -A.val 1 0 := by simpa using congrFun (congrFun hA 1) 0
  have hB01 : B.val 0 1 = -B.val 1 0 := by simpa using congrFun (congrFun hB 1) 0
  constructor
  · change (A.val * B.val - B.val * A.val) 0 0 = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10]
    ring
  · change (A.val * B.val - B.val * A.val) 1 1 = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA01, hB01]
    ring

private theorem derivedSeries_one_so_fin_two_smul_jMat
    (z : _root_.LieAlgebra.derivedSeries R (Orthogonal.so (Fin 2) R) 1) :
    z.val = z.val.val 0 1 • jMat R := by
  have hz : z.val ∈
      (_root_.LieAlgebra.derivedSeries R (Orthogonal.so (Fin 2) R) 1 : Submodule R _) :=
    z.property
  rw [coe_derivedSeries_one_eq] at hz
  have hdiag : z.val.val 0 0 = 0 ∧ z.val.val 1 1 = 0 := by
    refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hz
    rintro - ⟨A, B, rfl⟩
    exact diag_bracket_so_fin_two_eq_zero R A B
  have hzT := (Orthogonal.mem_so (Fin 2) R z.val.val).mp z.val.property
  have hz10 : z.val.val 1 0 = -z.val.val 0 1 := by simpa using congrFun (congrFun hzT 0) 1
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
  · simpa using hdiag.1
  · simp
  · simpa using hz10
  · simpa using hdiag.2

/-- Over any commutative ring `R`, the third derived ideal of `Euclidean (Fin 2) R` vanishes. -/
theorem derivedSeries_three_fin_two_eq_bot :
    _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 3 = ⊥ := by
  have h2_le :
      _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 2 ≤ translationIdeal (Fin 2) R := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_le_iff]
    intro x hx y hy
    rw [mem_translationIdeal_iff]
    change ⁅x.right, y.right⁆ = 0
    have hmap : ∀ u ∈ _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1,
        u.right ∈ _root_.LieAlgebra.derivedSeries R (Orthogonal.so (Fin 2) R) 1 := by
      intro u hu
      have hm : projRot (Fin 2) R u ∈
          (_root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1).map (projRot (Fin 2) R) :=
        LieIdeal.mem_map hu
      rwa [LieIdeal.derivedSeries_map_eq 1 (projRot_surjective (ι := Fin 2) (R := R)),
        projRot_apply] at hm
    have hx' : x.right = x.right.val 0 1 • jMat R :=
      derivedSeries_one_so_fin_two_smul_jMat R ⟨x.right, hmap x hx⟩
    have hy' : y.right = y.right.val 0 1 • jMat R :=
      derivedSeries_one_so_fin_two_smul_jMat R ⟨y.right, hmap y hy⟩
    rw [hx', hy', smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  rw [eq_bot_iff, derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def]
  exact (LieSubmodule.mono_lie h2_le h2_le).trans
    (le_bot_iff.mpr ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot _).mp inferInstance))

/-- Over any commutative ring `R`, `Euclidean (Fin 2) R` is solvable. -/
instance instIsSolvableFinTwo : _root_.LieAlgebra.IsSolvable (Euclidean (Fin 2) R) :=
  _root_.LieAlgebra.IsSolvable.mk (derivedSeries_three_fin_two_eq_bot R)

/-- Over any nontrivial commutative ring `R`, `Euclidean (Fin 2) R` is not abelian. -/
theorem not_isLieAbelian_fin_two [Nontrivial R] :
    ¬ IsLieAbelian (Euclidean (Fin 2) R) := by
  intro hab
  have h0 : p0 R = 0 := by rw [← lie_rotGen_p1 R, hab.trivial]
  have h1 : (p0 R).left 0 = 0 := by rw [h0]; rfl
  simp at h1

/-- Over any commutative ring `R`, `Euclidean (Fin 2) R` has trivial center. -/
theorem center_fin_two_eq_bot :
    _root_.LieAlgebra.center R (Euclidean (Fin 2) R) = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [LieModule.mem_maxTrivSubmodule] at hx
  have hp0 : ⁅p0 R, x⁆ = 0 := hx (p0 R)
  have hp1 : ⁅p1 R, x⁆ = 0 := hx (p1 R)
  have hrot : ⁅rotGen R, x⁆ = 0 := hx (rotGen R)
  rw [bracket_eq] at hp0 hp1 hrot
  have hr0 : x.right.val *ᵥ ![1, 0] = 0 := by
    simpa [pi_lie_eq_zero, neg_eq_zero] using congrArg SemiDirectSum.left hp0
  have hr1 : x.right.val *ᵥ ![0, 1] = 0 := by
    simpa [pi_lie_eq_zero, neg_eq_zero] using congrArg SemiDirectSum.left hp1
  have hright : x.right = 0 := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mulVec, dotProduct] using congrFun hr0 0
    · simpa [Matrix.mulVec, dotProduct] using congrFun hr1 0
    · simpa [Matrix.mulVec, dotProduct] using congrFun hr0 1
    · simpa [Matrix.mulVec, dotProduct] using congrFun hr1 1
  have hl : (jMat R).val *ᵥ x.left = 0 := by
    simpa [hright] using congrArg SemiDirectSum.left hrot
  have hleft : x.left = 0 := by
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct] using congrFun hl 1
    · simpa [Matrix.mulVec, dotProduct] using congrFun hl 0
  rw [LieSubmodule.mem_bot]
  ext1 <;> simp [hleft, hright]

/-- Over any commutative ring `R`, the adjoint representation of `Euclidean (Fin 2) R` is
faithful. -/
instance instIsFaithfulSelfFinTwo :
    LieModule.IsFaithful R (Euclidean (Fin 2) R) (Euclidean (Fin 2) R) :=
  (_root_.LieAlgebra.isFaithful_self_iff R (Euclidean (Fin 2) R)).mpr (center_fin_two_eq_bot R)

end FinTwoBase

section FinTwoReg

variable (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

private theorem diag_eq_zero_of_mem_so {A : Matrix (Fin 2) (Fin 2) R}
    (hA : A ∈ Orthogonal.so (Fin 2) R) (i : Fin 2) : A i i = 0 := by
  have hT := congrFun (congrFun ((Orthogonal.mem_so (Fin 2) R A).mp hA) i) i
  rw [Matrix.transpose_apply, Matrix.neg_apply] at hT
  have h2 : (2 : R) * A i i = 0 := by linear_combination hT
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Linear isomorphism `R ≃ₗ[R] Orthogonal.so (Fin 2) R` sending `c ↦ c • jMat R`, valid whenever
`R` has no zero divisors and `2 ≠ 0` in `R`. -/
def so2Equiv : R ≃ₗ[R] Orthogonal.so (Fin 2) R where
  toFun c := c • jMat R
  invFun A := A.val 0 1
  left_inv c := by simp
  right_inv A := by
    have h00 := diag_eq_zero_of_mem_so R A.property 0
    have h11 := diag_eq_zero_of_mem_so R A.property 1
    have h10 : A.val 1 0 = -A.val 0 1 := by
      simpa using congrFun (congrFun ((Orthogonal.mem_so (Fin 2) R A.val).mp A.property) 0) 1
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]
  map_add' a b := add_smul a b (jMat R)
  map_smul' a b := smul_eq_mul a b ▸ mul_smul a b (jMat R)

@[simp, grind =] theorem so2Equiv_apply (c : R) : so2Equiv R c = c • jMat R := by rfl

@[simp, grind =] theorem so2Equiv_symm_apply (A : Orthogonal.so (Fin 2) R) :
    (so2Equiv R).symm A = A.val 0 1 := by rfl

/-- Over a ring with `[NoZeroDivisors R] [NeZero (2 : R)]`, `Orthogonal.so (Fin 2) R` is
abelian. -/
theorem isLieAbelian_so_fin_two : IsLieAbelian (Orthogonal.so (Fin 2) R) where
  trivial A B := by
    rw [← (so2Equiv R).apply_symm_apply A, ← (so2Equiv R).apply_symm_apply B]
    simp only [so2Equiv_apply, smul_lie, lie_smul, lie_self, smul_zero]

local instance instIsLieAbelianSoFinTwo : IsLieAbelian (Orthogonal.so (Fin 2) R) :=
  isLieAbelian_so_fin_two R

/-- Over a ring with `[NoZeroDivisors R] [NeZero (2 : R)]`, `rotationSubalgebra (Fin 2) R` is
abelian. -/
instance instIsLieAbelianRotationSubalgebraFinTwo :
    IsLieAbelian (rotationSubalgebra (Fin 2) R) :=
  (rotationSubalgebraEquiv (Fin 2) R).surjective.isLieAbelian inferInstance

/-- Coordinate linear equivalence `Euclidean (Fin 2) R ≃ₗ[R] (Fin 3 → R)` sending
`(![a, b], c • jMat R)` to `![a, b, c]`. -/
def toFin3Equiv : Euclidean (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.left 0, x.left 1, x.right.val 0 1]
  invFun c := ⟨![c 0, c 1], so2Equiv R (c 2)⟩
  left_inv x := by
    ext1
    · ext i; fin_cases i <;> simp
    · simpa using (so2Equiv R).apply_symm_apply x.right
  right_inv c := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem toFin3Equiv_apply (x : Euclidean (Fin 2) R) :
    toFin3Equiv R x = ![x.left 0, x.left 1, x.right.val 0 1] := by rfl

/-- Standard `R`-basis `(p0 R, p1 R, rotGen R)` of `Euclidean (Fin 2) R`. -/
noncomputable def basisFin2 : Module.Basis (Fin 3) R (Euclidean (Fin 2) R) :=
  (Pi.basisFun R (Fin 3)).map (toFin3Equiv R).symm

@[simp]
theorem basisFin2_zero : basisFin2 R 0 = p0 R := by
  ext1 <;> [ext i; simp [basisFin2, toFin3Equiv]]
  fin_cases i <;> simp [basisFin2, toFin3Equiv]

@[simp]
theorem basisFin2_one : basisFin2 R 1 = p1 R := by
  ext1 <;> [ext i; simp [basisFin2, toFin3Equiv]]
  fin_cases i <;> simp [basisFin2, toFin3Equiv]

@[simp]
theorem basisFin2_two : basisFin2 R 2 = rotGen R := by
  ext1 <;> [ext i; simp [basisFin2, toFin3Equiv]]
  fin_cases i <;> simp [basisFin2, toFin3Equiv]

@[simp] theorem basisFin2_repr_zero (x : Euclidean (Fin 2) R) :
    (basisFin2 R).repr x 0 = x.left 0 := by simp [basisFin2]

@[simp] theorem basisFin2_repr_one (x : Euclidean (Fin 2) R) :
    (basisFin2 R).repr x 1 = x.left 1 := by simp [basisFin2]

@[simp] theorem basisFin2_repr_two (x : Euclidean (Fin 2) R) :
    (basisFin2 R).repr x 2 = x.right.val 0 1 := by simp [basisFin2]

theorem basisFin2_equivFun (x : Euclidean (Fin 2) R) :
    (basisFin2 R).equivFun x = ![x.left 0, x.left 1, x.right.val 0 1] := by
  ext i; fin_cases i <;> simp [Module.Basis.equivFun_apply]

/-- `Euclidean (Fin 2) R` is a free `R`-module over `[NoZeroDivisors R] [NeZero (2 : R)]`. -/
instance instModuleFreeEuclideanFinTwo : Module.Free R (Euclidean (Fin 2) R) :=
  Module.Free.of_basis (basisFin2 R)

/-- `Euclidean (Fin 2) R` is a finite `R`-module over `[NoZeroDivisors R] [NeZero (2 : R)]`. -/
instance instModuleFiniteEuclideanFinTwo : Module.Finite R (Euclidean (Fin 2) R) :=
  Module.Finite.of_basis (basisFin2 R)

/-- `Euclidean (Fin 2) R` has rank `3` over `[CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]`. -/
theorem finrank_euclidean_fin_two : Module.finrank R (Euclidean (Fin 2) R) = 3 := by
  have : Nontrivial R := nontrivial_of_ne 2 0 two_ne_zero
  rw [Module.finrank_eq_card_basis (basisFin2 R), Fintype.card_fin]

/-- Under `[NoZeroDivisors R] [NeZero (2 : R)]`, the first derived ideal of `Euclidean (Fin 2) R`
equals `translationIdeal (Fin 2) R`. -/
theorem derivedSeries_one_fin_two_eq_translationIdeal :
    _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 = translationIdeal (Fin 2) R := by
  refine le_antisymm ?_ (translationIdeal_le_derivedSeries_one_fin_two R)
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieSubmodule.lie_le_iff]
  intro x _ y _
  rw [mem_translationIdeal_iff]
  change ⁅x.right, y.right⁆ = 0
  exact trivial_lie_zero _ _ _ _

/-- Under `[NoZeroDivisors R] [NeZero (2 : R)]`, the second derived ideal of `Euclidean (Fin 2) R`
is `⊥`. -/
theorem derivedSeries_two_fin_two_eq_bot :
    _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def,
    derivedSeries_one_fin_two_eq_translationIdeal, ← LieSubmodule.lie_abelian_iff_lie_self_eq_bot]
  infer_instance

/-- **Exact Killing form formula on `Euclidean (Fin 2) R`**:
`κ(x, y) = -2 * (x.right.val 0 1 * y.right.val 0 1)`. -/
theorem killingForm_fin_two_apply (x y : Euclidean (Fin 2) R) :
    killingForm R (Euclidean (Fin 2) R) x y = -2 * (x.right.val 0 1 * y.right.val 0 1) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace R (basisFin2 R)]
  have hmat (w : Euclidean (Fin 2) R) :
      LinearMap.toMatrix (basisFin2 R) (basisFin2 R)
          (_root_.LieAlgebra.ad R (Euclidean (Fin 2) R) w) =
        Matrix.of ![![0, w.right.val 0 1, -w.left 1],
          ![-w.right.val 0 1, 0, w.left 0], ![0, 0, 0]] := by
    have hw : w = w.left 0 • p0 R + w.left 1 • p1 R + w.right.val 0 1 • rotGen R := by
      rw [← (basisFin2 R).sum_repr w, Fin.sum_univ_three]; simp
    have h0 : ⁅w, p0 R⁆ = (-w.right.val 0 1) • p1 R := by
      conv_lhs => rw [hw]
      rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie, lie_self, smul_zero, zero_add,
        lie_p1_p0_aux, smul_zero, zero_add, lie_rotGen_p0, smul_neg, neg_smul]
    have h1 : ⁅w, p1 R⁆ = w.right.val 0 1 • p0 R := by
      conv_lhs => rw [hw]
      rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie, lie_p0_p1, smul_zero, zero_add,
        lie_self, smul_zero, zero_add, lie_rotGen_p1]
    have h2 : ⁅w, rotGen R⁆ = (-w.left 1) • p0 R + w.left 0 • p1 R := by
      conv_lhs => rw [hw]
      rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie, lie_p0_rotGen, lie_p1_rotGen,
        lie_rotGen_rotGen, smul_zero, add_zero, smul_neg, neg_smul, add_comm]
    ext i j
    rw [LinearMap.toMatrix_apply, _root_.LieAlgebra.ad_apply]
    fin_cases j
    · change (basisFin2 R).repr ⁅w, basisFin2 R 0⁆ i = _
      rw [basisFin2_zero, h0]; fin_cases i <;> simp
    · change (basisFin2 R).repr ⁅w, basisFin2 R 1⁆ i = _
      rw [basisFin2_one, h1]; fin_cases i <;> simp
    · change (basisFin2 R).repr ⁅w, basisFin2 R 2⁆ i = _
      rw [basisFin2_two, h2]; fin_cases i <;> simp
  rw [LinearMap.toMatrix_comp (basisFin2 R) (basisFin2 R) (basisFin2 R), hmat x, hmat y]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  ring
where
  lie_p1_p0_aux : ⁅p1 R, p0 R⁆ = 0 := lie_inl_inl _ _

/-- In `basisFin2 R`, the Killing form of `Euclidean (Fin 2) R` is `diag(0, 0, -2)`. -/
theorem toMatrix_killingForm_fin_two :
    LinearMap.BilinForm.toMatrix (basisFin2 R) (killingForm R (Euclidean (Fin 2) R)) =
      Matrix.diagonal ![0, 0, -2] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, killingForm_fin_two_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **Negative witness for `IsKilling`**: `p0 R` lies in the Killing radical of
`Euclidean (Fin 2) R`. -/
theorem not_isKilling_fin_two : ¬ _root_.LieAlgebra.IsKilling R (Euclidean (Fin 2) R) := by
  intro hk
  have : Nontrivial R := nontrivial_of_ne 2 0 two_ne_zero
  have hmem : p0 R ∈ LieIdeal.killingCompl R (Euclidean (Fin 2) R) ⊤ := by
    rw [LieIdeal.mem_killingCompl]; intro u _; rw [killingForm_fin_two_apply]; simp
  rw [hk.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hmem
  have h1 : (p0 R).left 0 = 0 := by rw [hmem]; rfl
  simp only [p0_left, Matrix.cons_val_zero] at h1
  exact one_ne_zero h1

/-- Functorial `orthEquiv Q` fixes `so (Fin 2) R` pointwise under
`[NoZeroDivisors R] [NeZero (2 : R)]`. -/
theorem orthEquiv_right_fin_two (Q : Matrix.specialOrthogonalGroup (Fin 2) R)
    (x : Euclidean (Fin 2) R) :
    (orthEquiv Q x).right = x.right := by
  set a := Q.val 0 0; set b := Q.val 0 1; set c := Q.val 1 0; set d := Q.val 1 1
  have hQeq : Q.val = !![a, b; c, d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ : !![a, b; c, d] ∈ Matrix.specialOrthogonalGroup (Fin 2) R := hQeq ▸ Q.property
  obtain ⟨had, hbc, hnorm⟩ := Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.mp hQ
  apply Subtype.ext; ext i j
  rw [orthEquiv_right, hQeq]
  conv_lhs => rw [← (so2Equiv R).apply_symm_apply x.right, so2Equiv_apply]
  conv_rhs => rw [← (so2Equiv R).apply_symm_apply x.right, so2Equiv_apply]
  set r := (so2Equiv R).symm x.right
  have hd : d = a := had.symm
  have hc : c = -b := by rw [hbc, neg_neg]
  have h1 : r * (a ^ 2 + b ^ 2) = r := by rw [hnorm, mul_one]
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]; ring
  · suffices h01 : b * r * b + a * r * a = r by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hd, hc] using h01
    calc b * r * b + a * r * a = r * (a ^ 2 + b ^ 2) := by ring
      _ = r := h1
  · suffices h10 : -(a * r * a) + -(b * r * b) = -r by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hd, hc] using h10
    calc -(a * r * a) + -(b * r * b) = -(r * (a ^ 2 + b ^ 2)) := by ring
      _ = -r := by rw [h1]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]; ring

end FinTwoReg

section FinTwoCharTwoSharpness

/-- **Characteristic-2 sharpness witness**: over any nontrivial commutative ring `R` with
`(2 : R) = 0`, `derivedSeries R (Euclidean (Fin 2) R) 1 ≠ translationIdeal (Fin 2) R`. -/
theorem derivedSeries_one_fin_two_ne_translationIdeal_of_two_eq_zero {R : Type*} [CommRing R]
    [Nontrivial R] (h2 : (2 : R) = 0) :
    _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 ≠ translationIdeal (Fin 2) R := by
  have hneg1 : (-1 : R) = 1 := by linear_combination -h2
  let A : Orthogonal.so (Fin 2) R := ⟨Matrix.of ![![1, 0], ![0, 0]], by
    rw [Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [hneg1]⟩
  let B : Orthogonal.so (Fin 2) R := ⟨Matrix.of ![![0, 1], ![1, 0]], by
    rw [Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [hneg1]⟩
  intro heq
  have hmem : ⁅inr (Fin 2) R A, inr (Fin 2) R B⁆ ∈
      _root_.LieAlgebra.derivedSeries R (Euclidean (Fin 2) R) 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [heq, mem_translationIdeal_iff] at hmem
  have h01 : (⁅inr (Fin 2) R A, inr (Fin 2) R B⁆.right.val) 0 1 = 0 := by rw [hmem]; rfl
  rw [lie_inr_inr, inr_right] at h01
  simp [A, B, Ring.lie_def] at h01

end FinTwoCharTwoSharpness

/-! ### 4. Real inner automorphisms, derivatives, and optimal 1D system of `Euclidean (Fin 2) ℝ` -/

section RealInnerAut

section ExpAdGenerators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp] theorem expAdInl_p0_p0_vec (s : R) : expAdInl ![s, 0] (p0 R) = p0 R :=
  expAdInl_apply_inl _ _

@[simp] theorem expAdInl_p0_p1_vec (s : R) : expAdInl ![s, 0] (p1 R) = p1 R :=
  expAdInl_apply_inl _ _

@[simp] theorem expAdInl_p1_p0_vec (s : R) : expAdInl ![0, s] (p0 R) = p0 R :=
  expAdInl_apply_inl _ _

@[simp] theorem expAdInl_p1_p1_vec (s : R) : expAdInl ![0, s] (p1 R) = p1 R :=
  expAdInl_apply_inl _ _

theorem expAdInl_p0_p0 (s : R) : expAdInl (s • ![1, 0]) (p0 R) = p0 R :=
  expAdInl_apply_inl _ _

theorem expAdInl_p0_p1 (s : R) : expAdInl (s • ![1, 0]) (p1 R) = p1 R :=
  expAdInl_apply_inl _ _

theorem expAdInl_p1_p0 (s : R) : expAdInl (s • ![0, 1]) (p0 R) = p0 R :=
  expAdInl_apply_inl _ _

theorem expAdInl_p1_p1 (s : R) : expAdInl (s • ![0, 1]) (p1 R) = p1 R :=
  expAdInl_apply_inl _ _

@[simp]
theorem expAdInl_p0_rotGen_vec (s : R) :
    expAdInl ![s, 0] (rotGen R) = rotGen R + s • p1 R := by
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

theorem expAdInl_p0_rotGen (s : R) :
    expAdInl (s • ![1, 0]) (rotGen R) = rotGen R + s • p1 R := by
  simp

theorem expAdInl_neg_p0_rotGen (s : R) :
    expAdInl (-(s • ![1, 0])) (rotGen R) = rotGen R - s • p1 R := by
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

@[simp]
theorem expAdInl_p1_rotGen_vec (s : R) :
    expAdInl ![0, s] (rotGen R) = rotGen R - s • p0 R := by
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

theorem expAdInl_p1_rotGen (s : R) :
    expAdInl (s • ![0, 1]) (rotGen R) = rotGen R - s • p0 R := by
  simp

theorem expAdInl_neg_p1_rotGen (s : R) :
    expAdInl (-(s • ![0, 1])) (rotGen R) = rotGen R + s • p0 R := by
  ext1 <;> [ext i; simp]
  fin_cases i <;> simp

end ExpAdGenerators

/-- Derivative at `s = 0` of `expAdInl (s • v) x` in `basisFin2 ℝ` coordinates equals
`ad (inl v) x`. -/
theorem hasDerivAt_expAdInl_zero (v : Fin 2 → ℝ) (x : Euclidean (Fin 2) ℝ) :
    HasDerivAt (fun s : ℝ ↦ (basisFin2 ℝ).equivFun (expAdInl (s • v) x))
      ((basisFin2 ℝ).equivFun (_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (inl (Fin 2) ℝ v) x))
      0 := by
  rw [hasDerivAt_pi]; intro i
  have hexp (s : ℝ) : (basisFin2 ℝ).equivFun (expAdInl (s • v) x) =
      ![x.left 0 - s * (x.right.val *ᵥ v) 0, x.left 1 - s * (x.right.val *ᵥ v) 1,
        x.right.val 0 1] := by
    rw [basisFin2_equivFun]; simp [Matrix.mulVec_smul]
  have had :
      (basisFin2 ℝ).equivFun (_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (inl (Fin 2) ℝ v) x) =
        ![-(x.right.val *ᵥ v) 0, -(x.right.val *ᵥ v) 1, 0] := by
    rw [basisFin2_equivFun, _root_.LieAlgebra.ad_apply, bracket_eq]; simp
  rw [had]; simp_rw [hexp]; fin_cases i
  · simpa using (hasDerivAt_const (0 : ℝ) (x.left 0)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const ((x.right.val *ᵥ v) 0))
  · simpa using (hasDerivAt_const (0 : ℝ) (x.left 1)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const ((x.right.val *ᵥ v) 1))
  · simpa using hasDerivAt_const (0 : ℝ) (x.right.val 0 1)

/-- Derivative at `s = 0` of `expAdInl (-(s • v)) x` in `basisFin2 ℝ` coordinates equals
`-ad (inl v) x`. -/
theorem hasDerivAt_expAdInl_neg_zero (v : Fin 2 → ℝ) (x : Euclidean (Fin 2) ℝ) :
    HasDerivAt (fun s : ℝ ↦ (basisFin2 ℝ).equivFun (expAdInl (-(s • v)) x))
      ((basisFin2 ℝ).equivFun
        (-_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (inl (Fin 2) ℝ v) x)) 0 := by
  have h := (hasDerivAt_expAdInl_zero v x).scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  rw [map_neg]
  simpa [Function.comp_def, neg_smul, neg_one_smul] using h

/-- Planar rotation matrix `![![cos θ, sin θ], ![-sin θ, cos θ]]` in
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
noncomputable def rot2 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]], by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨rfl, by ring, (add_comm _ _).trans (Real.sin_sq_add_cos_sq θ)⟩⟩

@[simp, grind =]
theorem coe_rot2 (θ : ℝ) :
    (rot2 θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by rfl

theorem rot2_mulVec (θ : ℝ) (u : Fin 2 → ℝ) :
    (rot2 θ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u =
      ![Real.cos θ * u 0 + Real.sin θ * u 1, -Real.sin θ * u 0 + Real.cos θ * u 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem rot2_zero : rot2 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rot2_add (θ₁ θ₂ : ℝ) : rot2 (θ₁ + θ₂) = rot2 θ₁ * rot2 θ₂ := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rot2_neg (θ : ℝ) : rot2 (-θ) = (rot2 θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rot2_add, neg_add_cancel, rot2_zero]

/-- Every element of `Matrix.specialOrthogonalGroup (Fin 2) ℝ` is `rot2 θ` for some `θ : ℝ`. -/
theorem exists_rot2_eq_of_mem_specialOrthogonalGroup (Q : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ∃ θ : ℝ, rot2 θ = Q := by
  have hQ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp Q.property
  set z : ℂ := ⟨Q.val 0 0, Q.val 0 1⟩
  have hnorm : ‖z‖ = 1 := by simp [z, Complex.norm_def, Complex.normSq_apply, ← sq, hQ.2.2]
  have hcos : Real.cos z.arg = Q.val 0 0 := by simpa [hnorm] using Complex.norm_mul_cos_arg z
  have hsin : Real.sin z.arg = Q.val 0 1 := by simpa [hnorm] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, hQ.1, hQ.2.1]

@[simp]
theorem orthEquiv_rot2_p0 (θ : ℝ) :
    orthEquiv (rot2 θ) (p0 ℝ) = Real.cos θ • p0 ℝ - Real.sin θ • p1 ℝ := by
  ext1
  · rw [orthEquiv_left, p0_left, rot2_mulVec]; ext i; fin_cases i <;> simp
  · exact Subtype.ext (by simp)

@[simp]
theorem orthEquiv_rot2_p1 (θ : ℝ) :
    orthEquiv (rot2 θ) (p1 ℝ) = Real.sin θ • p0 ℝ + Real.cos θ • p1 ℝ := by
  ext1
  · rw [orthEquiv_left, p1_left, rot2_mulVec]; ext i; fin_cases i <;> simp
  · exact Subtype.ext (by simp)

@[simp]
theorem orthEquiv_rot2_rotGen (θ : ℝ) : orthEquiv (rot2 θ) (rotGen ℝ) = rotGen ℝ := by
  ext1 <;> [simp; exact orthEquiv_right_fin_two ℝ (rot2 θ) (rotGen ℝ)]

/-- Derivative at `θ = 0` of `orthEquiv (rot2 θ) x` in `basisFin2 ℝ` coordinates equals
`ad (rotGen ℝ) x`. -/
theorem hasDerivAt_orthEquiv_rot2_zero (x : Euclidean (Fin 2) ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (basisFin2 ℝ).equivFun (orthEquiv (rot2 θ) x))
      ((basisFin2 ℝ).equivFun (_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (rotGen ℝ) x)) 0 := by
  rw [hasDerivAt_pi]; intro i
  have hrot (θ : ℝ) : (basisFin2 ℝ).equivFun (orthEquiv (rot2 θ) x) =
      ![Real.cos θ * x.left 0 + Real.sin θ * x.left 1,
        -Real.sin θ * x.left 0 + Real.cos θ * x.left 1, x.right.val 0 1] := by
    rw [basisFin2_equivFun, orthEquiv_left, rot2_mulVec, orthEquiv_right_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have had :
      (basisFin2 ℝ).equivFun (_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (rotGen ℝ) x) =
        ![x.left 1, -x.left 0, 0] := by
    rw [basisFin2_equivFun, _root_.LieAlgebra.ad_apply, bracket_eq]
    have hj : ⁅jMat ℝ, x.right⁆ = 0 := (isLieAbelian_so_fin_two ℝ).trivial _ _
    simp [hj, dotProduct]
  rw [had]; simp_rw [hrot]; fin_cases i
  · simpa using ((Real.hasDerivAt_cos 0).mul_const (x.left 0)).fun_add
      ((Real.hasDerivAt_sin 0).mul_const (x.left 1))
  · simpa using ((Real.hasDerivAt_sin 0).fun_neg.mul_const (x.left 0)).fun_add
      ((Real.hasDerivAt_cos 0).mul_const (x.left 1))
  · simpa using hasDerivAt_const (0 : ℝ) (x.right.val 0 1)

/-- Derivative at `θ = 0` of `orthEquiv (rot2 (-θ)) x` in `basisFin2 ℝ` coordinates equals
`-ad (rotGen ℝ) x`. -/
theorem hasDerivAt_orthEquiv_rot2_neg_zero (x : Euclidean (Fin 2) ℝ) :
    HasDerivAt (fun θ : ℝ ↦ (basisFin2 ℝ).equivFun (orthEquiv (rot2 (-θ)) x))
      ((basisFin2 ℝ).equivFun (-_root_.LieAlgebra.ad ℝ (Euclidean (Fin 2) ℝ) (rotGen ℝ) x)) 0 := by
  have h := (hasDerivAt_orthEquiv_rot2_zero x).scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  rw [map_neg]
  simpa only [Function.comp_def, neg_one_smul] using h

/-- The inner automorphism group of `Euclidean (Fin 2) ℝ`, generated by translations
`expAdInl (s • ![1, 0] + t • ![0, 1])` and planar rotations `orthEquiv (rot2 θ)`. -/
noncomputable def euclidean2InnerAutSet :
    Set (Euclidean (Fin 2) ℝ ≃ₗ⁅ℝ⁆ Euclidean (Fin 2) ℝ) :=
  {g | ∃ s t θ : ℝ, g = (expAdInl (s • ![1, 0] + t • ![0, 1])).trans (orthEquiv (rot2 θ))}

/-- Membership characterization for `euclidean2InnerAutSet`. -/
theorem mem_euclidean2InnerAutSet_iff (g : Euclidean (Fin 2) ℝ ≃ₗ⁅ℝ⁆ Euclidean (Fin 2) ℝ) :
    g ∈ euclidean2InnerAutSet ↔
      ∃ s t θ : ℝ, g = (expAdInl (s • ![1, 0] + t • ![0, 1])).trans (orthEquiv (rot2 θ)) :=
  Iff.rfl

private theorem vec_fin_two_eq (v : Fin 2 → ℝ) : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- `euclidean2InnerAutSet` is an automorphism subgroup of `Euclidean (Fin 2) ℝ`. -/
theorem isAutSubgroup_euclidean2InnerAutSet :
    LieSubalgebra.IsAutSubgroup euclidean2InnerAutSet := by
  refine ⟨⟨0, 0, 0, ?_⟩, ?_, ?_⟩
  · simp only [zero_smul, add_zero, expAdInl_zero, rot2_zero, orthEquiv_one]; rfl
  · rintro _ ⟨s, t, θ, rfl⟩
    set v : Fin 2 → ℝ := s • ![1, 0] + t • ![0, 1]
    set w : Fin 2 → ℝ := (rot2 (-θ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ (-v)
    refine ⟨w 0, w 1, -θ, ?_⟩
    rw [← vec_fin_two_eq w]
    calc
      ((expAdInl v).trans (orthEquiv (rot2 θ))).symm
          = (orthEquiv (rot2 θ)).symm.trans (expAdInl v).symm := rfl
      _ = (orthEquiv (rot2 (-θ))).trans (expAdInl (-v)) := by
            rw [orthEquiv_symm, rot2_neg, expAdInl_symm]
      _ = (expAdInl w).trans (orthEquiv (rot2 (-θ))) := orthEquiv_trans_expAdInl (rot2 (-θ)) (-v)
  · rintro _ ⟨s₁, t₁, θ₁, rfl⟩ _ ⟨s₂, t₂, θ₂, rfl⟩
    set v₁ : Fin 2 → ℝ := s₁ • ![1, 0] + t₁ • ![0, 1]
    set v₂ : Fin 2 → ℝ := s₂ • ![1, 0] + t₂ • ![0, 1]
    set w : Fin 2 → ℝ := v₁ + (rot2 θ₁ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ v₂
    refine ⟨w 0, w 1, θ₂ + θ₁, ?_⟩
    rw [← vec_fin_two_eq w]
    calc
      ((expAdInl v₁).trans (orthEquiv (rot2 θ₁))).trans
          ((expAdInl v₂).trans (orthEquiv (rot2 θ₂)))
          = (expAdInl v₁).trans
              (((orthEquiv (rot2 θ₁)).trans (expAdInl v₂)).trans (orthEquiv (rot2 θ₂))) := rfl
      _ = (expAdInl v₁).trans
            (((expAdInl ((rot2 θ₁ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ v₂)).trans
              (orthEquiv (rot2 θ₁))).trans (orthEquiv (rot2 θ₂))) := by
            rw [orthEquiv_trans_expAdInl]
      _ = ((expAdInl v₁).trans (expAdInl ((rot2 θ₁ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ v₂))).trans
            ((orthEquiv (rot2 θ₁)).trans (orthEquiv (rot2 θ₂))) := rfl
      _ = (expAdInl w).trans (orthEquiv (rot2 (θ₂ + θ₁))) := by
            rw [expAdInl_trans, ← orthEquiv_mul, rot2_add]

/-- Every translation inner automorphism `expAdInl v` lies in `euclidean2InnerAutSet`. -/
theorem expAdInl_mem_euclidean2InnerAutSet (v : Fin 2 → ℝ) :
    expAdInl v ∈ euclidean2InnerAutSet := by
  refine ⟨v 0, v 1, 0, ?_⟩
  rw [← vec_fin_two_eq v, rot2_zero, orthEquiv_one]; rfl

/-- Every rotation automorphism `orthEquiv (rot2 θ)` lies in `euclidean2InnerAutSet`. -/
theorem orthEquiv_rot2_mem_euclidean2InnerAutSet (θ : ℝ) :
    orthEquiv (rot2 θ) ∈ euclidean2InnerAutSet :=
  ⟨0, 0, θ, by simp only [zero_smul, add_zero, expAdInl_zero]; rfl⟩

/-- Every `SO(2)` conjugation automorphism `orthEquiv Q` lies in `euclidean2InnerAutSet`. -/
theorem orthEquiv_mem_euclidean2InnerAutSet (Q : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    orthEquiv Q ∈ euclidean2InnerAutSet := by
  obtain ⟨θ, rfl⟩ := exists_rot2_eq_of_mem_specialOrthogonalGroup Q
  exact orthEquiv_rot2_mem_euclidean2InnerAutSet θ

/-- Every automorphism in `euclidean2InnerAutSet` preserves the `so (Fin 2) ℝ` component. -/
theorem right_eq_of_mem_euclidean2InnerAutSet
    {g : Euclidean (Fin 2) ℝ ≃ₗ⁅ℝ⁆ Euclidean (Fin 2) ℝ}
    (hg : g ∈ euclidean2InnerAutSet) (x : Euclidean (Fin 2) ℝ) :
    (g x).right = x.right := by
  obtain ⟨s, t, θ, rfl⟩ := hg
  simp only [LieEquiv.trans_apply, orthEquiv_right_fin_two, expAdInl_right]

private lemma rot2d_norm_arg (a b : ℝ) :
    Real.cos (⟨a, b⟩ : ℂ).arg * a + Real.sin (⟨a, b⟩ : ℂ).arg * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin (⟨a, b⟩ : ℂ).arg * a + Real.cos (⟨a, b⟩ : ℂ).arg * b = 0 := by
  set z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    simp [z, Complex.norm_def, Complex.normSq_apply, sq]
  by_cases hz : ‖z‖ = 0
  · have hz0 : z = 0 := norm_eq_zero.mp hz
    simp [show a = 0 from congrArg Complex.re hz0, show b = 0 from congrArg Complex.im hz0]
  · have hcos : Real.cos z.arg = a / ‖z‖ :=
      eq_div_of_mul_eq hz (by rw [mul_comm]; exact Complex.norm_mul_cos_arg z)
    have hsin : Real.sin z.arg = b / ‖z‖ :=
      eq_div_of_mul_eq hz (by rw [mul_comm]; exact Complex.norm_mul_sin_arg z)
    have hsq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hnorm, Real.sq_sqrt (by positivity)]
    exact ⟨by rw [← hnorm, hcos, hsin]; field_simp [hz]; linarith [hsq],
      by rw [hcos, hsin]; field_simp [hz]; ring⟩

private lemma rot2_mulVec_norm_arg (a b : ℝ) :
    (rot2 (⟨a, b⟩ : ℂ).arg : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![a, b] =
      ![Real.sqrt (a ^ 2 + b ^ 2), 0] := by
  obtain ⟨h1, h2⟩ := rot2d_norm_arg a b
  rw [rot2_mulVec]; ext i; fin_cases i
  · simpa using h1
  · simpa [neg_mul] using h2

private theorem rotGen_ne_zero : rotGen ℝ ≠ 0 := fun h ↦ by
  have h01 : (rotGen ℝ).right.val 0 1 = 0 := by rw [h]; rfl
  simp at h01

private theorem p0_ne_zero : p0 ℝ ≠ 0 := fun h ↦ by
  have h0 : (p0 ℝ).left 0 = 0 := by rw [h]; rfl
  simp at h0

/-- **Complete optimal 1D system theorem for `Euclidean (Fin 2) ℝ`**:
`{rotGen ℝ, p0 ℝ}` is an Ovsiannikov optimal one-dimensional system under
`euclidean2InnerAutSet`. -/
theorem isOptimalOneDimSystem_euclidean2 :
    _root_.LieAlgebra.IsOptimalOneDimSystem euclidean2InnerAutSet {rotGen ℝ, p0 ℝ} := by
  refine ⟨?_, fun x hx ↦ ?_, ?_⟩
  · rintro y (rfl | rfl) <;> [exact rotGen_ne_zero; exact p0_ne_zero]
  · set c : ℝ := x.right.val 0 1
    by_cases hc : c = 0
    · have hright0 : x.right = 0 := by
        rw [← (so2Equiv ℝ).apply_symm_apply x.right]; change so2Equiv ℝ c = 0; rw [hc, map_zero]
      set a := x.left 0; set b := x.left 1
      have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
        have hab : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h; push Not at h; apply hx
          ext1 <;> [ext i; exact hright0]
          fin_cases i <;> simp [a, b, h.1, h.2]
        rcases hab with ha | hb
        · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
        · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
      set θ : ℝ := (⟨a, b⟩ : ℂ).arg
      refine ⟨p0 ℝ, by simp, orthEquiv (rot2 θ), orthEquiv_rot2_mem_euclidean2InnerAutSet θ,
        Real.sqrt (a ^ 2 + b ^ 2), (Real.sqrt_pos.mpr hsq_pos).ne', ?_⟩
      ext1
      · have hxleft : x.left = ![a, b] := by ext i; fin_cases i <;> rfl
        rw [orthEquiv_left, hxleft, rot2_mulVec_norm_arg a b]; ext i; fin_cases i <;> simp
      · simp [orthEquiv_right_fin_two, hright0]
    · set s : ℝ := -x.left 1 / c; set t : ℝ := x.left 0 / c; set v : Fin 2 → ℝ := ![s, t]
      refine ⟨rotGen ℝ, by simp, expAdInl v, expAdInl_mem_euclidean2InnerAutSet v, c, hc, ?_⟩
      have hxright : x.right = c • jMat ℝ := by
        simpa [c] using ((so2Equiv ℝ).apply_symm_apply x.right).symm
      ext1
      · rw [expAdInl_left, hxright]
        ext i; fin_cases i <;> simp [v, s, t, hc]
      · simp [hxright]
  · rintro x (rfl | rfl) y (rfl | rfl) ⟨g, hg, c, hc, hgx⟩
    · rfl
    · have hr := congrArg (fun z : Euclidean (Fin 2) ℝ ↦ z.right.val 0 1) hgx
      rw [right_eq_of_mem_euclidean2InnerAutSet hg] at hr; simp at hr
    · have hr := congrArg (fun z : Euclidean (Fin 2) ℝ ↦ z.right.val 0 1) hgx
      rw [right_eq_of_mem_euclidean2InnerAutSet hg] at hr
      have h0 : c = 0 := by simpa using hr.symm
      exact False.elim (hc h0)
    · rfl

/-- **Optimal subalgebra system for `Euclidean (Fin 2) ℝ`**:
`{ℝ ∙ rotGen ℝ, ℝ ∙ p0 ℝ}` is an optimal system of one-dimensional subalgebras of
`Euclidean (Fin 2) ℝ` under `euclidean2InnerAutSet`. -/
theorem isOptimalSubalgebraSystem_euclidean2 :
    LieSubalgebra.IsOptimalSubalgebraSystem euclidean2InnerAutSet
      (_root_.LieAlgebra.oneDimSubalgebras ℝ (Euclidean (Fin 2) ℝ))
      {_root_.LieAlgebra.oneDimSubalgebra ℝ (rotGen ℝ),
        _root_.LieAlgebra.oneDimSubalgebra ℝ (p0 ℝ)} := by
  simpa [Set.image_pair] using
    isOptimalOneDimSystem_euclidean2.isOptimalSubalgebraSystem
      (isAutSubgroup_euclidean2InnerAutSet.refl_mem)

/-- **Negative sharpness witness (redundancy)**: `{rotGen ℝ, p0 ℝ, p1 ℝ}` is not an optimal
one-dimensional system of `Euclidean (Fin 2) ℝ`. -/
theorem not_isOptimalOneDimSystem_euclidean2_three :
    ¬ _root_.LieAlgebra.IsOptimalOneDimSystem euclidean2InnerAutSet
      {rotGen ℝ, p0 ℝ, p1 ℝ} := by
  intro hopt
  have hrot : orthEquiv (rot2 (Real.pi / 2)) (p1 ℝ) = (1 : ℝ) • p0 ℝ := by
    rw [orthEquiv_rot2_p1, Real.sin_pi_div_two, Real.cos_pi_div_two]; ext1 <;> simp
  have heq := hopt.2.2 (p1 ℝ) (by simp) (p0 ℝ) (by simp)
    ⟨orthEquiv (rot2 (Real.pi / 2)), orthEquiv_rot2_mem_euclidean2InnerAutSet _, 1, one_ne_zero,
      hrot⟩
  have h0 : (p1 ℝ).left 0 = (p0 ℝ).left 0 := by rw [heq]
  simp at h0

/-- **Negative sharpness witness (incompleteness, missing `p0 ℝ`)**: `{rotGen ℝ}` is not an
optimal one-dimensional system of `Euclidean (Fin 2) ℝ`. -/
theorem not_isOptimalOneDimSystem_euclidean2_singleton_rotGen :
    ¬ _root_.LieAlgebra.IsOptimalOneDimSystem euclidean2InnerAutSet {rotGen ℝ} := by
  intro hopt
  obtain ⟨y, hy, g, hg, c, hc, hgp⟩ := hopt.2.1 (p0 ℝ) p0_ne_zero
  rw [Set.mem_singleton_iff] at hy; subst hy
  have hr := congrArg (fun z : Euclidean (Fin 2) ℝ ↦ z.right.val 0 1) hgp
  rw [right_eq_of_mem_euclidean2InnerAutSet hg] at hr
  have h0 : c = 0 := by simpa using hr.symm
  exact hc h0

/-- **Negative sharpness witness (incompleteness, missing `rotGen ℝ`)**: `{p0 ℝ}` is not an
optimal one-dimensional system of `Euclidean (Fin 2) ℝ`. -/
theorem not_isOptimalOneDimSystem_euclidean2_singleton_p0 :
    ¬ _root_.LieAlgebra.IsOptimalOneDimSystem euclidean2InnerAutSet {p0 ℝ} := by
  intro hopt
  obtain ⟨y, hy, g, hg, c, _, hgr⟩ := hopt.2.1 (rotGen ℝ) rotGen_ne_zero
  rw [Set.mem_singleton_iff] at hy; subst hy
  have hr := congrArg (fun z : Euclidean (Fin 2) ℝ ↦ z.right.val 0 1) hgr
  rw [right_eq_of_mem_euclidean2InnerAutSet hg] at hr; simp at hr

end RealInnerAut

end Euclidean

end PaperLib.LieAlgebra
