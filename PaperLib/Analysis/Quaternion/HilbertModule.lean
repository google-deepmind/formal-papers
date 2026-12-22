module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Quaternion
import TauCeti.Analysis.Quaternion.Basic

/-!
# Quaternionic Hilbert Modules, Right-Linear Operators, and Real Hilbert Extensions

This module develops the operator-theoretic framework for right quaternionic Hilbert spaces
(real inner product spaces carrying an isometric right `ℍ`-module structure compatible with real
scalars), bounded right `ℍ`-linear operators, the canonical matrix-to-operator embedding on
`PiLp 2 (fun _ : ι ↦ ℍ)`, and the quaternionic extension `Quaternion.Extension X` of a real
Hilbert space `X`.

## Main declarations

* `Quaternion.hermitianInner`: the `ℍ`-valued Hermitian inner product recovered from the real
  inner product via `1, i, j, k` right-shifts, together with sesquilinearity, conjugate symmetry,
  Cauchy--Schwarz (`Quaternion.norm_hermitianInner_le`), and coordinate specialization on `PiLp 2`
  (`Quaternion.hermitianInner_piLp_eq`).
* `ContinuousLinearMap.IsQuatRightLinear`: predicate for bounded real-linear endomorphisms
  commuting with right multiplication by quaternions, closed under algebra operations and the
  Hilbert-space adjoint (`ContinuousLinearMap.IsQuatRightLinear.adjoint`).
* `Matrix.toQuatCLM`: canonical right-`ℍ`-linear operator action of `Matrix ι ι ℍ` on
  `PiLp 2 (fun _ : ι ↦ ℍ)`, preserving algebra structure and mapping conjugate transpose to the
  Hilbert-space adjoint (`Matrix.adjoint_toQuatCLM`).
* `Quaternion.Extension`: four-component quaternionic extension `X ⊕ X i ⊕ X j ⊕ X k` of a real
  Hilbert space `X`, equipped with its induced real Hilbert structure and isometric `(ℍ, ℍᵐᵒᵖ)`-
  bimodule structure.
* `Quaternion.leftMulCLM`, `Quaternion.Extension.adjoint_leftMulCLM`, and
  `ContinuousLinearMap.quatExtend`: bounded left-multiplication operators by quaternions and
  norm-preserving right-`ℍ`-linear extensions of real Hilbert-space operators.

## References

* K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius Inequalities*, arXiv:2608.00020
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MulOpposite Quaternion
open scoped InnerProduct InnerProductSpace Matrix Quaternion RightActions

/-! ### Quaternionic Hermitian inner product on right `ℍ`-Hilbert spaces -/

namespace Quaternion

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- The `ℍ`-valued Hermitian inner product on a real inner product space `E` carrying a right
`ℍ`-action, with real part `⟪x, y⟫_ℝ` and imaginary coordinates given by the real inner products
of `x <• i`, `x <• j`, `x <• k` against `y`. It is conjugate-linear in `x` and right `ℍ`-linear
in `y`. -/
def hermitianInner (x y : E) : ℍ :=
  ⟨⟪x, y⟫_ℝ, ⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), y⟫_ℝ, ⟪x <• (⟨0, 0, 1, 0⟩ : ℍ), y⟫_ℝ,
    ⟪x <• (⟨0, 0, 0, 1⟩ : ℍ), y⟫_ℝ⟩

/-- Definitional unfolding of `Quaternion.hermitianInner`. -/
theorem hermitianInner_def (x y : E) :
    hermitianInner x y =
      ⟨⟪x, y⟫_ℝ, ⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), y⟫_ℝ, ⟪x <• (⟨0, 0, 1, 0⟩ : ℍ), y⟫_ℝ,
        ⟪x <• (⟨0, 0, 0, 1⟩ : ℍ), y⟫_ℝ⟩ :=
  rfl

@[simp, grind =]
theorem re_hermitianInner (x y : E) : (hermitianInner x y).re = ⟪x, y⟫_ℝ :=
  rfl

@[simp, grind =]
theorem imI_hermitianInner (x y : E) :
    (hermitianInner x y).imI = ⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), y⟫_ℝ :=
  rfl

@[simp, grind =]
theorem imJ_hermitianInner (x y : E) :
    (hermitianInner x y).imJ = ⟪x <• (⟨0, 0, 1, 0⟩ : ℍ), y⟫_ℝ :=
  rfl

@[simp, grind =]
theorem imK_hermitianInner (x y : E) :
    (hermitianInner x y).imK = ⟪x <• (⟨0, 0, 0, 1⟩ : ℍ), y⟫_ℝ :=
  rfl

@[simp, grind =]
theorem hermitianInner_zero_left (y : E) : hermitianInner (0 : E) y = 0 := by
  ext <;> simp

@[simp, grind =]
theorem hermitianInner_zero_right (x : E) : hermitianInner x (0 : E) = 0 := by
  ext <;> simp

/-- Additivity of `Quaternion.hermitianInner` in its first argument. -/
theorem hermitianInner_add_left (x₁ x₂ y : E) :
    hermitianInner (x₁ + x₂) y = hermitianInner x₁ y + hermitianInner x₂ y := by
  ext <;> simp [smul_add, inner_add_left]

/-- Additivity of `Quaternion.hermitianInner` in its second argument. -/
theorem hermitianInner_add_right (x y₁ y₂ : E) :
    hermitianInner x (y₁ + y₂) = hermitianInner x y₁ + hermitianInner x y₂ := by
  ext <;> simp [inner_add_right]

@[simp, grind =]
theorem hermitianInner_neg_left (x y : E) : hermitianInner (-x) y = -hermitianInner x y := by
  ext <;> simp

@[simp, grind =]
theorem hermitianInner_neg_right (x y : E) : hermitianInner x (-y) = -hermitianInner x y := by
  ext <;> simp

/-- Subtraction in the first argument of `Quaternion.hermitianInner`. -/
theorem hermitianInner_sub_left (x₁ x₂ y : E) :
    hermitianInner (x₁ - x₂) y = hermitianInner x₁ y - hermitianInner x₂ y := by
  rw [sub_eq_add_neg, hermitianInner_add_left, hermitianInner_neg_left, ← sub_eq_add_neg]

/-- Subtraction in the second argument of `Quaternion.hermitianInner`. -/
theorem hermitianInner_sub_right (x y₁ y₂ : E) :
    hermitianInner x (y₁ - y₂) = hermitianInner x y₁ - hermitianInner x y₂ := by
  rw [sub_eq_add_neg, hermitianInner_add_right, hermitianInner_neg_right, ← sub_eq_add_neg]

@[simp, grind =]
theorem hermitianInner_smul_real_right (r : ℝ) (x y : E) :
    hermitianInner x (r • y) = r • hermitianInner x y := by
  ext <;> simp [real_inner_smul_right]

end Basic

section ScalarTower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E]

private lemma real_smul_op_smul_comm (r : ℝ) (q : ℍ) (x : E) :
    (r • x) <• q = r • (x <• q) := by
  have hr1 : (r : ℍ) = r • (1 : ℍ) := by ext <;> simp
  have hr : (r • x : E) = x <• (r : ℍ) := by
    rw [hr1, op_smul, smul_assoc, op_one, one_smul]
  rw [hr, smul_smul, ← op_mul, Quaternion.coe_mul_eq_smul, op_smul, smul_assoc]

@[simp, grind =]
theorem hermitianInner_smul_real_left (r : ℝ) (x y : E) :
    hermitianInner (r • x) y = r • hermitianInner x y := by
  ext <;> simp [real_smul_op_smul_comm, real_inner_smul_left]

/-- Riesz duality identity characterizing `Quaternion.hermitianInner`: its real inner product in
`ℍ` against any `q : ℍ` equals `⟪x <• q, y⟫_ℝ`. -/
theorem inner_hermitianInner_right (x y : E) (q : ℍ) :
    ⟪q, hermitianInner x y⟫_ℝ = ⟪x <• q, y⟫_ℝ := by
  have hq : q = q.re • (1 : ℍ) + q.imI • (⟨0, 1, 0, 0⟩ : ℍ) + q.imJ • (⟨0, 0, 1, 0⟩ : ℍ) +
      q.imK • (⟨0, 0, 0, 1⟩ : ℍ) := by
    ext <;> simp
  have hxq : x <• q = q.re • x + q.imI • (x <• (⟨0, 1, 0, 0⟩ : ℍ)) +
      q.imJ • (x <• (⟨0, 0, 1, 0⟩ : ℍ)) + q.imK • (x <• (⟨0, 0, 0, 1⟩ : ℍ)) := by
    conv_lhs => rw [hq]
    simp only [op_add, add_smul, op_smul, smul_assoc, op_one, one_smul]
  rw [hxq]
  simp only [Quaternion.inner_def, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, QuaternionAlgebra.re_mul, hermitianInner_def, inner_add_left,
    real_inner_smul_left]
  ring

@[simp, grind =]
theorem hermitianInner_op_smul_left (x y : E) (q : ℍ) :
    hermitianInner (x <• q) y = star q * hermitianInner x y := by
  refine ext_inner_left ℝ fun p ↦ ?_
  rw [inner_hermitianInner_right, smul_smul, ← op_mul, ← inner_hermitianInner_right]
  simp only [Quaternion.inner_def, star_mul, star_star, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

end ScalarTower

section NormSMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [NormSMulClass ℍᵐᵒᵖ E]

private lemma inner_op_smul_same (u v : E) (q : ℍ) :
    ⟪u <• q, v <• q⟫_ℝ = ‖q‖ ^ 2 * ⟪u, v⟫_ℝ := by
  have hnorm (z : E) : ‖z <• q‖ = ‖q‖ * ‖z‖ := by rw [norm_smul, norm_op]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v,
    ← smul_add, hnorm, hnorm, hnorm]
  ring

@[simp, grind =]
theorem hermitianInner_self (x : E) : hermitianInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
  rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one]
  ext <;> simp [TauCeti.inner_op_smul_self_left]

/-- The quaternion norm of `Quaternion.hermitianInner x x` equals `‖x‖ ^ 2`. -/
@[grind =]
theorem norm_hermitianInner_self (x : E) : ‖hermitianInner x x‖ = ‖x‖ ^ 2 := by
  rw [hermitianInner_self, Quaternion.norm_coe, Real.norm_of_nonneg (sq_nonneg ‖x‖)]

section FullHilbert

variable [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Adjointness of right quaternion multiplication with respect to the real inner product:
`⟪x <• q, y⟫_ℝ = ⟪x, y <• star q⟫_ℝ`. -/
theorem inner_op_smul_eq_inner_op_smul_star (x y : E) (q : ℍ) :
    ⟪x <• q, y⟫_ℝ = ⟪x, y <• star q⟫_ℝ := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq2 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hq)
  have hcoe : ((‖q‖ ^ 2 : ℝ) : ℍ) = (‖q‖ ^ 2) • (1 : ℍ) := by
    rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one]
  have hkey : ‖q‖ ^ 2 * ⟪x, y <• star q⟫_ℝ = ‖q‖ ^ 2 * ⟪x <• q, y⟫_ℝ := by
    calc
      ‖q‖ ^ 2 * ⟪x, y <• star q⟫_ℝ = ⟪x <• q, (y <• star q) <• q⟫_ℝ :=
        (inner_op_smul_same x (y <• star q) q).symm
      _ = ⟪x <• q, (‖q‖ ^ 2) • y⟫_ℝ := by
        rw [smul_smul, ← op_mul, star_mul_self, normSq_eq_norm_mul_self, ← sq, hcoe, op_smul,
          smul_assoc, op_one, one_smul]
      _ = ‖q‖ ^ 2 * ⟪x <• q, y⟫_ℝ := real_inner_smul_right _ _ _
  exact mul_left_cancel₀ hq2 hkey.symm

@[simp, grind =]
theorem star_hermitianInner (x y : E) : star (hermitianInner x y) = hermitianInner y x := by
  ext
  · rw [Quaternion.re_star, re_hermitianInner, re_hermitianInner, real_inner_comm]
  · rw [Quaternion.imI_star, imI_hermitianInner, imI_hermitianInner,
      inner_op_smul_eq_inner_op_smul_star]
    have hst : star (⟨0, 1, 0, 0⟩ : ℍ) = -⟨0, 1, 0, 0⟩ := by ext <;> simp
    rw [hst, op_neg, neg_smul, inner_neg_right, neg_neg, real_inner_comm]
  · rw [Quaternion.imJ_star, imJ_hermitianInner, imJ_hermitianInner,
      inner_op_smul_eq_inner_op_smul_star]
    have hst : star (⟨0, 0, 1, 0⟩ : ℍ) = -⟨0, 0, 1, 0⟩ := by ext <;> simp
    rw [hst, op_neg, neg_smul, inner_neg_right, neg_neg, real_inner_comm]
  · rw [Quaternion.imK_star, imK_hermitianInner, imK_hermitianInner,
      inner_op_smul_eq_inner_op_smul_star]
    have hst : star (⟨0, 0, 0, 1⟩ : ℍ) = -⟨0, 0, 0, 1⟩ := by ext <;> simp
    rw [hst, op_neg, neg_smul, inner_neg_right, neg_neg, real_inner_comm]

@[simp, grind =]
theorem hermitianInner_op_smul_right (x y : E) (q : ℍ) :
    hermitianInner x (y <• q) = hermitianInner x y * q := by
  rw [← star_star (hermitianInner x (y <• q)), star_hermitianInner, hermitianInner_op_smul_left,
    star_mul, star_star, star_hermitianInner]

/-- **Quaternionic Cauchy--Schwarz inequality** on any right `ℍ`-Hilbert space `E`:
`‖hermitianInner x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_hermitianInner_le (x y : E) : ‖hermitianInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  set h : ℍ := hermitianInner x y
  have hsq : ‖h‖ ^ 2 = ⟪x <• h, y⟫_ℝ := by
    rw [← re_hermitianInner, hermitianInner_op_smul_left, star_mul_self, re_coe,
      normSq_eq_norm_mul_self, sq]
  have hle : ‖h‖ ^ 2 ≤ ‖h‖ * (‖x‖ * ‖y‖) := by
    calc
      ‖h‖ ^ 2 = ⟪x <• h, y⟫_ℝ := hsq
      _ ≤ ‖x <• h‖ * ‖y‖ := real_inner_le_norm _ _
      _ = ‖h‖ * (‖x‖ * ‖y‖) := by rw [norm_smul, norm_op, mul_assoc]
  rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hhpos
  · rw [← hh0]
    positivity
  · exact le_of_mul_le_mul_left (by simpa [sq] using hle) hhpos

end FullHilbert

/-- Joint continuity of `Quaternion.hermitianInner` on `E × E`. -/
@[fun_prop]
theorem continuous_hermitianInner : Continuous fun p : E × E ↦ hermitianInner p.1 p.2 := by
  have heq : (fun p : E × E ↦ hermitianInner p.1 p.2) = fun p ↦
      ⟪p.1, p.2⟫_ℝ • (1 : ℍ) +
        ⟪p.1 <• (⟨0, 1, 0, 0⟩ : ℍ), p.2⟫_ℝ • (⟨0, 1, 0, 0⟩ : ℍ) +
        ⟪p.1 <• (⟨0, 0, 1, 0⟩ : ℍ), p.2⟫_ℝ • (⟨0, 0, 1, 0⟩ : ℍ) +
        ⟪p.1 <• (⟨0, 0, 0, 1⟩ : ℍ), p.2⟫_ℝ • (⟨0, 0, 0, 1⟩ : ℍ) := by
    funext p
    ext <;> simp
  rw [heq]
  exact ((((continuous_fst.inner (𝕜 := ℝ) continuous_snd).smul
      (continuous_const : Continuous fun _ : E × E ↦ (1 : ℍ))).add
    (((continuous_fst.const_smul (op (⟨0, 1, 0, 0⟩ : ℍ))).inner (𝕜 := ℝ) continuous_snd).smul
      (continuous_const : Continuous fun _ : E × E ↦ (⟨0, 1, 0, 0⟩ : ℍ)))).add
    (((continuous_fst.const_smul (op (⟨0, 0, 1, 0⟩ : ℍ))).inner (𝕜 := ℝ) continuous_snd).smul
      (continuous_const : Continuous fun _ : E × E ↦ (⟨0, 0, 1, 0⟩ : ℍ)))).add
    (((continuous_fst.const_smul (op (⟨0, 0, 0, 1⟩ : ℍ))).inner (𝕜 := ℝ) continuous_snd).smul
      (continuous_const : Continuous fun _ : E × E ↦ (⟨0, 0, 0, 1⟩ : ℍ)))

end NormSMul

/-- On `PiLp 2 (fun _ : ι ↦ ℍ)`, `Quaternion.hermitianInner x y` agrees with the standard
coordinatewise Hermitian dot product `∑ i, star (x i) * y i`. -/
theorem hermitianInner_piLp_eq {ι : Type*} [Fintype ι]
    (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    hermitianInner x y = ∑ i, star (x i) * y i := by
  refine ext_inner_left ℝ fun q ↦ ?_
  rw [inner_hermitianInner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, op_smul_eq_mul, Quaternion.inner_def, star_mul, star_star,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

end Quaternion

/-! ### Bounded right `ℍ`-linear operators -/

namespace ContinuousLinearMap

section Algebra

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- A bounded real-linear operator `T : E →L[ℝ] E` is **right `ℍ`-linear** if it commutes with
right scalar multiplication by quaternions: `T (x <• q) = T x <• q` for all `x : E` and `q : ℍ`. -/
def IsQuatRightLinear (T : E →L[ℝ] E) : Prop :=
  ∀ (x : E) (q : ℍ), T (x <• q) = T x <• q

/-- Definitional unfolding of `ContinuousLinearMap.IsQuatRightLinear`. -/
theorem isQuatRightLinear_def (T : E →L[ℝ] E) :
    T.IsQuatRightLinear ↔ ∀ (x : E) (q : ℍ), T (x <• q) = T x <• q :=
  Iff.rfl

@[simp, grind =]
theorem isQuatRightLinear_iff (T : E →L[ℝ] E) :
    T.IsQuatRightLinear ↔ ∀ (x : E) (q : ℍ), T (x <• q) = T x <• q :=
  Iff.rfl

/-- The zero operator is right `ℍ`-linear. -/
theorem isQuatRightLinear_zero : (0 : E →L[ℝ] E).IsQuatRightLinear :=
  fun _ _ ↦ by simp

/-- The identity operator `1 : E →L[ℝ] E` is right `ℍ`-linear. -/
theorem isQuatRightLinear_one : (1 : E →L[ℝ] E).IsQuatRightLinear :=
  fun _ _ ↦ rfl

/-- Right `ℍ`-linearity is preserved under addition. -/
theorem IsQuatRightLinear.add {S T : E →L[ℝ] E}
    (hS : S.IsQuatRightLinear) (hT : T.IsQuatRightLinear) :
    (S + T).IsQuatRightLinear :=
  fun x q ↦ by rw [add_apply, hS x q, hT x q, ← smul_add, add_apply]

/-- Right `ℍ`-linearity is preserved under negation. -/
theorem IsQuatRightLinear.neg {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    (-T).IsQuatRightLinear :=
  fun x q ↦ by rw [neg_apply, hT x q, ← smul_neg, neg_apply]

/-- Right `ℍ`-linearity is preserved under subtraction. -/
theorem IsQuatRightLinear.sub {S T : E →L[ℝ] E}
    (hS : S.IsQuatRightLinear) (hT : T.IsQuatRightLinear) :
    (S - T).IsQuatRightLinear :=
  fun x q ↦ by rw [sub_apply, hS x q, hT x q, ← smul_sub, sub_apply]

/-- Right `ℍ`-linearity is preserved under composition. -/
theorem IsQuatRightLinear.comp {S T : E →L[ℝ] E}
    (hS : S.IsQuatRightLinear) (hT : T.IsQuatRightLinear) :
    (S ∘L T).IsQuatRightLinear :=
  fun x q ↦ by rw [comp_apply, hT x q, hS (T x) q, comp_apply]

/-- Right `ℍ`-linearity is preserved under real scalar multiplication. -/
theorem IsQuatRightLinear.smul [IsScalarTower ℝ ℍᵐᵒᵖ E] {T : E →L[ℝ] E}
    (hT : T.IsQuatRightLinear) (r : ℝ) :
    (r • T).IsQuatRightLinear := by
  intro x q
  have hr1 : (r : ℍ) = r • (1 : ℍ) := by ext <;> simp
  have hcomm : (r • T x) <• q = r • (T x <• q) := by
    have hr : (r • T x : E) = T x <• (r : ℍ) := by
      rw [hr1, op_smul, smul_assoc, op_one, one_smul]
    rw [hr, smul_smul, ← op_mul, Quaternion.coe_mul_eq_smul, op_smul, smul_assoc]
  rw [smul_apply, hT x q, smul_apply, hcomm]

end Algebra

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

/-- The real Hilbert-space adjoint `T†` of a right `ℍ`-linear operator `T` is also right
`ℍ`-linear. -/
theorem IsQuatRightLinear.adjoint {T : E →L[ℝ] E} (hT : T.IsQuatRightLinear) :
    (T†).IsQuatRightLinear := by
  intro x q
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, Quaternion.inner_op_smul_eq_inner_op_smul_star, ← hT y (star q),
    ← adjoint_inner_left, ← Quaternion.inner_op_smul_eq_inner_op_smul_star]

/-- For a right `ℍ`-linear operator `T`, the Hilbert-space adjoint `T†` is the adjoint with
respect to `Quaternion.hermitianInner`: `hermitianInner ((T†) x) y = hermitianInner x (T y)`. -/
theorem IsQuatRightLinear.hermitianInner_adjoint_left {T : E →L[ℝ] E}
    (hT : T.IsQuatRightLinear) (x y : E) :
    Quaternion.hermitianInner ((T†) x) y = Quaternion.hermitianInner x (T y) := by
  refine ext_inner_left ℝ fun q ↦ ?_
  rw [Quaternion.inner_hermitianInner_right, Quaternion.inner_hermitianInner_right,
    ← hT.adjoint x q, adjoint_inner_left]

/-- Symmetric form of `hermitianInner_adjoint_left`: for right `ℍ`-linear `T`,
`hermitianInner (T x) y = hermitianInner x ((T†) y)`. -/
theorem IsQuatRightLinear.hermitianInner_adjoint_right {T : E →L[ℝ] E}
    (hT : T.IsQuatRightLinear) (x y : E) :
    Quaternion.hermitianInner (T x) y = Quaternion.hermitianInner x ((T†) y) := by
  simpa using hT.adjoint.hermitianInner_adjoint_left x y

end Adjoint

end ContinuousLinearMap

/-! ### Matrix-to-operator embedding on `PiLp 2 (fun _ : ι ↦ ℍ)` -/

namespace Matrix

section ToQuatCLM

variable {ι : Type*} [Fintype ι]

/-- The bounded right `ℍ`-linear operator `x ↦ A *ᵥ x` on `PiLp 2 (fun _ : ι ↦ ℍ)` induced by a
quaternionic matrix `A : Matrix ι ι ℍ`. -/
noncomputable def toQuatCLM (A : Matrix ι ι ℍ) :
    (PiLp 2 fun _ : ι ↦ ℍ) →L[ℝ] PiLp 2 fun _ : ι ↦ ℍ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul] }
    (Real.sqrt (∑ i : ι, (∑ j : ι, ‖A i j‖) ^ 2)) fun x ↦ by
      set C : ℝ := Real.sqrt (∑ i : ι, (∑ j : ι, ‖A i j‖) ^ 2)
      have hC0 : 0 ≤ C := Real.sqrt_nonneg _
      have hsq : ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : PiLp 2 fun _ : ι ↦ ℍ)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : ‖(A *ᵥ x.ofLp) i‖ ≤ (∑ j : ι, ‖A i j‖) * ‖x‖ := by
          calc
            ‖(A *ᵥ x.ofLp) i‖ = ‖∑ j : ι, A i j * x j‖ := rfl
            _ ≤ ∑ j : ι, ‖A i j * x j‖ := norm_sum_le _ _
            _ ≤ ∑ j : ι, ‖A i j‖ * ‖x‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
            _ = (∑ j : ι, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        calc
          ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : PiLp 2 fun _ : ι ↦ ℍ) i‖ ^ 2 =
              ‖(A *ᵥ x.ofLp) i‖ ^ 2 := rfl
          _ ≤ ((∑ j : ι, ‖A i j‖) * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcoord 2
          _ = (∑ j : ι, ‖A i j‖) ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      exact le_of_sq_le_sq hsq (mul_nonneg hC0 (norm_nonneg x))

/-- Unfolding formula for `Matrix.toQuatCLM` on vectors. -/
theorem toQuatCLM_def (A : Matrix ι ι ℍ) (x : PiLp 2 fun _ : ι ↦ ℍ) :
    A.toQuatCLM x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  rfl

@[simp, grind =]
theorem toQuatCLM_apply (A : Matrix ι ι ℍ) (x : PiLp 2 fun _ : ι ↦ ℍ) :
    A.toQuatCLM x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  rfl

/-- Every matrix operator `A.toQuatCLM` is right `ℍ`-linear. -/
theorem isQuatRightLinear_toQuatCLM (A : Matrix ι ι ℍ) : A.toQuatCLM.IsQuatRightLinear := by
  intro x q
  ext i : 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

@[simp, grind =]
theorem toQuatCLM_zero : (0 : Matrix ι ι ℍ).toQuatCLM = 0 := by
  ext x i : 2
  simp

@[simp, grind =]
theorem toQuatCLM_one [DecidableEq ι] : (1 : Matrix ι ι ℍ).toQuatCLM = 1 := by
  ext x i : 2
  simp

/-- `Matrix.toQuatCLM` preserves matrix addition. -/
theorem toQuatCLM_add (A B : Matrix ι ι ℍ) : (A + B).toQuatCLM = A.toQuatCLM + B.toQuatCLM := by
  ext x i : 2
  simp [Matrix.add_mulVec]

/-- `Matrix.toQuatCLM` preserves matrix negation. -/
@[simp, grind =]
theorem toQuatCLM_neg (A : Matrix ι ι ℍ) : (-A).toQuatCLM = -A.toQuatCLM := by
  ext x i : 2
  simp [Matrix.neg_mulVec]

/-- `Matrix.toQuatCLM` preserves matrix subtraction. -/
theorem toQuatCLM_sub (A B : Matrix ι ι ℍ) : (A - B).toQuatCLM = A.toQuatCLM - B.toQuatCLM := by
  ext x i : 2
  simp [Matrix.sub_mulVec]

/-- `Matrix.toQuatCLM` turns matrix multiplication into operator composition. -/
theorem toQuatCLM_mul (A B : Matrix ι ι ℍ) : (A * B).toQuatCLM = A.toQuatCLM ∘L B.toQuatCLM := by
  ext x i : 2
  simp [Matrix.mulVec_mulVec]

/-- `Matrix.toQuatCLM` commutes with real scalar multiplication. -/
theorem toQuatCLM_smul_real (r : ℝ) (A : Matrix ι ι ℍ) : (r • A).toQuatCLM = r • A.toQuatCLM := by
  ext x i : 2
  simp [Matrix.smul_mulVec]

/-- Hermitian adjointness of `Matrix.toQuatCLM`:
`hermitianInner x (A.toQuatCLM y) = hermitianInner (Aᴴ.toQuatCLM x) y`. -/
theorem hermitianInner_toQuatCLM (A : Matrix ι ι ℍ) (x y : PiLp 2 fun _ : ι ↦ ℍ) :
    Quaternion.hermitianInner x (A.toQuatCLM y) =
      Quaternion.hermitianInner (Aᴴ.toQuatCLM x) y := by
  rw [Quaternion.hermitianInner_piLp_eq, Quaternion.hermitianInner_piLp_eq]
  simp only [toQuatCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, conjTranspose_apply,
    Finset.mul_sum, star_sum, Finset.sum_mul, star_mul, star_star, mul_assoc]
  exact Finset.sum_comm

/-- The Hilbert-space adjoint of `A.toQuatCLM` is the operator of the conjugate transpose `Aᴴ`. -/
@[simp, grind =]
theorem adjoint_toQuatCLM (A : Matrix ι ι ℍ) : (A.toQuatCLM)† = Aᴴ.toQuatCLM := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← Quaternion.re_hermitianInner,
    ← Quaternion.re_hermitianInner, ← hermitianInner_toQuatCLM, Quaternion.re_hermitianInner,
    real_inner_comm]

/-- The matrix-to-operator embedding `Matrix.toQuatCLM` is injective. -/
theorem toQuatCLM_injective : Function.Injective (toQuatCLM (ι := ι)) := by
  classical
  intro A B hAB
  ext i j : 1
  have h := congrFun (congrArg WithLp.ofLp
    (DFunLike.congr_fun hAB (WithLp.toLp 2 (Pi.single j 1)))) i
  simpa [toQuatCLM_apply] using h

/-- `A.toQuatCLM` is self-adjoint if and only if `A` is a quaternionic Hermitian matrix. -/
@[simp, grind =]
theorem toQuatCLM_isSelfAdjoint_iff (A : Matrix ι ι ℍ) :
    IsSelfAdjoint A.toQuatCLM ↔ A.IsHermitian := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_toQuatCLM,
    toQuatCLM_injective.eq_iff, Matrix.IsHermitian]

end ToQuatCLM

end Matrix

/-! ### Quaternionic extension `Quaternion.Extension X` of a real Hilbert space -/

namespace Quaternion

/-- The four-component **quaternionic extension** `X ⊕ X i ⊕ X j ⊕ X k` of a real vector or
Hilbert space `X`, equipped with commuting left and right `ℍ`-module actions. -/
@[ext]
structure Extension (X : Type*) where
  /-- Real (`1`) component in `X`. -/
  re : X
  /-- First imaginary (`i`) component in `X`. -/
  imI : X
  /-- Second imaginary (`j`) component in `X`. -/
  imJ : X
  /-- Third imaginary (`k`) component in `X`. -/
  imK : X

namespace Extension

section AddCommGroup

variable {X : Type*} [AddCommGroup X]

/-- Zero vector in `Quaternion.Extension X`. -/
instance : Zero (Extension X) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition on `Quaternion.Extension X`. -/
instance : Add (Extension X) :=
  ⟨fun u v ↦ ⟨u.re + v.re, u.imI + v.imI, u.imJ + v.imJ, u.imK + v.imK⟩⟩

/-- Componentwise negation on `Quaternion.Extension X`. -/
instance : Neg (Extension X) :=
  ⟨fun u ↦ ⟨-u.re, -u.imI, -u.imJ, -u.imK⟩⟩

/-- Componentwise subtraction on `Quaternion.Extension X`. -/
instance : Sub (Extension X) :=
  ⟨fun u v ↦ ⟨u.re - v.re, u.imI - v.imI, u.imJ - v.imJ, u.imK - v.imK⟩⟩

/-- Natural-number scalar multiplication on `Quaternion.Extension X`. -/
instance : SMul ℕ (Extension X) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.imI, n • u.imJ, n • u.imK⟩⟩

/-- Integer scalar multiplication on `Quaternion.Extension X`. -/
instance : SMul ℤ (Extension X) :=
  ⟨fun n u ↦ ⟨n • u.re, n • u.imI, n • u.imJ, n • u.imK⟩⟩

@[simp] theorem zero_re : (0 : Extension X).re = 0 := rfl

@[simp] theorem zero_imI : (0 : Extension X).imI = 0 := rfl

@[simp] theorem zero_imJ : (0 : Extension X).imJ = 0 := rfl

@[simp] theorem zero_imK : (0 : Extension X).imK = 0 := rfl

@[simp] theorem add_re (u v : Extension X) : (u + v).re = u.re + v.re := rfl

@[simp] theorem add_imI (u v : Extension X) : (u + v).imI = u.imI + v.imI := rfl

@[simp] theorem add_imJ (u v : Extension X) : (u + v).imJ = u.imJ + v.imJ := rfl

@[simp] theorem add_imK (u v : Extension X) : (u + v).imK = u.imK + v.imK := rfl

@[simp] theorem neg_re (u : Extension X) : (-u).re = -u.re := rfl

@[simp] theorem neg_imI (u : Extension X) : (-u).imI = -u.imI := rfl

@[simp] theorem neg_imJ (u : Extension X) : (-u).imJ = -u.imJ := rfl

@[simp] theorem neg_imK (u : Extension X) : (-u).imK = -u.imK := rfl

@[simp] theorem sub_re (u v : Extension X) : (u - v).re = u.re - v.re := rfl

@[simp] theorem sub_imI (u v : Extension X) : (u - v).imI = u.imI - v.imI := rfl

@[simp] theorem sub_imJ (u v : Extension X) : (u - v).imJ = u.imJ - v.imJ := rfl

@[simp] theorem sub_imK (u v : Extension X) : (u - v).imK = u.imK - v.imK := rfl

/-- Componentwise additive commutative group structure on `Quaternion.Extension X`. -/
instance : AddCommGroup (Extension X) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n u := n • u
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul n u := n • u
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

end AddCommGroup

section Bimodule

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Componentwise real scalar multiplication on `Quaternion.Extension X`. -/
instance : SMul ℝ (Extension X) :=
  ⟨fun r u ↦ ⟨r • u.re, r • u.imI, r • u.imJ, r • u.imK⟩⟩

@[simp] theorem real_smul_re (r : ℝ) (u : Extension X) : (r • u).re = r • u.re := rfl

@[simp] theorem real_smul_imI (r : ℝ) (u : Extension X) : (r • u).imI = r • u.imI := rfl

@[simp] theorem real_smul_imJ (r : ℝ) (u : Extension X) : (r • u).imJ = r • u.imJ := rfl

@[simp] theorem real_smul_imK (r : ℝ) (u : Extension X) : (r • u).imK = r • u.imK := rfl

/-- Real vector space structure on `Quaternion.Extension X`. -/
instance : Module ℝ (Extension X) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Left quaternion multiplication `q • u` on `Quaternion.Extension X`. -/
instance : SMul ℍ (Extension X) where
  smul q u :=
    ⟨q.re • u.re - q.imI • u.imI - q.imJ • u.imJ - q.imK • u.imK,
      q.re • u.imI + q.imI • u.re + q.imJ • u.imK - q.imK • u.imJ,
      q.re • u.imJ - q.imI • u.imK + q.imJ • u.re + q.imK • u.imI,
      q.re • u.imK + q.imI • u.imJ - q.imJ • u.imI + q.imK • u.re⟩

/-- Right quaternion multiplication `u <• q` (`op q • u`) on `Quaternion.Extension X`. -/
instance : SMul ℍᵐᵒᵖ (Extension X) where
  smul q u :=
    let p := unop q
    ⟨p.re • u.re - p.imI • u.imI - p.imJ • u.imJ - p.imK • u.imK,
      p.imI • u.re + p.re • u.imI + p.imK • u.imJ - p.imJ • u.imK,
      p.imJ • u.re - p.imK • u.imI + p.re • u.imJ + p.imI • u.imK,
      p.imK • u.re + p.imJ • u.imI - p.imI • u.imJ + p.re • u.imK⟩

@[simp]
theorem quat_smul_re (q : ℍ) (u : Extension X) :
    (q • u).re = q.re • u.re - q.imI • u.imI - q.imJ • u.imJ - q.imK • u.imK := rfl

@[simp]
theorem quat_smul_imI (q : ℍ) (u : Extension X) :
    (q • u).imI = q.re • u.imI + q.imI • u.re + q.imJ • u.imK - q.imK • u.imJ := rfl

@[simp]
theorem quat_smul_imJ (q : ℍ) (u : Extension X) :
    (q • u).imJ = q.re • u.imJ - q.imI • u.imK + q.imJ • u.re + q.imK • u.imI := rfl

@[simp]
theorem quat_smul_imK (q : ℍ) (u : Extension X) :
    (q • u).imK = q.re • u.imK + q.imI • u.imJ - q.imJ • u.imI + q.imK • u.re := rfl

@[simp]
theorem op_smul_re (q : ℍ) (u : Extension X) :
    (u <• q).re = q.re • u.re - q.imI • u.imI - q.imJ • u.imJ - q.imK • u.imK := rfl

@[simp]
theorem op_smul_imI (q : ℍ) (u : Extension X) :
    (u <• q).imI = q.imI • u.re + q.re • u.imI + q.imK • u.imJ - q.imJ • u.imK := rfl

@[simp]
theorem op_smul_imJ (q : ℍ) (u : Extension X) :
    (u <• q).imJ = q.imJ • u.re - q.imK • u.imI + q.re • u.imJ + q.imI • u.imK := rfl

@[simp]
theorem op_smul_imK (q : ℍ) (u : Extension X) :
    (u <• q).imK = q.imK • u.re + q.imJ • u.imI - q.imI • u.imJ + q.re • u.imK := rfl

/-- Left `ℍ`-module structure on `Quaternion.Extension X`. -/
instance : Module ℍ (Extension X) where
  one_smul _ := by ext <;> simp
  mul_smul p q u := by
    ext <;> simp only [quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, neg_one_mul, zero_mul, add_zero, neg_neg] <;> module
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by
    ext <;> simp only [quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
      add_re, add_imI, add_imJ, add_imK] <;> module
  add_smul _ _ _ := by
    ext <;> simp only [quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
      add_re, add_imI, add_imJ, add_imK, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add] <;> module
  zero_smul _ := by ext <;> simp

/-- Right `ℍ`-module (`Module ℍᵐᵒᵖ`) structure on `Quaternion.Extension X`. -/
instance : Module ℍᵐᵒᵖ (Extension X) where
  one_smul u := by
    ext
    · exact (op_smul_re 1 u).trans (by simp)
    · exact (op_smul_imI 1 u).trans (by simp)
    · exact (op_smul_imJ 1 u).trans (by simp)
    · exact (op_smul_imK 1 u).trans (by simp)
  mul_smul p q u := by
    rw [← op_unop p, ← op_unop q, ← op_mul]
    ext <;> simp only [op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, neg_one_mul, zero_mul, add_zero, neg_neg] <;> module
  smul_zero q := by
    ext
    · exact (op_smul_re (unop q) 0).trans (by simp)
    · exact (op_smul_imI (unop q) 0).trans (by simp)
    · exact (op_smul_imJ (unop q) 0).trans (by simp)
    · exact (op_smul_imK (unop q) 0).trans (by simp)
  smul_add q u v := by
    rw [← op_unop q]
    ext <;> simp only [op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK,
      add_re, add_imI, add_imJ, add_imK] <;> module
  add_smul p q u := by
    rw [← op_unop p, ← op_unop q, ← op_add]
    ext <;> simp only [op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK,
      add_re, add_imI, add_imJ, add_imK, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add] <;> module
  zero_smul u := by
    ext
    · exact (op_smul_re 0 u).trans (by simp)
    · exact (op_smul_imI 0 u).trans (by simp)
    · exact (op_smul_imJ 0 u).trans (by simp)
    · exact (op_smul_imK 0 u).trans (by simp)

/-- Compatibility of real and left quaternionic scalar multiplication on
`Quaternion.Extension X`. -/
instance : IsScalarTower ℝ ℍ (Extension X) where
  smul_assoc r q u := by
    ext <;> simp only [quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
      real_smul_re, real_smul_imI, real_smul_imJ, real_smul_imK,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;> module

/-- Compatibility of real and right quaternionic scalar multiplication on
`Quaternion.Extension X`. -/
instance : IsScalarTower ℝ ℍᵐᵒᵖ (Extension X) where
  smul_assoc r q u := by
    rw [← op_unop q, ← op_smul]
    ext <;> simp only [op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK,
      real_smul_re, real_smul_imI, real_smul_imJ, real_smul_imK,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;> module

/-- Left and right quaternionic multiplications commute on `Quaternion.Extension X` by
associativity of quaternion multiplication. -/
instance : SMulCommClass ℍ ℍᵐᵒᵖ (Extension X) where
  smul_comm p q u := by
    rw [← op_unop q]
    ext <;> simp only [quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
      op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK] <;> module

end Bimodule

section NormedHilbert

variable {X : Type*} [NormedAddCommGroup X]

/-- Canonical additive equivalence embedding `Quaternion.Extension X` into
`PiLp 2 (Fin 4 → X)`. -/
def toPiLp : Extension X →+ PiLp 2 (fun _ : Fin 4 ↦ X) where
  toFun u := WithLp.toLp 2 ![u.re, u.imI, u.imJ, u.imK]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

/-- Injectivity of `Quaternion.Extension.toPiLp`. -/
theorem toPiLp_injective : Function.Injective (toPiLp (X := X)) := by
  intro u v h
  ext
  · exact congrFun (congrArg WithLp.ofLp h) 0
  · exact congrFun (congrArg WithLp.ofLp h) 1
  · exact congrFun (congrArg WithLp.ofLp h) 2
  · exact congrFun (congrArg WithLp.ofLp h) 3

/-- Euclidean `ℓ²`-sum `NormedAddCommGroup` on `Quaternion.Extension X` extending its
componentwise `AddCommGroup` structure without definitional diamonds. -/
noncomputable instance : NormedAddCommGroup (Extension X) where
  toAddCommGroup := inferInstance
  norm u := ‖toPiLp u‖
  dist u v := dist (toPiLp u) (toPiLp v)
  dist_eq u v := by
    change dist (toPiLp u) (toPiLp v) = ‖toPiLp (-u + v)‖
    rw [show -u + v = -(u - v) by abel, map_neg, norm_neg, map_sub, dist_eq_norm]
  dist_self u := dist_self (toPiLp u)
  dist_comm u v := dist_comm (toPiLp u) (toPiLp v)
  dist_triangle u v w := dist_triangle (toPiLp u) (toPiLp v) (toPiLp w)
  eq_of_dist_eq_zero h := toPiLp_injective (eq_of_dist_eq_zero h)

/-- Squared norm decomposition on `Quaternion.Extension X`:
`‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.imI‖ ^ 2 + ‖u.imJ‖ ^ 2 + ‖u.imK‖ ^ 2`. -/
theorem norm_sq_eq (u : Extension X) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.imI‖ ^ 2 + ‖u.imJ‖ ^ 2 + ‖u.imK‖ ^ 2 := by
  change ‖toPiLp u‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  rfl

/-- `Quaternion.Extension X` is complete whenever `X` is complete. -/
instance [CompleteSpace X] : CompleteSpace (Extension X) := by
  let e : Extension X ≃ᵢ PiLp 2 (fun _ : Fin 4 ↦ X) :=
    { toFun := toPiLp
      invFun := fun w ↦ ⟨w 0, w 1, w 2, w 3⟩
      left_inv := fun u ↦ by ext <;> rfl
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact e.completeSpace

/-- Normed real vector space structure on `Quaternion.Extension X`. -/
noncomputable instance [NormedSpace ℝ X] : NormedSpace ℝ (Extension X) where
  toModule := inferInstance
  norm_smul_le r u := by
    have hsq : ‖r • u‖ ^ 2 = (‖r‖ * ‖u‖) ^ 2 := by
      rw [norm_sq_eq, mul_pow, norm_sq_eq]
      simp only [real_smul_re, real_smul_imI, real_smul_imJ, real_smul_imK, norm_smul]
      ring
    exact le_of_sq_le_sq hsq.le (mul_nonneg (norm_nonneg r) (norm_nonneg u))

section InnerProduct

variable [InnerProductSpace ℝ X]

/-- Real inner product on `Quaternion.Extension X` given by the sum of the four component inner
products. -/
instance : Inner ℝ (Extension X) where
  inner u v := ⟪u.re, v.re⟫_ℝ + ⟪u.imI, v.imI⟫_ℝ + ⟪u.imJ, v.imJ⟫_ℝ + ⟪u.imK, v.imK⟫_ℝ

@[simp, grind =]
theorem inner_apply (u v : Extension X) :
    ⟪u, v⟫_ℝ = ⟪u.re, v.re⟫_ℝ + ⟪u.imI, v.imI⟫_ℝ + ⟪u.imJ, v.imJ⟫_ℝ + ⟪u.imK, v.imK⟫_ℝ :=
  rfl

/-- Real Hilbert-space structure on `Quaternion.Extension X`. -/
noncomputable instance : InnerProductSpace ℝ (Extension X) where
  toNormedSpace := inferInstance
  norm_sq_eq_re_inner u := by
    simp only [RCLike.re_to_real, inner_apply, real_inner_self_eq_norm_sq, norm_sq_eq]
  conj_inner_symm u v := by
    simp only [conj_trivial, inner_apply, real_inner_comm]
  add_left u v w := by
    simp only [inner_apply, add_re, add_imI, add_imJ, add_imK, inner_add_left]
    ring
  smul_left u v r := by
    simp only [conj_trivial, inner_apply, real_smul_re, real_smul_imI, real_smul_imJ,
      real_smul_imK, real_inner_smul_left]
    ring

private lemma inner_quat_smul_left (q : ℍ) (u v : Extension X) :
    ⟪q • u, v⟫_ℝ = ⟪u, star q • v⟫_ℝ := by
  simp only [inner_apply, quat_smul_re, quat_smul_imI, quat_smul_imJ, quat_smul_imK,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, neg_smul, inner_neg_right]
  ring

private lemma inner_quat_op_smul_left (q : ℍ) (u v : Extension X) :
    ⟪u <• q, v⟫_ℝ = ⟪u, v <• star q⟫_ℝ := by
  simp only [inner_apply, op_smul_re, op_smul_imI, op_smul_imJ, op_smul_imK,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, neg_smul, inner_neg_right]
  ring

/-- Exact norm multiplicativity `‖q • u‖ = ‖q‖ * ‖u‖` for left quaternion multiplication on
`Quaternion.Extension X`. -/
noncomputable instance : NormSMulClass ℍ (Extension X) where
  norm_smul q u := by
    have hcoe : ((‖q‖ ^ 2 : ℝ) : ℍ) = (‖q‖ ^ 2) • (1 : ℍ) := by
      rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one]
    have hsq : ‖q • u‖ ^ 2 = (‖q‖ * ‖u‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_quat_smul_left, smul_smul, star_mul_self,
        normSq_eq_norm_mul_self, ← sq, hcoe, smul_assoc, one_smul, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg q) (norm_nonneg u))).1 hsq

/-- Exact norm multiplicativity `‖op q • u‖ = ‖op q‖ * ‖u‖` for right quaternion multiplication
on `Quaternion.Extension X`. -/
noncomputable instance : NormSMulClass ℍᵐᵒᵖ (Extension X) where
  norm_smul q u := by
    change ‖u <• unop q‖ = ‖q‖ * ‖u‖
    rw [← norm_unop]
    have hcoe : ((‖unop q‖ ^ 2 : ℝ) : ℍ) = (‖unop q‖ ^ 2) • (1 : ℍ) := by
      rw [← Quaternion.algebraMap_def, Algebra.algebraMap_eq_smul_one]
    have hsq : ‖u <• unop q‖ ^ 2 = (‖unop q‖ * ‖u‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_quat_op_smul_left, smul_smul, ← op_mul,
        self_mul_star, normSq_eq_norm_mul_self, ← sq, hcoe, op_smul, smul_assoc, op_one, one_smul,
        real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg u))).1 hsq

end InnerProduct

end NormedHilbert

end Extension

/-! ### Left-multiplication operators and extended real operators -/

section LeftMulCLM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍ E]
  [IsScalarTower ℝ ℍ E] [NormSMulClass ℍ E]

/-- Bounded real-linear left-multiplication operator `x ↦ q • x` on a normed left `ℍ`-module
`E`. -/
noncomputable def leftMulCLM (q : ℍ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ q • x
      map_add' := smul_add q
      map_smul' := fun r x ↦ by
        have hr : r • x = (r • (1 : ℍ)) • x := by rw [smul_assoc, one_smul]
        rw [RingHom.id_apply, hr, ← mul_smul, mul_smul_comm, mul_one, smul_assoc] }
    ‖q‖ fun x ↦ (norm_smul q x).le

/-- Unfolding formula for `Quaternion.leftMulCLM`. -/
theorem leftMulCLM_def (q : ℍ) (x : E) : leftMulCLM q x = q • x :=
  rfl

@[simp, grind =]
theorem leftMulCLM_apply (q : ℍ) (x : E) : leftMulCLM q x = q • x :=
  rfl

/-- Left multiplication by `q : ℍ` is right `ℍ`-linear whenever left and right `ℍ`-actions
commute (`[SMulCommClass ℍ ℍᵐᵒᵖ E]`). -/
theorem isQuatRightLinear_leftMulCLM [Module ℍᵐᵒᵖ E] [SMulCommClass ℍ ℍᵐᵒᵖ E] (q : ℍ) :
    (leftMulCLM q : E →L[ℝ] E).IsQuatRightLinear :=
  fun x p ↦ smul_comm q (op p) x

@[simp, grind =]
theorem leftMulCLM_zero : (leftMulCLM 0 : E →L[ℝ] E) = 0 := by
  ext x
  simp

@[simp, grind =]
theorem leftMulCLM_one : (leftMulCLM 1 : E →L[ℝ] E) = 1 := by
  ext x
  simp

/-- `Quaternion.leftMulCLM` preserves quaternion addition. -/
theorem leftMulCLM_add (p q : ℍ) :
    (leftMulCLM (p + q) : E →L[ℝ] E) = leftMulCLM p + leftMulCLM q := by
  ext x
  simp [add_smul]

/-- `Quaternion.leftMulCLM` turns quaternion multiplication into operator composition. -/
theorem leftMulCLM_mul (p q : ℍ) :
    (leftMulCLM (p * q) : E →L[ℝ] E) = leftMulCLM p ∘L leftMulCLM q := by
  ext x
  simp [mul_smul]

end LeftMulCLM

namespace Extension

/-- On `Quaternion.Extension X`, the Hilbert-space adjoint of `Quaternion.leftMulCLM q` is left
multiplication by the conjugate quaternion `star q`. -/
@[simp, grind =]
theorem adjoint_leftMulCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (q : ℍ) :
    (Quaternion.leftMulCLM q : Extension X →L[ℝ] Extension X)† =
      Quaternion.leftMulCLM (star q) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, Quaternion.leftMulCLM_apply,
    Quaternion.leftMulCLM_apply, Extension.inner_quat_smul_left, star_star, real_inner_comm]

end Extension

end Quaternion

namespace ContinuousLinearMap

section QuatExtend

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Componentwise quaternionic extension
`A.quatExtend : Quaternion.Extension X →L[ℝ] Quaternion.Extension X` of a bounded real-linear
operator `A : X →L[ℝ] X`. -/
noncomputable def quatExtend (A : X →L[ℝ] X) :
    Quaternion.Extension X →L[ℝ] Quaternion.Extension X :=
  LinearMap.mkContinuous
    { toFun := fun u : Quaternion.Extension X ↦
        (⟨A u.re, A u.imI, A u.imJ, A u.imK⟩ : Quaternion.Extension X)
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun r u ↦ by ext <;> simp }
    ‖A‖ fun u ↦ by
      have hsq : ‖(⟨A u.re, A u.imI, A u.imJ, A u.imK⟩ : Quaternion.Extension X)‖ ^ 2 ≤
          (‖A‖ * ‖u‖) ^ 2 := by
        rw [Quaternion.Extension.norm_sq_eq, mul_pow, Quaternion.Extension.norm_sq_eq]
        dsimp only
        have h1 : ‖A u.re‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u.re‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u.re) 2
        have h2 : ‖A u.imI‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u.imI‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u.imI) 2
        have h3 : ‖A u.imJ‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u.imJ‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u.imJ) 2
        have h4 : ‖A u.imK‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u.imK‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u.imK) 2
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg u))

/-- Unfolding formula for `ContinuousLinearMap.quatExtend`. -/
theorem quatExtend_def (A : X →L[ℝ] X) (u : Quaternion.Extension X) :
    A.quatExtend u = ⟨A u.re, A u.imI, A u.imJ, A u.imK⟩ :=
  rfl

@[simp, grind =]
theorem re_quatExtend_apply (A : X →L[ℝ] X) (u : Quaternion.Extension X) :
    (A.quatExtend u).re = A u.re :=
  rfl

@[simp, grind =]
theorem imI_quatExtend_apply (A : X →L[ℝ] X) (u : Quaternion.Extension X) :
    (A.quatExtend u).imI = A u.imI :=
  rfl

@[simp, grind =]
theorem imJ_quatExtend_apply (A : X →L[ℝ] X) (u : Quaternion.Extension X) :
    (A.quatExtend u).imJ = A u.imJ :=
  rfl

@[simp, grind =]
theorem imK_quatExtend_apply (A : X →L[ℝ] X) (u : Quaternion.Extension X) :
    (A.quatExtend u).imK = A u.imK :=
  rfl

@[simp, grind =]
theorem quatExtend_zero : (0 : X →L[ℝ] X).quatExtend = 0 := by
  ext u <;> simp

@[simp, grind =]
theorem quatExtend_one : (1 : X →L[ℝ] X).quatExtend = 1 := by
  ext u <;> simp

/-- `ContinuousLinearMap.quatExtend` preserves operator addition. -/
theorem quatExtend_add (A B : X →L[ℝ] X) : (A + B).quatExtend = A.quatExtend + B.quatExtend := by
  ext u <;> simp

/-- `ContinuousLinearMap.quatExtend` preserves operator negation. -/
@[simp, grind =]
theorem quatExtend_neg (A : X →L[ℝ] X) : (-A).quatExtend = -A.quatExtend := by
  ext u <;> simp

/-- `ContinuousLinearMap.quatExtend` preserves operator subtraction. -/
theorem quatExtend_sub (A B : X →L[ℝ] X) : (A - B).quatExtend = A.quatExtend - B.quatExtend := by
  ext u <;> simp

/-- `ContinuousLinearMap.quatExtend` preserves real scalar multiplication. -/
theorem quatExtend_smul (r : ℝ) (A : X →L[ℝ] X) : (r • A).quatExtend = r • A.quatExtend := by
  ext u <;> simp

/-- `ContinuousLinearMap.quatExtend` preserves operator composition. -/
theorem quatExtend_comp (A B : X →L[ℝ] X) :
    (A ∘L B).quatExtend = A.quatExtend ∘L B.quatExtend := by
  ext u <;> simp

/-- Every extended real operator `A.quatExtend` is right `ℍ`-linear on
`Quaternion.Extension X`. -/
theorem isQuatRightLinear_quatExtend (A : X →L[ℝ] X) : A.quatExtend.IsQuatRightLinear := by
  intro u q
  ext <;> simp

/-- Quaternionic extension preserves the operator norm: `‖A.quatExtend‖ = ‖A‖`. -/
@[simp, grind =]
theorem norm_quatExtend (A : X →L[ℝ] X) : ‖A.quatExtend‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  · refine A.opNorm_le_bound (norm_nonneg A.quatExtend) fun x ↦ ?_
    let ux : Quaternion.Extension X := ⟨x, 0, 0, 0⟩
    have hux : ‖ux‖ = ‖x‖ := by
      have hsq : ‖ux‖ ^ 2 = ‖x‖ ^ 2 := by simp [ux, Quaternion.Extension.norm_sq_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hAx : ‖A.quatExtend ux‖ = ‖A x‖ := by
      have hsq : ‖A.quatExtend ux‖ ^ 2 = ‖A x‖ ^ 2 := by
        simp [ux, Quaternion.Extension.norm_sq_eq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    simpa [hux, hAx] using A.quatExtend.le_opNorm ux

end QuatExtend

/-- `A.quatExtend` commutes with left quaternion multiplication `Quaternion.leftMulCLM q`. -/
theorem quatExtend_comp_leftMulCLM {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →L[ℝ] X) (q : ℍ) :
    Quaternion.leftMulCLM q ∘L A.quatExtend = A.quatExtend ∘L Quaternion.leftMulCLM q := by
  ext u <;> simp

section QuatExtendAdjoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Quaternionic extension commutes with taking the Hilbert-space adjoint:
`(A.quatExtend)† = (A†).quatExtend`. -/
@[simp, grind =]
theorem adjoint_quatExtend (A : X →L[ℝ] X) : (A.quatExtend)† = (A†).quatExtend := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- `A.quatExtend` is self-adjoint if and only if `A` is self-adjoint. -/
@[simp, grind =]
theorem isSelfAdjoint_quatExtend_iff (A : X →L[ℝ] X) :
    IsSelfAdjoint A.quatExtend ↔ IsSelfAdjoint A := by
  simp only [isSelfAdjoint_iff, star_eq_adjoint, adjoint_quatExtend]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ congrArg quatExtend h⟩
  simpa using congrArg Quaternion.Extension.re (DFunLike.congr_fun h ⟨x, 0, 0, 0⟩)

end QuatExtendAdjoint

end ContinuousLinearMap
