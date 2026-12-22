/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Jordan.QuadraticOperator
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Jordan–Banach Algebras, JB-Algebras, Quadratic Operators, and Closed Jordan Subalgebras

Foundational theory of non-unital and unital Jordan–Banach algebras over `𝕜 ∈ {ℝ, ℂ}` and real
$JB$-algebras, unifying power-associativity, bounded Jordan multiplication and triple/quadratic
operators, closed Jordan subalgebras, Neumann-series Jordan invertibility, and single-generated
associative subalgebras (Alfsen–Shultz, *Geometry of State Spaces of Operator Algebras*, Chapter 1;
Hanche-Olsen–Størmer, *Jordan Operator Algebras*, Chapter 3). All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CommJordan.NonUnitalJordanBanachAlgebra`, `PaperLib.CommJordan.JordanBanachAlgebra`:
  complete normed commutative Jordan algebras over `𝕜` (`[RCLike 𝕜]`) with submultiplicative
  Jordan product `‖a * b‖ ≤ ‖a‖ * ‖b‖` (without requiring `‖(1 : A)‖ ≤ 1` in the unital class).
* `PaperLib.CommJordan.NonUnitalJBAlgebra`, `PaperLib.CommJordan.JBAlgebra`: real Jordan–Banach
  algebras satisfying the $C^*$-square identity `‖a * a‖ = ‖a‖ ^ 2` and positivity-norm
  inequality `‖a * a‖ ≤ ‖a * a + b * b‖`.
* `PaperLib.CommJordan.jordanTriple`, `PaperLib.CommJordan.jordanTripleMidLM`: normalized Jordan
  triple product $\{x, y, z\} = (x \circ y) \circ z + (y \circ z) \circ x - (x \circ z) \circ y$.
* `PaperLib.JordanBanach.mulLeftCLM`, `PaperLib.JordanBanach.mulCLM`,
  `PaperLib.JordanBanach.quadOpCLM`, `PaperLib.JordanBanach.jordanTripleMidCLM`,
  `PaperLib.CommJordan.quadOpCLM`, `PaperLib.CommJordan.quadOpCLE`: continuous linear and
  bilinear Jordan operators and bounded quadratic inverses $U_a^{-1} = U_{a^{-1}}$.
* `PaperLib.CommJordan.ClosedJordanSubalgebra`, `PaperLib.CommJordan.ClosedJordanSubalgebra.adjoin`,
  `PaperLib.CommJordan.ClosedJordanSubalgebra.adjoinTwo`,
  `PaperLib.CommJordan.singleGenSubalgebra`: closed unital Jordan subalgebras and closed
  single-generated associative subalgebras.
* `PaperLib.CommJordan.instJBAlgebraReal`, `PaperLib.CommJordan.instJBAlgebraSelfAdjoint`,
  `PaperLib.JordanBanach.instJordanBanachAlgebraComplex`,
  `PaperLib.JordanBanach.jordanBanachAlgebraComplexReal`: concrete scalar and $C^*$-self-adjoint
  instances.

## Main results

* `PaperLib.JordanBanach.isPowerAssociative`, `PaperLib.JordanBanach.continuous_mul`,
  `PaperLib.JordanBanach.norm_rightMulPow_le`, `PaperLib.JordanBanach.norm_unitalMulPow_le_of_pos`,
  `PaperLib.JordanBanach.norm_unitalMulPow_le`, `PaperLib.JordanBanach.norm_quadOp_le_three`,
  `PaperLib.JordanBanach.norm_jordanTriple_le`: power-associativity, joint continuity of Jordan
  multiplication, power norm bounds, and elementary quadratic/triple operator bounds.
* `PaperLib.CommJordan.JBAlgebra.norm_one_le`, `PaperLib.CommJordan.JBAlgebra.norm_one`,
  `PaperLib.CommJordan.jb_norm_one`, `PaperLib.CommJordan.jb_continuous_mul`: unit-norm and
  continuity consequences in JB-algebras.
* `PaperLib.CommJordan.isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self`,
  `PaperLib.CommJordan.isJordanInvertible_one_sub_of_norm_lt_one`,
  `PaperLib.CommJordan.singleGenSubalgebra_mul_assoc`, `PaperLib.CommJordan.norm_one_sub_sq_le_one`,
  `PaperLib.CommJordan.isJordanInvertible_one_add_sq`: Jordan inverse characterization, Neumann
  series invertibility, associativity of single-generated subalgebras, Alfsen–Shultz Lemma 1.6, and
  invertibility of $1 + x^2$.
* `PaperLib.JordanBanach.not_jbAlgebra_norm_mul_self_le_add_complex`: witness separating real
  Jordan–Banach algebras from JB-algebras.

## References

* E. M. Alfsen and F. W. Shultz, *Geometry of State Spaces of Operator Algebras*, Birkhäuser, 2003,
  Chapter 1 (Lemmas 1.6, 1.23, 1.24). DOI: `10.1007/978-1-4612-0019-2`.
* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Pitman, 1984, Chapter 3.
* E. M. Alfsen, F. W. Shultz, and E. Størmer, "A Gelfand–Neumark theorem for Jordan algebras",
  *Advances in Mathematics* **28** (1978), 11–56. DOI: `10.1016/0001-8708(78)90044-0`.
* J. D. Maitland Wright, "Jordan $C^*$-algebras", *Michigan Mathematical Journal* **24** (1977),
  291–302. DOI: `10.1307/mmj/1029001946`.
* K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004. DOI: `10.1007/b97489`.
* Amir Ghasem Ghazanfari, Somayeh Malekinejad, *An extension of the weighted geometric mean in
  unital $JB$-algebras*, arXiv:2306.06685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib

namespace CommJordan

/-! ### 1. Jordan–Banach and JB-Algebra Typeclasses -/

/-- A non-unital Jordan–Banach algebra over `𝕜 ∈ {ℝ, ℂ}`: a complete normed space endowed with
a commutative `𝕜`-bilinear Jordan multiplication satisfying `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
class NonUnitalJordanBanachAlgebra (𝕜 A : Type*) [RCLike 𝕜] extends
    NormedAddCommGroup A, CompleteSpace A, NormedSpace 𝕜 A, NonUnitalNonAssocCommRing A,
    SMulCommClass 𝕜 A A, IsScalarTower 𝕜 A A, IsCommJordan A where
  /-- Submultiplicativity of the norm with respect to Jordan multiplication. -/
  norm_mul_le : ∀ a b : A, ‖a * b‖ ≤ ‖a‖ * ‖b‖

/-- A unital Jordan–Banach algebra over `𝕜 ∈ {ℝ, ℂ}`: a complete normed space endowed with a
unital commutative `𝕜`-bilinear Jordan multiplication satisfying `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
class JordanBanachAlgebra (𝕜 A : Type*) [RCLike 𝕜] extends
    NormedAddCommGroup A, CompleteSpace A, NormedSpace 𝕜 A, NonAssocCommRing A,
    SMulCommClass 𝕜 A A, IsScalarTower 𝕜 A A, IsCommJordan A where
  /-- Submultiplicativity of the norm with respect to Jordan multiplication. -/
  norm_mul_le : ∀ a b : A, ‖a * b‖ ≤ ‖a‖ * ‖b‖

/-- Every unital Jordan–Banach algebra is a non-unital Jordan–Banach algebra. -/
instance (priority := 100) JordanBanachAlgebra.toNonUnitalJordanBanachAlgebra
    (𝕜 A : Type*) [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A] :
    NonUnitalJordanBanachAlgebra 𝕜 A where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le := JordanBanachAlgebra.norm_mul_le

/-- A non-unital JB-algebra: a real non-unital Jordan–Banach algebra satisfying the $C^*$-square
norm identity `‖a * a‖ = ‖a‖ ^ 2` and `‖a * a‖ ≤ ‖a * a + b * b‖`. -/
class NonUnitalJBAlgebra (A : Type*) extends NonUnitalJordanBanachAlgebra ℝ A where
  /-- Square norm identity `‖a * a‖ = ‖a‖ ^ 2`. -/
  norm_mul_self : ∀ a : A, ‖a * a‖ = ‖a‖ ^ 2
  /-- Positivity-norm compatibility `‖a * a‖ ≤ ‖a * a + b * b‖`. -/
  norm_mul_self_le_add : ∀ a b : A, ‖a * a‖ ≤ ‖a * a + b * b‖

/-- A unital JB-algebra: a real unital Jordan–Banach algebra satisfying `‖a * a‖ = ‖a‖ ^ 2` and
`‖a * a‖ ≤ ‖a * a + b * b‖`. -/
class JBAlgebra (A : Type*) extends JordanBanachAlgebra ℝ A where
  /-- Square norm identity `‖a * a‖ = ‖a‖ ^ 2`. -/
  norm_mul_self : ∀ a : A, ‖a * a‖ = ‖a‖ ^ 2
  /-- Positivity-norm compatibility `‖a * a‖ ≤ ‖a * a + b * b‖`. -/
  norm_mul_self_le_add : ∀ a b : A, ‖a * a‖ ≤ ‖a * a + b * b‖

/-- Every unital JB-algebra is a non-unital JB-algebra. -/
instance (priority := 100) JBAlgebra.toNonUnitalJBAlgebra (A : Type*) [JBAlgebra A] :
    NonUnitalJBAlgebra A where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le := JordanBanachAlgebra.norm_mul_le
  norm_mul_self := JBAlgebra.norm_mul_self
  norm_mul_self_le_add := JBAlgebra.norm_mul_self_le_add

end CommJordan

/-! ### 2. Power-Associativity, Norm Bounds, and Continuous Operators -/

namespace JordanBanach

open _root_.PaperLib.CommJordan

section NonUnital

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]

/-- Every non-unital Jordan–Banach algebra over `𝕜 ∈ {ℝ, ℂ}` is power-associative. -/
theorem isPowerAssociative : IsPowerAssociative A := by
  let _inst2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  exact _root_.CommJordan.isPowerAssociative 𝕜

variable {𝕜}

/-- Submultiplicativity of Jordan multiplication in a non-unital Jordan–Banach algebra. -/
theorem norm_mul_le' (a b : A) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  NonUnitalJordanBanachAlgebra.norm_mul_le a b

/-- Norm bound `‖a * a‖ ≤ ‖a‖ ^ 2` for Jordan squares. -/
theorem norm_mul_self_le (a : A) : ‖a * a‖ ≤ ‖a‖ ^ 2 := by
  simpa only [sq] using norm_mul_le' a a

/-- Norm bound `‖rightMulPow a n‖ ≤ ‖a‖ ^ (n + 1)` for positive iterated Jordan powers. -/
theorem norm_rightMulPow_le (a : A) (n : ℕ) : ‖rightMulPow a n‖ ≤ ‖a‖ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rightMulPow_succ, pow_succ']
    exact (norm_mul_le' a (rightMulPow a n)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg a))

end NonUnital

section Unital

variable {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Norm bound `‖unitalMulPow a n‖ ≤ ‖a‖ ^ n` for every positive exponent `n`. -/
theorem norm_unitalMulPow_le_of_pos (a : A) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow a n‖ ≤ ‖a‖ ^ n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    rw [unitalMulPow_succ]
    exact norm_rightMulPow_le a k

/-- Norm bound `‖unitalMulPow a n‖ ≤ ‖a‖ ^ n` for all `n : ℕ` when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_unitalMulPow_le (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖unitalMulPow a n‖ ≤ ‖a‖ ^ n := by
  cases n with
  | zero => simpa only [unitalMulPow_zero, pow_zero] using h1
  | succ k => exact norm_unitalMulPow_le_of_pos a k.succ_pos

/-- Product law `unitalMulPow a (m + n) = unitalMulPow a m * unitalMulPow a n` in any unital
Jordan–Banach algebra. -/
theorem unitalMulPow_add (a : A) (m n : ℕ) :
    unitalMulPow a (m + n) = unitalMulPow a m * unitalMulPow a n := by
  let _instPA : IsPowerAssociative A := isPowerAssociative 𝕜
  exact _root_.unitalMulPow_add a m n

/-- Commutativity `unitalMulPow a m * unitalMulPow a n = unitalMulPow a n * unitalMulPow a m` in
any unital Jordan–Banach algebra. -/
theorem unitalMulPow_mul_comm (a : A) (m n : ℕ) :
    unitalMulPow a m * unitalMulPow a n = unitalMulPow a n * unitalMulPow a m :=
  mul_comm _ _

/-- Associativity of single-element powers:
`(unitalMulPow a m * unitalMulPow a n) * unitalMulPow a k =
unitalMulPow a m * (unitalMulPow a n * unitalMulPow a k)`. -/
theorem unitalMulPow_mul_assoc (a : A) (m n k : ℕ) :
    unitalMulPow a m * unitalMulPow a n * unitalMulPow a k =
      unitalMulPow a m * (unitalMulPow a n * unitalMulPow a k) := by
  simp only [← unitalMulPow_add, add_assoc]

end Unital

section ContinuousOps

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]

/-- Left Jordan multiplication by `a` as a continuous `𝕜`-linear operator `A →L[𝕜] A`. -/
@[expose] def mulLeftCLM (a : A) : A →L[𝕜] A :=
  (LinearMap.mulLeft 𝕜 a).mkContinuous ‖a‖ fun x ↦ by
    simpa only [LinearMap.mulLeft_apply] using norm_mul_le' a x

/-- Definitional formula for `JordanBanach.mulLeftCLM`. -/
theorem mulLeftCLM_def (a : A) :
    mulLeftCLM 𝕜 a =
      (LinearMap.mulLeft 𝕜 a).mkContinuous ‖a‖ fun x ↦ norm_mul_le' a x := rfl

@[simp, grind =]
theorem mulLeftCLM_apply (a b : A) : mulLeftCLM 𝕜 a b = a * b := rfl

/-- Operator norm bound `‖mulLeftCLM 𝕜 a‖ ≤ ‖a‖`. -/
theorem norm_mulLeftCLM_le (a : A) : ‖mulLeftCLM 𝕜 a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

/-- Jordan multiplication on `A` as a continuous `𝕜`-bilinear operator `A →L[𝕜] A →L[𝕜] A`. -/
@[expose] def mulCLM : A →L[𝕜] A →L[𝕜] A :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun a b ↦ a * b) add_mul smul_mul_assoc mul_add mul_smul_comm) 1
    fun a b ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using norm_mul_le' a b

/-- Definitional formula for `JordanBanach.mulCLM`. -/
theorem mulCLM_def :
    ((mulCLM 𝕜 (A := A) : A →L[𝕜] A →L[𝕜] A) : A → A →L[𝕜] A) = mulLeftCLM 𝕜 := by
  ext a b; rfl

@[simp, grind =]
theorem mulCLM_apply (a b : A) : mulCLM 𝕜 a b = a * b := rfl

/-- Operator norm bound `‖(mulCLM 𝕜 : A →L[𝕜] A →L[𝕜] A)‖ ≤ 1`. -/
theorem norm_mulCLM_le : ‖(mulCLM 𝕜 : A →L[𝕜] A →L[𝕜] A)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Jordan multiplication on a non-unital Jordan–Banach algebra is jointly continuous. -/
theorem continuous_mul : Continuous (fun p : A × A ↦ p.1 * p.2) :=
  (mulCLM 𝕜 (A := A)).isBoundedBilinearMap.continuous

/-- Continuity structure `ContinuousMul A` derived from `NonUnitalJordanBanachAlgebra 𝕜 A`. -/
theorem continuousMul : ContinuousMul A :=
  ⟨continuous_mul 𝕜⟩

/-- McCrimmon's quadratic operator `_root_.CommJordan.quadOp 𝕜 a` as a continuous `𝕜`-linear map
`A →L[𝕜] A`. -/
@[expose] def quadOpCLM (a : A) : A →L[𝕜] A :=
  (_root_.CommJordan.quadOp 𝕜 a).mkContinuous (3 * ‖a‖ ^ 2) fun b ↦ by
    rw [_root_.CommJordan.quadOp_apply]
    have hsmul : ‖(2 : 𝕜) • (a * (a * b))‖ ≤ 2 * ‖a‖ ^ 2 * ‖b‖ := by
      rw [norm_smul, RCLike.norm_ofNat]
      calc
        2 * ‖a * (a * b)‖ ≤ 2 * (‖a‖ * ‖a * b‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le' a (a * b)) (by positivity)
        _ ≤ 2 * (‖a‖ * (‖a‖ * ‖b‖)) := by gcongr; exact norm_mul_le' a b
        _ = 2 * ‖a‖ ^ 2 * ‖b‖ := by ring
    have hsq : ‖a * a * b‖ ≤ ‖a‖ ^ 2 * ‖b‖ := by
      calc
        ‖a * a * b‖ ≤ ‖a * a‖ * ‖b‖ := norm_mul_le' _ _
        _ ≤ ‖a‖ ^ 2 * ‖b‖ := by gcongr; exact norm_mul_self_le a
    calc
      ‖(2 : 𝕜) • (a * (a * b)) - a * a * b‖ ≤ ‖(2 : 𝕜) • (a * (a * b))‖ + ‖a * a * b‖ :=
        norm_sub_le _ _
      _ ≤ 2 * ‖a‖ ^ 2 * ‖b‖ + ‖a‖ ^ 2 * ‖b‖ := add_le_add hsmul hsq
      _ = 3 * ‖a‖ ^ 2 * ‖b‖ := by ring

/-- Definitional formula for `JordanBanach.quadOpCLM`. -/
theorem quadOpCLM_def (a : A) :
    (quadOpCLM 𝕜 a : A → A) = _root_.CommJordan.quadOp 𝕜 a := rfl

@[simp, grind =]
theorem quadOpCLM_apply (a b : A) :
    quadOpCLM 𝕜 a b = _root_.CommJordan.quadOp 𝕜 a b := rfl

/-- Elementary operator norm bound `‖quadOpCLM 𝕜 a‖ ≤ 3 * ‖a‖ ^ 2` valid in any non-unital
Jordan–Banach algebra. -/
theorem norm_quadOpCLM_le (a : A) : ‖quadOpCLM 𝕜 a‖ ≤ 3 * ‖a‖ ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Elementary pointwise norm bound `‖_root_.CommJordan.quadOp 𝕜 a b‖ ≤ 3 * ‖a‖ ^ 2 * ‖b‖`. -/
theorem norm_quadOp_le_three (a b : A) :
    ‖_root_.CommJordan.quadOp 𝕜 a b‖ ≤ 3 * ‖a‖ ^ 2 * ‖b‖ := by
  calc
    ‖_root_.CommJordan.quadOp 𝕜 a b‖ = ‖quadOpCLM 𝕜 a b‖ := rfl
    _ ≤ ‖quadOpCLM 𝕜 a‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 3 * ‖a‖ ^ 2 * ‖b‖ := mul_le_mul_of_nonneg_right (norm_quadOpCLM_le 𝕜 a) (norm_nonneg b)

end ContinuousOps

end JordanBanach

/-! ### 3. Normalized Jordan Triple Product and JB-Algebra Norm Properties -/

namespace CommJordan

section Triple

variable {J : Type*} [NonUnitalNonAssocCommRing J]

/-- Normalized Jordan triple product
$\{x, y, z\} \coloneqq (x \circ y) \circ z + (y \circ z) \circ x - (x \circ z) \circ y$,
matching the convention $\{x, y, x\} = U_x(y)$ used in JB-algebra analysis (note that
`_root_.CommJordan.triple R x y z` equals `(2 : R) • jordanTriple x y z`). -/
@[expose] def jordanTriple (x y z : J) : J := x * y * z + y * z * x - x * z * y

/-- Definitional formula for `CommJordan.jordanTriple`. -/
theorem jordanTriple_def (x y z : J) :
    jordanTriple x y z = x * y * z + y * z * x - x * z * y := rfl

@[simp, grind =]
theorem jordanTriple_apply (x y z : J) :
    jordanTriple x y z = x * y * z + y * z * x - x * z * y := rfl

/-- Outer symmetry `{x, y, z} = {z, y, x}` of the normalized Jordan triple product. -/
theorem jordanTriple_comm (x y z : J) :
    jordanTriple x y z = jordanTriple z y x := by
  simp only [jordanTriple_apply, mul_comm z y, mul_comm z x, mul_comm y x]
  abel

/-- Specialization `{x, y, x} = _root_.CommJordan.quadOp R x y` at matching outer arguments. -/
theorem jordanTriple_self (R : Type*) [CommRing R] [Module R J] [SMulCommClass R J J] (x y : J) :
    jordanTriple x y x = _root_.CommJordan.quadOp R x y := by
  simp only [jordanTriple_apply, _root_.CommJordan.quadOp_apply, two_smul, mul_comm y x,
    mul_comm (x * y) x]

/-- Rewriting `_root_.CommJordan.quadOp R x y` into the normalized triple `{x, y, x}`. -/
theorem quadOp_eq_jordanTriple (R : Type*) [CommRing R] [Module R J] [SMulCommClass R J J]
    (x y : J) : _root_.CommJordan.quadOp R x y = jordanTriple x y x :=
  (jordanTriple_self R x y).symm

/-- Relation `triple R x y z = (2 : R) • jordanTriple x y z` between the two triple conventions. -/
theorem triple_eq_two_smul_jordanTriple (R : Type*) [CommRing R] [Module R J]
    [SMulCommClass R J J] (x y z : J) :
    _root_.CommJordan.triple R x y z = (2 : R) • jordanTriple x y z := by
  simp only [_root_.CommJordan.triple_apply, jordanTriple_apply, mul_comm y z]

/-- Relation `jordanTriple x y z = (2 : 𝕜)⁻¹ • triple 𝕜 x y z` over fields where `2 ≠ 0`. -/
theorem jordanTriple_eq_half_triple (𝕜 : Type*) [Field 𝕜] [Invertible (2 : 𝕜)]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] (x y z : J) :
    jordanTriple x y z = (2 : 𝕜)⁻¹ • _root_.CommJordan.triple 𝕜 x y z := by
  rw [triple_eq_two_smul_jordanTriple, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

/-- In a unital algebra, `{1, 1, 1} = 1`. -/
theorem jordanTriple_one_one {A : Type*} [NonAssocCommRing A] :
    jordanTriple (1 : A) 1 1 = 1 := by
  simp [jordanTriple_apply]

/-- Linear-in-middle map `y ↦ jordanTriple x y z`. -/
@[expose] def jordanTripleMidLM (R : Type*) [CommRing R] [Module R J] [SMulCommClass R J J]
    (x z : J) : J →ₗ[R] J where
  toFun y := jordanTriple x y z
  map_add' y₁ y₂ := by
    simp only [jordanTriple_apply, mul_add, add_mul]; abel
  map_smul' r y := by
    have : IsScalarTower R J J := ⟨fun c a b ↦ by
      simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
    simp only [jordanTriple_apply, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]; module

@[simp, grind =]
theorem jordanTripleMidLM_apply (R : Type*) [CommRing R] [Module R J] [SMulCommClass R J J]
    (x y z : J) : jordanTripleMidLM R x z y = jordanTriple x y z := rfl

end Triple

end CommJordan

namespace JordanBanach

open _root_.PaperLib.CommJordan

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [NonUnitalJordanBanachAlgebra 𝕜 A]

/-- Continuous linear map `y ↦ jordanTriple x y z` on any non-unital Jordan–Banach algebra. -/
@[expose] def jordanTripleMidCLM (x z : A) : A →L[𝕜] A :=
  (jordanTripleMidLM 𝕜 x z).mkContinuous (3 * ‖x‖ * ‖z‖) fun y ↦ by
    rw [jordanTripleMidLM_apply, jordanTriple_apply]
    have h1 : ‖x * y * z‖ ≤ ‖x‖ * ‖z‖ * ‖y‖ := by
      calc
        ‖x * y * z‖ ≤ ‖x * y‖ * ‖z‖ := norm_mul_le' _ _
        _ ≤ (‖x‖ * ‖y‖) * ‖z‖ := mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _)
        _ = ‖x‖ * ‖z‖ * ‖y‖ := by ring
    have h2 : ‖y * z * x‖ ≤ ‖x‖ * ‖z‖ * ‖y‖ := by
      calc
        ‖y * z * x‖ ≤ ‖y * z‖ * ‖x‖ := norm_mul_le' _ _
        _ ≤ (‖y‖ * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _)
        _ = ‖x‖ * ‖z‖ * ‖y‖ := by ring
    have h3 : ‖x * z * y‖ ≤ ‖x‖ * ‖z‖ * ‖y‖ := by
      calc
        ‖x * z * y‖ ≤ ‖x * z‖ * ‖y‖ := norm_mul_le' _ _
        _ ≤ (‖x‖ * ‖z‖) * ‖y‖ := mul_le_mul_of_nonneg_right (norm_mul_le' _ _) (norm_nonneg _)
        _ = ‖x‖ * ‖z‖ * ‖y‖ := by ring
    calc
      ‖x * y * z + y * z * x - x * z * y‖ ≤ ‖x * y * z + y * z * x‖ + ‖x * z * y‖ :=
        norm_sub_le _ _
      _ ≤ (‖x * y * z‖ + ‖y * z * x‖) + ‖x * z * y‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖x‖ * ‖z‖ * ‖y‖ + ‖x‖ * ‖z‖ * ‖y‖) + ‖x‖ * ‖z‖ * ‖y‖ := by gcongr
      _ = 3 * ‖x‖ * ‖z‖ * ‖y‖ := by ring

/-- Definitional formula for `JordanBanach.jordanTripleMidCLM`. -/
theorem jordanTripleMidCLM_def (x z : A) :
    (jordanTripleMidCLM 𝕜 x z : A → A) = fun y ↦ jordanTriple x y z := rfl

@[simp, grind =]
theorem jordanTripleMidCLM_apply (x y z : A) :
    jordanTripleMidCLM 𝕜 x z y = jordanTriple x y z := rfl

/-- Elementary norm bound `‖CommJordan.jordanTriple x y z‖ ≤ 3 * ‖x‖ * ‖z‖ * ‖y‖`. -/
theorem norm_jordanTriple_le (x y z : A) :
    ‖jordanTriple x y z‖ ≤ 3 * ‖x‖ * ‖z‖ * ‖y‖ := by
  have hnorm : ‖jordanTripleMidCLM 𝕜 x z‖ ≤ 3 * ‖x‖ * ‖z‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  calc
    ‖jordanTriple x y z‖ = ‖jordanTripleMidCLM 𝕜 x z y‖ := rfl
    _ ≤ ‖jordanTripleMidCLM 𝕜 x z‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 3 * ‖x‖ * ‖z‖ * ‖y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)

end JordanBanach

namespace CommJordan

namespace JBAlgebra

section NonUnital

variable {A : Type*} [NonUnitalJBAlgebra A]

/-- Every non-unital JB-algebra is power-associative. -/
instance (priority := 100) instIsPowerAssociative : IsPowerAssociative A :=
  JordanBanach.isPowerAssociative ℝ

/-- Every non-unital JB-algebra has continuous Jordan multiplication. -/
instance (priority := 100) toContinuousMul : ContinuousMul A :=
  JordanBanach.continuousMul ℝ

end NonUnital

section Unital

variable {A : Type*} [JBAlgebra A]

/-- Compatibility alias for `JBAlgebra.norm_mul_self`. -/
theorem norm_sq (a : A) : ‖a * a‖ = ‖a‖ ^ 2 :=
  JBAlgebra.norm_mul_self a

/-- Compatibility alias for `JBAlgebra.norm_mul_self_le_add`. -/
theorem norm_sq_le_norm_sq_add_sq (a b : A) : ‖a * a‖ ≤ ‖a * a + b * b‖ :=
  JBAlgebra.norm_mul_self_le_add a b

/-- In any unital JB-algebra, the identity satisfies `‖(1 : A)‖ ≤ 1`. -/
theorem norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  have hsq : ‖(1 : A)‖ = ‖(1 : A)‖ ^ 2 := by
    simpa only [one_mul] using JBAlgebra.norm_mul_self (1 : A)
  rcases eq_or_lt_of_le (norm_nonneg (1 : A)) with h0 | hpos
  · linarith
  · have : ‖(1 : A)‖ = 1 := by nlinarith
    exact this.le

/-- In any nontrivial unital JB-algebra, the identity has unit norm `‖(1 : A)‖ = 1`. -/
theorem norm_one [Nontrivial A] : ‖(1 : A)‖ = 1 := by
  have hsq : ‖(1 : A)‖ = ‖(1 : A)‖ ^ 2 := by
    simpa only [one_mul] using JBAlgebra.norm_mul_self (1 : A)
  have hpos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr one_ne_zero
  nlinarith

/-- In any unital JB-algebra, `‖unitalMulPow a n‖ ≤ ‖a‖ ^ n` holds for all `n : ℕ`. -/
theorem norm_unitalMulPow_le (a : A) (n : ℕ) : ‖unitalMulPow a n‖ ≤ ‖a‖ ^ n :=
  JordanBanach.norm_unitalMulPow_le (norm_one_le (A := A)) a n

/-- Elementary standard-Lean-axioms quadratic operator bound
`‖_root_.CommJordan.quadOp ℝ a b‖ ≤ 3 * ‖a‖ ^ 2 * ‖b‖` in any JB-algebra. -/
theorem norm_quadOp_le_three (a b : A) :
    ‖_root_.CommJordan.quadOp ℝ a b‖ ≤ 3 * ‖a‖ ^ 2 * ‖b‖ :=
  JordanBanach.norm_quadOp_le_three ℝ a b

end Unital

end JBAlgebra

/-! ### 4. Quadratic Operator Inverses and Continuity Aliases -/

section QuadraticInverses

variable {A : Type*} [JBAlgebra A]

/-- In a nontrivial unital $JB$-algebra, `‖(1 : A)‖ = 1`. -/
@[simp]
theorem jb_norm_one [Nontrivial A] : ‖(1 : A)‖ = 1 :=
  JBAlgebra.norm_one

/-- Continuity of Jordan multiplication in a unital $JB$-algebra. -/
theorem jb_continuous_mul : Continuous (fun p : A × A ↦ p.1 * p.2) :=
  JordanBanach.continuous_mul ℝ

/-- Equivalence between `_root_.CommJordan.IsJordanInverse ℝ a b` and the two Jordan inverse
equations $a \circ b = 1$ and $a^2 \circ b = a$ in a unital $JB$-algebra. -/
theorem isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self (a b : A) :
    _root_.CommJordan.IsJordanInverse ℝ a b ↔ a * b = 1 ∧ a * a * b = a := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · refine ⟨h.mul_eq_one, ?_⟩
    have hq := ((_root_.CommJordan.isJordanInverse_iff ℝ a b).mp h).1
    rw [_root_.CommJordan.quadOp_apply, h.mul_eq_one, mul_one, two_smul] at hq
    linear_combination (norm := abel) -hq
  · have hq1 : _root_.CommJordan.quadOp ℝ a b = a := by
      rw [_root_.CommJordan.quadOp_apply, h1, mul_one, h2, two_smul]; abel
    have hba : b * a = 1 := by rw [mul_comm, h1]
    have hbaa : b * (a * a) = a := by rw [mul_comm, h2]
    have haa_bb : a * a * (b * b) = 1 := by
      have hfive := _root_.CommJordan.mul_mul_mul_apply ℝ b a b a
      rw [hba, one_mul, hba, one_mul, h1, mul_one, hbaa, hba, mul_one, h1,
        mul_comm (b * b) (a * a)] at hfive
      linear_combination (norm := abel) -hfive
    have ha_abb : a * (a * (b * b)) = 1 := by
      have hfive := _root_.CommJordan.mul_mul_mul_apply ℝ b a a b
      rw [hba, one_mul, h1, mul_one, haa_bb, mul_one, hba, add_sub_cancel_right] at hfive
      exact add_left_cancel (sub_eq_iff_eq_add.mp hfive.symm).symm
    have hquad_one : _root_.CommJordan.quadOp ℝ a (b * b) = 1 := by
      rw [_root_.CommJordan.quadOp_apply, ha_abb, haa_bb, two_smul]; abel
    exact (_root_.CommJordan.isJordanInverse_iff ℝ a b).mpr ⟨hq1, hquad_one⟩

/-- Bounded linear operator $U_a \in \mathcal{B}(A)$ over `ℝ` attached to `a : A`. -/
abbrev quadOpCLM (a : A) : A →L[ℝ] A :=
  JordanBanach.quadOpCLM ℝ a

/-- Pointwise evaluation of `CommJordan.quadOpCLM`. -/
@[simp, grind =]
theorem quadOpCLM_apply (a b : A) : quadOpCLM a b = _root_.CommJordan.quadOp ℝ a b := rfl

/-- Bounded quadratic inverse $U_a^{-1} = U_{a^{-1}}$ as a continuous linear equivalence
`A ≃L[ℝ] A` for every Jordan-invertible element `a : A` (Alfsen–Shultz Lemma 1.23). -/
@[expose] def quadOpCLE {a : A} (ha : _root_.CommJordan.IsJordanInvertible ℝ a) :
    A ≃L[ℝ] A :=
  ContinuousLinearEquiv.ofContinuousLinearMap (quadOpCLM a) (quadOpCLM ha.inv)
    (ContinuousLinearMap.ext fun b ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        quadOpCLM_apply, quadOpCLM_apply, ← _root_.mul_apply_eq_comp,
        ha.quadOp_mul_quadOp_inv, one_apply_eq_self])
    (ContinuousLinearMap.ext fun b ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        quadOpCLM_apply, quadOpCLM_apply, ← _root_.mul_apply_eq_comp,
        ha.quadOp_inv_mul_quadOp, one_apply_eq_self])

@[simp, grind =]
theorem quadOpCLE_apply {a : A} (ha : _root_.CommJordan.IsJordanInvertible ℝ a) (b : A) :
    quadOpCLE ha b = _root_.CommJordan.quadOp ℝ a b := by
  rw [quadOpCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap, quadOpCLM_apply]

@[simp, grind =]
theorem quadOpCLE_symm_apply {a : A} (ha : _root_.CommJordan.IsJordanInvertible ℝ a) (b : A) :
    (quadOpCLE ha).symm b = _root_.CommJordan.quadOp ℝ ha.inv b := by
  rw [quadOpCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, quadOpCLM_apply]

end QuadraticInverses

/-! ### 5. Closed Unital Jordan Subalgebras -/

/-- A closed unital Jordan subalgebra of a unital Jordan–Banach `𝕜`-algebra `A`: a norm-closed
`𝕜`-submodule containing `1` and closed under Jordan multiplication. -/
@[expose] def ClosedJordanSubalgebra (𝕜 A : Type*) [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A] : Type _ :=
  { S : Submodule 𝕜 A // (1 : A) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ IsClosed (S : Set A) }

namespace ClosedJordanSubalgebra

section API

variable {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- View a `ClosedJordanSubalgebra 𝕜 A` as its underlying `Submodule 𝕜 A`. -/
@[expose] def toSubmodule (S : ClosedJordanSubalgebra 𝕜 A) : Submodule 𝕜 A := S.val

/-- `SetLike` instance viewing `S : ClosedJordanSubalgebra 𝕜 A` as a subset of `A`. -/
instance instSetLike : SetLike (ClosedJordanSubalgebra 𝕜 A) A where
  coe S := (S.val : Set A)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

@[simp, grind =]
theorem mem_toSubmodule {S : ClosedJordanSubalgebra 𝕜 A} {a : A} :
    a ∈ S.toSubmodule ↔ a ∈ S :=
  Iff.rfl

/-- Extensionality for closed Jordan subalgebras in terms of element membership. -/
@[ext]
theorem ext {S T : ClosedJordanSubalgebra 𝕜 A} (h : ∀ a : A, a ∈ S ↔ a ∈ T) : S = T :=
  SetLike.ext h

theorem zero_mem (S : ClosedJordanSubalgebra 𝕜 A) : (0 : A) ∈ S := S.val.zero_mem

theorem one_mem (S : ClosedJordanSubalgebra 𝕜 A) : (1 : A) ∈ S := S.property.1

theorem add_mem {S : ClosedJordanSubalgebra 𝕜 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    a + b ∈ S := S.val.add_mem ha hb

theorem neg_mem {S : ClosedJordanSubalgebra 𝕜 A} {a : A} (ha : a ∈ S) : -a ∈ S := S.val.neg_mem ha

theorem sub_mem {S : ClosedJordanSubalgebra 𝕜 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    a - b ∈ S := S.val.sub_mem ha hb

theorem smul_mem (S : ClosedJordanSubalgebra 𝕜 A) (c : 𝕜) {a : A} (ha : a ∈ S) :
    c • a ∈ S := S.val.smul_mem c ha

theorem mul_mem {S : ClosedJordanSubalgebra 𝕜 A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    a * b ∈ S := S.property.2.1 a ha b hb

theorem isClosed (S : ClosedJordanSubalgebra 𝕜 A) : IsClosed (S : Set A) := S.property.2.2

instance instAddSubgroupClass : AddSubgroupClass (ClosedJordanSubalgebra 𝕜 A) A where
  add_mem := fun {S _ _} ha hb ↦ S.add_mem ha hb
  zero_mem := fun S ↦ S.zero_mem
  neg_mem := fun {S _} ha ↦ S.neg_mem ha

instance instSMulMemClass : SMulMemClass (ClosedJordanSubalgebra 𝕜 A) 𝕜 A where
  smul_mem := fun {S} c _ hx ↦ S.smul_mem c hx

instance instOneMemClass : OneMemClass (ClosedJordanSubalgebra 𝕜 A) A where
  one_mem := fun S ↦ S.one_mem

instance instMulMemClass : MulMemClass (ClosedJordanSubalgebra 𝕜 A) A where
  mul_mem := fun {S _ _} ha hb ↦ S.mul_mem ha hb

instance instNormedAddCommGroup (S : ClosedJordanSubalgebra 𝕜 A) : NormedAddCommGroup S :=
  inferInstanceAs (NormedAddCommGroup S.toSubmodule)

instance instNormedSpace (S : ClosedJordanSubalgebra 𝕜 A) : NormedSpace 𝕜 S :=
  inferInstanceAs (NormedSpace 𝕜 S.toSubmodule)

instance instCompleteSpace (S : ClosedJordanSubalgebra 𝕜 A) : CompleteSpace S :=
  S.isClosed.completeSpace_coe

instance instOne (S : ClosedJordanSubalgebra 𝕜 A) : One S := ⟨⟨1, S.one_mem⟩⟩

instance instMul (S : ClosedJordanSubalgebra 𝕜 A) : Mul S :=
  ⟨fun x y ↦ ⟨x.val * y.val, S.mul_mem x.property y.property⟩⟩

theorem natCast_mem (S : ClosedJordanSubalgebra 𝕜 A) (n : ℕ) : (n : A) ∈ S := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using S.zero_mem
  | succ k ih => simpa only [Nat.cast_succ] using S.add_mem ih S.one_mem

instance instNatCast (S : ClosedJordanSubalgebra 𝕜 A) : NatCast S :=
  ⟨fun n ↦ ⟨(n : A), natCast_mem S n⟩⟩

instance instIntCast (S : ClosedJordanSubalgebra 𝕜 A) : IntCast S :=
  ⟨fun z ↦ ⟨(z : A), by
    cases z with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using natCast_mem S n
    | negSucc n =>
      simpa only [Int.cast_negSucc] using S.neg_mem (natCast_mem S (n + 1))⟩⟩

@[simp, norm_cast] theorem coe_zero (S : ClosedJordanSubalgebra 𝕜 A) : ((0 : S) : A) = 0 := rfl

@[simp, norm_cast] theorem coe_one (S : ClosedJordanSubalgebra 𝕜 A) : ((1 : S) : A) = 1 := rfl

@[simp, norm_cast] theorem coe_add (S : ClosedJordanSubalgebra 𝕜 A) (x y : S) :
    ((x + y : S) : A) = (x : A) + (y : A) := rfl

@[simp, norm_cast] theorem coe_neg (S : ClosedJordanSubalgebra 𝕜 A) (x : S) :
    ((-x : S) : A) = -(x : A) := rfl

@[simp, norm_cast] theorem coe_sub (S : ClosedJordanSubalgebra 𝕜 A) (x y : S) :
    ((x - y : S) : A) = (x : A) - (y : A) := rfl

@[simp, norm_cast] theorem coe_mul (S : ClosedJordanSubalgebra 𝕜 A) (x y : S) :
    ((x * y : S) : A) = (x : A) * (y : A) := rfl

@[simp, norm_cast] theorem coe_smul (S : ClosedJordanSubalgebra 𝕜 A) (c : 𝕜) (x : S) :
    ((c • x : S) : A) = c • (x : A) := rfl

@[simp, norm_cast] theorem coe_natCast (S : ClosedJordanSubalgebra 𝕜 A) (n : ℕ) :
    ((n : S) : A) = n := rfl

@[simp, norm_cast] theorem coe_intCast (S : ClosedJordanSubalgebra 𝕜 A) (z : ℤ) :
    ((z : S) : A) = z := rfl

@[norm_cast]
theorem norm_coe (S : ClosedJordanSubalgebra 𝕜 A) (x : S) : ‖(x : A)‖ = ‖x‖ := rfl

/-- Unital commutative nonassociative ring structure inherited by
`S : ClosedJordanSubalgebra 𝕜 A`. -/
instance instNonAssocCommRing (S : ClosedJordanSubalgebra 𝕜 A) : NonAssocCommRing S where
  __ := instNormedAddCommGroup S
  left_distrib x y z := Subtype.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := Subtype.ext (right_distrib x.val y.val z.val)
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  mul_comm x y := Subtype.ext (mul_comm x.val y.val)
  natCast_zero := Subtype.ext Nat.cast_zero
  natCast_succ n := Subtype.ext (Nat.cast_succ n)
  intCast_ofNat n := Subtype.ext (Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (Int.cast_negSucc n)

instance instSMulCommClass (S : ClosedJordanSubalgebra 𝕜 A) : SMulCommClass 𝕜 S S where
  smul_comm c x y := Subtype.ext (smul_comm c x.val y.val)

instance instIsScalarTower (S : ClosedJordanSubalgebra 𝕜 A) : IsScalarTower 𝕜 S S where
  smul_assoc c x y := Subtype.ext (smul_assoc c x.val y.val)

instance instIsCommJordan (S : ClosedJordanSubalgebra 𝕜 A) : IsCommJordan S where
  lmul_comm_rmul_rmul x y := Subtype.ext (IsCommJordan.lmul_comm_rmul_rmul x.val y.val)

/-- A closed unital Jordan subalgebra inherits `JordanBanachAlgebra 𝕜`. -/
instance instJordanBanachAlgebra (S : ClosedJordanSubalgebra 𝕜 A) :
    JordanBanachAlgebra 𝕜 S where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le x y := JordanBanachAlgebra.norm_mul_le x.val y.val

/-- A closed unital Jordan subalgebra of a JB-algebra is itself a `JBAlgebra`. -/
instance instJBAlgebra {B : Type*} [JBAlgebra B] (S : ClosedJordanSubalgebra ℝ B) :
    JBAlgebra S where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le x y := JordanBanachAlgebra.norm_mul_le x.val y.val
  norm_mul_self x := JBAlgebra.norm_mul_self x.val
  norm_mul_self_le_add x y := JBAlgebra.norm_mul_self_le_add x.val y.val

/-- Canonical unital inclusion `S →+* A` from a closed Jordan subalgebra. -/
@[expose] def subtype (S : ClosedJordanSubalgebra 𝕜 A) : S →+* A where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem subtype_def (S : ClosedJordanSubalgebra 𝕜 A) : (S.subtype : S → A) = Subtype.val := rfl

@[simp, grind =]
theorem subtype_apply (S : ClosedJordanSubalgebra 𝕜 A) (x : S) : S.subtype x = (x : A) := rfl

/-- The ambient algebra `A` viewed as a closed Jordan subalgebra of itself. -/
@[expose] def top : ClosedJordanSubalgebra 𝕜 A :=
  ⟨⊤, trivial, fun _ _ _ _ ↦ trivial, isClosed_univ⟩

instance instTop : Top (ClosedJordanSubalgebra 𝕜 A) := ⟨top⟩

@[simp] theorem mem_top (a : A) : a ∈ (⊤ : ClosedJordanSubalgebra 𝕜 A) := trivial

instance instPartialOrder : PartialOrder (ClosedJordanSubalgebra 𝕜 A) :=
  PartialOrder.lift (fun S : ClosedJordanSubalgebra 𝕜 A ↦ (S : Set A)) SetLike.coe_injective

end API

section Adjoin

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- The closed unital Jordan subalgebra generated by a subset `s : Set A`, constructed as the
intersection of all closed unital Jordan subalgebras containing `s`. -/
@[expose] def adjoin (s : Set A) : ClosedJordanSubalgebra 𝕜 A :=
  ⟨⨅ (T : ClosedJordanSubalgebra 𝕜 A) (_ : s ⊆ T), T.toSubmodule,
    by simp only [Submodule.mem_iInf]; exact fun T _ ↦ T.one_mem,
    by
      intro a ha b hb
      simp only [Submodule.mem_iInf] at ha hb ⊢
      exact fun T hT ↦ T.mul_mem (ha T hT) (hb T hT),
    by
      have hset : ((⨅ (T : ClosedJordanSubalgebra 𝕜 A) (_ : s ⊆ T), T.toSubmodule :
            Submodule 𝕜 A) : Set A) =
          ⋂ (T : ClosedJordanSubalgebra 𝕜 A) (_ : s ⊆ T), (T : Set A) := by
        ext a; simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, mem_toSubmodule]
      rw [hset]
      exact isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦ T.isClosed⟩

/-- Generators of `ClosedJordanSubalgebra.adjoin 𝕜 s` belong to `adjoin 𝕜 s`. -/
theorem subset_adjoin {s : Set A} : s ⊆ adjoin 𝕜 s := by
  intro x hx
  change x ∈ (adjoin 𝕜 s).toSubmodule
  simp only [adjoin, toSubmodule, Submodule.mem_iInf]
  exact fun T hT ↦ hT hx

/-- Any element `x ∈ s` belongs to `adjoin 𝕜 s`. -/
theorem mem_adjoin {s : Set A} {x : A} (hx : x ∈ s) : x ∈ adjoin 𝕜 s :=
  subset_adjoin 𝕜 hx

/-- `adjoin 𝕜 s` is the smallest closed unital Jordan subalgebra containing `s`. -/
theorem adjoin_le {s : Set A} {T : ClosedJordanSubalgebra 𝕜 A} (h : s ⊆ T) :
    adjoin 𝕜 s ≤ T := by
  intro x hx
  change x ∈ (adjoin 𝕜 s).toSubmodule at hx
  simp only [adjoin, toSubmodule, Submodule.mem_iInf] at hx
  exact hx T h

/-- The closed unital Jordan subalgebra generated by two elements `a, b : A`. -/
@[expose] def adjoinTwo (a b : A) : ClosedJordanSubalgebra 𝕜 A :=
  adjoin 𝕜 {a, b}

theorem left_mem_adjoinTwo (a b : A) : a ∈ adjoinTwo 𝕜 a b :=
  mem_adjoin 𝕜 (by simp)

theorem right_mem_adjoinTwo (a b : A) : b ∈ adjoinTwo 𝕜 a b :=
  mem_adjoin 𝕜 (by simp)

end Adjoin

end ClosedJordanSubalgebra

/-! ### 6. Concrete JB-Algebra Instances: `ℝ` and Self-Adjoint Elements of `C*`-Algebras -/

instance instJBAlgebraReal : JBAlgebra ℝ where
  toNormedSpace := inferInstance
  toCompleteSpace := inferInstance
  smul_comm := fun _ _ _ ↦ by simp only [smul_eq_mul]; ring
  smul_assoc := fun _ _ _ ↦ by simp only [smul_eq_mul]; ring
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le a b := by simp
  norm_mul_self a := by simp [sq]
  norm_mul_self_le_add a b := by
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_self_nonneg a),
      abs_of_nonneg (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))]
    exact le_add_of_nonneg_right (mul_self_nonneg b)

section SelfAdjointCStar

variable {B : Type*} [CStarAlgebra B]

/-- Jordan multiplication $x \circ y = \frac{1}{2}(xy + yx)$ on the self-adjoint elements of a
unital `CStarAlgebra`. -/
scoped instance CStarSelfAdjoint.instMulSelfAdjoint : Mul (selfAdjoint B) where
  mul x y :=
    ⟨(1 / 2 : ℝ) • (x.val * y.val + y.val * x.val), by
      change star ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)) =
        (1 / 2 : ℝ) • (x.val * y.val + y.val * x.val)
      rw [star_smul, star_trivial, star_add, star_mul, star_mul, x.property.star_eq,
          y.property.star_eq,
        add_comm]⟩

attribute [local instance] CStarSelfAdjoint.instMulSelfAdjoint

private lemma selfAdjoint_mul_val (x y : selfAdjoint B) :
    (x * y).val = (1 / 2 : ℝ) • (x.val * y.val + y.val * x.val) := rfl

private lemma selfAdjoint_mul_self_val (x : selfAdjoint B) :
    (x * x).val = x.val * x.val := by
  rw [selfAdjoint_mul_val, ← two_smul ℝ (x.val * x.val), smul_smul]; norm_num

/-- The self-adjoint part `selfAdjoint B` of any unital `CStarAlgebra B` (in particular, complex
Hermitian matrices `selfAdjoint (Matrix (Fin n) (Fin n) ℂ)` and real symmetric matrices
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`) is canonically a unital $JB$-algebra under the Jordan
product $x \circ y = \frac{1}{2}(xy + yx)$. -/
instance instJBAlgebraSelfAdjoint [PartialOrder B] [StarOrderedRing B] :
    JBAlgebra (selfAdjoint B) where
  mul := (· * ·)
  one_mul x := Subtype.ext <| by
    rw [selfAdjoint_mul_val, selfAdjoint.val_one, one_mul, mul_one, ← two_smul ℝ x.val, smul_smul]
    norm_num
  mul_one x := Subtype.ext <| by
    rw [selfAdjoint_mul_val, selfAdjoint.val_one, mul_one, one_mul, ← two_smul ℝ x.val, smul_smul]
    norm_num
  left_distrib x y z := Subtype.ext <| by
    change (1 / 2 : ℝ) • (x.val * (y.val + z.val) + (y.val + z.val) * x.val) =
      (1 / 2 : ℝ) • (x.val * y.val + y.val * x.val) + (1 / 2 : ℝ) • (x.val * z.val + z.val * x.val)
    rw [mul_add, add_mul, ← smul_add]; congr 1; abel
  right_distrib x y z := Subtype.ext <| by
    change (1 / 2 : ℝ) • ((x.val + y.val) * z.val + z.val * (x.val + y.val)) =
      (1 / 2 : ℝ) • (x.val * z.val + z.val * x.val) + (1 / 2 : ℝ) • (y.val * z.val + z.val * y.val)
    rw [add_mul, mul_add, ← smul_add]; congr 1; abel
  zero_mul x := Subtype.ext <| by simp [selfAdjoint_mul_val]
  mul_zero x := Subtype.ext <| by simp [selfAdjoint_mul_val]
  mul_comm x y := Subtype.ext <| by simp only [selfAdjoint_mul_val, add_comm]
  natCast n := ⟨(n : B), star_natCast n⟩
  natCast_zero := Subtype.ext Nat.cast_zero
  natCast_succ n := Subtype.ext (Nat.cast_succ n)
  intCast z := ⟨(z : B), star_intCast z⟩
  intCast_ofNat n := Subtype.ext (Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (Int.cast_negSucc n)
  toNormedSpace := inferInstance
  toCompleteSpace := (isClosed_eq continuous_star continuous_id).completeSpace_coe
  smul_comm r x y := Subtype.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val
    rw [selfAdjoint.val_smul, selfAdjoint_mul_val, selfAdjoint_mul_val, selfAdjoint.val_smul,
      mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
  smul_assoc r x y := Subtype.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val
    rw [selfAdjoint_mul_val, selfAdjoint.val_smul, selfAdjoint.val_smul, selfAdjoint_mul_val,
      smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm]
  lmul_comm_rmul_rmul x y := Subtype.ext <| by
    change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val) * (x * x).val +
        (x * x).val * ((1 / 2 : ℝ) • (x.val * y.val + y.val * x.val))) =
      (1 / 2 : ℝ) • (x.val * ((1 / 2 : ℝ) • (y.val * (x * x).val + (x * x).val * y.val)) +
        ((1 / 2 : ℝ) • (y.val * (x * x).val + (x * x).val * y.val)) * x.val)
    rw [selfAdjoint_mul_self_val, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      ← smul_add, ← smul_add]
    congr 2
    simp only [add_mul, mul_add, mul_assoc]
    abel
  norm_mul_le x y := by
    change ‖(x * y).val‖ ≤ ‖x.val‖ * ‖y.val‖
    rw [selfAdjoint_mul_val, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      (1 / 2 : ℝ) * ‖x.val * y.val + y.val * x.val‖
          ≤ (1 / 2 : ℝ) * (‖x.val * y.val‖ + ‖y.val * x.val‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖x.val‖ * ‖y.val‖ + ‖y.val‖ * ‖x.val‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (by norm_num)
      _ = ‖x.val‖ * ‖y.val‖ := by ring
  norm_mul_self x := by
    change ‖(x * x).val‖ = ‖x.val‖ ^ 2
    have hxx : (x * x).val = star x.val * x.val := by
        rw [selfAdjoint_mul_self_val, x.property.star_eq]
    rw [hxx, CStarRing.norm_star_mul_self, sq]
  norm_mul_self_le_add x y := by
    change ‖(x * x).val‖ ≤ ‖(x * x).val + (y * y).val‖
    have hxx : (x * x).val = star x.val * x.val := by
        rw [selfAdjoint_mul_self_val, x.property.star_eq]
    have hyy : (y * y).val = star y.val * y.val := by
        rw [selfAdjoint_mul_self_val, y.property.star_eq]
    rw [hxx, hyy]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_right (star_mul_self_nonneg y.val)) (star_mul_self_nonneg x.val)

end SelfAdjointCStar

/-! ### 7. Neumann Series, Square-Root Iteration, and Single-Generated Subalgebras -/

section FunctionalCalculus

variable {A : Type*} [JBAlgebra A]

private lemma jb_unitalMulPow_one (x : A) : unitalMulPow x 1 = x := by
  rw [unitalMulPow_succ, rightMulPow_zero]

private lemma jb_unitalMulPow_two (x : A) : unitalMulPow x 2 = x * x := by
  rw [unitalMulPow_succ, rightMulPow_succ, rightMulPow_zero]

private lemma jb_unitalMulPow_succ_succ (x : A) (n : ℕ) :
    unitalMulPow x (n + 2) = x * unitalMulPow x (n + 1) := by
  rw [unitalMulPow_succ, rightMulPow_succ, ← unitalMulPow_succ]

private lemma unitalMulPow_mul_comm_and_assoc (x : A) (m n : ℕ) :
    unitalMulPow x m * unitalMulPow x n = unitalMulPow x (m + n) :=
  (isPowerAssociative_iff_unitalMulPow_mul.mp
    (_root_.CommJordan.isPowerAssociative ℝ (J := A))) x m n

private lemma mul_unitalMulPow_eq (x : A) : ∀ n : ℕ, x * unitalMulPow x n = unitalMulPow x (n + 1)
  | 0 => by rw [unitalMulPow_zero, mul_one, jb_unitalMulPow_one]
  | n + 1 => (jb_unitalMulPow_succ_succ x n).symm

/-- Neumann series invertibility in a unital $JB$-algebra: if `‖x‖ < 1`, then `1 - x` is
Jordan-invertible with inverse $\sum_{n=0}^\infty x^{[n]}$. -/
theorem isJordanInvertible_one_sub_of_norm_lt_one {x : A} (hx : ‖x‖ < 1) :
    _root_.CommJordan.IsJordanInvertible ℝ ((1 : A) - x) := by
  let u : ℕ → A := unitalMulPow x
  have hu : Summable u :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
      (JBAlgebra.norm_unitalMulPow_le x)
  have hu_shift : Summable (fun n : ℕ ↦ u (n + 1)) := (summable_nat_add_iff 1).mpr hu
  let y : A := ∑' n : ℕ, u n
  let mulL : A →L[ℝ] A := (LinearMap.mulLeft ℝ x).mkContinuous ‖x‖ fun z ↦
    JordanBanachAlgebra.norm_mul_le x z
  have hmulL : ∀ z : A, mulL z = x * z := fun z ↦ LinearMap.mkContinuous_apply _ _ _ z
  have hxy : x * y = ∑' n : ℕ, u (n + 1) := by
    have hmap : mulL y = ∑' n : ℕ, mulL (u n) := mulL.map_tsum hu
    rw [hmulL] at hmap
    simp only [hmulL, u, mul_unitalMulPow_eq] at hmap
    exact hmap
  have hy_split : y = (1 : A) + ∑' n : ℕ, u (n + 1) := by
    simpa [y, u, unitalMulPow_zero] using hu.tsum_eq_zero_add
  have h1 : ((1 : A) - x) * y = 1 := by
    rw [sub_mul, one_mul, hxy, hy_split]; abel
  have h_assoc : (x * x) * y = x * (x * y) := by
    let mulL2 : A →L[ℝ] A := (LinearMap.mulLeft ℝ (x * x)).mkContinuous ‖x * x‖ fun z ↦
      JordanBanachAlgebra.norm_mul_le (x * x) z
    have hmulL2 : ∀ z : A, mulL2 z = (x * x) * z := fun z ↦ LinearMap.mkContinuous_apply _ _ _ z
    have hmap1 : mulL2 y = ∑' n : ℕ, mulL2 (u n) := mulL2.map_tsum hu
    have hterm : ∀ n : ℕ, mulL2 (u n) = mulL (u (n + 1)) := fun n ↦ by
      rw [hmulL2, hmulL]
      change (x * x) * unitalMulPow x n = x * unitalMulPow x (n + 1)
      rw [← jb_unitalMulPow_two x, unitalMulPow_mul_comm_and_assoc, mul_unitalMulPow_eq,
        Nat.add_comm 2 n]
    calc
      (x * x) * y = mulL2 y := (hmulL2 y).symm
      _ = ∑' n : ℕ, mulL2 (u n) := hmap1
      _ = ∑' n : ℕ, mulL (u (n + 1)) := tsum_congr hterm
      _ = mulL (∑' n : ℕ, u (n + 1)) := (mulL.map_tsum hu_shift).symm
      _ = mulL (x * y) := by rw [hxy]
      _ = x * (x * y) := hmulL (x * y)
  have h2 : ((1 : A) - x) * ((1 : A) - x) * y = (1 : A) - x := by
    have hassoc2 : ((1 : A) - x) * ((1 : A) - x) * y = ((1 : A) - x) * (((1 : A) - x) * y) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, h_assoc]
    rw [hassoc2, h1, mul_one]
  exact (_root_.CommJordan.isJordanInvertible_iff ℝ _).mpr
    ⟨y, (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self _ _).mpr ⟨h1, h2⟩⟩

private def polySpan (x : A) : Submodule ℝ A :=
  Submodule.span ℝ (Set.range (unitalMulPow x))

private lemma one_mem_polySpan (x : A) : (1 : A) ∈ polySpan x :=
  Submodule.subset_span ⟨0, unitalMulPow_zero x⟩

private lemma self_mem_polySpan (x : A) : x ∈ polySpan x :=
  Submodule.subset_span ⟨1, jb_unitalMulPow_one x⟩

private lemma polySpan_mul_mem {x u v : A} (hu : u ∈ polySpan x) (hv : v ∈ polySpan x) :
    u * v ∈ polySpan x := by
  induction hu using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨m, rfl⟩
      induction hv using Submodule.span_induction with
      | mem b hb =>
          rcases hb with ⟨n, rfl⟩
          exact Submodule.subset_span ⟨m + n, (unitalMulPow_mul_comm_and_assoc x m n).symm⟩
      | zero => simp
      | add b₁ b₂ _ _ hb₁ hb₂ =>
          rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
      | smul r b _ hb =>
          rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  | zero => simp
  | add a₁ a₂ _ _ ha₁ ha₂ =>
      rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂
  | smul r a _ ha =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

private lemma polySpan_mul_assoc {x u v w : A} (hu : u ∈ polySpan x) (hv : v ∈ polySpan x)
    (hw : w ∈ polySpan x) : (u * v) * w = u * (v * w) := by
  induction hu using Submodule.span_induction with
  | mem a ha =>
      rcases ha with ⟨m, rfl⟩
      induction hv using Submodule.span_induction with
      | mem b hb =>
          rcases hb with ⟨n, rfl⟩
          induction hw using Submodule.span_induction with
          | mem c hc =>
              rcases hc with ⟨k, rfl⟩
              rw [unitalMulPow_mul_comm_and_assoc, unitalMulPow_mul_comm_and_assoc,
                unitalMulPow_mul_comm_and_assoc, unitalMulPow_mul_comm_and_assoc, add_assoc]
          | zero => simp
          | add c₁ c₂ _ _ hc₁ hc₂ => simp only [mul_add, hc₁, hc₂]
          | smul r c _ hc => simp only [mul_smul_comm, hc]
      | zero => simp
      | add b₁ b₂ _ _ hb₁ hb₂ => simp only [add_mul, mul_add, hb₁, hb₂]
      | smul r b _ hb => simp only [smul_mul_assoc, mul_smul_comm, hb]
  | zero => simp
  | add a₁ a₂ _ _ ha₁ ha₂ => simp only [add_mul, ha₁, ha₂]
  | smul r a _ ha => simp only [smul_mul_assoc, ha]

/-- The closed unital associative Jordan subalgebra $C(a) \subseteq A$ generated by `a : A`. -/
@[expose] def singleGenSubalgebra (a : A) : Submodule ℝ A :=
  (Submodule.span ℝ (Set.range (unitalMulPow a))).topologicalClosure

/-- `CommJordan.singleGenSubalgebra a` is a closed subset of `A`. -/
theorem isClosed_singleGenSubalgebra (a : A) : IsClosed (singleGenSubalgebra a : Set A) :=
  Submodule.isClosed_topologicalClosure _

/-- Membership of `1` in `CommJordan.singleGenSubalgebra a`. -/
theorem one_mem_singleGenSubalgebra (a : A) : (1 : A) ∈ singleGenSubalgebra a :=
  Submodule.le_topologicalClosure _ (one_mem_polySpan a)

/-- Membership of `a` in `CommJordan.singleGenSubalgebra a`. -/
theorem self_mem_singleGenSubalgebra (a : A) : a ∈ singleGenSubalgebra a :=
  Submodule.le_topologicalClosure _ (self_mem_polySpan a)

/-- Closure of `CommJordan.singleGenSubalgebra a` under Jordan multiplication. -/
theorem mul_mem_singleGenSubalgebra {a u v : A} (hu : u ∈ singleGenSubalgebra a)
    (hv : v ∈ singleGenSubalgebra a) : u * v ∈ singleGenSubalgebra a := by
  have hcl : IsClosed (singleGenSubalgebra a : Set A) := Submodule.isClosed_topologicalClosure _
  have h1 : ∀ u₀ ∈ polySpan a, u₀ * v ∈ singleGenSubalgebra a := by
    intro u₀ hu₀
    have hcont : Continuous (fun z : A ↦ u₀ * z) :=
      jb_continuous_mul.comp (continuous_const.prodMk continuous_id)
    have hsub : (polySpan a : Set A) ⊆ (fun z : A ↦ u₀ * z) ⁻¹' (singleGenSubalgebra a : Set A) :=
      fun z hz ↦ Submodule.le_topologicalClosure _ (polySpan_mul_mem hu₀ hz)
    exact (hcl.preimage hcont).closure_subset_iff.mpr hsub hv
  have hcont2 : Continuous (fun z : A ↦ z * v) :=
    jb_continuous_mul.comp (continuous_id.prodMk continuous_const)
  have hsub2 : (polySpan a : Set A) ⊆ (fun z : A ↦ z * v) ⁻¹' (singleGenSubalgebra a : Set A) :=
    fun z hz ↦ h1 z hz
  exact (hcl.preimage hcont2).closure_subset_iff.mpr hsub2 hu

/-- Monotonicity of `CommJordan.singleGenSubalgebra`: if `b ∈ singleGenSubalgebra a`, then
`singleGenSubalgebra b ≤ singleGenSubalgebra a`. -/
theorem singleGenSubalgebra_mono {a b : A} (hb : b ∈ singleGenSubalgebra a) :
    singleGenSubalgebra b ≤ singleGenSubalgebra a := by
  refine (isClosed_singleGenSubalgebra a).closure_subset_iff.mpr fun z hz ↦ ?_
  induction hz using Submodule.span_induction with
  | mem w hw =>
      rcases hw with ⟨n, rfl⟩
      induction n with
      | zero => rw [unitalMulPow_zero]; exact one_mem_singleGenSubalgebra a
      | succ m ih =>
          rw [add_comm, ← unitalMulPow_mul_comm_and_assoc, jb_unitalMulPow_one]
          exact mul_mem_singleGenSubalgebra hb ih
  | zero => exact (singleGenSubalgebra a).zero_mem
  | add u v _ _ hu hv => exact (singleGenSubalgebra a).add_mem hu hv
  | smul r u _ hu => exact (singleGenSubalgebra a).smul_mem r hu

/-- Associativity of Jordan multiplication inside `CommJordan.singleGenSubalgebra a`. -/
theorem singleGenSubalgebra_mul_assoc {a u v w : A} (hu : u ∈ singleGenSubalgebra a)
    (hv : v ∈ singleGenSubalgebra a) (hw : w ∈ singleGenSubalgebra a) :
    (u * v) * w = u * (v * w) := by
  have h1 : ∀ u₀ ∈ polySpan a, ∀ v₀ ∈ polySpan a, (u₀ * v₀) * w = u₀ * (v₀ * w) := by
    intro u₀ hu₀ v₀ hv₀
    have hcL : Continuous (fun z : A ↦ (u₀ * v₀) * z) :=
      jb_continuous_mul.comp (continuous_const.prodMk continuous_id)
    have hcR : Continuous (fun z : A ↦ u₀ * (v₀ * z)) :=
      jb_continuous_mul.comp (continuous_const.prodMk
        (jb_continuous_mul.comp (continuous_const.prodMk continuous_id)))
    exact (isClosed_eq hcL hcR).closure_subset_iff.mpr
      (fun z hz ↦ polySpan_mul_assoc hu₀ hv₀ hz) hw
  have h2 : ∀ u₀ ∈ polySpan a, (u₀ * v) * w = u₀ * (v * w) := by
    intro u₀ hu₀
    have hcL : Continuous (fun z : A ↦ (u₀ * z) * w) :=
      jb_continuous_mul.comp
        ((jb_continuous_mul.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
    have hcR : Continuous (fun z : A ↦ u₀ * (z * w)) :=
      jb_continuous_mul.comp (continuous_const.prodMk
        (jb_continuous_mul.comp (continuous_id.prodMk continuous_const)))
    exact (isClosed_eq hcL hcR).closure_subset_iff.mpr (fun z hz ↦ h1 u₀ hu₀ z hz) hv
  have hcL : Continuous (fun z : A ↦ (z * v) * w) :=
    jb_continuous_mul.comp
      ((jb_continuous_mul.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
  have hcR : Continuous (fun z : A ↦ z * (v * w)) :=
    jb_continuous_mul.comp (continuous_id.prodMk continuous_const)
  exact (isClosed_eq hcL hcR).closure_subset_iff.mpr (fun z hz ↦ h2 z hz) hu

private noncomputable def sqrtIter (x : A) (n : ℕ) : A :=
  Nat.rec 0 (fun _ prev ↦ (1 / 2 : ℝ) • (x * x + prev * prev)) n

private lemma sqrtIter_zero (x : A) : sqrtIter x 0 = 0 := rfl

private lemma sqrtIter_succ (x : A) (n : ℕ) :
    sqrtIter x (n + 1) = (1 / 2 : ℝ) • (x * x + sqrtIter x n * sqrtIter x n) := rfl

private lemma norm_sqrtIter_le (u : A) {q : ℝ} (hq0 : 0 ≤ q)
    (hq_eq : (1 / 2 : ℝ) * (‖u‖ ^ 2 + q ^ 2) = q) (n : ℕ) : ‖sqrtIter u n‖ ≤ q := by
  induction n with
  | zero => simp [sqrtIter_zero, hq0]
  | succ n ih =>
      rw [sqrtIter_succ, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc
        (1 / 2 : ℝ) * ‖u * u + sqrtIter u n * sqrtIter u n‖
            ≤ (1 / 2 : ℝ) * (‖u * u‖ + ‖sqrtIter u n * sqrtIter u n‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖sqrtIter u n‖ ^ 2) := by
              rw [JBAlgebra.norm_mul_self u, JBAlgebra.norm_mul_self (sqrtIter u n)]
        _ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + q ^ 2) := by gcongr
        _ = q := hq_eq

private lemma norm_sqrtIter_sub_le (u : A) {q : ℝ} (hq0 : 0 ≤ q)
    (hq_eq : (1 / 2 : ℝ) * (‖u‖ ^ 2 + q ^ 2) = q) (n : ℕ) :
    ‖sqrtIter u (n + 1) - sqrtIter u n‖ ≤ q ^ n * ‖sqrtIter u 1 - sqrtIter u 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsq_diff : sqrtIter u (n + 1) * sqrtIter u (n + 1) - sqrtIter u n * sqrtIter u n =
          (sqrtIter u (n + 1) + sqrtIter u n) * (sqrtIter u (n + 1) - sqrtIter u n) := by
        rw [add_mul, mul_sub, mul_sub, mul_comm (sqrtIter u n) (sqrtIter u (n + 1))]; abel
      have hstep : sqrtIter u (n + 2) - sqrtIter u (n + 1) =
          (1 / 2 : ℝ) • ((sqrtIter u (n + 1) + sqrtIter u n) *
            (sqrtIter u (n + 1) - sqrtIter u n)) := by
        calc
          sqrtIter u (n + 2) - sqrtIter u (n + 1)
              = (1 / 2 : ℝ) • (u * u + sqrtIter u (n + 1) * sqrtIter u (n + 1)) -
                  (1 / 2 : ℝ) • (u * u + sqrtIter u n * sqrtIter u n) := rfl
          _ = (1 / 2 : ℝ) • ((sqrtIter u (n + 1) + sqrtIter u n) *
                (sqrtIter u (n + 1) - sqrtIter u n)) := by
              rw [← smul_sub, ← hsq_diff]; congr 1; abel
      have hb1 := norm_sqrtIter_le u hq0 hq_eq (n + 1)
      have hb0 := norm_sqrtIter_le u hq0 hq_eq n
      rw [hstep, norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ']
      calc
        (1 / 2 : ℝ) * ‖(sqrtIter u (n + 1) + sqrtIter u n) *
            (sqrtIter u (n + 1) - sqrtIter u n)‖
            ≤ (1 / 2 : ℝ) * (‖sqrtIter u (n + 1) + sqrtIter u n‖ *
                ‖sqrtIter u (n + 1) - sqrtIter u n‖) :=
              mul_le_mul_of_nonneg_left (JordanBanachAlgebra.norm_mul_le _ _) (by norm_num)
        _ ≤ ((1 / 2 : ℝ) * (‖sqrtIter u (n + 1)‖ + ‖sqrtIter u n‖)) *
                ‖sqrtIter u (n + 1) - sqrtIter u n‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)) (norm_nonneg _)
        _ ≤ ((1 / 2 : ℝ) * (q + q)) * (q ^ n * ‖sqrtIter u 1 - sqrtIter u 0‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hb1 hb0) (by norm_num))
                ih (norm_nonneg _) (by positivity)
        _ = q * q ^ n * ‖sqrtIter u 1 - sqrtIter u 0‖ := by ring

private noncomputable def sqrtRate (r : ℝ) : ℝ := 1 - Real.sqrt (1 - r)

private lemma sqrtRate_props {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ sqrtRate r ∧ sqrtRate r < 1 ∧ (1 / 2 : ℝ) * (r + (sqrtRate r) ^ 2) = sqrtRate r := by
  have hsq_pos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : Real.sqrt (1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq2 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  dsimp [sqrtRate]
  refine ⟨by linarith, by linarith, by nlinarith⟩

private lemma norm_one_sub_sq_le_one_of_lt {u : A} (hu : ‖u‖ < 1) :
    ‖(1 : A) - u * u‖ ≤ 1 := by
  have hr0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hr1 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  obtain ⟨hq0, hq1, hq_eq⟩ := sqrtRate_props hr0 hr1
  have hcauchy : CauchySeq (sqrtIter u) :=
    cauchySeq_of_le_geometric (f := sqrtIter u) (sqrtRate (‖u‖ ^ 2))
      ‖sqrtIter u 1 - sqrtIter u 0‖ hq1 fun n ↦ by
        rw [dist_comm, dist_eq_norm, mul_comm]
        exact norm_sqrtIter_sub_le u hq0 hq_eq n
  cases cauchySeq_tendsto_of_complete hcauchy with
  | intro y hy =>
    have hy_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) • (u * u + sqrtIter u n * sqrtIter u n))
        atTop (𝓝 y) :=
      hy.comp (tendsto_add_atTop_nat 1)
    have hmul_lim : Tendsto (fun n : ℕ ↦ sqrtIter u n * sqrtIter u n) atTop (𝓝 (y * y)) :=
      (jb_continuous_mul.tendsto (y, y)).comp (hy.prodMk_nhds hy)
    have hadd_lim : Tendsto (fun n : ℕ ↦ u * u + sqrtIter u n * sqrtIter u n)
        atTop (𝓝 (u * u + y * y)) :=
      tendsto_const_nhds.add hmul_lim
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) • (u * u + sqrtIter u n * sqrtIter u n))
        atTop (𝓝 ((1 / 2 : ℝ) • (u * u + y * y))) :=
      hadd_lim.const_smul (1 / 2 : ℝ)
    have hy_eq : y = (1 / 2 : ℝ) • (u * u + y * y) :=
      tendsto_nhds_unique hy_lim hrhs_lim
    have h1y_sq : ((1 : A) - y) * ((1 : A) - y) = (1 : A) - u * u := by
      have hexp : ((1 : A) - y) * ((1 : A) - y) = (1 : A) - (y + y) + y * y := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel
      have hy2 : y + y = u * u + y * y := by
        rw [← two_smul ℝ y]; nth_rw 1 [hy_eq]; rw [smul_smul]; norm_num
      rw [hexp, hy2]; abel
    calc
      ‖(1 : A) - u * u‖ = ‖((1 : A) - y) * ((1 : A) - y)‖ := by rw [h1y_sq]
      _ ≤ ‖((1 : A) - y) * ((1 : A) - y) + u * u‖ :=
          JBAlgebra.norm_mul_self_le_add _ _
      _ = ‖(1 : A)‖ := by rw [h1y_sq, sub_add_cancel]
      _ ≤ 1 := JBAlgebra.norm_one_le

/-- Alfsen–Shultz Lemma 1.6: if `‖x‖ ≤ 1` in a unital $JB$-algebra, then `‖1 - x * x‖ ≤ 1`. -/
theorem norm_one_sub_sq_le_one {x : A} (hx : ‖x‖ ≤ 1) : ‖(1 : A) - x * x‖ ≤ 1 := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hshift
  have ht : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
    simpa using h1.smul (tendsto_const_nhds (x := x))
  have hcont : Continuous (fun u : A ↦ ‖(1 : A) - u * u‖) :=
    continuous_norm.comp (continuous_const.sub (jb_continuous_mul.comp
      (continuous_id.prodMk continuous_id)))
  refine (isClosed_le hcont continuous_const).mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ norm_one_sub_sq_le_one_of_lt ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hcoef : ‖(1 : ℝ) - 1 / ((n : ℝ) + 2)‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith [div_le_one_of_le₀ hn_ge hn_pos.le])]
    linarith [div_pos zero_lt_one hn_pos]
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [norm_smul]
    calc
      ‖(1 : ℝ) - 1 / ((n : ℝ) + 2)‖ * ‖x‖ ≤ ‖(1 : ℝ) - 1 / ((n : ℝ) + 2)‖ * 1 :=
        mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ < 1 := by linarith

/-- In any unital $JB$-algebra, `1 + x * x` is Jordan-invertible for every `x : A`. -/
theorem isJordanInvertible_one_add_sq (x : A) :
    _root_.CommJordan.IsJordanInvertible ℝ ((1 : A) + x * x) := by
  by_cases hx : x = 0
  · rw [hx, mul_zero, add_zero]; exact _root_.CommJordan.isJordanInvertible_one ℝ
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : A := ‖x‖⁻¹ • x
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
    have h1u : ‖(1 : A) - u * u‖ ≤ 1 := norm_one_sub_sq_le_one hu
    let c : ℝ := 1 + ‖x‖ ^ 2
    have hc : 0 < c := by positivity
    let t : ℝ := ‖x‖ ^ 2 / c
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one hc]; linarith
    have hscaled : ‖t • ((1 : A) - u * u)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_of_le_one_right ht0 h1u).trans_lt ht1
    have hinv_sub := isJordanInvertible_one_sub_of_norm_lt_one hscaled
    have h_eq : (1 : A) + x * x = c • ((1 : A) - t • ((1 : A) - u * u)) := by
      have hu2 : u * u = (‖x‖ ^ 2)⁻¹ • (x * x) := by
        simp only [u, smul_mul_assoc, mul_smul_comm, smul_smul, sq, mul_inv]
      have hc1 : c * t = ‖x‖ ^ 2 := mul_div_cancel₀ _ hc.ne'
      have hc_sub : c • (1 : A) - ‖x‖ ^ 2 • (1 : A) = (1 : A) := by
        rw [← sub_smul]; simp [c]
      rw [hu2, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, hc1, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero 2 hnx.ne'), one_smul ℝ (x * x)]
      linear_combination (norm := abel) -hc_sub
    rw [h_eq]
    exact (_root_.CommJordan.isJordanInvertible_smul_unit_iff (Units.mk0 c hc.ne') _).mpr hinv_sub

end FunctionalCalculus

end CommJordan

/-! ### 8. Complex Scalar Instances and Class Separation -/

namespace JordanBanach

open _root_.PaperLib.CommJordan

/-- `ℂ` is canonically a unital complex Jordan–Banach algebra. -/
instance instJordanBanachAlgebraComplex : JordanBanachAlgebra ℂ ℂ where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le a b := by rw [norm_mul]

/-- `ℂ` regarded as a real unital Jordan–Banach algebra. -/
@[expose, instance_reducible]
def jordanBanachAlgebraComplexReal : JordanBanachAlgebra ℝ ℂ where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le a b := by rw [norm_mul]

/-- `ℂ` fails the JB-algebra positivity-norm axiom `‖a * a‖ ≤ ‖a * a + b * b‖`, witnessed by
`a = 1` and `b = Complex.I`. -/
theorem not_jbAlgebra_norm_mul_self_le_add_complex :
    ¬ (∀ a b : ℂ, ‖a * a‖ ≤ ‖a * a + b * b‖) := by
  intro h
  have h0 := h 1 Complex.I
  simp only [mul_one, Complex.I_mul_I, add_neg_cancel, norm_one, norm_zero] at h0
  linarith

end JordanBanach

end PaperLib
