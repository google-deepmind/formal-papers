module

public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SquareSplit

/-!
# Split Quaternions (Coquaternions): Involutions, Matrix Representations, Exponential, and Rotors

This module develops Cockle's split quaternion (coquaternion) algebra
`SplitQuaternion R = QuaternionAlgebra R (-1) 0 1 = ℍ[R, -1, 0, 1]` over commutative rings, fields,
and `ℝ`, building on `Mathlib.Algebra.Quaternion`, `TauCeti.Algebra.Quaternion`, and
`PaperLib.Algebra.Quaternion.Basic`:

1. **Basis units, coordinate multiplication, reduced norm, and pure part**: generators `i`, `j`,
   `k` (`i^2 = -1`, `j^2 = k^2 = 1`, `ij = -ji = k`, `jk = -kj = -i`, `ki = -ik = j`), indefinite
   reduced norm `normForm (-1) 0 1 q = q.re^2 + q.imI^2 - q.imJ^2 - q.imK^2`, pure part `im`, and
   `sq_of_re_eq_zero`.
2. **Component involutions (`conjI`, `conjJ`, `conjK`)**: three involutive `R`-linear
   anti-automorphisms preserving `normForm`, inner-conjugation identities
   (`conjI q = -i * star q * i`, `conjJ q = j * star q * j`, `conjK q = k * star q * k`), bundled
   `conjILinearEquiv` and `conjIAlgEquiv`, and Euclidean `(q * conjI q).re`.
3. **Inversion, causal classification, and Euclidean norm**: explicit field inversion `inv`; over
   `ℝ`, the four-way partition into `0`, `IsElliptic`, `IsHyperbolic`, and `IsParabolic` with
   exclusivity, witnesses, and zero divisors; plus `euclidNormSq` and `euclidNorm`.
4. **Matrix representations**: `toRealMatrixEquiv` (`SplitQuaternion R ≃ₐ[R] M₂(R)` for
   `[Invertible (2 : R)]`) inducing `unitaryEquivSL2`, complex `2 × 2` embedding `toComplexMatrix`
   intertwining `conjI` with `ᴴ`, and left-regular `4 × 4` representation `toRealMatrix4`
   intertwining `conjI` with `ᵀ`.
5. **Exponential, principal logarithm, and rotor action on `SplitQuaternion ℝ`**: three-branch
   `exp` with `normForm (exp q) = Real.exp (2 * q.re)`, `exp_add_smul`, `exp_noncomm_witness`,
   principal `log` with `exp_log` and `exp_log_of_pureNormSq_pos`, and unit-rotor invariance.

## Main declarations

* `SplitQuaternion`: Cockle's split quaternion algebra `QuaternionAlgebra R (-1) 0 1`.
* `SplitQuaternion.i`, `SplitQuaternion.j`, `SplitQuaternion.k`, `SplitQuaternion.im`,
  `SplitQuaternion.normForm_apply_eq`, `SplitQuaternion.sq_of_re_eq_zero`.
* `SplitQuaternion.conjI`, `SplitQuaternion.conjJ`, `SplitQuaternion.conjK`,
  `SplitQuaternion.conjILinearEquiv`, `SplitQuaternion.conjIAlgEquiv`,
  `SplitQuaternion.re_mul_conjI`.
* `SplitQuaternion.inv`, `SplitQuaternion.IsElliptic`, `SplitQuaternion.IsHyperbolic`,
  `SplitQuaternion.IsParabolic`, `SplitQuaternion.euclidNormSq`, `SplitQuaternion.euclidNorm`.
* `SplitQuaternion.toRealMatrixEquiv`, `SplitQuaternion.unitaryEquivSL2`,
  `SplitQuaternion.toComplexMatrix`, `SplitQuaternion.toRealMatrix4`.
* `SplitQuaternion.pureNormSq`, `SplitQuaternion.exp`, `SplitQuaternion.log`,
  `SplitQuaternion.exp_add_smul`, `SplitQuaternion.exp_log`,
  `SplitQuaternion.normForm_conj_of_mem_unitary`, `SplitQuaternion.re_conj_of_mem_unitary`.

## References

* Salman Ahmadi-Asl, Abbas Moradi, Yang Zhang, *Split Quaternion Toolbox: A MATLAB
  Implementation*, arXiv:2610.39904 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Quaternion

/-- Cockle's split quaternion (coquaternion) algebra `ℍ[R, -1, 0, 1]` over `R`, with generators
`i, j, k` satisfying `i ^ 2 = -1`, `j ^ 2 = k ^ 2 = 1`, and `i * j = -j * i = k`. -/
abbrev SplitQuaternion (R : Type*) [Zero R] [One R] [Neg R] :=
  QuaternionAlgebra R (-1) 0 1

namespace SplitQuaternion

/-! ### 1. Basis units, coordinate multiplication, reduced norm, and pure part -/

section BasisUnits

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The elliptic imaginary unit `i = ⟨0, 1, 0, 0⟩` in `SplitQuaternion R`, with `i ^ 2 = -1`. -/
def i : SplitQuaternion R := ⟨0, 1, 0, 0⟩

/-- The hyperbolic imaginary unit `j = ⟨0, 0, 1, 0⟩` in `SplitQuaternion R`, with `j ^ 2 = 1`. -/
def j : SplitQuaternion R := ⟨0, 0, 1, 0⟩

/-- The hyperbolic imaginary unit `k = ⟨0, 0, 0, 1⟩` in `SplitQuaternion R`, with `k ^ 2 = 1`. -/
def k : SplitQuaternion R := ⟨0, 0, 0, 1⟩

theorem i_def : (i : SplitQuaternion R) = ⟨0, 1, 0, 0⟩ := by rfl

theorem j_def : (j : SplitQuaternion R) = ⟨0, 0, 1, 0⟩ := by rfl

theorem k_def : (k : SplitQuaternion R) = ⟨0, 0, 0, 1⟩ := by rfl

@[simp, grind =] theorem re_i : (i : SplitQuaternion R).re = 0 := by rfl

@[simp, grind =] theorem imI_i : (i : SplitQuaternion R).imI = 1 := by rfl

@[simp, grind =] theorem imJ_i : (i : SplitQuaternion R).imJ = 0 := by rfl

@[simp, grind =] theorem imK_i : (i : SplitQuaternion R).imK = 0 := by rfl

@[simp, grind =] theorem re_j : (j : SplitQuaternion R).re = 0 := by rfl

@[simp, grind =] theorem imI_j : (j : SplitQuaternion R).imI = 0 := by rfl

@[simp, grind =] theorem imJ_j : (j : SplitQuaternion R).imJ = 1 := by rfl

@[simp, grind =] theorem imK_j : (j : SplitQuaternion R).imK = 0 := by rfl

@[simp, grind =] theorem re_k : (k : SplitQuaternion R).re = 0 := by rfl

@[simp, grind =] theorem imI_k : (k : SplitQuaternion R).imI = 0 := by rfl

@[simp, grind =] theorem imJ_k : (k : SplitQuaternion R).imJ = 0 := by rfl

@[simp, grind =] theorem imK_k : (k : SplitQuaternion R).imK = 1 := by rfl

/-- The pure (imaginary) part `⟨0, q.imI, q.imJ, q.imK⟩` of a split quaternion `q`. -/
def im (q : SplitQuaternion R) : SplitQuaternion R := ⟨0, q.imI, q.imJ, q.imK⟩

theorem im_def (q : SplitQuaternion R) : im q = ⟨0, q.imI, q.imJ, q.imK⟩ := by rfl

/-- `SplitQuaternion.im` agrees definitionally with `QuaternionAlgebra.im`. -/
theorem im_eq_quaternionAlgebra_im (q : SplitQuaternion R) :
    im q = QuaternionAlgebra.im q := by rfl

@[simp, grind =] theorem re_im (q : SplitQuaternion R) : (im q).re = 0 := by rfl

@[simp, grind =] theorem imI_im (q : SplitQuaternion R) : (im q).imI = q.imI := by rfl

@[simp, grind =] theorem imJ_im (q : SplitQuaternion R) : (im q).imJ = q.imJ := by rfl

@[simp, grind =] theorem imK_im (q : SplitQuaternion R) : (im q).imK = q.imK := by rfl

@[simp, grind =] theorem im_idem (q : SplitQuaternion R) : im (im q) = im q := by rfl

end BasisUnits

section RingBasic

variable {R : Type*} [CommRing R]

/-- The basis relation `i * i = -1` in `SplitQuaternion R`. -/
@[simp, grind =] theorem i_mul_i : (i : SplitQuaternion R) * i = -1 := by ext <;> simp

/-- The basis relation `j * j = 1` in `SplitQuaternion R`. -/
@[simp, grind =] theorem j_mul_j : (j : SplitQuaternion R) * j = 1 := by ext <;> simp

/-- The basis relation `k * k = 1` in `SplitQuaternion R`. -/
@[simp, grind =] theorem k_mul_k : (k : SplitQuaternion R) * k = 1 := by ext <;> simp

/-- The basis relation `i * j = k` in `SplitQuaternion R`. -/
@[simp, grind =] theorem i_mul_j : (i : SplitQuaternion R) * j = k := by ext <;> simp

/-- The basis relation `j * i = -k` in `SplitQuaternion R`. -/
@[simp, grind =] theorem j_mul_i : (j : SplitQuaternion R) * i = -k := by ext <;> simp

/-- The basis relation `j * k = -i` in `SplitQuaternion R`. -/
@[simp, grind =] theorem j_mul_k : (j : SplitQuaternion R) * k = -i := by ext <;> simp

/-- The basis relation `k * j = i` in `SplitQuaternion R`. -/
@[simp, grind =] theorem k_mul_j : (k : SplitQuaternion R) * j = i := by ext <;> simp

/-- The basis relation `k * i = j` in `SplitQuaternion R`. -/
@[simp, grind =] theorem k_mul_i : (k : SplitQuaternion R) * i = j := by ext <;> simp

/-- The basis relation `i * k = -j` in `SplitQuaternion R`. -/
@[simp, grind =] theorem i_mul_k : (i : SplitQuaternion R) * k = -j := by ext <;> simp

@[simp] theorem star_i : star (i : SplitQuaternion R) = -i := by ext <;> simp

@[simp] theorem star_j : star (j : SplitQuaternion R) = -j := by ext <;> simp

@[simp] theorem star_k : star (k : SplitQuaternion R) = -k := by ext <;> simp

/-- Scalar coordinate of a product in `SplitQuaternion R`. -/
theorem re_mul (p q : SplitQuaternion R) :
    (p * q).re = p.re * q.re - p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  simp only [QuaternionAlgebra.re_mul]; ring

/-- `i`-coordinate of a product in `SplitQuaternion R`. -/
theorem imI_mul (p q : SplitQuaternion R) :
    (p * q).imI = p.re * q.imI + p.imI * q.re - p.imJ * q.imK + p.imK * q.imJ := by
  simp only [QuaternionAlgebra.imI_mul]; ring

/-- `j`-coordinate of a product in `SplitQuaternion R`. -/
theorem imJ_mul (p q : SplitQuaternion R) :
    (p * q).imJ = p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI := by
  simp only [QuaternionAlgebra.imJ_mul]; ring

/-- `k`-coordinate of a product in `SplitQuaternion R`. -/
theorem imK_mul (p q : SplitQuaternion R) :
    (p * q).imK = p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re := by
  simp only [QuaternionAlgebra.imK_mul]; ring

/-- Indefinite split-signature `(2, 2)` coordinate formula for the reduced norm of a split
quaternion. -/
theorem normForm_apply_eq (q : SplitQuaternion R) :
    QuaternionAlgebra.normForm (-1) 0 1 q = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by
  rw [QuaternionAlgebra.normForm_apply_coordinates]; ring

@[simp] theorem normForm_i : QuaternionAlgebra.normForm (-1) 0 1 (i : SplitQuaternion R) = 1 := by
  rw [normForm_apply_eq]; simp

@[simp] theorem normForm_j : QuaternionAlgebra.normForm (-1) 0 1 (j : SplitQuaternion R) = -1 := by
  rw [normForm_apply_eq]; simp

@[simp] theorem normForm_k : QuaternionAlgebra.normForm (-1) 0 1 (k : SplitQuaternion R) = -1 := by
  rw [normForm_apply_eq]; simp

@[simp] theorem im_zero : im (0 : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem im_one : im (1 : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem im_coe (r : R) : im (r : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem im_i : im (i : SplitQuaternion R) = i := by ext <;> simp

@[simp] theorem im_j : im (j : SplitQuaternion R) = j := by ext <;> simp

@[simp] theorem im_k : im (k : SplitQuaternion R) = k := by ext <;> simp

@[simp] theorem im_add (p q : SplitQuaternion R) : im (p + q) = im p + im q := by ext <;> simp

@[simp] theorem im_neg (q : SplitQuaternion R) : im (-q) = -im q := by ext <;> simp

@[simp] theorem im_sub (p q : SplitQuaternion R) : im (p - q) = im p - im q := by ext <;> simp

@[simp] theorem im_smul (r : R) (q : SplitQuaternion R) : im (r • q) = r • im q := by ext <;> simp

@[simp] theorem star_im (q : SplitQuaternion R) : star (im q) = -im q := by ext <;> simp

/-- Every split quaternion decomposes as its scalar part plus its pure part `im q`. -/
theorem eq_coe_re_add_im (q : SplitQuaternion R) : q = (q.re : SplitQuaternion R) + im q := by
  ext <;> simp

/-- The square of any pure split quaternion (`q.re = 0`) is the negative of its reduced norm. -/
theorem sq_of_re_eq_zero {q : SplitQuaternion R} (hq : q.re = 0) :
    q ^ 2 = -((QuaternionAlgebra.normForm (-1) 0 1 q : R) : SplitQuaternion R) := by
  rw [sq, normForm_apply_eq]
  ext <;> simp [hq, sq] <;> ring

/-- Coordinate formula for the square of the pure part `im q`. -/
theorem sq_im (q : SplitQuaternion R) :
    (im q) ^ 2 = ((-q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : R) : SplitQuaternion R) := by
  rw [sq_of_re_eq_zero (re_im q), normForm_apply_eq]
  ext <;> simp <;> ring

end RingBasic

/-! ### 2. Component involutions `conjI`, `conjJ`, `conjK` -/

section Involutions

section Defs

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The `i`-component involution on `SplitQuaternion R`, negating only `imI`. -/
def conjI (q : SplitQuaternion R) : SplitQuaternion R := ⟨q.re, -q.imI, q.imJ, q.imK⟩

/-- The `j`-component involution on `SplitQuaternion R`, negating only `imJ`. -/
def conjJ (q : SplitQuaternion R) : SplitQuaternion R := ⟨q.re, q.imI, -q.imJ, q.imK⟩

/-- The `k`-component involution on `SplitQuaternion R`, negating only `imK`. -/
def conjK (q : SplitQuaternion R) : SplitQuaternion R := ⟨q.re, q.imI, q.imJ, -q.imK⟩

theorem conjI_def (q : SplitQuaternion R) : conjI q = ⟨q.re, -q.imI, q.imJ, q.imK⟩ := by rfl

theorem conjJ_def (q : SplitQuaternion R) : conjJ q = ⟨q.re, q.imI, -q.imJ, q.imK⟩ := by rfl

theorem conjK_def (q : SplitQuaternion R) : conjK q = ⟨q.re, q.imI, q.imJ, -q.imK⟩ := by rfl

@[simp, grind =] theorem re_conjI (q : SplitQuaternion R) : (conjI q).re = q.re := by rfl

@[simp, grind =] theorem imI_conjI (q : SplitQuaternion R) : (conjI q).imI = -q.imI := by rfl

@[simp, grind =] theorem imJ_conjI (q : SplitQuaternion R) : (conjI q).imJ = q.imJ := by rfl

@[simp, grind =] theorem imK_conjI (q : SplitQuaternion R) : (conjI q).imK = q.imK := by rfl

@[simp, grind =] theorem re_conjJ (q : SplitQuaternion R) : (conjJ q).re = q.re := by rfl

@[simp, grind =] theorem imI_conjJ (q : SplitQuaternion R) : (conjJ q).imI = q.imI := by rfl

@[simp, grind =] theorem imJ_conjJ (q : SplitQuaternion R) : (conjJ q).imJ = -q.imJ := by rfl

@[simp, grind =] theorem imK_conjJ (q : SplitQuaternion R) : (conjJ q).imK = q.imK := by rfl

@[simp, grind =] theorem re_conjK (q : SplitQuaternion R) : (conjK q).re = q.re := by rfl

@[simp, grind =] theorem imI_conjK (q : SplitQuaternion R) : (conjK q).imI = q.imI := by rfl

@[simp, grind =] theorem imJ_conjK (q : SplitQuaternion R) : (conjK q).imJ = q.imJ := by rfl

@[simp, grind =] theorem imK_conjK (q : SplitQuaternion R) : (conjK q).imK = -q.imK := by rfl

end Defs

section CommRing

variable {R : Type*} [CommRing R]

/-- `conjI` is an involution on `SplitQuaternion R`. -/
@[simp, grind =] theorem conjI_conjI (q : SplitQuaternion R) : conjI (conjI q) = q := by
  ext <;> simp

/-- `conjJ` is an involution on `SplitQuaternion R`. -/
@[simp, grind =] theorem conjJ_conjJ (q : SplitQuaternion R) : conjJ (conjJ q) = q := by
  ext <;> simp

/-- `conjK` is an involution on `SplitQuaternion R`. -/
@[simp, grind =] theorem conjK_conjK (q : SplitQuaternion R) : conjK (conjK q) = q := by
  ext <;> simp

@[simp] theorem conjI_zero : conjI (0 : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem conjI_one : conjI (1 : SplitQuaternion R) = 1 := by ext <;> simp

@[simp] theorem conjI_coe (r : R) : conjI (r : SplitQuaternion R) = r := by ext <;> simp

@[simp] theorem conjI_add (p q : SplitQuaternion R) : conjI (p + q) = conjI p + conjI q := by
  ext <;> simp [add_comm]

@[simp] theorem conjI_neg (q : SplitQuaternion R) : conjI (-q) = -conjI q := by ext <;> simp

@[simp] theorem conjI_sub (p q : SplitQuaternion R) : conjI (p - q) = conjI p - conjI q := by
  ext <;> simp [sub_eq_add_neg]

@[simp] theorem conjI_smul (r : R) (q : SplitQuaternion R) : conjI (r • q) = r • conjI q := by
  ext <;> simp

@[simp] theorem conjJ_zero : conjJ (0 : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem conjJ_one : conjJ (1 : SplitQuaternion R) = 1 := by ext <;> simp

@[simp] theorem conjJ_coe (r : R) : conjJ (r : SplitQuaternion R) = r := by ext <;> simp

@[simp] theorem conjJ_add (p q : SplitQuaternion R) : conjJ (p + q) = conjJ p + conjJ q := by
  ext <;> simp [add_comm]

@[simp] theorem conjJ_neg (q : SplitQuaternion R) : conjJ (-q) = -conjJ q := by ext <;> simp

@[simp] theorem conjJ_sub (p q : SplitQuaternion R) : conjJ (p - q) = conjJ p - conjJ q := by
  ext <;> simp [sub_eq_add_neg]

@[simp] theorem conjJ_smul (r : R) (q : SplitQuaternion R) : conjJ (r • q) = r • conjJ q := by
  ext <;> simp

@[simp] theorem conjK_zero : conjK (0 : SplitQuaternion R) = 0 := by ext <;> simp

@[simp] theorem conjK_one : conjK (1 : SplitQuaternion R) = 1 := by ext <;> simp

@[simp] theorem conjK_coe (r : R) : conjK (r : SplitQuaternion R) = r := by ext <;> simp

@[simp] theorem conjK_add (p q : SplitQuaternion R) : conjK (p + q) = conjK p + conjK q := by
  ext <;> simp [add_comm]

@[simp] theorem conjK_neg (q : SplitQuaternion R) : conjK (-q) = -conjK q := by ext <;> simp

@[simp] theorem conjK_sub (p q : SplitQuaternion R) : conjK (p - q) = conjK p - conjK q := by
  ext <;> simp [sub_eq_add_neg]

@[simp] theorem conjK_smul (r : R) (q : SplitQuaternion R) : conjK (r • q) = r • conjK q := by
  ext <;> simp

/-- `conjI` is anti-multiplicative on `SplitQuaternion R`. -/
@[simp, grind =]
theorem conjI_mul (p q : SplitQuaternion R) : conjI (p * q) = conjI q * conjI p := by
  ext <;> simp <;> ring

/-- `conjJ` is anti-multiplicative on `SplitQuaternion R`. -/
@[simp, grind =]
theorem conjJ_mul (p q : SplitQuaternion R) : conjJ (p * q) = conjJ q * conjJ p := by
  ext <;> simp <;> ring

/-- `conjK` is anti-multiplicative on `SplitQuaternion R`. -/
@[simp, grind =]
theorem conjK_mul (p q : SplitQuaternion R) : conjK (p * q) = conjK q * conjK p := by
  ext <;> simp <;> ring

/-- `conjI` preserves the reduced norm form. -/
@[simp, grind =]
theorem normForm_conjI (q : SplitQuaternion R) :
    QuaternionAlgebra.normForm (-1) 0 1 (conjI q) = QuaternionAlgebra.normForm (-1) 0 1 q := by
  rw [normForm_apply_eq, normForm_apply_eq]; simp

/-- `conjJ` preserves the reduced norm form. -/
@[simp, grind =]
theorem normForm_conjJ (q : SplitQuaternion R) :
    QuaternionAlgebra.normForm (-1) 0 1 (conjJ q) = QuaternionAlgebra.normForm (-1) 0 1 q := by
  rw [normForm_apply_eq, normForm_apply_eq]; simp

/-- `conjK` preserves the reduced norm form. -/
@[simp, grind =]
theorem normForm_conjK (q : SplitQuaternion R) :
    QuaternionAlgebra.normForm (-1) 0 1 (conjK q) = QuaternionAlgebra.normForm (-1) 0 1 q := by
  rw [normForm_apply_eq, normForm_apply_eq]; simp

/-- `conjI` bundled as a self-inverse `R`-linear equivalence on `SplitQuaternion R`. -/
def conjILinearEquiv : SplitQuaternion R ≃ₗ[R] SplitQuaternion R where
  toFun := conjI
  invFun := conjI
  left_inv := conjI_conjI
  right_inv := conjI_conjI
  map_add' := conjI_add
  map_smul' := conjI_smul

@[simp, grind =]
theorem conjILinearEquiv_apply (q : SplitQuaternion R) :
    (conjILinearEquiv : SplitQuaternion R ≃ₗ[R] SplitQuaternion R) q = conjI q := by rfl

@[simp, grind =]
theorem conjILinearEquiv_symm :
    (conjILinearEquiv (R := R)).symm = conjILinearEquiv := by rfl

/-- `conjI` bundled as an `R`-algebra equivalence
`SplitQuaternion R ≃ₐ[R] (SplitQuaternion R)ᵐᵒᵖ`. -/
def conjIAlgEquiv : SplitQuaternion R ≃ₐ[R] (SplitQuaternion R)ᵐᵒᵖ where
  toFun q := MulOpposite.op (conjI q)
  invFun q := conjI q.unop
  left_inv q := by simp
  right_inv q := by simp
  map_mul' p q := by simp [← MulOpposite.op_mul]
  map_add' p q := by simp [← MulOpposite.op_add]
  map_smul' r q := by simp

@[simp, grind =]
theorem conjIAlgEquiv_apply (q : SplitQuaternion R) :
    (conjIAlgEquiv : SplitQuaternion R ≃ₐ[R] (SplitQuaternion R)ᵐᵒᵖ) q =
      MulOpposite.op (conjI q) := by rfl

@[simp, grind =]
theorem conjIAlgEquiv_symm_apply (q : (SplitQuaternion R)ᵐᵒᵖ) :
    (conjIAlgEquiv (R := R)).symm q = conjI q.unop := by rfl

/-- Inner-conjugation identity realizing `conjI` via `i` and quaternion conjugation `star`. -/
theorem conjI_eq_neg_i_mul_star_mul_i (q : SplitQuaternion R) :
    conjI q = -i * star q * i := by ext <;> simp

/-- Inner-conjugation identity realizing `conjJ` via `j` and quaternion conjugation `star`. -/
theorem conjJ_eq_j_mul_star_mul_j (q : SplitQuaternion R) :
    conjJ q = j * star q * j := by ext <;> simp

/-- Inner-conjugation identity realizing `conjK` via `k` and quaternion conjugation `star`. -/
theorem conjK_eq_k_mul_star_mul_k (q : SplitQuaternion R) :
    conjK q = k * star q * k := by ext <;> simp

/-- The scalar part of `q * conjI q` equals the Euclidean sum of squares of the coordinates
of `q`. -/
theorem re_mul_conjI (q : SplitQuaternion R) :
    (q * conjI q).re = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [re_mul]; simp only [re_conjI, imI_conjI, imJ_conjI, imK_conjI]; ring

end CommRing

end Involutions

/-! ### 3. Explicit inversion over fields, causal classification, and Euclidean norm -/

section FieldInv

variable {K : Type*} [Field K]

/-- Explicit totalized inverse `(normForm (-1) 0 1 q)⁻¹ • star q` on `SplitQuaternion K` over a
field `K`, agreeing with the two-sided inverse when `normForm q ≠ 0` and returning `0` on the
null cone. -/
def inv (q : SplitQuaternion K) : SplitQuaternion K :=
  (QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q

theorem inv_def (q : SplitQuaternion K) :
    inv q = (QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ • star q := by rfl

/-- Right inverse identity `q * inv q = 1` for every non-null split quaternion over a field. -/
theorem mul_inv_self {q : SplitQuaternion K}
    (hq : QuaternionAlgebra.normForm (-1) 0 1 q ≠ 0) : q * inv q = 1 := by
  rw [inv_def, Algebra.mul_smul_comm, QuaternionAlgebra.self_mul_star,
    QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hq, QuaternionAlgebra.coe_one]

/-- Left inverse identity `inv q * q = 1` for every non-null split quaternion over a field. -/
theorem inv_mul_self {q : SplitQuaternion K}
    (hq : QuaternionAlgebra.normForm (-1) 0 1 q ≠ 0) : inv q * q = 1 := by
  rw [inv_def, Algebra.smul_mul_assoc, QuaternionAlgebra.star_mul_self,
    QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hq, QuaternionAlgebra.coe_one]

/-- `SplitQuaternion.inv` vanishes on the null cone `normForm (-1) 0 1 q = 0`. -/
theorem inv_eq_zero_of_normForm_eq_zero {q : SplitQuaternion K}
    (hq : QuaternionAlgebra.normForm (-1) 0 1 q = 0) : inv q = 0 := by
  rw [inv_def, hq, inv_zero, zero_smul]

@[simp] theorem inv_zero : inv (0 : SplitQuaternion K) = 0 :=
  inv_eq_zero_of_normForm_eq_zero (by simp [normForm_apply_eq])

@[simp] theorem inv_one : inv (1 : SplitQuaternion K) = 1 := by
  rw [inv_def]
  have h1 : QuaternionAlgebra.normForm (-1) 0 1 (1 : SplitQuaternion K) = 1 := by
    rw [normForm_apply_eq]; simp
  rw [h1, _root_.inv_one, one_smul, star_one]

/-- The reduced norm of `inv q` is the inverse of the reduced norm of `q` when `normForm q ≠ 0`. -/
theorem normForm_inv {q : SplitQuaternion K}
    (hq : QuaternionAlgebra.normForm (-1) 0 1 q ≠ 0) :
    QuaternionAlgebra.normForm (-1) 0 1 (inv q) =
      (QuaternionAlgebra.normForm (-1) 0 1 q)⁻¹ := by
  rw [inv_def, QuadraticMap.map_smul, smul_eq_mul, QuaternionAlgebra.normForm_star]
  field_simp [hq]

/-- `SplitQuaternion.inv q` agrees with the inverse produced by
`QuaternionAlgebra.unitOfNormUnit`. -/
theorem inv_eq_val_inv_unitOfNormUnit {q : SplitQuaternion K} (u : Kˣ)
    (hu : QuaternionAlgebra.normForm (-1) 0 1 q = u) :
    inv q = (↑(QuaternionAlgebra.unitOfNormUnit q u hu)⁻¹ : SplitQuaternion K) := by
  rw [QuaternionAlgebra.val_inv_unitOfNormUnit, inv_def, hu, Units.val_inv_eq_inv_val]

end FieldInv

section CausalAndEuclid

/-- A real split quaternion is *elliptic* (timelike) if its reduced norm is strictly positive. -/
def IsElliptic (q : SplitQuaternion ℝ) : Prop :=
  0 < QuaternionAlgebra.normForm (-1) 0 1 q

/-- A real split quaternion is *hyperbolic* (spacelike) if its reduced norm is strictly negative. -/
def IsHyperbolic (q : SplitQuaternion ℝ) : Prop :=
  QuaternionAlgebra.normForm (-1) 0 1 q < 0

/-- A real split quaternion is *parabolic* (nonzero null/isotropic) if it is nonzero with vanishing
reduced norm. -/
def IsParabolic (q : SplitQuaternion ℝ) : Prop :=
  q ≠ 0 ∧ QuaternionAlgebra.normForm (-1) 0 1 q = 0

@[simp, grind =] theorem isElliptic_iff {q : SplitQuaternion ℝ} :
    IsElliptic q ↔ 0 < QuaternionAlgebra.normForm (-1) 0 1 q := Iff.rfl

@[simp, grind =] theorem isHyperbolic_iff {q : SplitQuaternion ℝ} :
    IsHyperbolic q ↔ QuaternionAlgebra.normForm (-1) 0 1 q < 0 := Iff.rfl

@[simp, grind =] theorem isParabolic_iff {q : SplitQuaternion ℝ} :
    IsParabolic q ↔ q ≠ 0 ∧ QuaternionAlgebra.normForm (-1) 0 1 q = 0 := Iff.rfl

/-- Four-way causal partition of `SplitQuaternion ℝ`: every element is `0`, elliptic, hyperbolic,
or parabolic. -/
theorem eq_zero_or_isElliptic_or_isHyperbolic_or_isParabolic (q : SplitQuaternion ℝ) :
    q = 0 ∨ IsElliptic q ∨ IsHyperbolic q ∨ IsParabolic q := by
  by_cases hq : q = 0
  · exact Or.inl hq
  · rcases lt_trichotomy 0 (QuaternionAlgebra.normForm (-1) 0 1 q) with hpos | hzero | hneg
    · exact Or.inr (Or.inl hpos)
    · exact Or.inr (Or.inr (Or.inr ⟨hq, hzero.symm⟩))
    · exact Or.inr (Or.inr (Or.inl hneg))

theorem not_isElliptic_zero : ¬ IsElliptic (0 : SplitQuaternion ℝ) := by simp [normForm_apply_eq]

theorem not_isHyperbolic_zero : ¬ IsHyperbolic (0 : SplitQuaternion ℝ) := by
  simp [normForm_apply_eq]

theorem not_isParabolic_zero : ¬ IsParabolic (0 : SplitQuaternion ℝ) := by simp

theorem IsElliptic.ne_zero {q : SplitQuaternion ℝ} (hq : IsElliptic q) : q ≠ 0 := by
  rintro rfl; exact not_isElliptic_zero hq

theorem IsHyperbolic.ne_zero {q : SplitQuaternion ℝ} (hq : IsHyperbolic q) : q ≠ 0 := by
  rintro rfl; exact not_isHyperbolic_zero hq

theorem IsParabolic.ne_zero {q : SplitQuaternion ℝ} (hq : IsParabolic q) : q ≠ 0 := hq.1

theorem IsElliptic.not_isHyperbolic {q : SplitQuaternion ℝ} (hq : IsElliptic q) :
    ¬ IsHyperbolic q := not_lt.mpr hq.le

theorem IsHyperbolic.not_isElliptic {q : SplitQuaternion ℝ} (hq : IsHyperbolic q) :
    ¬ IsElliptic q := not_lt.mpr hq.le

theorem IsElliptic.not_isParabolic {q : SplitQuaternion ℝ} (hq : IsElliptic q) :
    ¬ IsParabolic q := fun hp ↦ hq.ne' hp.2

theorem IsHyperbolic.not_isParabolic {q : SplitQuaternion ℝ} (hq : IsHyperbolic q) :
    ¬ IsParabolic q := fun hp ↦ hq.ne hp.2

/-- Every elliptic real split quaternion is a unit. -/
theorem IsElliptic.isUnit {q : SplitQuaternion ℝ} (hq : IsElliptic q) : IsUnit q := by
  rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit]; exact isUnit_iff_ne_zero.mpr hq.ne'

/-- Every hyperbolic real split quaternion is a unit. -/
theorem IsHyperbolic.isUnit {q : SplitQuaternion ℝ} (hq : IsHyperbolic q) : IsUnit q := by
  rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit]; exact isUnit_iff_ne_zero.mpr hq.ne

/-- No parabolic real split quaternion is a unit. -/
theorem IsParabolic.not_isUnit {q : SplitQuaternion ℝ} (hq : IsParabolic q) : ¬ IsUnit q := by
  rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, hq.2]; exact not_isUnit_zero

/-- Every parabolic real split quaternion is a zero divisor, witnessed by `star q`. -/
theorem IsParabolic.exists_mul_eq_zero {q : SplitQuaternion ℝ} (hq : IsParabolic q) :
    ∃ r : SplitQuaternion ℝ, r ≠ 0 ∧ q * r = 0 := by
  refine ⟨star q, fun hs ↦ hq.1 (by simpa using congrArg star hs), ?_⟩
  rw [QuaternionAlgebra.self_mul_star, hq.2, QuaternionAlgebra.coe_zero]

/-- The generator `i` is elliptic. -/
theorem isElliptic_i : IsElliptic (i : SplitQuaternion ℝ) := by simp [isElliptic_iff]

/-- The generator `j` is hyperbolic. -/
theorem isHyperbolic_j : IsHyperbolic (j : SplitQuaternion ℝ) := by simp [isHyperbolic_iff]

/-- The nonzero sum `i + j` is parabolic (isotropic). -/
theorem isParabolic_i_add_j : IsParabolic ((i : SplitQuaternion ℝ) + j) := by
  refine ⟨fun h ↦ ?_, by rw [normForm_apply_eq]; simp⟩
  have hI := congrArg QuaternionAlgebra.imI h
  simp at hI

/-- Concrete nilpotent zero-divisor witness for the parabolic element `i + j`. -/
theorem i_add_j_mul_i_add_j : ((i : SplitQuaternion ℝ) + j) * (i + j) = 0 := by
  ext <;> simp

/-- Non-vacuity and non-tautology witnesses for `IsElliptic`, `IsHyperbolic`, and `IsParabolic`. -/
theorem exists_causal_witnesses :
    (∃ q : SplitQuaternion ℝ, IsElliptic q) ∧ (∃ q : SplitQuaternion ℝ, ¬ IsElliptic q) ∧
      (∃ q : SplitQuaternion ℝ, IsHyperbolic q) ∧ (∃ q : SplitQuaternion ℝ, ¬ IsHyperbolic q) ∧
      (∃ q : SplitQuaternion ℝ, IsParabolic q) ∧ (∃ q : SplitQuaternion ℝ, ¬ IsParabolic q) :=
  ⟨⟨i, isElliptic_i⟩, ⟨j, isHyperbolic_j.not_isElliptic⟩,
    ⟨j, isHyperbolic_j⟩, ⟨i, isElliptic_i.not_isHyperbolic⟩,
    ⟨i + j, isParabolic_i_add_j⟩, ⟨i, isElliptic_i.not_isParabolic⟩⟩

/-- Squared Euclidean norm `q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2` on `SplitQuaternion ℝ`. -/
def euclidNormSq (q : SplitQuaternion ℝ) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Euclidean norm `√(q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)` on `SplitQuaternion ℝ`. -/
noncomputable def euclidNorm (q : SplitQuaternion ℝ) : ℝ := Real.sqrt (euclidNormSq q)

theorem euclidNormSq_def (q : SplitQuaternion ℝ) :
    euclidNormSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by rfl

theorem euclidNorm_def (q : SplitQuaternion ℝ) :
    euclidNorm q = Real.sqrt (euclidNormSq q) := by rfl

/-- `euclidNormSq q` equals the scalar part `(q * conjI q).re`. -/
theorem euclidNormSq_eq_re_mul_conjI (q : SplitQuaternion ℝ) :
    euclidNormSq q = (q * conjI q).re := (re_mul_conjI q).symm

theorem euclidNormSq_nonneg (q : SplitQuaternion ℝ) : 0 ≤ euclidNormSq q := by
  rw [euclidNormSq_def]; positivity

@[simp]
theorem euclidNormSq_eq_zero_iff {q : SplitQuaternion ℝ} : euclidNormSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    rw [euclidNormSq_def] at h
    have h0 := sq_nonneg q.re
    have h1 := sq_nonneg q.imI
    have h2 := sq_nonneg q.imJ
    have h3 := sq_nonneg q.imK
    ext <;> simp <;> nlinarith
  · rintro rfl; simp [euclidNormSq_def]

@[simp]
theorem euclidNormSq_smul (r : ℝ) (q : SplitQuaternion ℝ) :
    euclidNormSq (r • q) = r ^ 2 * euclidNormSq q := by
  simp only [euclidNormSq_def, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul]; ring

theorem euclidNorm_nonneg (q : SplitQuaternion ℝ) : 0 ≤ euclidNorm q := Real.sqrt_nonneg _

@[simp] theorem euclidNorm_sq (q : SplitQuaternion ℝ) : euclidNorm q ^ 2 = euclidNormSq q :=
  Real.sq_sqrt (euclidNormSq_nonneg q)

@[simp] theorem euclidNorm_eq_zero_iff {q : SplitQuaternion ℝ} : euclidNorm q = 0 ↔ q = 0 := by
  rw [euclidNorm_def, Real.sqrt_eq_zero (euclidNormSq_nonneg q), euclidNormSq_eq_zero_iff]

@[simp] theorem euclidNorm_zero : euclidNorm (0 : SplitQuaternion ℝ) = 0 :=
  euclidNorm_eq_zero_iff.mpr rfl

@[simp] theorem euclidNorm_one : euclidNorm (1 : SplitQuaternion ℝ) = 1 := by
  simp [euclidNorm_def, euclidNormSq_def]

@[simp] theorem euclidNorm_neg (q : SplitQuaternion ℝ) : euclidNorm (-q) = euclidNorm q := by
  simp [euclidNorm_def, euclidNormSq_def]

@[simp] theorem euclidNorm_star (q : SplitQuaternion ℝ) : euclidNorm (star q) = euclidNorm q := by
  simp [euclidNorm_def, euclidNormSq_def]

@[simp] theorem euclidNorm_conjI (q : SplitQuaternion ℝ) : euclidNorm (conjI q) = euclidNorm q := by
  simp [euclidNorm_def, euclidNormSq_def]

/-- Absolute homogeneity of the Euclidean norm on `SplitQuaternion ℝ`. -/
@[simp]
theorem euclidNorm_smul (r : ℝ) (q : SplitQuaternion ℝ) :
    euclidNorm (r • q) = |r| * euclidNorm q := by
  rw [euclidNorm_def, euclidNormSq_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
    euclidNorm_def]

/-- Triangle inequality for the Euclidean norm on `SplitQuaternion ℝ`. -/
theorem euclidNorm_add_le (p q : SplitQuaternion ℝ) :
    euclidNorm (p + q) ≤ euclidNorm p + euclidNorm q := by
  have hcs :
      (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) ^ 2 ≤
        euclidNormSq p * euclidNormSq q := by
    rw [euclidNormSq_def, euclidNormSq_def]
    nlinarith [sq_nonneg (p.re * q.imI - p.imI * q.re), sq_nonneg (p.re * q.imJ - p.imJ * q.re),
      sq_nonneg (p.re * q.imK - p.imK * q.re), sq_nonneg (p.imI * q.imJ - p.imJ * q.imI),
      sq_nonneg (p.imI * q.imK - p.imK * q.imI), sq_nonneg (p.imJ * q.imK - p.imK * q.imJ)]
  have hprod :
      p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK ≤
        euclidNorm p * euclidNorm q := by
    have hsq : (euclidNorm p * euclidNorm q) ^ 2 = euclidNormSq p * euclidNormSq q := by
      rw [mul_pow, euclidNorm_sq, euclidNorm_sq]
    nlinarith [mul_nonneg (euclidNorm_nonneg p) (euclidNorm_nonneg q)]
  have hsum : euclidNormSq (p + q) ≤ (euclidNorm p + euclidNorm q) ^ 2 := by
    have hpq :
        euclidNormSq (p + q) = euclidNormSq p + euclidNormSq q +
          2 * (p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) := by
      simp only [euclidNormSq_def, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; ring
    rw [hpq]
    nlinarith [euclidNorm_sq p, euclidNorm_sq q]
  rw [euclidNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (euclidNorm_nonneg p) (euclidNorm_nonneg q), hsum⟩

/-- The absolute value of the indefinite reduced norm is bounded by the squared Euclidean norm. -/
theorem abs_normForm_le_euclidNormSq (q : SplitQuaternion ℝ) :
    |QuaternionAlgebra.normForm (-1) 0 1 q| ≤ euclidNormSq q := by
  rw [normForm_apply_eq, euclidNormSq_def, abs_le]
  constructor <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

end CausalAndEuclid

/-! ### 4. Matrix representations -/

section RealMatrix2

variable {R : Type*} [CommRing R]

private def castThird {c₁ c₂ c₃ c₃' : R} (h : c₃ = c₃') :
    ℍ[R,c₁,c₂,c₃] ≃ₐ[R] ℍ[R,c₁,c₂,c₃'] := h ▸ AlgEquiv.refl

private theorem castThird_apply_coords {c₁ c₂ c₃ c₃' : R} (h : c₃ = c₃') (q : ℍ[R,c₁,c₂,c₃]) :
    (castThird h q).re = q.re ∧ (castThird h q).imI = q.imI ∧
      (castThird h q).imJ = q.imJ ∧ (castThird h q).imK = q.imK := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

variable [Invertible (2 : R)]

/-- Explicit `R`-algebra isomorphism `SplitQuaternion R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R` whenever
`2` is invertible in `R`, constructed from `TauCeti.QuaternionAlgebra.secondSquareEquivMatrix`. -/
noncomputable def toRealMatrixEquiv :
    SplitQuaternion R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (castThird (one_pow 2 : ((1 : Rˣ) : R) ^ 2 = 1).symm).trans
    (TauCeti.QuaternionAlgebra.secondSquareEquivMatrix (-1 : Rˣ) (1 : Rˣ))

/-- Explicit `2 × 2` entry formula for `SplitQuaternion.toRealMatrixEquiv`. -/
theorem toRealMatrixEquiv_apply (q : SplitQuaternion R) :
    toRealMatrixEquiv q =
      !![q.re + q.imJ, -q.imI + q.imK; q.imI + q.imK, q.re - q.imJ] := by
  rw [toRealMatrixEquiv, AlgEquiv.trans_apply,
    TauCeti.QuaternionAlgebra.secondSquareEquivMatrix_apply]
  obtain ⟨hre, hI, hJ, hK⟩ := castThird_apply_coords (one_pow 2 : ((1 : Rˣ) : R) ^ 2 = 1).symm q
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hre, hI, hJ, hK]

/-- Explicit inverse coordinate formula for `SplitQuaternion.toRealMatrixEquiv`. -/
theorem toRealMatrixEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) R) :
    toRealMatrixEquiv.symm M =
      ⟨⅟(2 : R) * (M 0 0 + M 1 1), ⅟(2 : R) * (-M 0 1 + M 1 0),
        ⅟(2 : R) * (M 0 0 - M 1 1), ⅟(2 : R) * (M 1 0 + M 0 1)⟩ := by
  apply toRealMatrixEquiv.injective
  rw [AlgEquiv.apply_symm_apply, toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp <;> grind [invOf_mul_self]

/-- The determinant of `toRealMatrixEquiv q` equals the reduced norm `normForm (-1) 0 1 q`. -/
theorem det_toRealMatrixEquiv (q : SplitQuaternion R) :
    (toRealMatrixEquiv q).det = QuaternionAlgebra.normForm (-1) 0 1 q :=
  QuaternionAlgebra.det_apply_eq_normForm_of_algEquiv_matrix toRealMatrixEquiv q

/-- The trace of `toRealMatrixEquiv q` equals `2 * q.re` (the reduced trace). -/
theorem trace_toRealMatrixEquiv (q : SplitQuaternion R) :
    (toRealMatrixEquiv q).trace = 2 * q.re := by
  rw [QuaternionAlgebra.trace_algEquiv_matrix toRealMatrixEquiv q,
    QuaternionAlgebra.reducedTrace_zero_middle]

/-- Group isomorphism `unitary (SplitQuaternion R) ≃* Matrix.SpecialLinearGroup (Fin 2) R`
induced by `toRealMatrixEquiv` via `QuaternionAlgebra.unitaryEquivSpecialLinearOfAlgEquiv`. -/
noncomputable def unitaryEquivSL2 :
    unitary (SplitQuaternion R) ≃* Matrix.SpecialLinearGroup (Fin 2) R :=
  QuaternionAlgebra.unitaryEquivSpecialLinearOfAlgEquiv toRealMatrixEquiv

@[simp]
theorem coe_unitaryEquivSL2_apply (q : unitary (SplitQuaternion R)) :
    ((unitaryEquivSL2 q : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = toRealMatrixEquiv (q : SplitQuaternion R) :=
  QuaternionAlgebra.coe_unitaryEquivSpecialLinearOfAlgEquiv_apply toRealMatrixEquiv q

@[simp]
theorem coe_unitaryEquivSL2_symm_apply (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (unitaryEquivSL2.symm A : SplitQuaternion R) = toRealMatrixEquiv.symm A :=
  QuaternionAlgebra.coe_unitaryEquivSpecialLinearOfAlgEquiv_symm_apply toRealMatrixEquiv A

end RealMatrix2

section ComplexMatrix2

/-- Faithful `ℝ`-algebra embedding `SplitQuaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ` mapping
`q ↦ !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩]`. -/
def toComplexMatrix : SplitQuaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp
  map_mul' p q := by
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp
  map_add' p q := by
    ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit entry formula for `SplitQuaternion.toComplexMatrix`. -/
theorem toComplexMatrix_apply (q : SplitQuaternion ℝ) :
    toComplexMatrix q =
      !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩] := by rfl

/-- `SplitQuaternion.toComplexMatrix` is injective. -/
theorem toComplexMatrix_injective : Function.Injective toComplexMatrix := by
  intro p q hpq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hpq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hpq
  simp only [toComplexMatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ext_iff] at h00 h01
  exact QuaternionAlgebra.ext h00.1 h00.2 h01.1 h01.2

/-- `toComplexMatrix` intertwines `conjI` with conjugate transpose `ᴴ`. -/
@[simp]
theorem toComplexMatrix_conjI (q : SplitQuaternion ℝ) :
    toComplexMatrix (conjI q) = (toComplexMatrix q)ᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [toComplexMatrix_apply, Matrix.conjTranspose_apply]

/-- The determinant of `toComplexMatrix q` equals the reduced norm coerced into `ℂ`. -/
@[simp]
theorem det_toComplexMatrix (q : SplitQuaternion ℝ) :
    (toComplexMatrix q).det = ((QuaternionAlgebra.normForm (-1 : ℝ) 0 1 q : ℝ) : ℂ) := by
  rw [toComplexMatrix_apply, Matrix.det_fin_two_of, normForm_apply_eq]
  apply Complex.ext <;> simp [sq] <;> ring

/-- The trace of `toComplexMatrix q` equals `2 * q.re` coerced into `ℂ`. -/
@[simp]
theorem trace_toComplexMatrix (q : SplitQuaternion ℝ) :
    (toComplexMatrix q).trace = ((2 * q.re : ℝ) : ℂ) := by
  rw [toComplexMatrix_apply, Matrix.trace_fin_two_of]
  apply Complex.ext <;> simp [two_mul]

/-- Characterization of the range of `toComplexMatrix` as the real form
`{M ∈ M₂(ℂ) | M 1 1 = star (M 0 0) ∧ M 1 0 = star (M 0 1)}`. -/
theorem mem_range_toComplexMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ Set.range toComplexMatrix ↔ M 1 1 = star (M 0 0) ∧ M 1 0 = star (M 0 1) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp [toComplexMatrix_apply, Complex.ext_iff]
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> simp [toComplexMatrix_apply, h₁, h₂, Complex.ext_iff]

end ComplexMatrix2

section RealMatrix4

variable {R : Type*} [CommRing R]

/-- Left regular `4 × 4` matrix representation of `SplitQuaternion R` in the standard ordered
basis `QuaternionAlgebra.basisOneIJK (-1) 0 1 = (1, i, j, k)`. -/
noncomputable def toRealMatrix4 : SplitQuaternion R →ₐ[R] Matrix (Fin 4) (Fin 4) R :=
  Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 1)

theorem toRealMatrix4_def :
    (toRealMatrix4 : SplitQuaternion R →ₐ[R] Matrix (Fin 4) (Fin 4) R) =
      Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 1) := by rfl

/-- Explicit `4 × 4` entry formula for `SplitQuaternion.toRealMatrix4`. -/
theorem toRealMatrix4_apply (q : SplitQuaternion R) :
    toRealMatrix4 q =
      Matrix.of ![![q.re, -q.imI, q.imJ, q.imK],
        ![q.imI, q.re, q.imK, -q.imJ],
        ![q.imJ, q.imK, q.re, -q.imI],
        ![q.imK, -q.imJ, q.imI, q.re]] := by
  rw [toRealMatrix4_def, QuaternionAlgebra.leftMulMatrix_basisOneIJK]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- `toRealMatrix4` intertwines `conjI` with matrix transpose `ᵀ`. -/
@[simp]
theorem toRealMatrix4_conjI (q : SplitQuaternion R) :
    toRealMatrix4 (conjI q) = (toRealMatrix4 q)ᵀ := by
  rw [toRealMatrix4_apply, toRealMatrix4_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The determinant of `toRealMatrix4 q` equals the square of the reduced norm. -/
@[simp]
theorem det_toRealMatrix4 (q : SplitQuaternion R) :
    (toRealMatrix4 q).det = QuaternionAlgebra.normForm (-1) 0 1 q ^ 2 := by
  rw [toRealMatrix4_def, ← Algebra.toMatrix_lmul_eq,
    LinearMap.det_toMatrix (QuaternionAlgebra.basisOneIJK (-1 : R) 0 1),
    QuaternionAlgebra.det_mulLeft]

/-- The trace of `toRealMatrix4 q` equals `4 * q.re`. -/
@[simp]
theorem trace_toRealMatrix4 (q : SplitQuaternion R) : (toRealMatrix4 q).trace = 4 * q.re := by
  rw [toRealMatrix4_apply, Matrix.trace]; simp [Fin.sum_univ_four]; ring

/-- `SplitQuaternion.toRealMatrix4` is injective. -/
theorem toRealMatrix4_injective : Function.Injective (toRealMatrix4 (R := R)) := by
  intro p q hpq
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R ↦ M 0 0) hpq
  have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R ↦ M 1 0) hpq
  have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R ↦ M 2 0) hpq
  have h3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R ↦ M 3 0) hpq
  simp only [toRealMatrix4_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  exact QuaternionAlgebra.ext h0 h1 h2 h3

end RealMatrix4

/-! ### 5. Exponential, principal logarithm, and rotor action -/

section ExpLog

/-- The pure reduced norm `q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2` of a real split quaternion `q`,
governing the elliptic (`> 0`), hyperbolic (`< 0`), and parabolic (`= 0`) branches of `exp`. -/
def pureNormSq (q : SplitQuaternion ℝ) : ℝ := q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2

theorem pureNormSq_def (q : SplitQuaternion ℝ) :
    pureNormSq q = q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by rfl

/-- `pureNormSq q` equals the reduced norm of the pure part `im q`. -/
theorem pureNormSq_eq_normForm_im (q : SplitQuaternion ℝ) :
    pureNormSq q = QuaternionAlgebra.normForm (-1) 0 1 (im q) := by
  rw [pureNormSq_def, normForm_apply_eq]; simp

/-- Decomposition of `normForm (-1) 0 1 q` into scalar square plus `pureNormSq q`. -/
theorem normForm_eq_re_sq_add_pureNormSq (q : SplitQuaternion ℝ) :
    QuaternionAlgebra.normForm (-1) 0 1 q = q.re ^ 2 + pureNormSq q := by
  rw [normForm_apply_eq, pureNormSq_def]; ring

@[simp] theorem pureNormSq_zero : pureNormSq (0 : SplitQuaternion ℝ) = 0 := by simp [pureNormSq_def]

@[simp] theorem pureNormSq_coe (r : ℝ) : pureNormSq (r : SplitQuaternion ℝ) = 0 := by
  simp [pureNormSq_def]

@[simp] theorem pureNormSq_im (q : SplitQuaternion ℝ) : pureNormSq (im q) = pureNormSq q := by
  simp [pureNormSq_def]

@[simp] theorem pureNormSq_smul (r : ℝ) (q : SplitQuaternion ℝ) :
    pureNormSq (r • q) = r ^ 2 * pureNormSq q := by
  simp only [pureNormSq_def, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul]; ring

@[simp] theorem pureNormSq_coe_add (r : ℝ) (q : SplitQuaternion ℝ) :
    pureNormSq ((r : SplitQuaternion ℝ) + q) = pureNormSq q := by simp [pureNormSq_def]

/-- The square of `im q` equals `(-pureNormSq q : SplitQuaternion ℝ)`. -/
theorem sq_im_eq_neg_pureNormSq (q : SplitQuaternion ℝ) :
    (im q) ^ 2 = (-(pureNormSq q) : SplitQuaternion ℝ) := by
  rw [sq_im, pureNormSq_def, ← QuaternionAlgebra.coe_neg]
  congr 1; ring

/-- Three-branch closed-form exponential map on `SplitQuaternion ℝ`:
`e^a (cos ν + (sin ν / ν) • im q)` if `pureNormSq q > 0`,
`e^a (cosh ν + (sinh ν / ν) • im q)` if `pureNormSq q < 0`, and
`e^a (1 + im q)` if `pureNormSq q = 0`. -/
noncomputable def exp (q : SplitQuaternion ℝ) : SplitQuaternion ℝ :=
  if 0 < pureNormSq q then
    let ν := Real.sqrt (pureNormSq q)
    Real.exp q.re • ((Real.cos ν : SplitQuaternion ℝ) + (Real.sin ν / ν) • im q)
  else if pureNormSq q < 0 then
    let ν := Real.sqrt (-pureNormSq q)
    Real.exp q.re • ((Real.cosh ν : SplitQuaternion ℝ) + (Real.sinh ν / ν) • im q)
  else
    Real.exp q.re • (1 + im q)

theorem exp_def (q : SplitQuaternion ℝ) :
    exp q =
      if 0 < pureNormSq q then
        let ν := Real.sqrt (pureNormSq q)
        Real.exp q.re • ((Real.cos ν : SplitQuaternion ℝ) + (Real.sin ν / ν) • im q)
      else if pureNormSq q < 0 then
        let ν := Real.sqrt (-pureNormSq q)
        Real.exp q.re • ((Real.cosh ν : SplitQuaternion ℝ) + (Real.sinh ν / ν) • im q)
      else
        Real.exp q.re • (1 + im q) := by rfl

private theorem normForm_coe_add_smul_im (α β : ℝ) (q : SplitQuaternion ℝ) :
    QuaternionAlgebra.normForm (-1) 0 1 ((α : SplitQuaternion ℝ) + β • im q) =
      α ^ 2 + β ^ 2 * pureNormSq q := by
  rw [normForm_apply_eq, pureNormSq_def]; simp; ring

private theorem coe_add_smul_im_mul (α₁ β₁ α₂ β₂ : ℝ) (q : SplitQuaternion ℝ) :
    ((α₁ : SplitQuaternion ℝ) + β₁ • im q) * ((α₂ : SplitQuaternion ℝ) + β₂ • im q) =
      ((α₁ * α₂ - β₁ * β₂ * pureNormSq q : ℝ) : SplitQuaternion ℝ) +
        (α₁ * β₂ + β₁ * α₂) • im q := by
  ext <;> simp [pureNormSq_def, sq] <;> ring

private theorem exp_smul_of_pureNormSq_pos {q : SplitQuaternion ℝ} (hp : 0 < pureNormSq q)
    (r : ℝ) :
    exp (r • q) =
      Real.exp (r * q.re) •
        ((Real.cos (r * Real.sqrt (pureNormSq q)) : SplitQuaternion ℝ) +
          (Real.sin (r * Real.sqrt (pureNormSq q)) / Real.sqrt (pureNormSq q)) • im q) := by
  set ν := Real.sqrt (pureNormSq q)
  have hν : 0 < ν := Real.sqrt_pos.mpr hp
  by_cases hr : r = 0
  · subst hr; simp [exp_def]
  · have hpr : 0 < pureNormSq (r • q) := by
      rw [pureNormSq_smul]; exact mul_pos (sq_pos_of_ne_zero hr) hp
    have hsqrt : Real.sqrt (pureNormSq (r • q)) = |r| * ν := by
      rw [pureNormSq_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    rw [exp_def]; simp only [hpr, ↓reduceIte, QuaternionAlgebra.re_smul, smul_eq_mul, hsqrt,
      im_smul, smul_smul]
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · rw [abs_of_neg hrneg, neg_mul, Real.cos_neg, Real.sin_neg]
      congr 2; field_simp [hr, hν.ne']
    · rw [abs_of_pos hrpos]
      congr 2; field_simp [hr, hν.ne']

private theorem exp_smul_of_pureNormSq_neg {q : SplitQuaternion ℝ} (hp : pureNormSq q < 0)
    (r : ℝ) :
    exp (r • q) =
      Real.exp (r * q.re) •
        ((Real.cosh (r * Real.sqrt (-pureNormSq q)) : SplitQuaternion ℝ) +
          (Real.sinh (r * Real.sqrt (-pureNormSq q)) / Real.sqrt (-pureNormSq q)) • im q) := by
  set ν := Real.sqrt (-pureNormSq q)
  have hν : 0 < ν := Real.sqrt_pos.mpr (neg_pos.mpr hp)
  by_cases hr : r = 0
  · subst hr; simp [exp_def]
  · have hpr : pureNormSq (r • q) < 0 := by
      rw [pureNormSq_smul]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) hp
    have hsqrt : Real.sqrt (-pureNormSq (r • q)) = |r| * ν := by
      rw [pureNormSq_smul, ← mul_neg, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    rw [exp_def]; simp only [not_lt.mpr hpr.le, hpr, ↓reduceIte, QuaternionAlgebra.re_smul,
      smul_eq_mul, hsqrt, im_smul, smul_smul]
    rcases lt_or_gt_of_ne hr with hrneg | hrpos
    · rw [abs_of_neg hrneg, neg_mul, Real.cosh_neg, Real.sinh_neg]
      congr 2; field_simp [hr, hν.ne']
    · rw [abs_of_pos hrpos]
      congr 2; field_simp [hr, hν.ne']

private theorem exp_smul_of_pureNormSq_eq_zero {q : SplitQuaternion ℝ} (hp : pureNormSq q = 0)
    (r : ℝ) : exp (r • q) = Real.exp (r * q.re) • (1 + r • im q) := by
  have hpr : pureNormSq (r • q) = 0 := by rw [pureNormSq_smul, hp, mul_zero]
  rw [exp_def]; simp only [hpr, lt_irrefl, ↓reduceIte, QuaternionAlgebra.re_smul, smul_eq_mul,
    im_smul]

/-- The exponential of `0` is `1`. -/
@[simp] theorem exp_zero : exp (0 : SplitQuaternion ℝ) = 1 := by simp [exp_def]

/-- The exponential of a real scalar `r` is the real exponential `Real.exp r`. -/
@[simp]
theorem exp_coe (r : ℝ) : exp (r : SplitQuaternion ℝ) = (Real.exp r : SplitQuaternion ℝ) := by
  rw [exp_def]
  simp only [pureNormSq_coe, lt_irrefl, ↓reduceIte, QuaternionAlgebra.re_coe, im_coe, add_zero,
    ← QuaternionAlgebra.coe_one, QuaternionAlgebra.smul_coe, mul_one]

/-- Euler's formula along the elliptic axis `i`: `exp (θ • i) = cos θ + sin θ • i`. -/
theorem exp_smul_i (θ : ℝ) :
    exp (θ • (i : SplitQuaternion ℝ)) = (Real.cos θ : SplitQuaternion ℝ) + Real.sin θ • i := by
  have hp : pureNormSq (i : SplitQuaternion ℝ) = 1 := by simp [pureNormSq_def]
  rw [exp_smul_of_pureNormSq_pos (by rw [hp]; exact one_pos) θ]; simp [hp]

/-- Hyperbolic Euler formula along `j`: `exp (θ • j) = cosh θ + sinh θ • j`. -/
theorem exp_smul_j (θ : ℝ) :
    exp (θ • (j : SplitQuaternion ℝ)) = (Real.cosh θ : SplitQuaternion ℝ) + Real.sinh θ • j := by
  have hp : pureNormSq (j : SplitQuaternion ℝ) = -1 := by simp [pureNormSq_def]
  rw [exp_smul_of_pureNormSq_neg (by rw [hp]; norm_num) θ]; simp [hp]

/-- Hyperbolic Euler formula along `k`: `exp (θ • k) = cosh θ + sinh θ • k`. -/
theorem exp_smul_k (θ : ℝ) :
    exp (θ • (k : SplitQuaternion ℝ)) = (Real.cosh θ : SplitQuaternion ℝ) + Real.sinh θ • k := by
  have hp : pureNormSq (k : SplitQuaternion ℝ) = -1 := by simp [pureNormSq_def]
  rw [exp_smul_of_pureNormSq_neg (by rw [hp]; norm_num) θ]; simp [hp]

/-- Determinant law for the split-quaternion exponential:
`normForm (-1) 0 1 (exp q) = Real.exp (2 * q.re)`. -/
@[simp]
theorem normForm_exp (q : SplitQuaternion ℝ) :
    QuaternionAlgebra.normForm (-1) 0 1 (exp q) = Real.exp (2 * q.re) := by
  have hexp : Real.exp q.re * Real.exp q.re = Real.exp (2 * q.re) := by
    rw [← Real.exp_add, two_mul]
  rw [exp_def]
  split_ifs with hpos hneg
  · set ν := Real.sqrt (pureNormSq q)
    have hν : ν ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hνsq : ν ^ 2 = pureNormSq q := Real.sq_sqrt hpos.le
    rw [QuadraticMap.map_smul, smul_eq_mul, normForm_coe_add_smul_im]
    have h1 : Real.cos ν ^ 2 + (Real.sin ν / ν) ^ 2 * pureNormSq q = 1 := by
      rw [← hνsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hν), Real.cos_sq_add_sin_sq]
    rw [h1, mul_one, hexp]
  · set ν := Real.sqrt (-pureNormSq q)
    have hν : ν ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
    have hνsq : ν ^ 2 = -pureNormSq q := Real.sq_sqrt (neg_pos.mpr hneg).le
    rw [QuadraticMap.map_smul, smul_eq_mul, normForm_coe_add_smul_im]
    have h1 : Real.cosh ν ^ 2 + (Real.sinh ν / ν) ^ 2 * pureNormSq q = 1 := by
      have hp : pureNormSq q = -(ν ^ 2) := by linarith
      rw [hp, div_pow, mul_neg, div_mul_cancel₀ _ (pow_ne_zero 2 hν), ← sub_eq_add_neg,
        Real.cosh_sq_sub_sinh_sq]
    rw [h1, mul_one, hexp]
  · have hp0 : pureNormSq q = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have h1 : (1 : SplitQuaternion ℝ) + im q = ((1 : ℝ) : SplitQuaternion ℝ) + (1 : ℝ) • im q := by
      simp
    rw [h1, normForm_coe_add_smul_im, hp0]
    simp [hexp]

/-- Every pure real split quaternion exponentiates into `unitary (SplitQuaternion ℝ)`. -/
theorem exp_mem_unitary_of_re_eq_zero {q : SplitQuaternion ℝ} (hq : q.re = 0) :
    exp q ∈ unitary (SplitQuaternion ℝ) := by
  rw [QuaternionAlgebra.mem_unitary_iff_normForm_eq_one, normForm_exp, hq, mul_zero, Real.exp_zero]

/-- One-parameter subgroup homomorphism law `exp ((s + t) • q) = exp (s • q) * exp (t • q)`. -/
theorem exp_add_smul (s t : ℝ) (q : SplitQuaternion ℝ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  have hexp : Real.exp ((s + t) * q.re) = Real.exp (s * q.re) * Real.exp (t * q.re) := by
    rw [add_mul, Real.exp_add]
  rcases lt_trichotomy 0 (pureNormSq q) with hpos | hzero | hneg
  · set ν := Real.sqrt (pureNormSq q)
    have hν : ν ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hνsq : ν ^ 2 = pureNormSq q := Real.sq_sqrt hpos.le
    rw [exp_smul_of_pureNormSq_pos hpos (s + t), exp_smul_of_pureNormSq_pos hpos s,
      exp_smul_of_pureNormSq_pos hpos t, smul_mul_smul_comm, hexp, coe_add_smul_im_mul]
    congr 1
    have hre : Real.cos ((s + t) * ν) = Real.cos (s * ν) * Real.cos (t * ν) -
        Real.sin (s * ν) / ν * (Real.sin (t * ν) / ν) * pureNormSq q := by
      rw [add_mul, Real.cos_add, ← hνsq]; field_simp [hν]
    have him : Real.sin ((s + t) * ν) / ν = Real.cos (s * ν) * (Real.sin (t * ν) / ν) +
        Real.sin (s * ν) / ν * Real.cos (t * ν) := by
      rw [add_mul, Real.sin_add]; field_simp [hν]; ring
    rw [hre, him]
  · have hp0 : pureNormSq q = 0 := hzero.symm
    rw [exp_smul_of_pureNormSq_eq_zero hp0 (s + t), exp_smul_of_pureNormSq_eq_zero hp0 s,
      exp_smul_of_pureNormSq_eq_zero hp0 t, smul_mul_smul_comm, hexp]
    congr 1
    have h1 (r : ℝ) : (1 : SplitQuaternion ℝ) + r • im q =
        ((1 : ℝ) : SplitQuaternion ℝ) + r • im q := by simp
    rw [h1, h1, h1, coe_add_smul_im_mul, hp0]
    simp [add_comm]
  · set ν := Real.sqrt (-pureNormSq q)
    have hν : ν ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
    have hνsq : ν ^ 2 = -pureNormSq q := Real.sq_sqrt (neg_pos.mpr hneg).le
    rw [exp_smul_of_pureNormSq_neg hneg (s + t), exp_smul_of_pureNormSq_neg hneg s,
      exp_smul_of_pureNormSq_neg hneg t, smul_mul_smul_comm, hexp, coe_add_smul_im_mul]
    congr 1
    have hp : pureNormSq q = -(ν ^ 2) := by linarith
    have hre : Real.cosh ((s + t) * ν) = Real.cosh (s * ν) * Real.cosh (t * ν) -
        Real.sinh (s * ν) / ν * (Real.sinh (t * ν) / ν) * pureNormSq q := by
      rw [add_mul, Real.cosh_add, hp]; field_simp [hν]; ring
    have him : Real.sinh ((s + t) * ν) / ν = Real.cosh (s * ν) * (Real.sinh (t * ν) / ν) +
        Real.sinh (s * ν) / ν * Real.cosh (t * ν) := by
      rw [add_mul, Real.sinh_add]; field_simp [hν]; ring
    rw [hre, him]

/-- Every exponential `exp q` has explicit right inverse `exp (-q)`. -/
@[simp] theorem exp_mul_exp_neg (q : SplitQuaternion ℝ) : exp q * exp (-q) = 1 := by
  have h := exp_add_smul 1 (-1) q; simpa using h.symm

/-- Every exponential `exp q` has explicit left inverse `exp (-q)`. -/
@[simp] theorem exp_neg_mul_exp (q : SplitQuaternion ℝ) : exp (-q) * exp q = 1 := by
  have h := exp_add_smul (-1) 1 q; simpa using h.symm

/-- Concrete witness that `exp` does not satisfy `exp (p + q) = exp p * exp q` for non-commuting
split quaternions: `exp (i + j) ≠ exp i * exp j`. -/
theorem exp_noncomm_witness : exp ((i : SplitQuaternion ℝ) + j) ≠ exp i * exp j := by
  intro h
  have hp0 : pureNormSq ((i : SplitQuaternion ℝ) + j) = 0 := by simp [pureNormSq_def]
  have hLHS : exp ((i : SplitQuaternion ℝ) + j) = 1 + i + j := by
    rw [exp_def]; simp only [hp0, lt_irrefl, ↓reduceIte]; ext <;> simp
  have hI : exp (i : SplitQuaternion ℝ) = (Real.cos 1 : SplitQuaternion ℝ) + Real.sin 1 • i := by
    simpa using exp_smul_i 1
  have hJ : exp (j : SplitQuaternion ℝ) = (Real.cosh 1 : SplitQuaternion ℝ) + Real.sinh 1 • j := by
    simpa using exp_smul_j 1
  have hK := congrArg QuaternionAlgebra.imK h
  rw [hLHS, hI, hJ, imK_mul] at hK
  simp only [QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_one, imK_i, imK_j, add_zero,
    QuaternionAlgebra.re_add, QuaternionAlgebra.re_coe, QuaternionAlgebra.re_smul, re_i, re_j,
    smul_eq_mul, mul_zero, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_coe,
    QuaternionAlgebra.imI_smul, imI_i, imI_j, mul_one, zero_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imJ_smul, imJ_i, imJ_j,
    QuaternionAlgebra.imK_coe, QuaternionAlgebra.imK_smul, sub_zero] at hK
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  linarith [mul_pos hsin hsinh]

/-- Principal logarithm on elliptic elements (`0 < normForm (-1) 0 1 q`) of `SplitQuaternion ℝ`,
defined across all three pure-norm regimes (`pureNormSq q > 0`, `< 0`, `= 0`). -/
noncomputable def log (q : SplitQuaternion ℝ) : SplitQuaternion ℝ :=
  let r := Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)
  if 0 < pureNormSq q then
    (Real.log r : SplitQuaternion ℝ) +
      (Real.arccos (q.re / r) / Real.sqrt (pureNormSq q)) • im q
  else if pureNormSq q < 0 then
    (Real.log r : SplitQuaternion ℝ) +
      (Real.arcosh (q.re / r) / Real.sqrt (-pureNormSq q)) • im q
  else
    (Real.log r : SplitQuaternion ℝ) + r⁻¹ • im q

theorem log_def (q : SplitQuaternion ℝ) :
    log q =
      let r := Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)
      if 0 < pureNormSq q then
        (Real.log r : SplitQuaternion ℝ) +
          (Real.arccos (q.re / r) / Real.sqrt (pureNormSq q)) • im q
      else if pureNormSq q < 0 then
        (Real.log r : SplitQuaternion ℝ) +
          (Real.arcosh (q.re / r) / Real.sqrt (-pureNormSq q)) • im q
      else
        (Real.log r : SplitQuaternion ℝ) + r⁻¹ • im q := by rfl

@[simp]
theorem re_log (q : SplitQuaternion ℝ) :
    (log q).re = Real.log (Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)) := by
  rw [log_def]; split_ifs <;> simp

@[simp]
theorem log_one : log (1 : SplitQuaternion ℝ) = 0 := by
  have h1 : QuaternionAlgebra.normForm (-1) 0 1 (1 : SplitQuaternion ℝ) = 1 := by
    rw [normForm_apply_eq]; simp
  simp [log_def, h1, pureNormSq_def]

/-- For positive real scalars `r > 0`, `log r = Real.log r`. -/
theorem log_coe {r : ℝ} (hr : 0 < r) :
    log (r : SplitQuaternion ℝ) = (Real.log r : SplitQuaternion ℝ) := by
  have hn : QuaternionAlgebra.normForm (-1) 0 1 (r : SplitQuaternion ℝ) = r ^ 2 := by
    rw [normForm_apply_eq]; simp
  rw [log_def]
  simp only [pureNormSq_coe, lt_irrefl, ↓reduceIte, hn, Real.sqrt_sq hr.le, im_coe, smul_zero,
    add_zero]

/-- Right-inverse identity `exp (log q) = q` for every elliptic split quaternion with strictly
positive pure norm (`0 < pureNormSq q`), without requiring `0 < q.re`. -/
theorem exp_log_of_pureNormSq_pos {q : SplitQuaternion ℝ}
    (hN : 0 < QuaternionAlgebra.normForm (-1) 0 1 q) (hp : 0 < pureNormSq q) :
    exp (log q) = q := by
  set r := Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)
  have hr : 0 < r := Real.sqrt_pos.mpr hN
  have hrsq : r ^ 2 = QuaternionAlgebra.normForm (-1) 0 1 q := Real.sq_sqrt hN.le
  set s := Real.sqrt (pureNormSq q)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hssq : s ^ 2 = pureNormSq q := Real.sq_sqrt hp.le
  have hre_sq : q.re ^ 2 < r ^ 2 := by rw [hrsq, normForm_eq_re_sq_add_pureNormSq]; linarith
  have hlt1 : q.re / r < 1 := by rw [div_lt_one hr]; nlinarith [sq_nonneg (r - q.re)]
  have hgt_neg1 : -1 < q.re / r := by rw [lt_div_iff₀ hr]; nlinarith [sq_nonneg (r + q.re)]
  set ν := Real.arccos (q.re / r)
  have hν : 0 < ν := Real.arccos_pos.mpr hlt1
  have hlog : log q = (Real.log r : SplitQuaternion ℝ) + (ν / s) • im q := by
    rw [log_def]; simp only [hp, ↓reduceIte]; rfl
  have hplog : pureNormSq (log q) = ν ^ 2 := by
    rw [hlog, pureNormSq_coe_add, pureNormSq_smul, pureNormSq_im, div_pow, hssq,
      div_mul_cancel₀ _ hp.ne']
  have hcos : Real.cos ν = q.re / r := Real.cos_arccos hgt_neg1.le hlt1.le
  have hsin : Real.sin ν = s / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - (q.re / r) ^ 2 = pureNormSq q / r ^ 2 := by
      have hdecomp : pureNormSq q = r ^ 2 - q.re ^ 2 := by
        rw [hrsq, normForm_eq_re_sq_add_pureNormSq]; ring
      rw [hdecomp]; field_simp [hr.ne']
    rw [h1, Real.sqrt_div hp.le, Real.sqrt_sq hr.le]
  have hexp_re : Real.exp (log q).re = r := by rw [re_log]; exact Real.exp_log hr
  have hplog_pos : 0 < pureNormSq (log q) := by rw [hplog]; exact pow_pos hν 2
  rw [exp_def]
  simp only [hplog_pos, ↓reduceIte]
  rw [hexp_re, hplog, Real.sqrt_sq hν.le, hcos, hsin, hlog]
  simp only [im_add, im_coe, zero_add, im_smul, im_idem, smul_smul, smul_add,
    QuaternionAlgebra.smul_coe]
  have hc1 : r * (q.re / r) = q.re := mul_div_cancel₀ q.re hr.ne'
  have hc2 : r * (s / r / ν * (ν / s)) = 1 := by field_simp [hr.ne', hs.ne', hν.ne']
  rw [hc1, hc2, one_smul, ← eq_coe_re_add_im]

/-- Right-inverse identity `exp (log q) = q` for every elliptic split quaternion with positive
scalar part (`0 < normForm (-1) 0 1 q` and `0 < q.re`). -/
theorem exp_log {q : SplitQuaternion ℝ}
    (hN : 0 < QuaternionAlgebra.normForm (-1) 0 1 q) (hre : 0 < q.re) :
    exp (log q) = q := by
  rcases lt_trichotomy 0 (pureNormSq q) with hpos | hzero | hneg
  · exact exp_log_of_pureNormSq_pos hN hpos
  · have hp0 : pureNormSq q = 0 := hzero.symm
    set r := Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)
    have hr : 0 < r := Real.sqrt_pos.mpr hN
    have hreq : r = q.re := by
      rw [show r = Real.sqrt (q.re ^ 2) by
        simp only [r, normForm_eq_re_sq_add_pureNormSq, hp0, add_zero], Real.sqrt_sq hre.le]
    have hlog : log q = (Real.log r : SplitQuaternion ℝ) + r⁻¹ • im q := by
      rw [log_def]; simp only [hp0, lt_irrefl, ↓reduceIte]; rfl
    have hplog : pureNormSq (log q) = 0 := by
      rw [hlog, pureNormSq_coe_add, pureNormSq_smul, pureNormSq_im, hp0, mul_zero]
    have hexp_re : Real.exp (log q).re = r := by rw [re_log]; exact Real.exp_log hr
    rw [exp_def]
    simp only [hplog, lt_irrefl, ↓reduceIte]
    rw [hexp_re, hlog]
    simp only [im_add, im_coe, zero_add, im_smul, im_idem, smul_add, smul_smul,
      ← QuaternionAlgebra.coe_one, QuaternionAlgebra.smul_coe, mul_one, hreq]
    rw [mul_inv_cancel₀ hre.ne', one_smul, ← eq_coe_re_add_im]
  · set r := Real.sqrt (QuaternionAlgebra.normForm (-1) 0 1 q)
    have hr : 0 < r := Real.sqrt_pos.mpr hN
    have hrsq : r ^ 2 = QuaternionAlgebra.normForm (-1) 0 1 q := Real.sq_sqrt hN.le
    set s := Real.sqrt (-pureNormSq q)
    have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    have hssq : s ^ 2 = -pureNormSq q := Real.sq_sqrt (neg_pos.mpr hneg).le
    have hgt1 : 1 < q.re / r := by
      rw [one_lt_div hr]
      have hsq : r ^ 2 < q.re ^ 2 := by rw [hrsq, normForm_eq_re_sq_add_pureNormSq]; linarith
      nlinarith
    set ν := Real.arcosh (q.re / r)
    have hν : 0 < ν := Real.arcosh_pos hgt1
    have hlog : log q = (Real.log r : SplitQuaternion ℝ) + (ν / s) • im q := by
      rw [log_def]; simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte]; rfl
    have hplog : pureNormSq (log q) = -(ν ^ 2) := by
      rw [hlog, pureNormSq_coe_add, pureNormSq_smul, pureNormSq_im, div_pow]
      have hp : pureNormSq q = -(s ^ 2) := by linarith
      rw [hp, mul_neg, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    have hcosh : Real.cosh ν = q.re / r := Real.cosh_arcosh hgt1.le
    have hsinh : Real.sinh ν = s / r := by
      rw [Real.sinh_arcosh hgt1.le]
      have h1 : (q.re / r) ^ 2 - 1 = (-pureNormSq q) / r ^ 2 := by
        have hdecomp : -pureNormSq q = q.re ^ 2 - r ^ 2 := by
          rw [hrsq, normForm_eq_re_sq_add_pureNormSq]; ring
        rw [hdecomp]; field_simp [hr.ne']
      rw [h1, Real.sqrt_div (neg_pos.mpr hneg).le, Real.sqrt_sq hr.le]
    have hexp_re : Real.exp (log q).re = r := by rw [re_log]; exact Real.exp_log hr
    have hplog_neg : pureNormSq (log q) < 0 := by rw [hplog]; exact neg_neg_of_pos (pow_pos hν 2)
    rw [exp_def]
    simp only [not_lt.mpr hplog_neg.le, hplog_neg, ↓reduceIte]
    rw [hexp_re, hplog, neg_neg, Real.sqrt_sq hν.le, hcosh, hsinh, hlog]
    simp only [im_add, im_coe, zero_add, im_smul, im_idem, smul_smul, smul_add,
      QuaternionAlgebra.smul_coe]
    have hc1 : r * (q.re / r) = q.re := mul_div_cancel₀ q.re hr.ne'
    have hc2 : r * (s / r / ν * (ν / s)) = 1 := by field_simp [hr.ne', hs.ne', hν.ne']
    rw [hc1, hc2, one_smul, ← eq_coe_re_add_im]

end ExpLog

section RotorAction

/-- Rotor conjugation `x ↦ r * x * star r` by any unit split quaternion preserves `normForm`. -/
theorem normForm_conj_of_mem_unitary {R : Type*} [CommRing R] {r : SplitQuaternion R}
    (hr : r ∈ unitary (SplitQuaternion R)) (x : SplitQuaternion R) :
    QuaternionAlgebra.normForm (-1) 0 1 (r * x * star r) =
      QuaternionAlgebra.normForm (-1) 0 1 x := by
  have h1 : QuaternionAlgebra.normForm (-1) 0 1 r = 1 :=
    (QuaternionAlgebra.mem_unitary_iff_normForm_eq_one (-1) 0 1 r).mp hr
  rw [QuaternionAlgebra.normForm_mul, QuaternionAlgebra.normForm_mul,
    QuaternionAlgebra.normForm_star, h1, one_mul, mul_one]

/-- Rotor conjugation `x ↦ r * x * star r` by any unit split quaternion preserves the scalar part
`re`. -/
theorem re_conj_of_mem_unitary {R : Type*} [CommRing R] {r : SplitQuaternion R}
    (hr : r ∈ unitary (SplitQuaternion R)) (x : SplitQuaternion R) :
    (r * x * star r).re = x.re := by
  rw [QuaternionAlgebra.re_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hr).1, one_mul]

/-- Rotor conjugation `x ↦ r * x * star r` by a unit real split quaternion preserves
`pureNormSq`. -/
@[simp]
theorem pureNormSq_conj_of_mem_unitary {r : SplitQuaternion ℝ}
    (hr : r ∈ unitary (SplitQuaternion ℝ)) (x : SplitQuaternion ℝ) :
    pureNormSq (r * x * star r) = pureNormSq x := by
  have hnorm := normForm_conj_of_mem_unitary hr x
  rw [normForm_eq_re_sq_add_pureNormSq, normForm_eq_re_sq_add_pureNormSq,
    re_conj_of_mem_unitary hr] at hnorm
  linarith

end RotorAction

end SplitQuaternion
