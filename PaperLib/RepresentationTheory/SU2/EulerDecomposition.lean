module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Single-Qubit Pauli Rotations and Euler Angle Decompositions in `SU(2)`

This module defines the one-parameter Pauli rotation subgroups `rotZ`, `rotX`, `rotY : ℝ → SU2`,
establishes their algebraic, exponential, conjugation, Hadamard, and `SO(3)` properties, and
proves `ZXZ`, `XZX`, `ZYZ`, `XYX`, `XZXZ`, and depth-`N ≥ 2` alternating `XZ` Euler factorizations
in `SU(2)` and `SO(3)`. All results hold under standard Lean axioms.

## Main declarations

* `SU2.rotZ`, `SU2.rotX`, `SU2.rotY`: Pauli rotation subgroups in `SU(2)`.
* `SU2.coe_rotZ_eq_exp`, `SU2.coe_rotX_eq_exp`, `SU2.coe_rotY_eq_exp`:
  matrix exponential realizations of the Pauli rotations.
* `SU2.coe_toSO3_rotZ`, `SU2.coe_toSO3_rotX`, `SU2.coe_toSO3_rotY`:
  induced `SO(3)` rotation matrices.
* `SU2.hadamardSU2`: `SU(2)` Hadamard representative intertwining `rotZ` and `rotX`.
* `SU2.ext_topRow`: uniqueness of an `SU(2)` matrix from its first row.
* `SU2.exists_euler_zxz`, `SU2.exists_euler_zxz_mem_Icc`,
  `SU2.exists_euler_xzx`, `SU2.exists_euler_zyz`,
  `SU2.exists_euler_xyx`, `SU2.exists_euler_xzxz`: Euler factorizations.
* `SU2.eulerXZProd`, `SU2.exists_eulerXZProd_eq`: alternating `XZ` product
  factorization for all depths `N ≥ 2`.
* `SU2.exists_toSO3_euler_zxz`, `SU2.exists_toSO3_euler_zyz`:
  `SO(3)` factorizations.

## References

* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SU2

open Matrix Complex TauCeti TauCeti.SU2

private lemma pauli_zero_eq : pauli (Pi.single 0 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]

private lemma pauli_one_eq : pauli (Pi.single 1 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]

private lemma pauli_two_eq : pauli (Pi.single 2 1) =
    Matrix.of fun | 0, 0 => (1 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]

private lemma exp_mul_I_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h := Complex.exp_mul_I (x : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  linear_combination h

private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma coe_torusHom_neg_one : (torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### Single-qubit Pauli rotation subgroups `rotZ`, `rotX`, `rotY` -/

/-- The `Z`-axis rotation `exp(-i θ σ_Z / 2) = diag(exp(-i θ / 2), exp(i θ / 2))` in `SU(2)`. -/
noncomputable def rotZ (θ : ℝ) : SU2 := torusExp (-(θ / 2))

/-- Unfolding identity expressing `SU2.rotZ θ` in terms of `TauCeti.SU2.torusExp`. -/
theorem rotZ_def (θ : ℝ) : rotZ θ = torusExp (-(θ / 2)) := (rfl)

/-- Matrix entries of `rotZ θ` as a diagonal `2 × 2` complex matrix. -/
@[simp, grind =]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-((θ : ℂ) * Complex.I / 2)),
        Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [rotZ_def, coe_torusExp]; congr 1; ext i; fin_cases i <;> simp <;> ring_nf

/-- Pauli expansion `rotZ θ = cos(θ / 2) • 1 - i sin(θ / 2) • σ_Z`. -/
theorem coe_rotZ_eq_pauli (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 2 1) := by
  have h0 : Complex.exp (-((θ : ℂ) * Complex.I / 2)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (θ : ℂ) * Complex.I / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal]
  rw [coe_rotZ, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]

private lemma coe_rotZ_eq_of (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [coe_rotZ_eq_pauli, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `rotZ θ` belongs to the maximal torus of `SU(2)`. -/
theorem rotZ_mem_torus (θ : ℝ) : rotZ θ ∈ torus := torusExp_mem_torus _

/-- `rotZ 0 = 1`. -/
@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by rw [rotZ_def, zero_div, neg_zero, torusExp_zero]

/-- Multiplicative homomorphism law `rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂`. -/
@[simp]
theorem rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := by
  rw [rotZ_def, rotZ_def, rotZ_def, ← torusExp_add]; congr 1; ring

/-- Inverse law `rotZ (-θ) = (rotZ θ)⁻¹`. -/
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, neg_neg, ← torusExp_neg, neg_neg]

/-- Doubling identity `rotZ θ * rotZ θ = rotZ (2 * θ)`. -/
theorem rotZ_mul_self (θ : ℝ) : rotZ θ * rotZ θ = rotZ (2 * θ) := by rw [← rotZ_add, two_mul]

/-- At `θ = 2π`, `rotZ (2π)` is the central matrix `-1`. -/
theorem coe_rotZ_two_pi : (rotZ (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [coe_rotZ_eq_pauli]; simp [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring]

/-- `rotZ` has period `4π` in `SU(2)`. -/
@[simp]
theorem rotZ_four_pi : rotZ (4 * Real.pi) = 1 := by
  rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, rotZ_add]
  apply Subtype.ext; rw [Submonoid.coe_mul, coe_rotZ_two_pi]; simp

/-- `rotZ θ = 1` if and only if `θ` is an integer multiple of `4π`. -/
theorem rotZ_eq_one_iff {θ : ℝ} : rotZ θ = 1 ↔ ∃ n : ℤ, θ = n * (4 * Real.pi) := by
  rw [rotZ_def, torusExp_eq_one_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩

/-- Continuity of `rotZ : ℝ → SU2`. -/
theorem continuous_rotZ : Continuous rotZ :=
  continuous_torusExp.comp (continuous_id.div_const 2).neg

private noncomputable def rotXMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
  | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ)

private theorem rotXMat_mem (θ : ℝ) : rotXMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      first | linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq | ring
  · rw [Matrix.det_fin_two]; simp only [rotXMat, Matrix.of_apply]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- The `X`-axis rotation `exp(-i θ σ_X / 2)` in `SU(2)`. -/
noncomputable def rotX (θ : ℝ) : SU2 := ⟨rotXMat θ, rotXMat_mem θ⟩

/-- Matrix entries of `rotX θ` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
      | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)

/-- Pauli expansion `rotX θ = cos(θ / 2) • 1 - i sin(θ / 2) • σ_X`. -/
theorem coe_rotX_eq_pauli (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 0 1) := by
  rw [pauli_zero_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `rotX 0 = 1`. -/
@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicative homomorphism law `rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂`. -/
@[simp]
theorem rotX_add (θ₁ θ₂ : ℝ) : rotX (θ₁ + θ₂) = rotX θ₁ * rotX θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotX, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;>
    first
    | linear_combination -(Real.sin (θ₁ / 2) : ℂ) * Real.sin (θ₂ / 2) * Complex.I_sq
    | ring

/-- Inverse law `rotX (-θ) = (rotX θ)⁻¹`. -/
@[simp]
theorem rotX_neg (θ : ℝ) : rotX (-θ) = (rotX θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotX_add, neg_add_cancel, rotX_zero])

/-- Doubling identity `rotX θ * rotX θ = rotX (2 * θ)`. -/
theorem rotX_mul_self (θ : ℝ) : rotX θ * rotX θ = rotX (2 * θ) := by rw [← rotX_add, two_mul]

/-- At `θ = 2π`, `rotX (2π)` is the central matrix `-1`. -/
theorem coe_rotX_two_pi : (rotX (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring]

/-- `rotX` has period `4π` in `SU(2)`. -/
@[simp]
theorem rotX_four_pi : rotX (4 * Real.pi) = 1 := by
  rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, rotX_add]
  apply Subtype.ext; rw [Submonoid.coe_mul, coe_rotX_two_pi]; simp

/-- Continuity of `rotX : ℝ → SU2`. -/
theorem continuous_rotX : Continuous rotX := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hc : Continuous fun θ : ℝ ↦ (Real.cos (θ / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  have hs : Continuous fun θ : ℝ ↦ -(Complex.I * (Real.sin (θ / 2) : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_id.div_const 2)))).neg
  fin_cases i <;> fin_cases j <;> first | exact hc | exact hs

private noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
  | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ)

private theorem rotYMat_mem (θ : ℝ) : rotYMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotYMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | linear_combination hcs | ring
  · rw [Matrix.det_fin_two]; simp only [rotYMat, Matrix.of_apply]; linear_combination hcs

/-- The `Y`-axis rotation `exp(-i θ σ_Y / 2)` in `SU(2)`. -/
noncomputable def rotY (θ : ℝ) : SU2 := ⟨rotYMat θ, rotYMat_mem θ⟩

/-- Matrix entries of `rotY θ` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
      | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)

/-- Pauli expansion `rotY θ = cos(θ / 2) • 1 - i sin(θ / 2) • σ_Y`. -/
theorem coe_rotY_eq_pauli (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 1 1) := by
  rw [coe_rotY, pauli_one_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      sub_zero, zero_sub] <;>
    first
    | linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_sq
    | linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_sq

/-- `rotY 0 = 1`. -/
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicative homomorphism law `rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂`. -/
@[simp]
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring

/-- Inverse law `rotY (-θ) = (rotY θ)⁻¹`. -/
@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotY_add, neg_add_cancel, rotY_zero])

/-- Doubling identity `rotY θ * rotY θ = rotY (2 * θ)`. -/
theorem rotY_mul_self (θ : ℝ) : rotY θ * rotY θ = rotY (2 * θ) := by rw [← rotY_add, two_mul]

/-- At `θ = 2π`, `rotY (2π)` is the central matrix `-1`. -/
theorem coe_rotY_two_pi : (rotY (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [show (2 * Real.pi / 2 : ℝ) = Real.pi by ring]

/-- `rotY` has period `4π` in `SU(2)`. -/
@[simp]
theorem rotY_four_pi : rotY (4 * Real.pi) = 1 := by
  rw [show (4 * Real.pi : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, rotY_add]
  apply Subtype.ext; rw [Submonoid.coe_mul, coe_rotY_two_pi]; simp

/-- Continuity of `rotY : ℝ → SU2`. -/
theorem continuous_rotY : Continuous rotY := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hc : Continuous fun θ : ℝ ↦ (Real.cos (θ / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  have hs : Continuous fun θ : ℝ ↦ (Real.sin (θ / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_id.div_const 2))
  fin_cases i <;> fin_cases j <;> first | exact hc | exact hs | exact hs.neg

/-! ### Determinants, conjugation symmetries, `SO(3)` images, and exponentials -/

private lemma coe_rotY_pi_div_two :
    (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 1) := by
  rw [coe_rotY, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma coe_rotY_neg_pi_div_two :
    (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1) := by
  rw [coe_rotY, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma coe_rotZ_pi_div_two :
    (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 - Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 + Complex.I) := by
  rw [coe_rotZ_eq_of, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma coe_rotZ_neg_pi_div_two :
    (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 - Complex.I) := by
  rw [coe_rotZ_eq_of, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma coe_rotX_pi_div_two :
    (rotX (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => -Complex.I | 1, 0 => -Complex.I | 1, 1 => 1) := by
  rw [coe_rotX, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma coe_rotX_neg_pi_div_two :
    (rotX (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => Complex.I | 1, 0 => Complex.I | 1, 1 => 1) := by
  rw [coe_rotX, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Determinant of `rotZ θ` as a `2 × 2` matrix equals `1`. -/
theorem det_coe_rotZ (θ : ℝ) : (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (rotZ θ).property).2

/-- Determinant of `rotX θ` as a `2 × 2` matrix equals `1`. -/
theorem det_coe_rotX (θ : ℝ) : (rotX θ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (rotX θ).property).2

/-- Determinant of `rotY θ` as a `2 × 2` matrix equals `1`. -/
theorem det_coe_rotY (θ : ℝ) : (rotY θ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (rotY θ).property).2

private lemma su2_isUnit_coe (g : SU2) : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]⟩, rfl⟩

private lemma su2_coe_inv_eq (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one])

/-- Conjugating `rotZ θ` by `rotY (π / 2)` gives `rotX θ`. -/
theorem rotY_pi_div_two_conj_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ * (rotY (Real.pi / 2))⁻¹ = rotX θ := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotZ_eq_of, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring

/-- Conjugating `rotX θ` by `rotY (π / 2)` gives `rotZ (-θ)`. -/
theorem rotY_pi_div_two_conj_rotX (θ : ℝ) :
    rotY (Real.pi / 2) * rotX θ * (rotY (Real.pi / 2))⁻¹ = rotZ (-θ) := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotX, coe_rotZ_eq_of, show -θ / 2 = -(θ / 2) by ring, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring

/-- Conjugating `rotX θ` by `rotZ (π / 2)` gives `rotY θ`. -/
theorem rotZ_pi_div_two_conj_rotX (θ : ℝ) :
    rotZ (Real.pi / 2) * rotX θ * (rotZ (Real.pi / 2))⁻¹ = rotY θ := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two,
    coe_rotX, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring

/-- Conjugating `rotZ θ` by `rotX (-(π / 2))` gives `rotY θ`. -/
theorem rotX_neg_pi_div_two_conj_rotZ (θ : ℝ) :
    rotX (-(Real.pi / 2)) * rotZ θ * (rotX (-(Real.pi / 2)))⁻¹ = rotY θ := by
  rw [← rotX_neg, neg_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotX_neg_pi_div_two, coe_rotX_pi_div_two,
    coe_rotZ_eq_of, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring

/-- Conjugating `rotZ θ` by `rotX π` negates the rotation angle. -/
theorem rotX_pi_conj_rotZ (θ : ℝ) : rotX Real.pi * rotZ θ * (rotX Real.pi)⁻¹ = rotZ (-θ) := by
  rw [← rotX_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_eq_of, coe_rotZ_eq_of, coe_rotX, coe_rotX,
    show -(Real.pi) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, show -θ / 2 = -(θ / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq, hI3] <;> ring

/-- Conjugating `rotX θ` by `rotZ π` negates the rotation angle. -/
theorem rotZ_pi_conj_rotX (θ : ℝ) : rotZ Real.pi * rotX θ * (rotZ Real.pi)⁻¹ = rotX (-θ) := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_eq_of, coe_rotZ_eq_of, coe_rotX, coe_rotX,
    show -(Real.pi) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, show -θ / 2 = -(θ / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq, hI3]

/-- Conjugating `rotZ θ` by `pauli (Pi.single 0 1)` yields `rotZ (-θ)`. -/
theorem pauli_zero_mul_coe_rotZ_mul_pauli_zero (θ : ℝ) :
    pauli (Pi.single 0 1) * (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single 0 1) =
      (rotZ (-θ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli_zero_eq, coe_rotZ_eq_of, coe_rotZ_eq_of, show -θ / 2 = -(θ / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Conjugating `rotX θ` by `pauli (Pi.single 2 1)` yields `rotX (-θ)`. -/
theorem pauli_two_mul_coe_rotX_mul_pauli_two (θ : ℝ) :
    pauli (Pi.single 2 1) * (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) * pauli (Pi.single 2 1) =
      (rotX (-θ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli_two_eq, coe_rotX, coe_rotX, show -θ / 2 = -(θ / 2) by ring,
    Real.cos_neg, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `toSO3 (rotZ θ)` is the right-handed rotation about the third coordinate axis by angle `θ`. -/
theorem coe_toSO3_rotZ (θ : ℝ) :
    (toSO3 (rotZ θ) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of fun
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 0, 2 => 0
      | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ  | 1, 2 => 0
      | 2, 0 => 0          | 2, 1 => 0           | 2, 2 => 1 := by
  rw [rotZ_def, torusExp_def, coe_toSO3_torusHom]
  have hz : ((Circle.exp (-(θ / 2)) : ℂ) ^ 2) = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [sq, Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hz, show (-(θ : ℂ) * Complex.I) = (-θ : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `pauliRotation` of `rotZ θ` equals the `3 × 3` rotation matrix about the `z`-axis. -/
theorem pauliRotation_rotZ (θ : ℝ) :
    pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (rotZ θ)) =
      (toSO3 (rotZ θ) : Matrix (Fin 3) (Fin 3) ℝ) := (coe_toSO3 (rotZ θ)).symm

/-- `toSO3 (rotX θ)` is the right-handed rotation about the first coordinate axis by angle `θ`. -/
theorem coe_toSO3_rotX (θ : ℝ) :
    (toSO3 (rotX θ) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of fun
      | 0, 0 => 1 | 0, 1 => 0          | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => Real.cos θ | 1, 2 => -Real.sin θ
      | 2, 0 => 0 | 2, 1 => Real.sin θ | 2, 2 => Real.cos θ := by
  have hy : (toSO3 (rotY (Real.pi / 2)) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of fun
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -1 | 2, 1 => 0 | 2, 2 => 0 := by
    rw [coe_toSO3]; refine (pauliRotation_eq_iff _).mpr fun x ↦ ?_
    rw [Submonoid.coe_inclusion, coe_rotY_pi_div_two, pauli_apply, pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.conj_ofReal,
        mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring_nf <;> simp [sqrt_two_sq_c] <;> ring
  have hyi : (toSO3 ((rotY (Real.pi / 2))⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of fun
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0 := by
    rw [← rotY_neg, coe_toSO3]; refine (pauliRotation_eq_iff _).mpr fun x ↦ ?_
    rw [Submonoid.coe_inclusion, coe_rotY_neg_pi_div_two, pauli_apply, pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.conj_ofReal,
        mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring_nf <;> simp [sqrt_two_sq_c] <;> ring
  rw [← rotY_pi_div_two_conj_rotZ θ, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    hy, hyi, coe_toSO3_rotZ]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `pauliRotation` of `rotX θ` equals the `3 × 3` rotation matrix about the `x`-axis. -/
theorem pauliRotation_rotX (θ : ℝ) :
    pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (rotX θ)) =
      (toSO3 (rotX θ) : Matrix (Fin 3) (Fin 3) ℝ) := (coe_toSO3 (rotX θ)).symm

/-- `toSO3 (rotY θ)` is the right-handed rotation about the second coordinate axis by `θ`. -/
theorem coe_toSO3_rotY (θ : ℝ) :
    (toSO3 (rotY θ) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.of fun
      | 0, 0 => Real.cos θ  | 0, 1 => 0 | 0, 2 => Real.sin θ
      | 1, 0 => 0           | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -Real.sin θ | 2, 1 => 0 | 2, 2 => Real.cos θ := by
  rw [← rotZ_pi_div_two_conj_rotX θ, map_mul, map_mul, ← rotZ_neg, Submonoid.coe_mul,
    Submonoid.coe_mul, coe_toSO3_rotZ, coe_toSO3_rotZ, coe_toSO3_rotX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The `SU(2)` Hadamard representative `rotZ (π / 2) * rotX (π / 2) * rotZ (π / 2) = -i H`. -/
noncomputable def hadamardSU2 : SU2 :=
  rotZ (Real.pi / 2) * rotX (Real.pi / 2) * rotZ (Real.pi / 2)

/-- Unfolding identity for `SU2.hadamardSU2`. -/
theorem hadamardSU2_def :
    hadamardSU2 = rotZ (Real.pi / 2) * rotX (Real.pi / 2) * rotZ (Real.pi / 2) := (rfl)

/-- Matrix form of `hadamardSU2` as `(-i / √2) (σ_X + σ_Z)`. -/
theorem coe_hadamardSU2 :
    (hadamardSU2 : Matrix (Fin 2) (Fin 2) ℂ) =
      (-Complex.I / (Real.sqrt 2 : ℂ)) • (pauli (Pi.single 0 1) + pauli (Pi.single 2 1)) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt_two_sq_c]; norm_num
  rw [hadamardSU2_def, Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two,
    coe_rotX_pi_div_two, pauli_zero_eq, pauli_two_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hsq2] <;>
    rw [hsq4] <;> linear_combination 4 * Complex.I_sq

/-- Squaring `hadamardSU2` yields the central spin involution `-1 = torusHom (-1)`. -/
theorem hadamardSU2_sq : hadamardSU2 * hadamardSU2 = torusHom (-1) := by
  apply Subtype.ext; rw [Submonoid.coe_mul, coe_hadamardSU2, coe_torusHom_neg_one, pauli_zero_eq,
    pauli_two_eq]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hsq2] <;>
    simp [sqrt_two_sq_c] <;> norm_num

/-- Hadamard conjugation maps `rotZ θ` to `rotX θ`. -/
theorem hadamardSU2_conj_rotZ (θ : ℝ) : hadamardSU2 * rotZ θ * hadamardSU2⁻¹ = rotX θ := by
  have hinv : (hadamardSU2⁻¹ : SU2) = hadamardSU2 * torusHom (-1) := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [← mul_assoc, hadamardSU2_sq, ← map_mul]; simp
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Subtype.ext
  rw [hinv, Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_hadamardSU2,
    coe_rotZ_eq_of, coe_torusHom_neg_one, pauli_zero_eq, pauli_two_eq, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.neg_apply, Fin.isValue, smul_eq_mul, zero_add, add_zero,
      neg_zero, mul_neg, neg_mul, neg_neg, mul_zero, mul_one] <;>
    field_simp [hsq2] <;> simp [sqrt_two_sq_c] <;> ring_nf <;> simp [Complex.I_sq]

/-- Hadamard conjugation maps `rotX θ` to `rotZ θ`. -/
theorem hadamardSU2_conj_rotX (θ : ℝ) : hadamardSU2 * rotX θ * hadamardSU2⁻¹ = rotZ θ := by
  have hcomm : torusHom (-1) * rotZ θ = rotZ θ * torusHom (-1) := by
    apply Subtype.ext; rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_torusHom_neg_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hadamardSU2_conj_rotZ θ]
  have hmul : hadamardSU2 * (hadamardSU2 * rotZ θ * hadamardSU2⁻¹) * hadamardSU2⁻¹ =
      (hadamardSU2 * hadamardSU2) * rotZ θ * (hadamardSU2 * hadamardSU2)⁻¹ := by group
  rw [hmul, hadamardSU2_sq, hcomm, mul_inv_cancel_right]

/-- Matrix exponential representation of `rotZ θ`. -/
theorem coe_rotZ_eq_exp (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1)) := by
  have hsmul : (-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1) =
      Matrix.diagonal ![-((θ : ℂ) * Complex.I / 2), (θ : ℂ) * Complex.I / 2] := by
    rw [pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal, coe_rotZ]
  congr 1; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]

/-- Matrix exponential representation of `rotX θ`. -/
theorem coe_rotX_eq_exp (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 0 1)) := by
  let y := (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 0 1) = y * pauli (Pi.single 2 1) * y⁻¹ := by
    rw [show y⁻¹ = (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotY _), ← rotY_neg], show y = (rotY (Real.pi / 2) : _) from rfl,
      coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two, pauli_zero_eq, pauli_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] <;>
      first | linear_combination sqrt_two_sq_c / 2 | linear_combination -(sqrt_two_sq_c / 2) | ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotZ_eq_exp, su2_coe_inv_eq]
  simpa [y] using (congrArg Subtype.val (rotY_pi_div_two_conj_rotZ θ)).symm

/-- Matrix exponential representation of `rotY θ`. -/
theorem coe_rotY_eq_exp (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 1 1)) := by
  let z := (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 1 1) = z * pauli (Pi.single 0 1) * z⁻¹ := by
    rw [show z⁻¹ = (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotZ _), ← rotZ_neg], show z = (rotZ (Real.pi / 2) : _) from rfl,
      coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two, pauli_one_eq, pauli_zero_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;>
      ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotX_eq_exp, su2_coe_inv_eq]
  simpa [z] using (congrArg Subtype.val (rotZ_pi_div_two_conj_rotX θ)).symm

/-- Non-commutativity witness: `rotX (π / 2)` and `rotZ (π / 2)` do not commute in `SU(2)`. -/
theorem rotX_pi_div_two_mul_rotZ_pi_div_two_ne :
    rotX (Real.pi / 2) * rotZ (Real.pi / 2) ≠ rotZ (Real.pi / 2) * rotX (Real.pi / 2) := by
  intro h
  have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotX_pi_div_two] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.isValue] at h01
  have h2 : (2 : ℂ) = 0 := by
    linear_combination 2 * h01 + sqrt_two_sq_c * Complex.I ^ 2 + 2 * Complex.I_sq
  norm_num at h2

/-! ### Top-row rigidity and Euler decompositions of `SU(2)` and `SO(3)` -/

/-- For any `U ∈ SU(2)`, entry `(1, 1)` equals `conj (U 0 0)`. -/
theorem coe_apply_one_one (U : SU2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  have h := congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate U) 0) 0
  simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] using h.symm

/-- For any `U ∈ SU(2)`, entry `(1, 0)` equals `-conj (U 0 1)`. -/
theorem coe_apply_one_zero (U : SU2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have h := congrFun (congrFun (Matrix.specialUnitaryGroup.star_eq_adjugate U) 1) 0
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)

/-- For any `U ∈ SU(2)`, `‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2 = 1`. -/
theorem norm_sq_add_norm_sq_eq_one (U : SU2) :
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1‖ ^ 2 = 1 := by
  have h00 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup U.property)) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re,
    Complex.ofReal_re, Complex.one_re] at hre
  exact hre

/-- Two elements of `SU(2)` are equal whenever their first rows coincide. -/
theorem ext_topRow {U V : SU2}
    (h00 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h01 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (V : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :
    U = V := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · exact h00
  · exact h01
  · rw [coe_apply_one_zero U, coe_apply_one_zero V, h01]
  · rw [coe_apply_one_one U, coe_apply_one_one V, h00]

/-- `ZXZ` Euler decomposition of any `U ∈ SU(2)` with middle angle `α₂ ∈ [0, π]`. -/
theorem exists_euler_zxz_mem_Icc (U : SU2) :
    ∃ α₁ α₂ α₃ : ℝ, α₂ ∈ Set.Icc 0 Real.pi ∧ U = rotZ α₃ * rotX α₂ * rotZ α₁ := by
  let u00 : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let u01 : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  have hnorm : ‖u00‖ ^ 2 + ‖u01‖ ^ 2 = 1 := norm_sq_add_norm_sq_eq_one U
  have hu00_le : ‖u00‖ ≤ 1 := by nlinarith [norm_nonneg u00, norm_nonneg u01]
  let α₂ : ℝ := 2 * Real.arccos ‖u00‖
  let α₃ : ℝ := -(u00.arg + u01.arg + Real.pi / 2)
  let α₁ : ℝ := -u00.arg + u01.arg + Real.pi / 2
  refine ⟨α₁, α₂, α₃, ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _),
    by linarith [Real.arccos_le_pi_div_two.mpr (norm_nonneg u00)]⟩, ?_⟩
  have hcos : Real.cos (α₂ / 2) = ‖u00‖ := by
    rw [show α₂ / 2 = Real.arccos ‖u00‖ by ring,
      Real.cos_arccos (by linarith [norm_nonneg u00]) hu00_le]
  have hsin : Real.sin (α₂ / 2) = ‖u01‖ := by
    rw [show α₂ / 2 = Real.arccos ‖u00‖ by ring, Real.sin_arccos,
      show 1 - ‖u00‖ ^ 2 = ‖u01‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg u01)]
  have h00_rhs :
      ((rotZ α₃ * rotX α₂ * rotZ α₁ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u00 := by
    have hexp : Complex.exp (-((α₃ : ℂ) * Complex.I / 2)) *
        Complex.exp (-((α₁ : ℂ) * Complex.I / 2)) = Complex.exp ((u00.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; simp only [α₃, α₁]; push_cast; ring
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotZ, coe_rotX,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, zero_mul, mul_zero, add_zero]
    rw [mul_right_comm, hexp, hcos, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I u00
  have h01_rhs :
      ((rotZ α₃ * rotX α₂ * rotZ α₁ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = u01 := by
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [exp_mul_I_ofReal, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp : -Complex.I * (Complex.exp (-((α₃ : ℂ) * Complex.I / 2)) *
        Complex.exp ((α₁ : ℂ) * Complex.I / 2)) = Complex.exp ((u01.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show -((α₃ : ℂ) * Complex.I / 2) + (α₁ : ℂ) * Complex.I / 2 =
          (u01.arg : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          simp only [α₃, α₁]; push_cast; ring,
        Complex.exp_add, hpi2]
      linear_combination -(Complex.exp ((u01.arg : ℂ) * Complex.I) * Complex.I_sq)
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_rotZ, coe_rotX,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    rw [hsin]
    calc Complex.exp (-((α₃ : ℂ) * Complex.I / 2)) * -(Complex.I * (‖u01‖ : ℂ)) *
          Complex.exp ((α₁ : ℂ) * Complex.I / 2)
        = (‖u01‖ : ℂ) * (-Complex.I * (Complex.exp (-((α₃ : ℂ) * Complex.I / 2)) *
            Complex.exp ((α₁ : ℂ) * Complex.I / 2))) := by ring
      _ = u01 := by rw [hexp, Complex.norm_mul_exp_arg_mul_I]
  exact ext_topRow h00_rhs.symm h01_rhs.symm

/-- `ZXZ` Euler decomposition: every `U ∈ SU(2)` factors as `rotZ α₃ * rotX α₂ * rotZ α₁`. -/
theorem exists_euler_zxz (U : SU2) : ∃ α₁ α₂ α₃ : ℝ, U = rotZ α₃ * rotX α₂ * rotZ α₁ :=
  let ⟨α₁, α₂, α₃, _, h⟩ := exists_euler_zxz_mem_Icc U; ⟨α₁, α₂, α₃, h⟩

/-- `XZX` Euler decomposition: every `U ∈ SU(2)` factors as `rotX α₃ * rotZ α₂ * rotX α₁`. -/
theorem exists_euler_xzx (U : SU2) : ∃ α₁ α₂ α₃ : ℝ, U = rotX α₃ * rotZ α₂ * rotX α₁ := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_euler_zxz ((rotY (Real.pi / 2))⁻¹ * U * rotY (Real.pi / 2))
  refine ⟨α₁, -α₂, α₃, ?_⟩
  rw [← rotY_pi_div_two_conj_rotZ α₃, ← rotY_pi_div_two_conj_rotZ α₁,
    ← rotY_pi_div_two_conj_rotX α₂]
  calc U = rotY (Real.pi / 2) * ((rotY (Real.pi / 2))⁻¹ * U * rotY (Real.pi / 2)) *
        (rotY (Real.pi / 2))⁻¹ := by group
    _ = _ := by rw [h]; group

/-- `ZYZ` Euler decomposition: every `U ∈ SU(2)` factors as `rotZ α₃ * rotY α₂ * rotZ α₁`. -/
theorem exists_euler_zyz (U : SU2) : ∃ α₁ α₂ α₃ : ℝ, U = rotZ α₃ * rotY α₂ * rotZ α₁ := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_euler_zxz U
  refine ⟨α₁ + Real.pi / 2, α₂, α₃ - Real.pi / 2, ?_⟩
  rw [h, ← rotZ_pi_div_two_conj_rotX, sub_eq_add_neg, rotZ_add, rotZ_neg, add_comm α₁, rotZ_add]
  group

/-- `XYX` Euler decomposition: every `U ∈ SU(2)` factors as `rotX α₃ * rotY α₂ * rotX α₁`. -/
theorem exists_euler_xyx (U : SU2) : ∃ α₁ α₂ α₃ : ℝ, U = rotX α₃ * rotY α₂ * rotX α₁ := by
  obtain ⟨α₁, α₂, α₃, h⟩ := exists_euler_xzx U
  refine ⟨α₁ - Real.pi / 2, α₂, α₃ + Real.pi / 2, ?_⟩
  rw [h, ← rotX_neg_pi_div_two_conj_rotZ, rotX_add, sub_eq_add_neg, add_comm α₁, rotX_add,
    ← neg_neg (Real.pi / 2), rotX_neg (-(Real.pi / 2)), neg_neg]
  group

/-- Four-factor `XZXZ` decomposition: `U = rotZ α₄ * rotX α₃ * rotZ α₂ * rotX α₁`. -/
theorem exists_euler_xzxz (U : SU2) :
    ∃ α₁ α₂ α₃ α₄ : ℝ, U = rotZ α₄ * rotX α₃ * rotZ α₂ * rotX α₁ := by
  obtain ⟨α₂, α₃, α₄, h⟩ := exists_euler_zxz U; exact ⟨0, α₂, α₃, α₄, by simp [h]⟩

/-- Alternating `XZ` rotation product of `N` layers `α : Fin (2 * N) → ℝ`, ordered right-to-left:
`rotZ (α (2 * N - 1)) * rotX (α (2 * N - 2)) * ... * rotZ (α 1) * rotX (α 0)`. -/
noncomputable def eulerXZProd : (N : ℕ) → (Fin (2 * N) → ℝ) → SU2
  | 0, _ => 1
  | N + 1, α =>
    rotZ (α ⟨2 * N + 1, by omega⟩) * rotX (α ⟨2 * N, by omega⟩) *
      eulerXZProd N (fun i ↦ α ⟨i.val, by omega⟩)

/-- Base case `N = 0` of `SU2.eulerXZProd`. -/
@[simp]
theorem eulerXZProd_zero (α : Fin 0 → ℝ) : eulerXZProd 0 α = 1 := (rfl)

/-- Inductive step of `SU2.eulerXZProd`. -/
theorem eulerXZProd_succ (N : ℕ) (α : Fin (2 * (N + 1)) → ℝ) :
    eulerXZProd (N + 1) α =
      rotZ (α ⟨2 * N + 1, by omega⟩) * rotX (α ⟨2 * N, by omega⟩) *
        eulerXZProd N (fun i ↦ α ⟨i.val, by omega⟩) := (rfl)

/-- Characterization of `eulerXZProd N α` as an explicit ordered `List.prod`. -/
theorem eulerXZProd_eq_listProd (N : ℕ) (α : Fin (2 * N) → ℝ) :
    eulerXZProd N α =
      ((List.finRange N).reverse.map fun k ↦
        rotZ (α ⟨2 * k.val + 1, by omega⟩) * rotX (α ⟨2 * k.val, by omega⟩)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerXZProd_succ, List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ih (fun i ↦ α ⟨i.val, by omega⟩)]
    congr 1; simp only [List.map_reverse, List.map_map]; rfl

/-- Every `U ∈ SU(2)` can be represented as `eulerXZProd N α` whenever `N ≥ 2`. -/
theorem exists_eulerXZProd_eq (U : SU2) {N : ℕ} (hN : 2 ≤ N) :
    ∃ α : Fin (2 * N) → ℝ, U = eulerXZProd N α := by
  obtain ⟨α₂, α₃, α₄, hU⟩ := exists_euler_zxz U
  let αExt : ℕ → ℝ := fun j ↦
    if j = 1 then α₂ else if j = 2 then α₃ else if j = 3 then α₄ else 0
  have hprefix : ∀ M : ℕ, 2 ≤ M → eulerXZProd M (fun i ↦ αExt i.val) = U := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      change eulerXZProd (1 + 1) (fun i ↦ αExt i.val) = U
      simp only [eulerXZProd_succ, eulerXZProd_zero, mul_one]
      simp [αExt, hU]
    | succ M hM ih =>
      rw [eulerXZProd_succ]
      have hz : αExt (2 * M + 1) = 0 := by
        dsimp [αExt]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]
      have hx : αExt (2 * M) = 0 := by
        dsimp [αExt]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)]
      rw [hz, hx, rotZ_zero, rotX_zero, one_mul, one_mul]; exact ih
  exact ⟨fun i ↦ αExt i.val, (hprefix N hN).symm⟩

/-- `ZXZ` Euler decomposition in `SO(3)`. -/
theorem exists_toSO3_euler_zxz (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α₁ α₂ α₃ : ℝ, R = toSO3 (rotZ α₃) * toSO3 (rotX α₂) * toSO3 (rotZ α₁) := by
  obtain ⟨U, rfl⟩ := toSO3_surjective R
  obtain ⟨α₁, α₂, α₃, hU⟩ := exists_euler_zxz U
  exact ⟨α₁, α₂, α₃, by rw [hU, map_mul, map_mul]⟩

/-- `ZYZ` Euler decomposition in `SO(3)`. -/
theorem exists_toSO3_euler_zyz (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ α₁ α₂ α₃ : ℝ, R = toSO3 (rotZ α₃) * toSO3 (rotY α₂) * toSO3 (rotZ α₁) := by
  obtain ⟨U, rfl⟩ := toSO3_surjective R
  obtain ⟨α₁, α₂, α₃, hU⟩ := exists_euler_zyz U
  exact ⟨α₁, α₂, α₃, by rw [hU, map_mul, map_mul]⟩

end SU2

section CompatShims

open SU2 renaming
  rotZ → su2_rotZ,
  rotZ_def → su2_rotZ_def,
  coe_rotZ → su2_coe_rotZ,
  coe_rotZ_eq_pauli → su2_coe_rotZ_eq_pauli,
  rotZ_mem_torus → su2_rotZ_mem_torus,
  rotZ_zero → su2_rotZ_zero,
  rotZ_add → su2_rotZ_add,
  rotZ_neg → su2_rotZ_neg,
  rotZ_mul_self → su2_rotZ_mul_self,
  coe_rotZ_two_pi → su2_coe_rotZ_two_pi,
  rotZ_four_pi → su2_rotZ_four_pi,
  rotZ_eq_one_iff → su2_rotZ_eq_one_iff,
  continuous_rotZ → su2_continuous_rotZ,
  rotX → su2_rotX,
  coe_rotX → su2_coe_rotX,
  coe_rotX_eq_pauli → su2_coe_rotX_eq_pauli,
  rotX_zero → su2_rotX_zero,
  rotX_add → su2_rotX_add,
  rotX_neg → su2_rotX_neg,
  rotX_mul_self → su2_rotX_mul_self,
  coe_rotX_two_pi → su2_coe_rotX_two_pi,
  rotX_four_pi → su2_rotX_four_pi,
  continuous_rotX → su2_continuous_rotX,
  rotY → su2_rotY,
  coe_rotY → su2_coe_rotY,
  coe_rotY_eq_pauli → su2_coe_rotY_eq_pauli,
  rotY_zero → su2_rotY_zero,
  rotY_add → su2_rotY_add,
  rotY_neg → su2_rotY_neg,
  rotY_mul_self → su2_rotY_mul_self,
  coe_rotY_two_pi → su2_coe_rotY_two_pi,
  rotY_four_pi → su2_rotY_four_pi,
  continuous_rotY → su2_continuous_rotY,
  det_coe_rotZ → su2_det_coe_rotZ,
  det_coe_rotX → su2_det_coe_rotX,
  det_coe_rotY → su2_det_coe_rotY,
  rotY_pi_div_two_conj_rotZ → su2_rotY_pi_div_two_conj_rotZ,
  rotY_pi_div_two_conj_rotX → su2_rotY_pi_div_two_conj_rotX,
  rotZ_pi_div_two_conj_rotX → su2_rotZ_pi_div_two_conj_rotX,
  rotX_neg_pi_div_two_conj_rotZ → su2_rotX_neg_pi_div_two_conj_rotZ,
  rotX_pi_conj_rotZ → su2_rotX_pi_conj_rotZ,
  rotZ_pi_conj_rotX → su2_rotZ_pi_conj_rotX,
  pauli_zero_mul_coe_rotZ_mul_pauli_zero → su2_pauli_zero_mul_coe_rotZ_mul_pauli_zero,
  pauli_two_mul_coe_rotX_mul_pauli_two → su2_pauli_two_mul_coe_rotX_mul_pauli_two,
  coe_toSO3_rotZ → su2_coe_toSO3_rotZ,
  pauliRotation_rotZ → su2_pauliRotation_rotZ,
  coe_toSO3_rotX → su2_coe_toSO3_rotX,
  pauliRotation_rotX → su2_pauliRotation_rotX,
  coe_toSO3_rotY → su2_coe_toSO3_rotY,
  hadamardSU2 → su2_hadamardSU2,
  hadamardSU2_def → su2_hadamardSU2_def,
  coe_hadamardSU2 → su2_coe_hadamardSU2,
  hadamardSU2_sq → su2_hadamardSU2_sq,
  hadamardSU2_conj_rotZ → su2_hadamardSU2_conj_rotZ,
  hadamardSU2_conj_rotX → su2_hadamardSU2_conj_rotX,
  coe_rotZ_eq_exp → su2_coe_rotZ_eq_exp,
  coe_rotX_eq_exp → su2_coe_rotX_eq_exp,
  coe_rotY_eq_exp → su2_coe_rotY_eq_exp,
  rotX_pi_div_two_mul_rotZ_pi_div_two_ne → su2_rotX_pi_div_two_mul_rotZ_pi_div_two_ne,
  coe_apply_one_one → su2_coe_apply_one_one,
  coe_apply_one_zero → su2_coe_apply_one_zero,
  norm_sq_add_norm_sq_eq_one → su2_norm_sq_add_norm_sq_eq_one,
  ext_topRow → su2_ext_topRow,
  exists_euler_zxz_mem_Icc → su2_exists_euler_zxz_mem_Icc,
  exists_euler_zxz → su2_exists_euler_zxz,
  exists_euler_xzx → su2_exists_euler_xzx,
  exists_euler_zyz → su2_exists_euler_zyz,
  exists_euler_xyx → su2_exists_euler_xyx,
  exists_euler_xzxz → su2_exists_euler_xzxz,
  eulerXZProd → su2_eulerXZProd,
  eulerXZProd_zero → su2_eulerXZProd_zero,
  eulerXZProd_succ → su2_eulerXZProd_succ,
  eulerXZProd_eq_listProd → su2_eulerXZProd_eq_listProd,
  exists_eulerXZProd_eq → su2_exists_eulerXZProd_eq,
  exists_toSO3_euler_zxz → su2_exists_toSO3_euler_zxz,
  exists_toSO3_euler_zyz → su2_exists_toSO3_euler_zyz

namespace TauCeti.SU2

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SU2.rotZ`. -/
noncomputable abbrev rotZ := su2_rotZ

alias rotZ_def := su2_rotZ_def

alias coe_rotZ := su2_coe_rotZ

alias coe_rotZ_eq_pauli := su2_coe_rotZ_eq_pauli

alias rotZ_mem_torus := su2_rotZ_mem_torus

alias rotZ_zero := su2_rotZ_zero

alias rotZ_add := su2_rotZ_add

alias rotZ_neg := su2_rotZ_neg

alias rotZ_mul_self := su2_rotZ_mul_self

alias coe_rotZ_two_pi := su2_coe_rotZ_two_pi

alias rotZ_four_pi := su2_rotZ_four_pi

alias rotZ_eq_one_iff := su2_rotZ_eq_one_iff

alias continuous_rotZ := su2_continuous_rotZ

/-- Compatibility alias for `SU2.rotX`. -/
noncomputable abbrev rotX := su2_rotX

alias coe_rotX := su2_coe_rotX

alias coe_rotX_eq_pauli := su2_coe_rotX_eq_pauli

alias rotX_zero := su2_rotX_zero

alias rotX_add := su2_rotX_add

alias rotX_neg := su2_rotX_neg

alias rotX_mul_self := su2_rotX_mul_self

alias coe_rotX_two_pi := su2_coe_rotX_two_pi

alias rotX_four_pi := su2_rotX_four_pi

alias continuous_rotX := su2_continuous_rotX

/-- Compatibility alias for `SU2.rotY`. -/
noncomputable abbrev rotY := su2_rotY

alias coe_rotY := su2_coe_rotY

alias coe_rotY_eq_pauli := su2_coe_rotY_eq_pauli

alias rotY_zero := su2_rotY_zero

alias rotY_add := su2_rotY_add

alias rotY_neg := su2_rotY_neg

alias rotY_mul_self := su2_rotY_mul_self

alias coe_rotY_two_pi := su2_coe_rotY_two_pi

alias rotY_four_pi := su2_rotY_four_pi

alias continuous_rotY := su2_continuous_rotY

alias det_coe_rotZ := su2_det_coe_rotZ

alias det_coe_rotX := su2_det_coe_rotX

alias det_coe_rotY := su2_det_coe_rotY

alias rotY_pi_div_two_conj_rotZ := su2_rotY_pi_div_two_conj_rotZ

alias rotY_pi_div_two_conj_rotX := su2_rotY_pi_div_two_conj_rotX

alias rotZ_pi_div_two_conj_rotX := su2_rotZ_pi_div_two_conj_rotX

alias rotX_neg_pi_div_two_conj_rotZ := su2_rotX_neg_pi_div_two_conj_rotZ

alias rotX_pi_conj_rotZ := su2_rotX_pi_conj_rotZ

alias rotZ_pi_conj_rotX := su2_rotZ_pi_conj_rotX

alias pauli_zero_mul_coe_rotZ_mul_pauli_zero := su2_pauli_zero_mul_coe_rotZ_mul_pauli_zero

alias pauli_two_mul_coe_rotX_mul_pauli_two := su2_pauli_two_mul_coe_rotX_mul_pauli_two

alias coe_toSO3_rotZ := su2_coe_toSO3_rotZ

alias pauliRotation_rotZ := su2_pauliRotation_rotZ

alias coe_toSO3_rotX := su2_coe_toSO3_rotX

alias pauliRotation_rotX := su2_pauliRotation_rotX

alias coe_toSO3_rotY := su2_coe_toSO3_rotY

/-- Compatibility alias for `SU2.hadamardSU2`. -/
noncomputable abbrev hadamardSU2 := su2_hadamardSU2

alias hadamardSU2_def := su2_hadamardSU2_def

alias coe_hadamardSU2 := su2_coe_hadamardSU2

alias hadamardSU2_sq := su2_hadamardSU2_sq

alias hadamardSU2_conj_rotZ := su2_hadamardSU2_conj_rotZ

alias hadamardSU2_conj_rotX := su2_hadamardSU2_conj_rotX

alias coe_rotZ_eq_exp := su2_coe_rotZ_eq_exp

alias coe_rotX_eq_exp := su2_coe_rotX_eq_exp

alias coe_rotY_eq_exp := su2_coe_rotY_eq_exp

alias rotX_pi_div_two_mul_rotZ_pi_div_two_ne := su2_rotX_pi_div_two_mul_rotZ_pi_div_two_ne

alias coe_apply_one_one := su2_coe_apply_one_one

alias coe_apply_one_zero := su2_coe_apply_one_zero

alias norm_sq_add_norm_sq_eq_one := su2_norm_sq_add_norm_sq_eq_one

alias ext_topRow := su2_ext_topRow

alias exists_euler_zxz_mem_Icc := su2_exists_euler_zxz_mem_Icc

alias exists_euler_zxz := su2_exists_euler_zxz

alias exists_euler_xzx := su2_exists_euler_xzx

alias exists_euler_zyz := su2_exists_euler_zyz

alias exists_euler_xyx := su2_exists_euler_xyx

alias exists_euler_xzxz := su2_exists_euler_xzxz

/-- Compatibility alias for `SU2.eulerXZProd`. -/
noncomputable abbrev eulerXZProd := su2_eulerXZProd

alias eulerXZProd_zero := su2_eulerXZProd_zero

alias eulerXZProd_succ := su2_eulerXZProd_succ

alias eulerXZProd_eq_listProd := su2_eulerXZProd_eq_listProd

alias exists_eulerXZProd_eq := su2_exists_eulerXZProd_eq

alias exists_toSO3_euler_zxz := su2_exists_toSO3_euler_zxz

alias exists_toSO3_euler_zyz := su2_exists_toSO3_euler_zyz

end TauCeti.SU2

end CompatShims
