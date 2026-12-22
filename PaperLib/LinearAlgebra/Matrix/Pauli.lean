module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli Matrices and Traceless $2 \times 2$ Matrix Algebra

This module defines the three Pauli matrices $\sigma^x, \sigma^y, \sigma^z$ and the Pauli vector
expansion $\mathbf{d} \cdot \boldsymbol{\sigma} = d_0 \sigma^x + d_1 \sigma^y + d_2 \sigma^z$,
establishing their involution, anticommutation, trace, determinant, characteristic polynomial,
Hermiticity, conjugation, nilpotency, and $2 \times 2$ basis decomposition identities.

## Main declarations

* `Matrix.pauliXFin`, `Matrix.pauliYFin`, `Matrix.pauliZFin`: the three standard $2 \times 2$ Pauli
  matrices (`pauliXFin` and `pauliZFin` universe-polymorphically over rings, `pauliYFin` over `ℂ`).
* `Matrix.pauliVec`: the linear combination `d 0 • pauliXFin ℂ + d 1 • pauliYFin + d 2 • pauliZFin`
  for `d : Fin 3 → ℂ`.
* `Matrix.pauliXFin_mul_pauliXFin`, `Matrix.pauliYFin_mul_pauliYFin`,
  `Matrix.pauliZFin_mul_pauliZFin`: involution identities $\sigma^i \sigma^i = I_2$.
* `Matrix.pauliXFin_mul_pauliYFin`, `Matrix.pauliYFin_mul_pauliXFin`,
  `Matrix.pauliYFin_mul_pauliZFin`, `Matrix.pauliZFin_mul_pauliYFin`,
  `Matrix.pauliZFin_mul_pauliXFin`, `Matrix.pauliXFin_mul_pauliZFin`: cyclic products and
  anticommutation relations of Pauli matrices.
* `Matrix.trace_pauliVec`, `Matrix.det_pauliVec`, `Matrix.pauliVec_sq`,
  `Matrix.charpoly_pauliVec`: trace, determinant, Clifford square identity, and characteristic
  polynomial of $\mathbf{d} \cdot \boldsymbol{\sigma}$.
* `Matrix.isHermitian_pauliXFin`, `Matrix.isHermitian_pauliYFin`, `Matrix.isHermitian_pauliZFin`,
  `Matrix.isHermitian_pauliVec_iff`: Hermiticity of the Pauli matrices and characterization of
  Hermitian traceless $2 \times 2$ matrices.
* `Matrix.pauliXFin_conj_pauliVec`, `Matrix.pauliZFin_conj_pauliVec`,
  `Matrix.conjTranspose_pauliVec`, `Matrix.map_star_pauliVec`: conjugation, conjugate transpose, and
  entrywise complex conjugation of $\mathbf{d} \cdot \boldsymbol{\sigma}$.
* `Matrix.pauliVec_eq_zero_iff`, `Matrix.pauliVec_sq_eq_zero_iff`,
  `Matrix.exists_smul_one_add_pauliVec`, `Matrix.exists_pauliVec_of_trace_eq_zero`: vanishing,
  nilpotency, and complete Pauli basis expansion for $2 \times 2$ complex matrices.

## References

* Marcus Stålhammar, Cristiane Morais Smith, *Fractal Nodal Band Structures*, arXiv:2304.09188
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-- The first Pauli matrix $\sigma^x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over any
type with `0` and `1`. -/
@[expose] def pauliXFin (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- The second Pauli matrix $\sigma^y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ over `ℂ`. -/
@[expose] def pauliYFin : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- The third Pauli matrix $\sigma^z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ over any
type with `0`, `1`, and negation. -/
@[expose] def pauliZFin (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- The Pauli vector expansion $\mathbf{d} \cdot \boldsymbol{\sigma} = d_0 \sigma^x + d_1 \sigma^y
+ d_2 \sigma^z$ for `d : Fin 3 → ℂ`. -/
@[expose] def pauliVec (d : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  d 0 • pauliXFin ℂ + d 1 • pauliYFin + d 2 • pauliZFin ℂ

/-- Definitional unfolding of `Matrix.pauliXFin`. -/
theorem pauliXFin_def (R : Type*) [Zero R] [One R] :
    pauliXFin R = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

/-- Definitional unfolding of `Matrix.pauliYFin`. -/
theorem pauliYFin_def :
    pauliYFin =
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I :=
  rfl

/-- Definitional unfolding of `Matrix.pauliZFin`. -/
theorem pauliZFin_def (R : Type*) [Zero R] [One R] [Neg R] :
    pauliZFin R = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

/-- Definitional unfolding of `Matrix.pauliVec`. -/
theorem pauliVec_def (d : Fin 3 → ℂ) :
    pauliVec d = d 0 • pauliXFin ℂ + d 1 • pauliYFin + d 2 • pauliZFin ℂ := rfl

@[simp]
theorem pauliXFin_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    pauliXFin R i j = if i = j then 0 else 1 := rfl

@[simp]
theorem pauliYFin_apply (i j : Fin 2) :
    pauliYFin i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := rfl

@[simp]
theorem pauliZFin_apply (R : Type*) [Zero R] [One R] [Neg R] (i j : Fin 2) :
    pauliZFin R i j = if i = j then (if i = 0 then 1 else -1) else 0 := rfl

@[simp]
theorem pauliVec_apply (d : Fin 3 → ℂ) (i j : Fin 2) :
    pauliVec d i j =
      d 0 * (if i = j then 0 else 1) +
        d 1 * (if i = j then 0 else if i = 0 then -Complex.I else Complex.I) +
        d 2 * (if i = j then (if i = 0 then 1 else -1) else 0) := rfl

/-- Squaring $\sigma^x$ yields the identity matrix over any non-associative semiring. -/
@[simp]
theorem pauliXFin_mul_pauliXFin (R : Type*) [NonAssocSemiring R] :
    pauliXFin R * pauliXFin R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Squaring $\sigma^y$ yields the identity matrix over `ℂ`. -/
@[simp]
theorem pauliYFin_mul_pauliYFin : pauliYFin * pauliYFin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Squaring $\sigma^z$ yields the identity matrix over any ring. -/
@[simp]
theorem pauliZFin_mul_pauliZFin (R : Type*) [Ring R] :
    pauliZFin R * pauliZFin R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Cyclic Pauli product $\sigma^x \sigma^y = i \sigma^z$. -/
theorem pauliXFin_mul_pauliYFin : pauliXFin ℂ * pauliYFin = Complex.I • pauliZFin ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Anticyclic Pauli product $\sigma^y \sigma^x = -i \sigma^z$. -/
theorem pauliYFin_mul_pauliXFin : pauliYFin * pauliXFin ℂ = (-Complex.I) • pauliZFin ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Cyclic Pauli product $\sigma^y \sigma^z = i \sigma^x$. -/
theorem pauliYFin_mul_pauliZFin : pauliYFin * pauliZFin ℂ = Complex.I • pauliXFin ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Anticyclic Pauli product $\sigma^z \sigma^y = -i \sigma^x$. -/
theorem pauliZFin_mul_pauliYFin : pauliZFin ℂ * pauliYFin = (-Complex.I) • pauliXFin ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Cyclic Pauli product $\sigma^z \sigma^x = i \sigma^y$. -/
theorem pauliZFin_mul_pauliXFin : pauliZFin ℂ * pauliXFin ℂ = Complex.I • pauliYFin := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Anticyclic Pauli product $\sigma^x \sigma^z = -i \sigma^y$. -/
theorem pauliXFin_mul_pauliZFin : pauliXFin ℂ * pauliZFin ℂ = (-Complex.I) • pauliYFin := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Every Pauli vector expansion $\mathbf{d} \cdot \boldsymbol{\sigma}$ is traceless. -/
@[simp]
theorem trace_pauliVec (d : Fin 3 → ℂ) : (pauliVec d).trace = 0 := by
  simp [Matrix.trace]

/-- Determinant formula $\det(\mathbf{d} \cdot \boldsymbol{\sigma}) = -(d_0^2 + d_1^2 + d_2^2)$. -/
theorem det_pauliVec (d : Fin 3 → ℂ) :
    (pauliVec d).det = -(d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [pauliVec_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  linear_combination (d 1) ^ 2 * Complex.I_sq

/-- Clifford squaring identity $(\mathbf{d} \cdot \boldsymbol{\sigma})^2 =
(d_0^2 + d_1^2 + d_2^2) I_2$. -/
theorem pauliVec_sq (d : Fin 3 → ℂ) :
    pauliVec d * pauliVec d = (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliVec_apply]
  · linear_combination -(d 1) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination -(d 1) ^ 2 * Complex.I_sq

/-- Characteristic polynomial $\det(X I_2 - \mathbf{d} \cdot \boldsymbol{\sigma}) =
X^2 - (d_0^2 + d_1^2 + d_2^2)$. -/
theorem charpoly_pauliVec (d : Fin 3 → ℂ) :
    (pauliVec d).charpoly = Polynomial.X ^ 2 - Polynomial.C (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  change (pauliVec d).charmatrix.det = _
  rw [Matrix.det_fin_two]
  have hCI : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, pauliVec_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_add, add_zero, mul_one, zero_sub,
    map_add, map_neg, map_mul, map_pow, map_one]
  linear_combination (Polynomial.C (d 1)) ^ 2 * hCI

/-- $\sigma^x$ is Hermitian over any star semiring. -/
theorem isHermitian_pauliXFin (R : Type*) [Semiring R] [StarRing R] :
    (pauliXFin R).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- $\sigma^y$ is Hermitian over `ℂ`. -/
theorem isHermitian_pauliYFin : pauliYFin.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- $\sigma^z$ is Hermitian over any star ring. -/
theorem isHermitian_pauliZFin (R : Type*) [Ring R] [StarRing R] :
    (pauliZFin R).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose of $\mathbf{d} \cdot \boldsymbol{\sigma}$ conjugates the components
`d 0`, `d 1`, `d 2`. -/
theorem conjTranspose_pauliVec (d : Fin 3 → ℂ) :
    (pauliVec d)ᴴ = pauliVec ![star (d 0), star (d 1), star (d 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Entrywise complex conjugation of $\mathbf{d} \cdot \boldsymbol{\sigma}$ conjugates
`d 0`, `d 2` and negates-conjugates `d 1`. -/
theorem map_star_pauliVec (d : Fin 3 → ℂ) :
    (pauliVec d).map star = pauliVec ![star (d 0), -star (d 1), star (d 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating $\mathbf{d} \cdot \boldsymbol{\sigma}$ by $\sigma^x$ flips the signs of
`d 1` and `d 2`. -/
theorem pauliXFin_conj_pauliVec (d : Fin 3 → ℂ) :
    pauliXFin ℂ * pauliVec d * pauliXFin ℂ = pauliVec ![d 0, -d 1, -d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Conjugating $\mathbf{d} \cdot \boldsymbol{\sigma}$ by $\sigma^z$ flips the signs of
`d 0` and `d 1`. -/
theorem pauliZFin_conj_pauliVec (d : Fin 3 → ℂ) :
    pauliZFin ℂ * pauliVec d * pauliZFin ℂ = pauliVec ![-d 0, -d 1, d 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- $\mathbf{d} \cdot \boldsymbol{\sigma}$ vanishes if and only if all three components vanish. -/
theorem pauliVec_eq_zero_iff (d : Fin 3 → ℂ) :
    pauliVec d = 0 ↔ d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0
    simp only [pauliVec_apply, Matrix.zero_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, mul_zero, zero_add, add_zero, mul_one] at h00 h01 h10
    have hd0 : d 0 = 0 := by linear_combination (h01 + h10) / 2
    have hd1 : d 1 = 0 := by
      have hdiff : Complex.I * d 1 = 0 := by linear_combination (h10 - h01) / 2
      have hmul := congr_arg (fun z ↦ -Complex.I * z) hdiff
      simp only [mul_zero] at hmul
      linear_combination hmul + d 1 * Complex.I_sq
    exact ⟨hd0, hd1, h00⟩
  · rintro ⟨h0, h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

/-- $\mathbf{d} \cdot \boldsymbol{\sigma}$ is Hermitian if and only if all three components are
self-conjugate (real). -/
theorem isHermitian_pauliVec_iff (d : Fin 3 → ℂ) :
    (pauliVec d).IsHermitian ↔ star (d 0) = d 0 ∧ star (d 1) = d 1 ∧ star (d 2) = d 2 := by
  rw [Matrix.IsHermitian, conjTranspose_pauliVec, ← sub_eq_zero]
  have hsub :
      pauliVec ![star (d 0), star (d 1), star (d 2)] - pauliVec d =
        pauliVec ![star (d 0) - d 0, star (d 1) - d 1, star (d 2) - d 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, pauliVec_eq_zero_iff]
  simp [sub_eq_zero]

/-- $(\mathbf{d} \cdot \boldsymbol{\sigma})^2 = 0$ if and only if $d_0^2 + d_1^2 + d_2^2 = 0$. -/
theorem pauliVec_sq_eq_zero_iff (d : Fin 3 → ℂ) :
    pauliVec d * pauliVec d = 0 ↔ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 0 := by
  rw [pauliVec_sq]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simpa using h00
  · intro h
    simp [h]

/-- Every $2 \times 2$ complex matrix expands as
$c_0 I_2 + \mathbf{d} \cdot \boldsymbol{\sigma}$. -/
theorem exists_smul_one_add_pauliVec (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (c₀ : ℂ) (d : Fin 3 → ℂ),
      A = c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliVec d := by
  refine ⟨(A 0 0 + A 1 1) / 2,
    ![(A 0 1 + A 1 0) / 2, Complex.I * (A 0 1 - A 1 0) / 2, (A 0 0 - A 1 1) / 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.add_apply, Matrix.smul_apply, pauliVec_apply]
  · ring
  · linear_combination (A 0 1 - A 1 0) / 2 * Complex.I_sq
  · linear_combination -(A 0 1 - A 1 0) / 2 * Complex.I_sq
  · ring

/-- Every traceless $2 \times 2$ complex matrix expands as
$\mathbf{d} \cdot \boldsymbol{\sigma}$. -/
theorem exists_pauliVec_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    ∃ d : Fin 3 → ℂ, A = pauliVec d := by
  obtain ⟨c₀, d, hA⟩ := exists_smul_one_add_pauliVec A
  have hc₀ : c₀ = 0 := by
    have htr' := congr_arg Matrix.trace hA
    rw [htr, Matrix.trace_add, Matrix.trace_smul, trace_pauliVec, add_zero] at htr'
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
    rw [htr1, smul_eq_mul] at htr'
    linear_combination htr'.symm / 2
  refine ⟨d, ?_⟩
  rw [hA, hc₀, zero_smul, zero_add]

end Matrix
