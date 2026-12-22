/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Matrix.Order

/-!
# Four-Matrix Kronecker Trace Identities, Star Quadratic Forms, and Shifted Kronecker Positivity

This module develops trace-vectorization identities and Kronecker-identity algebraic and
positivity bridges extending `TauCeti.LinearAlgebra.Matrix.Vec` and
`Mathlib.LinearAlgebra.Matrix.PosDef`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Hjørungnes's four-matrix trace-Kronecker-vectorization identity**:
   `PaperLib.Matrix.trace_mul_four_eq_vec_dotProduct_kronecker`, expressing
   $\mathrm{Tr}(A B C D) = \mathrm{vec}(B)^T (C \otimes A^T) \mathrm{vec}(D^T)$ over any
   non-unital commutative semiring.
2. **Hermitian/star Kronecker quadratic forms**:
   `PaperLib.Matrix.star_vec_dotProduct_kronecker_mulVec_vec` and
   `PaperLib.Matrix.star_vec_dotProduct_kronecker_one_mulVec_vec`, reducing conjugate vectorized
   forms $\mathrm{vec}(X)^H (V \otimes U) \mathrm{vec}(Y)$ and
   $\mathrm{vec}(X)^H (A \otimes I_l) \mathrm{vec}(Y)$ to matrix traces.
3. **Shifted Kronecker algebraic factorization and positive definiteness**:
   `PaperLib.Matrix.smul_kronecker_one_add_smul_one` and
   `PaperLib.Matrix.posDef_smul_kronecker_one_add_smul_one`, together with a concrete $2 \times 2$
   non-vacuity example.

## Main results

- `PaperLib.Matrix.trace_mul_four_eq_vec_dotProduct_kronecker`
- `PaperLib.Matrix.star_vec_dotProduct_kronecker_mulVec_vec`
- `PaperLib.Matrix.star_vec_dotProduct_kronecker_one_mulVec_vec`
- `PaperLib.Matrix.smul_kronecker_one_add_smul_one`
- `PaperLib.Matrix.posDef_smul_kronecker_one_add_smul_one`

## References

- A. Hjørungnes, *Complex-Valued Matrix Derivatives*, Cambridge University Press, 2011,
  ISBN 978-0-521-19264-4, doi:10.1017/cbo9780511921490.
- J. R. Magnus and H. Neudecker, *Matrix Differential Calculus with Applications in Statistics and
  Econometrics*, 3rd ed., Wiley, 2019, ISBN 978-1-119-54120-2, doi:10.1002/9781119541219.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  ISBN 978-0-521-46713-1, doi:10.1017/cbo9780511840371.
* Shaohan Wu, *Impedance Variation Detection at MISO Receivers*, arXiv:2211.03677 (2022) (source
  licensed under CC BY 4.0).

## Tags

Kronecker product, matrix vectorization, trace identity, positive definite matrix
-/

public section

open Matrix
open scoped Kronecker ComplexOrder

namespace PaperLib.Matrix

section TraceIdentities

variable {l m n p q R : Type*}

/-- Hjørungnes's four-matrix trace-Kronecker-vectorization identity over any non-unital commutative
semiring:
$$\mathrm{Tr}(A B C D) = \mathrm{vec}(B)^T (C \otimes A^T)\,\mathrm{vec}(D^T) .$$ -/
theorem trace_mul_four_eq_vec_dotProduct_kronecker [NonUnitalCommSemiring R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (B : Matrix n p R) (C : Matrix p q R) (D : Matrix q m R) :
    (A * B * C * D).trace = B.vec ⬝ᵥ (C ⊗ₖ Aᵀ) *ᵥ Dᵀ.vec := by
  rw [Matrix.vec_dotProduct_kronecker_mulVec_vec B Aᵀ Dᵀ C]
  have htr : Bᵀ * Aᵀ * Dᵀ * Cᵀ = (C * D * (A * B))ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr, Matrix.trace_transpose, Matrix.trace_mul_comm (C * D) (A * B)]
  simp only [Matrix.mul_assoc]

/-- Starred Kronecker bilinear form on column-stacked matrices over any non-unital commutative
star semiring:
$$\mathrm{vec}(X)^H (V \otimes U)\,\mathrm{vec}(Y) = \mathrm{Tr}(X^H U Y V^T) .$$ -/
theorem star_vec_dotProduct_kronecker_mulVec_vec [NonUnitalCommSemiring R] [StarRing R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix l p R) (U : Matrix l m R) (Y : Matrix m n R) (V : Matrix p n R) :
    star X.vec ⬝ᵥ (V ⊗ₖ U) *ᵥ Y.vec = (Xᴴ * U * Y * Vᵀ).trace := by
  rw [Matrix.star_vec, Matrix.vec_dotProduct_kronecker_mulVec_vec (X.map star) U Y V]
  rfl

/-- Right-identity specialization of the starred Kronecker bilinear form over any commutative star
semiring:
$$\mathrm{vec}(X)^H (A \otimes I_l)\,\mathrm{vec}(Y) = \mathrm{Tr}(X^* A Y^T) .$$ -/
theorem star_vec_dotProduct_kronecker_one_mulVec_vec [CommSemiring R] [StarRing R]
    [Fintype l] [Fintype m] [DecidableEq l]
    (X Y : Matrix l m R) (A : Matrix m m R) :
    star X.vec ⬝ᵥ (A ⊗ₖ (1 : Matrix l l R)) *ᵥ Y.vec = (X.map star * A * Yᵀ).trace := by
  rw [star_vec_dotProduct_kronecker_mulVec_vec]
  have htr : (Xᴴ * (1 : Matrix l l R) * Y * Aᵀ)ᵀ = A * Yᵀ * X.map star := by
    simp only [Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.conjTranspose_transpose, Matrix.mul_assoc]
  rw [← Matrix.trace_transpose, htr]
  calc
    (A * Yᵀ * X.map star).trace = (A * (Yᵀ * X.map star)).trace := by rw [Matrix.mul_assoc]
    _ = (Yᵀ * (X.map star * A)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (X.map star * A * Yᵀ).trace := Matrix.trace_mul_comm _ _

end TraceIdentities

section KroneckerPosDef

/-- Algebraic factorization of a scaled Kronecker product shifted by a scalar multiple of the
identity over any semiring:
$$a (C \otimes I_n) + b I_{m \times n} = (a C + b I_m) \otimes I_n .$$ -/
theorem smul_kronecker_one_add_smul_one {m n R : Type*} [Semiring R]
    [DecidableEq m] [DecidableEq n] (a b : R) (C : Matrix m m R) :
    a • (C ⊗ₖ (1 : Matrix n n R)) + b • (1 : Matrix (m × n) (m × n) R) =
      (a • C + b • (1 : Matrix m m R)) ⊗ₖ (1 : Matrix n n R) := by
  rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]

/-- Positive definiteness of a non-negatively scaled positive-semidefinite Kronecker factor shifted
by a strictly positive multiple of the identity over any `RCLike` scalar field (`ℝ` or `ℂ`). -/
theorem posDef_smul_kronecker_one_add_smul_one {m n 𝕜 : Type*} [RCLike 𝕜]
    [DecidableEq m] [DecidableEq n]
    {C : Matrix m m 𝕜} (hC : C.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ((a : 𝕜) • (C ⊗ₖ (1 : Matrix n n 𝕜)) +
      (b : 𝕜) • (1 : Matrix (m × n) (m × n) 𝕜)).PosDef := by
  have ha' : (a : 𝕜) • C = a • C := by
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  have hb' : (b : 𝕜) • (1 : Matrix m m 𝕜) = b • (1 : Matrix m m 𝕜) := by
    rw [← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  rw [smul_kronecker_one_add_smul_one, ha', hb']
  exact (Matrix.PosDef.posSemidef_add (hC.smul ha)
    (Matrix.PosDef.one.smul hb)).kronecker Matrix.PosDef.one

/- Concrete $2 \times 2$ non-vacuity and evaluation check for
`posDef_smul_kronecker_one_add_smul_one` and `star_vec_dotProduct_kronecker_one_mulVec_vec`
at $C = X = I_2$. -/
example :
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := 1
    C.PosSemidef ∧
      ((1 : ℂ) • (C ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosDef ∧
      star X.vec ⬝ᵥ (C ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ X.vec = 2 := by
  refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
  · have hpd := posDef_smul_kronecker_one_add_smul_one
      (m := Fin 2) (n := Fin 2) (𝕜 := ℂ) Matrix.PosSemidef.one zero_le_one zero_lt_one
    simpa only [Complex.coe_algebraMap, Complex.ofReal_one] using hpd
  · rw [star_vec_dotProduct_kronecker_one_mulVec_vec]
    simp only [Matrix.map_one, star_zero, star_one, Matrix.transpose_one, Matrix.mul_one,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]

end KroneckerPosDef

end PaperLib.Matrix
