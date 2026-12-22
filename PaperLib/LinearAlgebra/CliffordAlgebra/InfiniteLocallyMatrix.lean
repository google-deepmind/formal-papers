module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Infinite-Dimensional Clifford Algebras as Locally Matrix Algebras

Over an algebraically closed field `F` of characteristic different from `2`, every
even-dimensional nondegenerate quadratic space admits an orthonormal frame of length `2 * k`,
and its Clifford algebra is isomorphic as an `F`-algebra to the matrix algebra
`Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F`. Consequently, for any nondegenerate quadratic form `Q` on
an infinite-dimensional `F`-vector space `V`, the Clifford algebra `CliffordAlgebra Q` is locally a
`2 ^ k × 2 ^ k` matrix algebra: every finite subset of `CliffordAlgebra Q` is contained in a
unital `F`-subalgebra isomorphic to `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F` for some `k ≥ 1`, and
unital subalgebras isomorphic to `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F` exist for every `k : ℕ`.

## Main declarations

* `CliffordAlgebra.algEquivMatrixFinTwoOfOrthonormal`: explicit `F`-algebra isomorphism
  `CliffordAlgebra Q ≃ₐ[F] Matrix (Fin 2) (Fin 2) F` for a `2`-dimensional orthonormal basis over
  any field `F` with `NeZero (2 : F)`.
* `CliffordAlgebra.algEquivTensorMatrixFinTwoOfOrthonormal`: ungraded tensor product isomorphism
  `CliffordAlgebra (Q₁.prod Q₂) ≃ₐ[F] CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F` over an
  algebraically closed field `F` with `NeZero (2 : F)`.
* `CliffordAlgebra.algEquivMatrixPowTwoOfOrthonormalFrame`: inductive isomorphism
  `CliffordAlgebra Q ≃ₐ[F] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F` for an orthonormal frame of
  length `2 * k`.
* `QuadraticForm.exists_le_orthonormalFrame_even`, `QuadraticForm.exists_orthonormalFrame_two_mul`:
  existence of finite-dimensional subspaces of arbitrary even dimension `2 * k` containing any
  given finite-dimensional subspace and admitting an orthonormal frame inside an
  infinite-dimensional nondegenerate quadratic space.
* `CliffordAlgebra.exists_matrixSubalgebra_of_finset`,
  `CliffordAlgebra.exists_matrixSubalgebra_pow_two`: local matrix subalgebra exhaustion of
  `CliffordAlgebra Q` by unital subalgebras isomorphic to `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F`.

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace CliffordAlgebra

section PauliMatrices

private def pauliZ (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![(1 : F), 0; 0, -1]

private def pauliX (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![(0 : F), 1; 1, 0]

private def pauliY {F : Type*} [Ring F] (I : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(0 : F), -I; I, 0]

private lemma pauliZ_mul_pauliZ (F : Type*) [Ring F] : pauliZ F * pauliZ F = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliX_mul_pauliX (F : Type*) [Ring F] : pauliX F * pauliX F = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_mul_pauliY {F : Type*} [CommRing F] {I : F} (hI : I * I = -1) :
    pauliY I * pauliY I = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two, hI]

private lemma pauliZ_mul_pauliX_add (F : Type*) [Ring F] :
    pauliZ F * pauliX F + pauliX F * pauliZ F = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX]

private lemma pauliZ_mul_pauliY_add {F : Type*} [Ring F] (I : F) :
    pauliZ F * pauliY I + pauliY I * pauliZ F = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliY]

private lemma pauliX_mul_pauliY_add {F : Type*} [Ring F] (I : F) :
    pauliX F * pauliY I + pauliY I * pauliX F = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY]

private lemma neg_I_smul_pauliZ_mul_pauliX {F : Type*} [CommRing F] (I : F) :
    (-I) • (pauliZ F * pauliX F) = pauliY I := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY]

private lemma neg_I_smul_pauliX_mul_pauliY {F : Type*} [CommRing F] {I : F} (hI : I * I = -1) :
    (-I) • (pauliX F * pauliY I) = pauliZ F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY, hI]

private lemma pauliZ_mul_pauliX_mul_pauliY {F : Type*} [CommRing F] (I : F) :
    pauliZ F * pauliX F * pauliY I = I • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX, pauliY]

private lemma matrix_finTwo_eq_pauli_combo {F : Type*} [Field F] [NeZero (2 : F)]
    (A : Matrix (Fin 2) (Fin 2) F) :
    A = (2 : F)⁻¹ • ((A 0 0 + A 1 1) • (1 : Matrix (Fin 2) (Fin 2) F) +
      (A 0 0 - A 1 1) • pauliZ F + (A 0 1 + A 1 0) • pauliX F +
      (A 0 1 - A 1 0) • (pauliZ F * pauliX F)) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliX] <;> grind

private lemma quadraticForm_finTwo_orthonormal_apply {F U : Type*} [CommRing F] [AddCommGroup U]
    [Module F U] {Q : QuadraticForm F U} (b : Module.Basis (Fin 2) F U)
    (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1) (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0)
    (u : U) :
    Q u = b.repr u 0 * b.repr u 0 + b.repr u 1 * b.repr u 1 := by
  have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
    calc
      u = ∑ i : Fin 2, b.repr u i • b i := (b.sum_repr u).symm
      _ = b.repr u 0 • b 0 + b.repr u 1 • b 1 := Fin.sum_univ_two _
  conv_lhs => rw [hu]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hb0, hb1, hpol]
  simp [smul_eq_mul]

private noncomputable def pauliLiftFinTwo {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} (b : Module.Basis (Fin 2) F U)
    (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1) (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    CliffordAlgebra Q →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  CliffordAlgebra.lift Q
    ⟨b.constr F ![pauliZ F, pauliX F], fun u ↦ by
      have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := by
        calc
          u = ∑ i : Fin 2, b.repr u i • b i := (b.sum_repr u).symm
          _ = b.repr u 0 • b 0 + b.repr u 1 • b 1 := Fin.sum_univ_two _
      have hfu : b.constr F ![pauliZ F, pauliX F] u =
          b.repr u 0 • pauliZ F + b.repr u 1 • pauliX F := by
        conv_lhs => rw [hu]
        simp [map_add, map_smul]
      rw [hfu]
      set c₀ := b.repr u 0
      set c₁ := b.repr u 1
      calc
        (c₀ • pauliZ F + c₁ • pauliX F) * (c₀ • pauliZ F + c₁ • pauliX F)
          = (c₀ * c₀) • (pauliZ F * pauliZ F) +
              (c₀ * c₁) • (pauliZ F * pauliX F + pauliX F * pauliZ F) +
              (c₁ * c₁) • (pauliX F * pauliX F) := by
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_smul, smul_add, mul_comm c₁ c₀]
            abel
        _ = (c₀ * c₀ + c₁ * c₁) • (1 : Matrix (Fin 2) (Fin 2) F) := by
            rw [pauliZ_mul_pauliZ, pauliX_mul_pauliX, pauliZ_mul_pauliX_add,
              smul_zero, add_zero, add_smul]
        _ = algebraMap F (Matrix (Fin 2) (Fin 2) F) (Q u) := by
            rw [quadraticForm_finTwo_orthonormal_apply b hb0 hb1 hpol u,
              Algebra.algebraMap_eq_smul_one]⟩

private lemma pauliLiftFinTwo_ι_zero {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} (b : Module.Basis (Fin 2) F U)
    (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1) (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    pauliLiftFinTwo b hb0 hb1 hpol (ι Q (b 0)) = !![(1 : F), 0; 0, -1] := by
  simp [pauliLiftFinTwo, pauliZ]

private lemma pauliLiftFinTwo_ι_one {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {Q : QuadraticForm F U} (b : Module.Basis (Fin 2) F U)
    (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1) (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    pauliLiftFinTwo b hb0 hb1 hpol (ι Q (b 1)) = !![(0 : F), 1; 1, 0] := by
  simp [pauliLiftFinTwo, pauliX]

private lemma pauliLiftFinTwo_surjective {F U : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup U] [Module F U] {Q : QuadraticForm F U} (b : Module.Basis (Fin 2) F U)
    (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1) (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    Function.Surjective (pauliLiftFinTwo b hb0 hb1 hpol) := by
  intro A
  refine ⟨(2 : F)⁻¹ • ((A 0 0 + A 1 1) • (1 : CliffordAlgebra Q) +
      (A 0 0 - A 1 1) • ι Q (b 0) + (A 0 1 + A 1 0) • ι Q (b 1) +
      (A 0 1 - A 1 0) • (ι Q (b 0) * ι Q (b 1))), ?_⟩
  simp only [map_smul, map_add, map_one, map_mul, pauliLiftFinTwo_ι_zero, pauliLiftFinTwo_ι_one]
  exact (matrix_finTwo_eq_pauli_combo A).symm

/-- For a two-dimensional quadratic space `(U, Q)` over a field `F` of characteristic different from
`2` equipped with an orthonormal basis `b`, `CliffordAlgebra Q` is isomorphic as an `F`-algebra to
`Matrix (Fin 2) (Fin 2) F`, sending `ι Q (b 0) ↦ !![1, 0; 0, -1]` and
`ι Q (b 1) ↦ !![0, 1; 1, 0]`. -/
noncomputable def algEquivMatrixFinTwoOfOrthonormal (F : Type*) {U : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (b : Module.Basis (Fin 2) F U) (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1)
    (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    CliffordAlgebra Q ≃ₐ[F] Matrix (Fin 2) (Fin 2) F := by
  have : FiniteDimensional F U := Module.Finite.of_basis b
  have hfin : Module.finrank F (CliffordAlgebra Q) =
      Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
    simp [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_eq_card_basis b, Module.finrank_matrix]
  have hsurj : Function.Surjective (pauliLiftFinTwo b hb0 hb1 hpol).toLinearMap :=
    pauliLiftFinTwo_surjective b hb0 hb1 hpol
  have hinj : Function.Injective (pauliLiftFinTwo b hb0 hb1 hpol).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact AlgEquiv.ofBijective (pauliLiftFinTwo b hb0 hb1 hpol) ⟨hinj, hsurj⟩

/-- Evaluation of `algEquivMatrixFinTwoOfOrthonormal` on the first orthonormal basis vector. -/
@[simp]
theorem algEquivMatrixFinTwoOfOrthonormal_ι_zero (F : Type*) {U : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (b : Module.Basis (Fin 2) F U) (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1)
    (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol (ι Q (b 0)) = !![(1 : F), 0; 0, -1] :=
  pauliLiftFinTwo_ι_zero b hb0 hb1 hpol

/-- Evaluation of `algEquivMatrixFinTwoOfOrthonormal` on the second orthonormal basis vector. -/
@[simp]
theorem algEquivMatrixFinTwoOfOrthonormal_ι_one (F : Type*) {U : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (b : Module.Basis (Fin 2) F U) (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1)
    (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol (ι Q (b 1)) = !![(0 : F), 1; 1, 0] :=
  pauliLiftFinTwo_ι_one b hb0 hb1 hpol

/-- Evaluation of `(algEquivMatrixFinTwoOfOrthonormal ...).symm` on `!![1, 0; 0, -1]`. -/
@[simp]
theorem algEquivMatrixFinTwoOfOrthonormal_symm_pauliZ (F : Type*) {U : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (b : Module.Basis (Fin 2) F U) (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1)
    (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    (algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol).symm !![(1 : F), 0; 0, -1] =
      ι Q (b 0) := by
  apply (algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol).injective
  simp

/-- Evaluation of `(algEquivMatrixFinTwoOfOrthonormal ...).symm` on `!![0, 1; 1, 0]`. -/
@[simp]
theorem algEquivMatrixFinTwoOfOrthonormal_symm_pauliX (F : Type*) {U : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U}
    (b : Module.Basis (Fin 2) F U) (hb0 : Q (b 0) = 1) (hb1 : Q (b 1) = 1)
    (hpol : QuadraticMap.polar Q (b 0) (b 1) = 0) :
    (algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol).symm !![(0 : F), 1; 1, 0] =
      ι Q (b 1) := by
  apply (algEquivMatrixFinTwoOfOrthonormal F b hb0 hb1 hpol).injective
  simp

end PauliMatrices

section TensorProductStep

private noncomputable def tensorFinTwoFwd {F M₁ M₂ : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂} (b : Module.Basis (Fin 2) F M₂)
    (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1) (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0) :
    CliffordAlgebra (Q₁.prod Q₂) →ₐ[F] CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F :=
  have hsq : IsSquare (-1 : F) := IsAlgClosed.isSquare (-1)
  let I : F := hsq.choose
  have hI : I * I = -1 := hsq.choose_spec.symm
  let g : M₁ × M₂ →ₗ[F] CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F :=
    { toFun := fun p ↦
        ι Q₁ p.1 ⊗ₜ[F] pauliZ F +
          (1 : CliffordAlgebra Q₁) ⊗ₜ[F] (b.repr p.2 0 • pauliX F + b.repr p.2 1 • pauliY I)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, add_smul,
          TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul,
          mul_smul, smul_add, RingHom.id_apply]
        rw [TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← smul_add] }
  CliffordAlgebra.lift (Q₁.prod Q₂)
    ⟨g, fun p ↦ by
      set c₀ := b.repr p.2 0
      set c₁ := b.repr p.2 1
      set Y := c₀ • pauliX F + c₁ • pauliY I
      have hYsq : Y * Y = (c₀ * c₀ + c₁ * c₁) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        dsimp [Y]
        calc
          (c₀ • pauliX F + c₁ • pauliY I) * (c₀ • pauliX F + c₁ • pauliY I)
            = (c₀ * c₀) • (pauliX F * pauliX F) +
                (c₀ * c₁) • (pauliX F * pauliY I + pauliY I * pauliX F) +
                (c₁ * c₁) • (pauliY I * pauliY I) := by
              simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
                smul_smul, smul_add, mul_comm c₁ c₀]
              abel
          _ = (c₀ * c₀ + c₁ * c₁) • (1 : Matrix (Fin 2) (Fin 2) F) := by
              rw [pauliX_mul_pauliX, pauliY_mul_pauliY hI, pauliX_mul_pauliY_add,
                smul_zero, add_zero, add_smul]
      have hZY : pauliZ F * Y + Y * pauliZ F = 0 := by
        dsimp [Y]
        rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, add_add_add_comm, ← smul_add,
          ← smul_add, pauliZ_mul_pauliX_add, pauliZ_mul_pauliY_add, smul_zero, smul_zero,
          add_zero]
      have hAA : (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) * (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) =
          Q₁ p.1 • (1 : CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, pauliZ_mul_pauliZ,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          ← Algebra.TensorProduct.one_def]
      have hBB : ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) * ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) =
          Q₂ p.2 • (1 : CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hYsq,
          quadraticForm_finTwo_orthonormal_apply b hb0 hb1 hpol p.2,
          TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def]
      have hAB : (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) * ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) +
          ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) * (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) = 0 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, ← TensorProduct.tmul_add, hZY, TensorProduct.tmul_zero]
      change (ι Q₁ p.1 ⊗ₜ[F] pauliZ F + (1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) *
          (ι Q₁ p.1 ⊗ₜ[F] pauliZ F + (1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) =
        algebraMap F _ ((Q₁.prod Q₂) p)
      calc
        (ι Q₁ p.1 ⊗ₜ[F] pauliZ F + (1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) *
            (ι Q₁ p.1 ⊗ₜ[F] pauliZ F + (1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y)
          = (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) * (ι Q₁ p.1 ⊗ₜ[F] pauliZ F) +
              ((ι Q₁ p.1 ⊗ₜ[F] pauliZ F) * ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) +
                ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) * (ι Q₁ p.1 ⊗ₜ[F] pauliZ F)) +
              ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) * ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] Y) := by
            simp only [add_mul, mul_add]
            abel
        _ = (Q₁ p.1 + Q₂ p.2) • (1 : CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F) := by
            rw [hAA, hAB, hBB, add_zero, add_smul]
        _ = algebraMap F _ ((Q₁.prod Q₂) p) := by
            rw [QuadraticMap.prod_apply, Algebra.algebraMap_eq_smul_one]⟩

private noncomputable def tensorFinTwoInv {F M₁ M₂ : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂} (b : Module.Basis (Fin 2) F M₂)
    (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1) (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0) :
    CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F →ₐ[F] CliffordAlgebra (Q₁.prod Q₂) := by
  have hsq : IsSquare (-1 : F) := IsAlgClosed.isSquare (-1)
  let I : F := hsq.choose
  have hI : I * I = -1 := hsq.choose_spec.symm
  let e₀ : CliffordAlgebra (Q₁.prod Q₂) := ι (Q₁.prod Q₂) (0, b 0)
  let e₁ : CliffordAlgebra (Q₁.prod Q₂) := ι (Q₁.prod Q₂) (0, b 1)
  have he₀_sq : e₀ * e₀ = 1 := by
    dsimp [e₀]
    rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, hb0, map_one]
  have he₁_sq : e₁ * e₁ = 1 := by
    dsimp [e₁]
    rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, hb1, map_one]
  have he₀₁ : e₀ * e₁ = -(e₁ * e₀) := by
    apply ι_mul_ι_comm_of_isOrtho
    simp only [QuadraticMap.polar] at hpol
    simp only [QuadraticMap.IsOrtho, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add,
      add_zero, map_zero, zero_add]
    linear_combination hpol
  have hm_e₀ : ∀ m₁ : M₁, ι (Q₁.prod Q₂) (m₁, 0) * e₀ = -(e₀ * ι (Q₁.prod Q₂) (m₁, 0)) := by
    intro m₁
    apply ι_mul_ι_comm_of_isOrtho
    simp [QuadraticMap.IsOrtho]
  have hm_e₁ : ∀ m₁ : M₁, ι (Q₁.prod Q₂) (m₁, 0) * e₁ = -(e₁ * ι (Q₁.prod Q₂) (m₁, 0)) := by
    intro m₁
    apply ι_mul_ι_comm_of_isOrtho
    simp [QuadraticMap.IsOrtho]
  let Z : CliffordAlgebra (Q₁.prod Q₂) := (-I) • (e₀ * e₁)
  let X : CliffordAlgebra (Q₁.prod Q₂) := e₀
  have hZsq : Z * Z = 1 := by
    dsimp [Z]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, neg_mul_neg, hI, neg_one_smul]
    calc
      -((e₀ * e₁) * (e₀ * e₁))
        = -(e₀ * (e₁ * e₀) * e₁) := by simp only [mul_assoc]
      _ = (e₀ * e₀) * (e₁ * e₁) := by
          rw [← neg_eq_iff_eq_neg.mpr he₀₁]
          simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = 1 := by rw [he₀_sq, he₁_sq, mul_one]
  have hXsq : X * X = 1 := he₀_sq
  have hZX : Z * X + X * Z = 0 := by
    dsimp [Z, X]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
    have hcomm : e₀ * e₁ * e₀ + e₀ * (e₀ * e₁) = 0 := by
      calc
        e₀ * e₁ * e₀ + e₀ * (e₀ * e₁)
          = e₀ * (e₁ * e₀) + (e₀ * e₀) * e₁ := by simp only [mul_assoc]
        _ = e₀ * (-(e₀ * e₁)) + 1 * e₁ := by rw [← neg_eq_iff_eq_neg.mpr he₀₁, he₀_sq]
        _ = -((e₀ * e₀) * e₁) + e₁ := by simp only [mul_neg, mul_assoc, one_mul]
        _ = 0 := by rw [he₀_sq, one_mul, neg_add_cancel]
    rw [hcomm, smul_zero]
  let Qstd : QuadraticForm F (Fin 2 → F) := QuadraticMap.weightedSumSquares F (1 : Fin 2 → F)
  let bstd : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
  have hbstd0 : Qstd (bstd 0) = 1 := by simp [Qstd, bstd]
  have hbstd1 : Qstd (bstd 1) = 1 := by simp [Qstd, bstd]
  have hpolstd : QuadraticMap.polar Qstd (bstd 0) (bstd 1) = 0 := by
    simp [Qstd, bstd, QuadraticMap.polar]
  let eMat : CliffordAlgebra Qstd ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    algEquivMatrixFinTwoOfOrthonormal F bstd hbstd0 hbstd1 hpolstd
  let θstd : CliffordAlgebra Qstd →ₐ[F] CliffordAlgebra (Q₁.prod Q₂) :=
    CliffordAlgebra.lift Qstd
      ⟨bstd.constr F ![Z, X], fun u ↦ by
        have hu : u = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := by
          calc
            u = ∑ i : Fin 2, bstd.repr u i • bstd i := (bstd.sum_repr u).symm
            _ = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := Fin.sum_univ_two _
        have hfu : bstd.constr F ![Z, X] u = bstd.repr u 0 • Z + bstd.repr u 1 • X := by
          conv_lhs => rw [hu]
          simp [map_add, map_smul]
        rw [hfu]
        set c₀ := bstd.repr u 0
        set c₁ := bstd.repr u 1
        calc
          (c₀ • Z + c₁ • X) * (c₀ • Z + c₁ • X)
            = (c₀ * c₀) • (Z * Z) + (c₀ * c₁) • (Z * X + X * Z) + (c₁ * c₁) • (X * X) := by
              simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
                smul_smul, smul_add, mul_comm c₁ c₀]
              abel
          _ = (c₀ * c₀ + c₁ * c₁) • (1 : CliffordAlgebra (Q₁.prod Q₂)) := by
              rw [hZsq, hXsq, hZX, smul_zero, add_zero, add_smul]
          _ = algebraMap F _ (Qstd u) := by
              rw [quadraticForm_finTwo_orthonormal_apply bstd hbstd0 hbstd1 hpolstd u,
                Algebra.algebraMap_eq_smul_one]⟩
  let θ₂ : Matrix (Fin 2) (Fin 2) F →ₐ[F] CliffordAlgebra (Q₁.prod Q₂) :=
    θstd.comp eMat.symm.toAlgHom
  let w : M₁ →ₗ[F] CliffordAlgebra (Q₁.prod Q₂) :=
    { toFun := fun m₁ ↦ (-I) • (ι (Q₁.prod Q₂) (m₁, 0) * e₀ * e₁)
      map_add' := fun a b' ↦ by
        have hp : (a + b', (0 : M₂)) = (a, 0) + (b', 0) :=
          Prod.ext rfl (add_zero (0 : M₂)).symm
        rw [hp, map_add, add_mul, add_mul, smul_add]
      map_smul' := fun r a ↦ by
        have hp : (r • a, (0 : M₂)) = r • (a, (0 : M₂)) := Prod.ext rfl (smul_zero r).symm
        rw [hp, map_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          ← mul_smul, mul_comm (-I) r, mul_smul]
        rfl }
  let θ₁ : CliffordAlgebra Q₁ →ₐ[F] CliffordAlgebra (Q₁.prod Q₂) :=
    CliffordAlgebra.lift Q₁
      ⟨w, fun m₁ ↦ by
        dsimp [w]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, neg_mul_neg, hI,
          neg_one_smul]
        set v := ι (Q₁.prod Q₂) (m₁, 0)
        have hv1 : v * e₁ = -(e₁ * v) := hm_e₁ m₁
        have hv0 : v * e₀ = -(e₀ * v) := hm_e₀ m₁
        have h1 : (v * e₀ * e₁) * (v * e₀ * e₁) = -(v * v) := by
          calc
            (v * e₀ * e₁) * (v * e₀ * e₁)
              = v * e₀ * (e₁ * v) * e₀ * e₁ := by simp only [mul_assoc]
            _ = -(v * (e₀ * v) * e₁ * e₀ * e₁) := by
                rw [← neg_eq_iff_eq_neg.mpr hv1]
                simp only [mul_neg, neg_mul, mul_assoc]
            _ = (v * v) * (e₀ * (e₁ * e₀) * e₁) := by
                rw [← neg_eq_iff_eq_neg.mpr hv0]
                simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
            _ = -(v * v) := by
                rw [← neg_eq_iff_eq_neg.mpr he₀₁]
                simp only [mul_neg, neg_mul, ← mul_assoc, he₀_sq, one_mul, he₁_sq, mul_one]
        rw [h1, neg_neg]
        dsimp [v]
        rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, add_zero]⟩
  refine Algebra.TensorProduct.lift θ₁ θ₂ fun x A ↦ ?_
  have hwZ : ∀ m₁ : M₁, Commute (w m₁) Z := by
    intro m₁
    dsimp [Commute, SemiconjBy, w, Z]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    congr 2
    set v := ι (Q₁.prod Q₂) (m₁, 0)
    have hv1 : v * e₁ = -(e₁ * v) := hm_e₁ m₁
    have hv0 : v * e₀ = -(e₀ * v) := hm_e₀ m₁
    have hlhs : v * e₀ * e₁ * (e₀ * e₁) = -v := by
      calc
        v * e₀ * e₁ * (e₀ * e₁)
          = v * e₀ * (e₁ * e₀) * e₁ := by simp only [mul_assoc]
        _ = -(v * (e₀ * e₀) * e₁ * e₁) := by
            rw [← neg_eq_iff_eq_neg.mpr he₀₁]
            simp only [mul_neg, neg_mul, ← mul_assoc]
        _ = -v := by rw [he₀_sq, mul_one, mul_assoc, he₁_sq, mul_one]
    have hrhs : (e₀ * e₁) * (v * e₀ * e₁) = -v := by
      calc
        (e₀ * e₁) * (v * e₀ * e₁)
          = e₀ * (e₁ * v) * e₀ * e₁ := by simp only [mul_assoc]
        _ = -(e₀ * v * e₁ * e₀ * e₁) := by
            rw [← neg_eq_iff_eq_neg.mpr hv1]
            simp only [mul_neg, neg_mul, ← mul_assoc]
        _ = v * (e₀ * (e₁ * e₀) * e₁) := by
            rw [← neg_eq_iff_eq_neg.mpr hv0]
            simp only [neg_mul, neg_neg, mul_assoc]
        _ = -v := by
            rw [← neg_eq_iff_eq_neg.mpr he₀₁]
            simp only [mul_neg, neg_mul, ← mul_assoc, he₀_sq, one_mul, he₁_sq, mul_one]
    exact hlhs.trans hrhs.symm
  have hwX : ∀ m₁ : M₁, Commute (w m₁) X := by
    intro m₁
    dsimp [Commute, SemiconjBy, w, X]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    set v := ι (Q₁.prod Q₂) (m₁, 0)
    have hv0 : v * e₀ = -(e₀ * v) := hm_e₀ m₁
    calc
      v * e₀ * e₁ * e₀
        = v * e₀ * (e₁ * e₀) := by simp only [mul_assoc]
      _ = -(v * (e₀ * e₀) * e₁) := by
          rw [← neg_eq_iff_eq_neg.mpr he₀₁]
          simp only [mul_neg, ← mul_assoc]
      _ = -(v * e₁) := by rw [he₀_sq, mul_one]
      _ = e₀ * (v * e₀ * e₁) := by
          rw [← mul_assoc e₀ (v * e₀) e₁, ← mul_assoc e₀ v e₀, ← neg_eq_iff_eq_neg.mpr hv0]
          simp only [neg_mul]
          rw [mul_assoc v e₀ e₀, he₀_sq, mul_one]
  have hθ₁_Z : Commute (θ₁ x) Z := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r Z
    | ι m₁ => simpa [θ₁] using hwZ m₁
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_left hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_left hb
  have hθ₁_X : Commute (θ₁ x) X := by
    clear hθ₁_Z
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r X
    | ι m₁ => simpa [θ₁] using hwX m₁
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_left hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_left hb
  have hA : eMat (eMat.symm A) = A := eMat.apply_symm_apply A
  rw [← hA]
  generalize eMat.symm A = y
  dsimp [θ₂]
  rw [AlgEquiv.symm_apply_apply]
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r (θ₁ x)).symm
  | ι u =>
    have hu : u = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := by
      calc
        u = ∑ i : Fin 2, bstd.repr u i • bstd i := (bstd.sum_repr u).symm
        _ = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := Fin.sum_univ_two _
    have hθu : θstd (ι Qstd u) = bstd.repr u 0 • Z + bstd.repr u 1 • X := by
      rw [hu]
      simp [θstd, map_add, map_smul]
    rw [hθu]
    exact (hθ₁_Z.smul_right _).add_right (hθ₁_X.smul_right _)
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

private lemma tensorFinTwoFwd_ι {F M₁ M₂ : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂} (b : Module.Basis (Fin 2) F M₂)
    (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1) (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0)
    (p : M₁ × M₂) :
    tensorFinTwoFwd Q₁ b hb0 hb1 hpol (ι (Q₁.prod Q₂) p) =
      ι Q₁ p.1 ⊗ₜ[F] pauliZ F +
        (1 : CliffordAlgebra Q₁) ⊗ₜ[F]
          (b.repr p.2 0 • pauliX F +
            b.repr p.2 1 • pauliY (IsAlgClosed.isSquare (-1 : F)).choose) :=
  lift_ι_apply _ _ p

/-- Over an algebraically closed field `F` with `NeZero (2 : F)`, the Clifford algebra of the
orthogonal direct sum `Q₁.prod Q₂` with an orthonormal `2`-space `(M₂, Q₂)` is isomorphic as an
`F`-algebra to the ungraded tensor product `CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F`. -/
noncomputable def algEquivTensorMatrixFinTwoOfOrthonormal (F : Type*) {M₁ M₂ : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂}
    (b : Module.Basis (Fin 2) F M₂) (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1)
    (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0) :
    CliffordAlgebra (Q₁.prod Q₂) ≃ₐ[F] CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F :=
  AlgEquiv.ofAlgHom
    (tensorFinTwoFwd Q₁ b hb0 hb1 hpol)
    (tensorFinTwoInv Q₁ b hb0 hb1 hpol)
    (by
      have hsq : IsSquare (-1 : F) := IsAlgClosed.isSquare (-1)
      let I : F := hsq.choose
      have hI : I * I = -1 := hsq.choose_spec.symm
      apply Algebra.TensorProduct.ext
      · ext m₁
        suffices -(I • ((ι Q₁) m₁ ⊗ₜ[F] (pauliZ F * pauliX F * pauliY I))) =
            (ι Q₁) m₁ ⊗ₜ[F] 1 by
          dsimp [tensorFinTwoInv]
          simpa [tensorFinTwoFwd_ι, lift_ι_apply] using this
        rw [pauliZ_mul_pauliX_mul_pauliY I, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_neg,
          ← neg_smul, smul_smul, neg_mul, hI, neg_neg, one_smul]
      · refine AlgHom.ext fun A ↦ ?_
        simp only [AlgHom.restrictScalars_apply, AlgHom.comp_apply, AlgHom.id_apply,
          Algebra.TensorProduct.includeRight_apply]
        set Qstd : QuadraticForm F (Fin 2 → F) :=
          QuadraticMap.weightedSumSquares F (1 : Fin 2 → F)
        set bstd : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
        have hbstd0 : Qstd (bstd 0) = 1 := by simp [Qstd, bstd]
        have hbstd1 : Qstd (bstd 1) = 1 := by simp [Qstd, bstd]
        have hpolstd : QuadraticMap.polar Qstd (bstd 0) (bstd 1) = 0 := by
          simp [Qstd, bstd, QuadraticMap.polar]
        set eMat := algEquivMatrixFinTwoOfOrthonormal F bstd hbstd0 hbstd1 hpolstd
        have hA : eMat (eMat.symm A) = A := eMat.apply_symm_apply A
        rw [← hA]
        generalize eMat.symm A = y
        induction y using CliffordAlgebra.induction with
        | algebraMap r =>
          have hr : (1 : CliffordAlgebra Q₁) ⊗ₜ[F]
              eMat (algebraMap F (CliffordAlgebra Qstd) r) =
              algebraMap F (CliffordAlgebra Q₁ ⊗[F] Matrix (Fin 2) (Fin 2) F) r := by
            have he : eMat (algebraMap F (CliffordAlgebra Qstd) r) =
                algebraMap F (Matrix (Fin 2) (Fin 2) F) r :=
              AlgHom.commutes eMat.toAlgHom r
            rw [he, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def]
          rw [hr, AlgHom.commutes, AlgHom.commutes]
        | ι u =>
          have hu : u = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := by
            calc
              u = ∑ i : Fin 2, bstd.repr u i • bstd i := (bstd.sum_repr u).symm
              _ = bstd.repr u 0 • bstd 0 + bstd.repr u 1 • bstd 1 := Fin.sum_univ_two _
          have heZ : eMat (ι Qstd (bstd 0)) = pauliZ F :=
            algEquivMatrixFinTwoOfOrthonormal_ι_zero F bstd hbstd0 hbstd1 hpolstd
          have heX : eMat (ι Qstd (bstd 1)) = pauliX F :=
            algEquivMatrixFinTwoOfOrthonormal_ι_one F bstd hbstd0 hbstd1 hpolstd
          have h0 : (tensorFinTwoFwd Q₁ b hb0 hb1 hpol)
              ((tensorFinTwoInv Q₁ b hb0 hb1 hpol) (1 ⊗ₜ[F] pauliZ F)) = 1 ⊗ₜ[F] pauliZ F := by
            suffices -(I • ((1 : CliffordAlgebra Q₁) ⊗ₜ[F] (pauliX F * pauliY I))) =
                (1 : CliffordAlgebra Q₁) ⊗ₜ[F] !![1, 0; 0, -1] by
              dsimp [tensorFinTwoInv, pauliZ]
              simpa [algEquivMatrixFinTwoOfOrthonormal_symm_pauliZ, lift_ι_apply,
                tensorFinTwoFwd_ι] using this
            rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_neg, ← neg_smul,
              neg_I_smul_pauliX_mul_pauliY hI]
            rfl
          have h1 : (tensorFinTwoFwd Q₁ b hb0 hb1 hpol)
              ((tensorFinTwoInv Q₁ b hb0 hb1 hpol) (1 ⊗ₜ[F] pauliX F)) = 1 ⊗ₜ[F] pauliX F := by
            dsimp [tensorFinTwoInv, pauliX]
            simp [algEquivMatrixFinTwoOfOrthonormal_symm_pauliX, lift_ι_apply,
              tensorFinTwoFwd_ι]
            rfl
          rw [hu]
          simp only [map_add, map_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
          rw [heZ, heX, h0, h1]
        | mul a c ha hc =>
          rw [map_mul, ← one_mul (1 : CliffordAlgebra Q₁), ← Algebra.TensorProduct.tmul_mul_tmul,
            map_mul, map_mul, ha, hc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        | add a c ha hc =>
          rw [map_add, TensorProduct.tmul_add, map_add, map_add, ha, hc, ← TensorProduct.tmul_add])
    (by
      have hsq : IsSquare (-1 : F) := IsAlgClosed.isSquare (-1)
      let I : F := hsq.choose
      have hI : I * I = -1 := hsq.choose_spec.symm
      ext m₁
      · suffices (tensorFinTwoInv Q₁ b hb0 hb1 hpol) (ι Q₁ m₁ ⊗ₜ[F] pauliZ F) =
            ι (Q₁.prod Q₂) (m₁, 0) by
          simpa [tensorFinTwoFwd_ι] using this
        dsimp [tensorFinTwoInv]
        rw [pauliZ, algEquivMatrixFinTwoOfOrthonormal_symm_pauliZ]
        simp only [lift_ι_apply, Module.Basis.constr_basis, Matrix.cons_val_zero,
          LinearMap.coe_mk, AddHom.coe_mk]
        set e₀ := ι (Q₁.prod Q₂) (0, b 0)
        set e₁ := ι (Q₁.prod Q₂) (0, b 1)
        have he₀_sq : e₀ * e₀ = 1 := by
          dsimp [e₀]
          rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, hb0, map_one]
        have he₁_sq : e₁ * e₁ = 1 := by
          dsimp [e₁]
          rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, hb1, map_one]
        have he₀₁ : e₀ * e₁ = -(e₁ * e₀) := by
          apply ι_mul_ι_comm_of_isOrtho
          simp only [QuadraticMap.IsOrtho, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add,
            add_zero, zero_add, map_zero]
          have hq : Q₂ (b 0 + b 1) - Q₂ (b 0) - Q₂ (b 1) = 0 := hpol
          rw [← sub_eq_zero, sub_add_eq_sub_sub]
          exact hq
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, neg_mul_neg, hI,
          neg_one_smul]
        calc
          -(ι (Q₁.prod Q₂) (m₁, 0) * e₀ * e₁ * (e₀ * e₁))
            = -(ι (Q₁.prod Q₂) (m₁, 0) * e₀ * (e₁ * e₀) * e₁) := by simp only [mul_assoc]
          _ = ι (Q₁.prod Q₂) (m₁, 0) * (e₀ * e₀) * e₁ * e₁ := by
              rw [← neg_eq_iff_eq_neg.mpr he₀₁]
              simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
          _ = ι (Q₁.prod Q₂) (m₁, 0) := by
              rw [he₀_sq, mul_one, mul_assoc, he₁_sq, mul_one]
      · have hm₁ : m₁ = b.repr m₁ 0 • b 0 + b.repr m₁ 1 • b 1 := by
          calc
            m₁ = ∑ i : Fin 2, b.repr m₁ i • b i := (b.sum_repr m₁).symm
            _ = b.repr m₁ 0 • b 0 + b.repr m₁ 1 • b 1 := Fin.sum_univ_two _
        suffices (tensorFinTwoInv Q₁ b hb0 hb1 hpol)
            ((1 : CliffordAlgebra Q₁) ⊗ₜ[F]
              (b.repr m₁ 0 • pauliX F + b.repr m₁ 1 • pauliY I)) =
            ι (Q₁.prod Q₂) (0, m₁) by
          simpa [tensorFinTwoFwd_ι] using this
        dsimp [tensorFinTwoInv]
        simp only [map_add, map_smul, map_one, one_mul]
        rw [← neg_I_smul_pauliZ_mul_pauliX I, map_smul, map_mul, pauliZ, pauliX,
          algEquivMatrixFinTwoOfOrthonormal_symm_pauliZ,
          algEquivMatrixFinTwoOfOrthonormal_symm_pauliX]
        simp only [lift_ι_apply, Module.Basis.constr_basis, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_smul, map_mul]
        set e₀ := ι (Q₁.prod Q₂) (0, b 0)
        set e₁ := ι (Q₁.prod Q₂) (0, b 1)
        have he₀_sq : e₀ * e₀ = 1 := by
          dsimp [e₀]
          rw [ι_sq_scalar, QuadraticMap.prod_apply, map_zero, zero_add, hb0, map_one]
        have he₀₁ : e₀ * e₁ = -(e₁ * e₀) := by
          apply ι_mul_ι_comm_of_isOrtho
          simp only [QuadraticMap.IsOrtho, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add,
            add_zero, zero_add, map_zero]
          have hq : Q₂ (b 0 + b 1) - Q₂ (b 0) - Q₂ (b 1) = 0 := hpol
          rw [← sub_eq_zero, sub_add_eq_sub_sub]
          exact hq
        have hterm2 : (-I) • ((-I) • (e₀ * e₁) * e₀) = e₁ := by
          rw [Algebra.smul_mul_assoc, smul_smul, neg_mul_neg, hI, neg_one_smul, mul_assoc,
            ← neg_eq_iff_eq_neg.mpr he₀₁, mul_neg, neg_neg, ← mul_assoc, he₀_sq, one_mul]
        rw [hterm2]
        have hmr : ((0 : M₁), m₁) = b.repr m₁ 0 • (0, b 0) + b.repr m₁ 1 • (0, b 1) :=
          Prod.ext (by simp) hm₁
        rw [hmr]
        simp only [map_add, map_smul, e₀, e₁])

/-- Evaluation of `algEquivTensorMatrixFinTwoOfOrthonormal` on `ι (Q₁.prod Q₂) (m₁, 0)`. -/
@[simp]
theorem algEquivTensorMatrixFinTwoOfOrthonormal_ι_inl (F : Type*) {M₁ M₂ : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂}
    (b : Module.Basis (Fin 2) F M₂) (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1)
    (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0) (m₁ : M₁) :
    algEquivTensorMatrixFinTwoOfOrthonormal F Q₁ b hb0 hb1 hpol (ι (Q₁.prod Q₂) (m₁, 0)) =
      ι Q₁ m₁ ⊗ₜ[F] !![(1 : F), 0; 0, -1] := by
  change tensorFinTwoFwd Q₁ b hb0 hb1 hpol (ι (Q₁.prod Q₂) (m₁, 0)) = _
  rw [tensorFinTwoFwd_ι]
  simp [pauliZ]

/-- Evaluation of `algEquivTensorMatrixFinTwoOfOrthonormal` on `ι (Q₁.prod Q₂) (0, b 0)`. -/
@[simp]
theorem algEquivTensorMatrixFinTwoOfOrthonormal_ι_inr_zero (F : Type*) {M₁ M₂ : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] (Q₁ : QuadraticForm F M₁) {Q₂ : QuadraticForm F M₂}
    (b : Module.Basis (Fin 2) F M₂) (hb0 : Q₂ (b 0) = 1) (hb1 : Q₂ (b 1) = 1)
    (hpol : QuadraticMap.polar Q₂ (b 0) (b 1) = 0) :
    algEquivTensorMatrixFinTwoOfOrthonormal F Q₁ b hb0 hb1 hpol (ι (Q₁.prod Q₂) (0, b 0)) =
      (1 : CliffordAlgebra Q₁) ⊗ₜ[F] !![(0 : F), 1; 1, 0] := by
  change tensorFinTwoFwd Q₁ b hb0 hb1 hpol (ι (Q₁.prod Q₂) (0, b 0)) = _
  rw [tensorFinTwoFwd_ι]
  simp [pauliX]

end TensorProductStep

section InductionPowTwo

private noncomputable def isometryEquivSumSquaresOfOrthonormal {F U : Type*} [CommRing F]
    [AddCommGroup U] [Module F U] {Q : QuadraticForm F U} {n : ℕ}
    (b : Module.Basis (Fin n) F U) (hnorm : ∀ i, Q (b i) = 1)
    (hortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) :
    Q.IsometryEquiv (QuadraticMap.weightedSumSquares F (1 : Fin n → F)) where
  toLinearEquiv := b.equivFun
  map_app' u := by
    have hu : u = ∑ i : Fin n, b.repr u i • b i := (b.sum_repr u).symm
    have hq : Q (∑ i : Fin n, b.repr u i • b i) = ∑ i : Fin n, b.repr u i * b.repr u i := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have horth_sum :
            QuadraticMap.polar Q (b.repr u a • b a) (∑ j ∈ s, b.repr u j • b j) = 0 := by
          rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_smul_right, hortho a j (fun h ↦ ha (h ▸ hj)), smul_zero, smul_zero]
        rw [Finset.sum_insert ha, QuadraticMap.map_add Q, QuadraticMap.map_smul, hnorm a,
          smul_eq_mul, mul_one, ih, horth_sum, add_zero, Finset.sum_insert ha]
    rw [QuadraticMap.weightedSumSquares_apply]
    conv_rhs => rw [hu]
    rw [hq]
    simp [b.equivFun_apply]

private def splitProdLinearEquiv (F : Type*) [CommRing F] (k : ℕ) :
    (Fin (2 * (k + 1)) → F) ≃ₗ[F] (Fin (2 * k) → F) × (Fin 2 → F) where
  toFun x := (fun i ↦ x (Fin.castLE (by omega) i), fun j ↦ x ⟨2 * k + j.val, by omega⟩)
  invFun p i :=
    if hi : i.val < 2 * k then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - 2 * k, by omega⟩
  left_inv x := by
    ext i
    dsimp only
    split_ifs with hi
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨x₁, x₂⟩
    ext i
    · simp [Fin.is_lt]
    · dsimp only
      split_ifs with hi
      · omega
      · congr 1
        ext
        dsimp only
        omega
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def isometryEquivProdTwo {F : Type*} [CommRing F] (k : ℕ) :
    (QuadraticMap.weightedSumSquares F (1 : Fin (2 * (k + 1)) → F)).IsometryEquiv
      ((QuadraticMap.weightedSumSquares F (1 : Fin (2 * k) → F)).prod
        (QuadraticMap.weightedSumSquares F (1 : Fin 2 → F))) where
  toLinearEquiv := splitProdLinearEquiv F k
  map_app' x := by
    simp only [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply, Pi.one_apply,
      one_smul, splitProdLinearEquiv]
    have heq : 2 * (k + 1) = 2 * k + 2 := by ring
    have hsum : ∑ i : Fin (2 * (k + 1)), x i * x i =
        ∑ i : Fin (2 * k + 2), x (finCongr heq.symm i) * x (finCongr heq.symm i) :=
      (Equiv.sum_comp (finCongr heq.symm) (fun j ↦ x j * x j)).symm
    rw [hsum, Fin.sum_univ_add]
    congr 1

private noncomputable def algEquivMatrixPowTwoStd {F : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] :
    ∀ k : ℕ,
      CliffordAlgebra (QuadraticMap.weightedSumSquares F (1 : Fin (2 * k) → F)) ≃ₐ[F]
        Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F
  | 0 =>
    let e0 : CliffordAlgebra (QuadraticMap.weightedSumSquares F (1 : Fin (2 * 0) → F)) ≃ₐ[F] F :=
      AlgEquiv.ofAlgHom
        (CliffordAlgebra.lift _ ⟨0, fun u ↦ by
          have hu : u = 0 := funext fun i ↦ Fin.elim0 i
          simp [hu]⟩)
        (Algebra.ofId F _)
        (by ext)
        (by
          ext i
          exact Fin.elim0 i)
    e0.trans ((Matrix.finOneAlgEquiv F F).trans
      (Matrix.reindexAlgEquiv F F (finCongr (pow_zero 2).symm)))
  | k + 1 =>
    let Q₁ := QuadraticMap.weightedSumSquares F (1 : Fin (2 * k) → F)
    let Q₂ := QuadraticMap.weightedSumSquares F (1 : Fin 2 → F)
    let b₂ : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
    have hb0 : Q₂ (b₂ 0) = 1 := by simp [Q₂, b₂]
    have hb1 : Q₂ (b₂ 1) = 1 := by simp [Q₂, b₂]
    have hpol : QuadraticMap.polar Q₂ (b₂ 0) (b₂ 1) = 0 := by
      simp [Q₂, b₂, QuadraticMap.polar]
    (CliffordAlgebra.equivOfIsometry (isometryEquivProdTwo k)).trans <|
      (algEquivTensorMatrixFinTwoOfOrthonormal F Q₁ b₂ hb0 hb1 hpol).trans <|
        (Algebra.TensorProduct.congr (algEquivMatrixPowTwoStd k) AlgEquiv.refl).trans <|
          (Matrix.kroneckerFinAlgEquiv (2 ^ k) 2 F).trans
            (Matrix.reindexAlgEquiv F F (finCongr (pow_succ 2 k).symm))

/-- Over an algebraically closed field `F` with `NeZero (2 : F)`, if `(U, Q)` admits an
orthonormal basis of length `2 * k`, then `CliffordAlgebra Q` is isomorphic as an `F`-algebra to
`Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F`. -/
noncomputable def algEquivMatrixPowTwoOfOrthonormalFrame (F : Type*) {U : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup U] [Module F U] {Q : QuadraticForm F U} {k : ℕ}
    (b : Module.Basis (Fin (2 * k)) F U) (hnorm : ∀ i, Q (b i) = 1)
    (hortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) :
    CliffordAlgebra Q ≃ₐ[F] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
  (CliffordAlgebra.equivOfIsometry (isometryEquivSumSquaresOfOrthonormal b hnorm hortho)).trans
    (algEquivMatrixPowTwoStd k)

end InductionPowTwo

end CliffordAlgebra

namespace QuadraticForm

section InfiniteNondegenerateExtensions

private lemma disjoint_orthogonal_comp_nondegenerate {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} (U : Submodule F V)
    (hdisj : Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)) :
    (Q.comp U.subtype).polarBilin.Nondegenerate := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun x y h ↦ by
        rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
          ← QuadraticMap.polarBilin_apply_apply] at h),
    LinearMap.separatingLeft_iff_ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  have horth : (u : V) ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U := by
    intro w hw
    have h0 := LinearMap.congr_fun hu ⟨w, hw⟩
    simp only [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, Submodule.coe_subtype,
      LinearMap.zero_apply] at h0
    rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply] at h0
  have hmem : (u : V) ∈ U ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin U := ⟨u.property, horth⟩
  rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

private lemma exists_orthonormalBasis_of_disjoint_orthogonal {F V : Type*} [Field F]
    [IsAlgClosed F] [NeZero (2 : F)] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    (U : Submodule F V) [FiniteDimensional F U]
    (hdisj : Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)) :
    ∃ b : Module.Basis (Fin (Module.finrank F U)) F U,
      (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  have hnd : (Q.comp U.subtype).Nondegenerate :=
    (QuadraticMap.nondegenerate_polar_iff).mp (disjoint_orthogonal_comp_nondegenerate U hdisj)
  have hasc : (QuadraticMap.associated (Q.comp U.subtype)).SeparatingLeft :=
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun x y h ↦ by
        simp only [QuadraticMap.associated_apply] at h ⊢
        rwa [add_comm y x, sub_sub, add_comm ((Q.comp U.subtype) y), ← sub_sub])
      |>.mp ((QuadraticMap.nondegenerate_associated_iff).mpr hnd)
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed (Q.comp U.subtype) hasc
  let b : Module.Basis (Fin (Module.finrank F U)) F U :=
    (Pi.basisFun F (Fin (Module.finrank F U))).map e.symm.toLinearEquiv
  refine ⟨b, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi := e.symm.map_app (Pi.basisFun F (Fin (Module.finrank F U)) i)
    change (Q.comp U.subtype) (e.symm (Pi.basisFun F (Fin (Module.finrank F U)) i)) = 1
    rw [hi, QuadraticMap.weightedSumSquares_apply]
    simp [Pi.single_apply]
  · have hadd := e.symm.map_app
      (Pi.basisFun F (Fin (Module.finrank F U)) i + Pi.basisFun F (Fin (Module.finrank F U)) j)
    have hi := e.symm.map_app (Pi.basisFun F (Fin (Module.finrank F U)) i)
    have hj := e.symm.map_app (Pi.basisFun F (Fin (Module.finrank F U)) j)
    have hpol0 : QuadraticMap.polar (Q.comp U.subtype) (b i) (b j) =
        QuadraticMap.polar (QuadraticMap.weightedSumSquares F (1 : Fin (Module.finrank F U) → F))
          (Pi.basisFun F (Fin (Module.finrank F U)) i)
          (Pi.basisFun F (Fin (Module.finrank F U)) j) := by
      simp only [QuadraticMap.polar, b, Module.Basis.map_apply,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, ← map_add, hadd, hi, hj]
    change QuadraticMap.polar (Q.comp U.subtype) (b i) (b j) = 0
    rw [hpol0, QuadraticMap.polar]
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul, Pi.basisFun_apply,
      Pi.add_apply, Pi.single_apply]
    have hdiag : ∀ x : Fin (Module.finrank F U),
        ((if x = i then (1 : F) else 0) + if x = j then 1 else 0) *
          ((if x = i then 1 else 0) + if x = j then 1 else 0) =
        (if x = i then 1 else 0) + if x = j then 1 else 0 := by
      intro x
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
    have hsum_eq : ∑ x : Fin (Module.finrank F U),
        ((if x = i then (1 : F) else 0) + if x = j then 1 else 0) *
          ((if x = i then 1 else 0) + if x = j then 1 else 0) =
        ∑ x : Fin (Module.finrank F U),
          ((if x = i then (1 : F) else 0) + if x = j then 1 else 0) :=
      Finset.sum_congr rfl fun x _ ↦ hdiag x
    rw [hsum_eq, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']

private lemma exists_le_finiteDimensional_disjoint_orthogonal_aux {F V : Type*} [Field F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
    (hQ : Q.polarBilin.Nondegenerate) :
    ∀ (d : ℕ) (W : Submodule F V) [FiniteDimensional F W],
      Module.finrank F ↥(W ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin W) = d →
      ∃ U : Submodule F V, W ≤ U ∧ FiniteDimensional F U ∧
        Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)
  | 0, W, hWfin, hd => by
    refine ⟨W, le_rfl, hWfin, disjoint_iff.mpr ?_⟩
    exact Submodule.finrank_eq_zero.mp hd
  | d + 1, W, hWfin, hd => by
    let R : Submodule F V := W ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin W
    have hRpos : 0 < Module.finrank F R := by
      dsimp [R]
      omega
    have hRnt : Nontrivial R := Module.nontrivial_of_finrank_pos hRpos
    obtain ⟨⟨x, hxR⟩, hx0⟩ := exists_ne (0 : R)
    have hxne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    have hsep : Q.polarBilin.SeparatingLeft :=
      (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun a b h ↦ by
        rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
          ← QuadraticMap.polarBilin_apply_apply] at h)).mp hQ
    have hne_zero_map : Q.polarBilin x ≠ 0 := fun h ↦ hxne (hsep x fun y ↦ LinearMap.congr_fun h y)
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne_zero_map
    rw [LinearMap.zero_apply] at hy
    let W' : Submodule F V := W ⊔ (F ∙ y)
    have hW'fin : FiniteDimensional F W' := Submodule.finiteDimensional_sup W (F ∙ y)
    let R' : Submodule F V := W' ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin W'
    have hR'le : R' ≤ R := by
      intro z hz
      obtain ⟨hzW', hzorth⟩ := hz
      have hzorthW : z ∈ LinearMap.BilinForm.orthogonal Q.polarBilin W :=
        fun w hw ↦ hzorth w (Submodule.mem_sup_left hw)
      change z ∈ W ⊔ (F ∙ y) at hzW'
      rw [Submodule.mem_sup] at hzW'
      obtain ⟨w, hw, u, hu, rfl⟩ := hzW'
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      have hzx : Q.polarBilin x (w + c • y) = 0 := hzorth x (Submodule.mem_sup_left hxR.1)
      have hxw : Q.polarBilin x w = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
          ← QuadraticMap.polarBilin_apply_apply]
        exact hxR.2 w hw
      rw [map_add, map_smul, smul_eq_mul, hxw, zero_add, mul_eq_zero] at hzx
      rcases hzx with rfl | hxy0
      · rw [zero_smul, add_zero] at hzorthW ⊢
        exact ⟨hw, hzorthW⟩
      · exact False.elim (hy hxy0)
    have hxnotR' : x ∉ R' := by
      intro hx'
      have hxy0 : Q.polarBilin y x = 0 :=
        hx'.2 y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply] at hxy0
      exact hy hxy0
    have hR'lt : R' < R := lt_of_le_of_ne hR'le fun h ↦ hxnotR' (h ▸ hxR)
    have hfinlt : Module.finrank F R' < d + 1 :=
      hd ▸ Submodule.finrank_lt_finrank_of_lt hR'lt
    obtain ⟨U, hW'U, hUfin, hdisj⟩ :=
      exists_le_finiteDimensional_disjoint_orthogonal_aux hQ (Module.finrank F R') W' rfl
    exact ⟨U, le_sup_left.trans hW'U, hUfin, hdisj⟩
termination_by d => d
decreasing_by
  exact Nat.lt_succ_iff.mp (by simpa [R'] using hfinlt)

private lemma exists_nonzero_mem_orthogonal_of_not_finiteDimensional {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V) (Q : QuadraticForm F V)
    (U : Submodule F V) [FiniteDimensional F U] :
    ∃ v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U, v ≠ 0 := by
  let Φ : V →ₗ[F] (U →ₗ[F] F) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ Q.polarBilin v u
          map_add' := fun a b ↦ by simp
          map_smul' := fun r a ↦ by simp }
      map_add' := fun v w ↦ by
        ext u
        simp
      map_smul' := fun r v ↦ by
        ext u
        simp }
  by_contra! hall
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine hall v fun u hu ↦ ?_
    have h0 := LinearMap.congr_fun hv ⟨u, hu⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
    rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply] at h0
  have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
  exact hV (Module.Finite.of_injective Φ hinj)

private lemma isCompl_orthogonal_of_finiteDimensional {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} (U : Submodule F V)
    [FiniteDimensional F U] (hdisj : Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)) :
    IsCompl U (LinearMap.BilinForm.orthogonal Q.polarBilin U) := by
  rw [isCompl_iff]
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  rw [eq_top_iff]
  intro v _
  let Ψ : V →ₗ[F] (U →ₗ[F] F) :=
    { toFun := fun x ↦
        { toFun := fun u ↦ Q.polarBilin x u
          map_add' := fun a b ↦ by simp
          map_smul' := fun r a ↦ by simp }
      map_add' := fun x y ↦ by
        ext u
        simp
      map_smul' := fun r x ↦ by
        ext u
        simp }
  let ΨU : U →ₗ[F] (U →ₗ[F] F) := Ψ.comp U.subtype
  have hΨU_inj : Function.Injective ΨU := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    have horth : (u : V) ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U := by
      intro w hw
      have h0 := LinearMap.congr_fun hu ⟨w, hw⟩
      simp only [ΨU, Ψ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.zero_apply] at h0
      rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply] at h0
    have hmem : (u : V) ∈ U ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin U := ⟨u.property, horth⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hfin : Module.finrank F U = Module.finrank F (U →ₗ[F] F) :=
    (Subspace.dual_finrank_eq).symm
  have hΨU_surj : Function.Surjective ΨU :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΨU_inj
  obtain ⟨u, hu⟩ := hΨU_surj (Ψ v)
  have hvsub : v - (u : V) ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U := by
    intro w hw
    have h0 := LinearMap.congr_fun hu ⟨w, hw⟩
    simp only [ΨU, Ψ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk,
      AddHom.coe_mk] at h0
    simp only [map_sub, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q w]
    rw [← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply, h0,
      sub_self]
  have heq : v = (u : V) + (v - (u : V)) := (add_sub_cancel (u : V) v).symm
  rw [heq]
  exact Submodule.add_mem_sup u.property hvsub

private lemma exists_anisotropic_mem_orthogonal {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V) {Q : QuadraticForm F V}
    (hQ : Q.polarBilin.Nondegenerate) (U : Submodule F V) [FiniteDimensional F U]
    (hdisj : Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)) :
    ∃ w ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U, Q w ≠ 0 := by
  by_contra! hall
  obtain ⟨v, hvorth, hvne⟩ := exists_nonzero_mem_orthogonal_of_not_finiteDimensional hV Q U
  have hsep : Q.polarBilin.SeparatingLeft :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun a b h ↦ by
      rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply] at h)).mp hQ
  have hne : Q.polarBilin v ≠ 0 := fun h ↦ hvne (hsep v fun z ↦ LinearMap.congr_fun h z)
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hne
  rw [LinearMap.zero_apply] at hz
  have hcompl := isCompl_orthogonal_of_finiteDimensional U hdisj
  have hzmem : z ∈ U ⊔ LinearMap.BilinForm.orthogonal Q.polarBilin U := by
    rw [hcompl.sup_eq_top]
    trivial
  rw [Submodule.mem_sup] at hzmem
  obtain ⟨u, hu, w, hw, rfl⟩ := hzmem
  have hvw : Q.polarBilin v w = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      hall (v + w) (Submodule.add_mem _ hvorth hw), hall v hvorth, hall w hw, sub_zero, sub_zero]
  have hvu : Q.polarBilin v u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
    exact hvorth u hu
  rw [map_add, hvu, hvw, add_zero] at hz
  exact hz rfl

private lemma exists_strictly_larger_disjoint_orthogonal {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V) {Q : QuadraticForm F V}
    (hQ : Q.polarBilin.Nondegenerate) (U : Submodule F V) [FiniteDimensional F U]
    (hdisj : Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U)) :
    ∃ U' : Submodule F V, U < U' ∧ FiniteDimensional F U' ∧
      Disjoint U' (LinearMap.BilinForm.orthogonal Q.polarBilin U') := by
  obtain ⟨v, hvorth, hvne⟩ := exists_nonzero_mem_orthogonal_of_not_finiteDimensional hV Q U
  let W₁ : Submodule F V := U ⊔ (F ∙ v)
  have hW₁fin : FiniteDimensional F W₁ := Submodule.finiteDimensional_sup U (F ∙ v)
  obtain ⟨U', hW₁U', hU'fin, hdisj'⟩ :=
    exists_le_finiteDimensional_disjoint_orthogonal_aux hQ
      (Module.finrank F ↥(W₁ ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin W₁)) W₁ rfl
  have hvnotU : v ∉ U := fun hvU ↦ by
    have hmem : v ∈ U ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin U := ⟨hvU, hvorth⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
    exact hvne hmem
  have hvU' : v ∈ U' := hW₁U' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  refine ⟨U', lt_of_le_of_ne (le_sup_left.trans hW₁U') fun h ↦ hvnotU (h ▸ hvU'), hU'fin, hdisj'⟩

private lemma exists_le_even_disjoint_orthogonal {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V) {Q : QuadraticForm F V}
    (hQ : Q.polarBilin.Nondegenerate) (W : Submodule F V) [FiniteDimensional F W] :
    ∃ U : Submodule F V, W ≤ U ∧ FiniteDimensional F U ∧
      Disjoint U (LinearMap.BilinForm.orthogonal Q.polarBilin U) ∧
      0 < Module.finrank F U ∧ Even (Module.finrank F U) := by
  obtain ⟨U₀, hWU₀, hU₀fin, hdisj₀⟩ :=
    exists_le_finiteDimensional_disjoint_orthogonal_aux hQ
      (Module.finrank F ↥(W ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin W)) W rfl
  obtain ⟨U₁, hU₀U₁, hU₁fin, hdisj₁⟩ :=
    exists_strictly_larger_disjoint_orthogonal hV hQ U₀ hdisj₀
  have hpos₁ : 0 < Module.finrank F U₁ :=
    lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt_finrank_of_lt hU₀U₁)
  by_cases heven : Even (Module.finrank F U₁)
  · exact ⟨U₁, hWU₀.trans hU₀U₁.le, hU₁fin, hdisj₁, hpos₁, heven⟩
  · obtain ⟨w, hworth, hwQ⟩ := exists_anisotropic_mem_orthogonal hV hQ U₁ hdisj₁
    have h2 : (2 : F) ≠ 0 := NeZero.ne 2
    have hww : Q.polarBilin w w ≠ 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat]
      exact mul_ne_zero h2 hwQ
    have hwnotU₁ : w ∉ U₁ := fun hwU₁ ↦ hww (hworth w hwU₁)
    let U₂ : Submodule F V := U₁ ⊔ (F ∙ w)
    have hU₂fin : FiniteDimensional F U₂ := Submodule.finiteDimensional_sup U₁ (F ∙ w)
    have hdisj₂ : Disjoint U₂ (LinearMap.BilinForm.orthogonal Q.polarBilin U₂) := by
      rw [disjoint_iff, eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      obtain ⟨hzU₂, hzorth⟩ := hz
      change z ∈ U₁ ⊔ (F ∙ w) at hzU₂
      rw [Submodule.mem_sup] at hzU₂
      obtain ⟨u, hu, y, hy, rfl⟩ := hzU₂
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      have hzw : Q.polarBilin w (u + c • w) = 0 :=
        hzorth w (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
      have hwu : Q.polarBilin w u = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
          ← QuadraticMap.polarBilin_apply_apply]
        exact hworth u hu
      rw [map_add, map_smul, smul_eq_mul, hwu, zero_add, mul_eq_zero] at hzw
      have hc0 : c = 0 := hzw.resolve_right hww
      subst hc0
      rw [zero_smul, add_zero] at hzorth ⊢
      have horthU₁ : u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U₁ :=
        fun x hx ↦ hzorth x (Submodule.mem_sup_left hx)
      have hmem : u ∈ U₁ ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin U₁ := ⟨hu, horthU₁⟩
      rw [hdisj₁.eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hfin₂ : Module.finrank F U₂ = Module.finrank F U₁ + 1 := by
      have hdisj_span : Disjoint U₁ (F ∙ w) :=
        Submodule.disjoint_span_singleton.mpr fun hwU₁ ↦ False.elim (hwnotU₁ hwU₁)
      have hspan_dim : Module.finrank F (F ∙ w) = 1 :=
        finrank_span_singleton (fun h ↦ hwQ (h ▸ map_zero Q))
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ (F ∙ w)
      rw [hdisj_span.eq_bot, finrank_bot, add_zero, hspan_dim] at hsum
      exact hsum
    have heven₂ : Even (Module.finrank F U₂) := by
      rw [hfin₂]
      exact (Nat.not_even_iff_odd.mp heven).add_odd odd_one
    exact ⟨U₂, hWU₀.trans (hU₀U₁.le.trans le_sup_left), hU₂fin, hdisj₂, by omega, heven₂⟩

/-- In an infinite-dimensional vector space `V` equipped with a nondegenerate quadratic form `Q`
over an algebraically closed field `F` with `NeZero (2 : F)`, every finite-dimensional subspace `W`
is contained in a finite-dimensional subspace `U` admitting an orthonormal basis of even length
`2 * k` with `1 ≤ k`. -/
theorem exists_le_orthonormalFrame_even (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) (W : Submodule F V)
    [FiniteDimensional F W] :
    ∃ (U : Submodule F V) (k : ℕ), W ≤ U ∧ 1 ≤ k ∧
      ∃ b : Module.Basis (Fin (2 * k)) F U,
        (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) := by
  obtain ⟨U, hWU, hUfin, hdisj, hpos, heven⟩ := exists_le_even_disjoint_orthogonal hV hQ W
  obtain ⟨k, hk⟩ := heven
  have hk_eq : Module.finrank F U = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨b, hnorm, hortho⟩ := exists_orthonormalBasis_of_disjoint_orthogonal U hdisj
  refine ⟨U, k, hWU, hk1, b.reindex (finCongr hk_eq), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [Module.Basis.reindex_apply] using hnorm (finCongr hk_eq.symm i)
  · simpa [Module.Basis.reindex_apply] using
      hortho _ _ (fun h ↦ hij ((finCongr hk_eq.symm).injective h))

/-- In an infinite-dimensional vector space `V` equipped with a nondegenerate quadratic form `Q`
over an algebraically closed field `F` with `NeZero (2 : F)`, for every `k ≥ 1` there exists a
subspace `U` admitting an orthonormal basis of length `2 * k`. -/
theorem exists_orthonormalFrame_two_mul (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) :
    ∀ {k : ℕ}, 1 ≤ k →
      ∃ (U : Submodule F V) (b : Module.Basis (Fin (2 * k)) F U),
        (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    obtain ⟨U₀, m, _, hm1, b₀, hnorm₀, hortho₀⟩ :=
      exists_le_orthonormalFrame_even F hV hQ (⊥ : Submodule F V)
    have hle : 2 * 1 ≤ 2 * m := by omega
    let v : Fin (2 * 1) → V := fun i ↦ (b₀ (Fin.castLE hle i) : V)
    have hv_li : LinearIndependent F v := by
      have hli0 : LinearIndependent F (fun j : Fin (2 * m) ↦ (b₀ j : V)) :=
        b₀.linearIndependent.map' U₀.subtype (Submodule.ker_subtype U₀)
      exact hli0.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    let U : Submodule F V := Submodule.span F (Set.range v)
    let b : Module.Basis (Fin (2 * 1)) F U := Module.Basis.span hv_li
    refine ⟨U, b, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hbi : (b i : V) = v i := congrArg Subtype.val (Module.Basis.span_apply hv_li i)
      rw [hbi]
      exact hnorm₀ (Fin.castLE hle i)
    · have hbi : (b i : V) = v i := congrArg Subtype.val (Module.Basis.span_apply hv_li i)
      have hbj : (b j : V) = v j := congrArg Subtype.val (Module.Basis.span_apply hv_li j)
      rw [hbi, hbj]
      exact hortho₀ _ _ (fun h ↦ hij (Fin.castLE_injective hle h))
  | k + 2, _ => by
    obtain ⟨U₁, b₁, hnorm₁, hortho₁⟩ :=
      exists_orthonormalFrame_two_mul F hV hQ (k := k + 1) (by omega)
    have : FiniteDimensional F U₁ := Module.Finite.of_basis b₁
    obtain ⟨v, hvorth, hvne⟩ := exists_nonzero_mem_orthogonal_of_not_finiteDimensional hV Q U₁
    have hvnotU₁ : v ∉ U₁ := fun hvU₁ ↦ by
      have hsum : v = ∑ j : Fin (2 * (k + 1)), b₁.repr ⟨v, hvU₁⟩ j • (b₁ j : V) := by
        have hrepr := congrArg Subtype.val (b₁.sum_repr ⟨v, hvU₁⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrepr
      have hcoord : ∀ i : Fin (2 * (k + 1)), b₁.repr ⟨v, hvU₁⟩ i = b₁.repr 0 i := by
        intro i
        have hvi' : Q.polarBilin (b₁ i) v = 0 := hvorth (b₁ i) (b₁ i).property
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, hsum,
          ← QuadraticMap.polarBilin_apply_apply, map_sum] at hvi'
        have hsingle : (∑ x : Fin (2 * (k + 1)),
            Q.polarBilin (b₁.repr ⟨v, hvU₁⟩ x • (b₁ x : V))) (b₁ i) =
            b₁.repr ⟨v, hvU₁⟩ i * 2 := by
          rw [LinearMap.sum_apply, Finset.sum_eq_single i]
          · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
              QuadraticMap.polar_self, hnorm₁ i, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
          · intro j _ hji
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
              hortho₁ j i hji, mul_zero]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        rw [hsingle, mul_eq_zero] at hvi'
        simp only [map_zero, zero_apply]
        exact hvi'.resolve_right (NeZero.ne 2)
      have hv0 : (⟨v, hvU₁⟩ : U₁) = 0 := b₁.ext_elem hcoord
      exact hvne (congrArg Subtype.val hv0)
    let W₁ : Submodule F V := U₁ ⊔ (F ∙ v)
    have : FiniteDimensional F W₁ := Submodule.finiteDimensional_sup U₁ (F ∙ v)
    obtain ⟨U₂, m, hW₁U₂, _, b₂, hnorm₂, hortho₂⟩ := exists_le_orthonormalFrame_even F hV hQ W₁
    have : FiniteDimensional F U₂ := Module.Finite.of_basis b₂
    have hvU₂ : v ∈ U₂ := hW₁U₂ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hU₁ltU₂ : U₁ < U₂ :=
      lt_of_le_of_ne (le_sup_left.trans hW₁U₂) fun h ↦ hvnotU₁ (h ▸ hvU₂)
    have hfin1 : Module.finrank F U₁ = 2 * (k + 1) := by
      rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin]
    have hfin2 : Module.finrank F U₂ = 2 * m := by
      rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]
    have hlt : 2 * (k + 1) < 2 * m := by
      rw [← hfin1, ← hfin2]
      exact Submodule.finrank_lt_finrank_of_lt hU₁ltU₂
    have hle : 2 * (k + 2) ≤ 2 * m := by omega
    let w : Fin (2 * (k + 2)) → V := fun i ↦ (b₂ (Fin.castLE hle i) : V)
    have hw_li : LinearIndependent F w := by
      have hli2 : LinearIndependent F (fun j : Fin (2 * m) ↦ (b₂ j : V)) :=
        b₂.linearIndependent.map' U₂.subtype (Submodule.ker_subtype U₂)
      exact hli2.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    let U : Submodule F V := Submodule.span F (Set.range w)
    let b : Module.Basis (Fin (2 * (k + 2))) F U := Module.Basis.span hw_li
    refine ⟨U, b, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hbi : (b i : V) = w i := congrArg Subtype.val (Module.Basis.span_apply hw_li i)
      rw [hbi]
      exact hnorm₂ (Fin.castLE hle i)
    · have hbi : (b i : V) = w i := congrArg Subtype.val (Module.Basis.span_apply hw_li i)
      have hbj : (b j : V) = w j := congrArg Subtype.val (Module.Basis.span_apply hw_li j)
      rw [hbi, hbj]
      exact hortho₂ _ _ (fun h ↦ hij (Fin.castLE_injective hle h))

end InfiniteNondegenerateExtensions

end QuadraticForm

namespace CliffordAlgebra

section LocallyMatrix

private def inclIsometry {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (U : Submodule F V) : (Q.comp U.subtype) →qᵢ Q where
  toLinearMap := U.subtype
  map_app' _ := rfl

private def leIsometry {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {W U : Submodule F V} (hWU : W ≤ U) :
    (Q.comp W.subtype) →qᵢ (Q.comp U.subtype) where
  toLinearMap := Submodule.inclusion hWU
  map_app' _ := rfl

private lemma map_inclIsometry_comp_le {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) {W U : Submodule F V} (hWU : W ≤ U) :
    (CliffordAlgebra.map (inclIsometry Q U)).comp (CliffordAlgebra.map (leIsometry Q hWU)) =
      CliffordAlgebra.map (inclIsometry Q W) := by
  rw [CliffordAlgebra.map_comp_map]
  rfl

private lemma exists_finiteDimensional_mem_range_map {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) (x : CliffordAlgebra Q) :
    ∃ (W : Submodule F V) (_ : FiniteDimensional F W),
      x ∈ (CliffordAlgebra.map (inclIsometry Q W)).range := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨⊥, inferInstance, ⟨algebraMap F _ r, AlgHom.commutes _ r⟩⟩
  | ι v =>
    refine ⟨F ∙ v, inferInstance,
      ⟨ι (Q.comp (F ∙ v).subtype) ⟨v, Submodule.mem_span_singleton_self v⟩, ?_⟩⟩
    change (CliffordAlgebra.map (inclIsometry Q (F ∙ v)))
      (ι (Q.comp (F ∙ v).subtype) ⟨v, Submodule.mem_span_singleton_self v⟩) = ι Q v
    rw [map_apply_ι]
    rfl
  | mul a b iha ihb =>
    obtain ⟨W₁, hW₁, x₁, hx₁⟩ := iha
    obtain ⟨W₂, hW₂, x₂, hx₂⟩ := ihb
    let W : Submodule F V := W₁ ⊔ W₂
    have hW : FiniteDimensional F W := Submodule.finiteDimensional_sup W₁ W₂
    refine ⟨W, hW, ?_⟩
    have hx₁' : a ∈ (CliffordAlgebra.map (inclIsometry Q W)).range := by
      refine ⟨CliffordAlgebra.map (leIsometry Q le_sup_left) x₁, ?_⟩
      change (CliffordAlgebra.map (inclIsometry Q W))
        ((CliffordAlgebra.map (leIsometry Q le_sup_left)) x₁) = a
      rw [← AlgHom.comp_apply, map_inclIsometry_comp_le]
      exact hx₁
    have hx₂' : b ∈ (CliffordAlgebra.map (inclIsometry Q W)).range := by
      refine ⟨CliffordAlgebra.map (leIsometry Q le_sup_right) x₂, ?_⟩
      change (CliffordAlgebra.map (inclIsometry Q W))
        ((CliffordAlgebra.map (leIsometry Q le_sup_right)) x₂) = b
      rw [← AlgHom.comp_apply, map_inclIsometry_comp_le]
      exact hx₂
    exact Subalgebra.mul_mem _ hx₁' hx₂'
  | add a b iha ihb =>
    obtain ⟨W₁, hW₁, x₁, hx₁⟩ := iha
    obtain ⟨W₂, hW₂, x₂, hx₂⟩ := ihb
    let W : Submodule F V := W₁ ⊔ W₂
    have hW : FiniteDimensional F W := Submodule.finiteDimensional_sup W₁ W₂
    refine ⟨W, hW, ?_⟩
    have hx₁' : a ∈ (CliffordAlgebra.map (inclIsometry Q W)).range := by
      refine ⟨CliffordAlgebra.map (leIsometry Q le_sup_left) x₁, ?_⟩
      change (CliffordAlgebra.map (inclIsometry Q W))
        ((CliffordAlgebra.map (leIsometry Q le_sup_left)) x₁) = a
      rw [← AlgHom.comp_apply, map_inclIsometry_comp_le]
      exact hx₁
    have hx₂' : b ∈ (CliffordAlgebra.map (inclIsometry Q W)).range := by
      refine ⟨CliffordAlgebra.map (leIsometry Q le_sup_right) x₂, ?_⟩
      change (CliffordAlgebra.map (inclIsometry Q W))
        ((CliffordAlgebra.map (leIsometry Q le_sup_right)) x₂) = b
      rw [← AlgHom.comp_apply, map_inclIsometry_comp_le]
      exact hx₂
    exact Subalgebra.add_mem _ hx₁' hx₂'

private lemma nontrivial_cliffordAlgebra_of_field {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) : Nontrivial (CliffordAlgebra Q) := by
  have hinj : Function.Injective (algebraMap F (CliffordAlgebra Q)) :=
    CliffordAlgebra.algebraMap_injective_of_free Q
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 : algebraMap F (CliffordAlgebra Q) 1 = 1 := map_one _
  have h0 : algebraMap F (CliffordAlgebra Q) 0 = 0 := map_zero _
  exact one_ne_zero (hinj (h1.trans (h10.trans h0.symm)))

private noncomputable def rangeMapAlgEquivMatrix {F V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    (U : Submodule F V) {k : ℕ} (b : Module.Basis (Fin (2 * k)) F U)
    (hnorm : ∀ i, Q (b i) = 1)
    (hortho : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) :
    (CliffordAlgebra.map (inclIsometry Q U)).range ≃ₐ[F]
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F := by
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_field Q
  have eMat : CliffordAlgebra (Q.comp U.subtype) ≃ₐ[F] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F :=
    algEquivMatrixPowTwoOfOrthonormalFrame F b hnorm hortho
  have hsimple : IsSimpleRing (CliffordAlgebra (Q.comp U.subtype)) :=
    IsSimpleRing.of_ringEquiv eMat.symm.toRingEquiv inferInstance
  have hinj : Function.Injective (CliffordAlgebra.map (inclIsometry Q U)) :=
    RingHom.injective (CliffordAlgebra.map (inclIsometry Q U)).toRingHom
  exact (AlgEquiv.ofInjective (CliffordAlgebra.map (inclIsometry Q U)) hinj).symm.trans eMat

/-- Let `V` be an infinite-dimensional vector space over an algebraically closed field `F` with
`NeZero (2 : F)`, and let `Q : QuadraticForm F V` be nondegenerate. Then every finite subset
`S : Finset (CliffordAlgebra Q)` is contained in a unital `F`-subalgebra `B` isomorphic as an
`F`-algebra to `Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F` for some `k ≥ 1`. -/
theorem exists_matrixSubalgebra_of_finset (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) (S : Finset (CliffordAlgebra Q)) :
    ∃ (B : Subalgebra F (CliffordAlgebra Q)) (k : ℕ),
      1 ≤ k ∧ (S : Set (CliffordAlgebra Q)) ⊆ B ∧
        Nonempty (B ≃ₐ[F] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F) := by
  classical
  choose W hWfin hWmem using fun x : CliffordAlgebra Q ↦ exists_finiteDimensional_mem_range_map Q x
  let WS : Submodule F V := ⨆ x ∈ S, W x
  have hWSfin : FiniteDimensional F WS := by
    have : ∀ x : S, FiniteDimensional F (W x.val) := fun x ↦ hWfin x.val
    have heq : WS = ⨆ x : S, W x.val := iSup_subtype'
    rw [heq]
    exact Submodule.finiteDimensional_iSup (fun x : S ↦ W x.val)
  obtain ⟨U, k, hWSU, hk1, b, hnorm, hortho⟩ :=
    QuadraticForm.exists_le_orthonormalFrame_even F hV hQ WS
  let φ := CliffordAlgebra.map (inclIsometry Q U)
  refine ⟨φ.range, k, hk1, ?_, ⟨rangeMapAlgEquivMatrix Q U b hnorm hortho⟩⟩
  intro x hxS
  have hxWS : W x ≤ U := (le_iSup₂ (f := fun y (_ : y ∈ S) ↦ W y) x hxS).trans hWSU
  obtain ⟨y, hy⟩ := hWmem x
  refine ⟨CliffordAlgebra.map (leIsometry Q hxWS) y, ?_⟩
  exact (AlgHom.congr_fun (map_inclIsometry_comp_le Q hxWS) y).trans hy

/-- Let `V` be an infinite-dimensional vector space over an algebraically closed field `F` with
`NeZero (2 : F)`, and let `Q : QuadraticForm F V` be nondegenerate. Then for every `k : ℕ`, there
exists a unital `F`-subalgebra `B` of `CliffordAlgebra Q` isomorphic as an `F`-algebra to
`Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F`. -/
theorem exists_matrixSubalgebra_pow_two (F : Type*) {V : Type*} [Field F] [IsAlgClosed F]
    [NeZero (2 : F)] [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V)
    {Q : QuadraticForm F V} (hQ : Q.polarBilin.Nondegenerate) :
    ∀ k : ℕ, ∃ B : Subalgebra F (CliffordAlgebra Q),
      Nonempty (B ≃ₐ[F] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F)
  | 0 => by
    have : Nontrivial (CliffordAlgebra Q) := nontrivial_cliffordAlgebra_of_field Q
    have hinj : Function.Injective (Algebra.ofId F (CliffordAlgebra Q)) :=
      RingHom.injective (Algebra.ofId F (CliffordAlgebra Q)).toRingHom
    let e0 : (Algebra.ofId F (CliffordAlgebra Q)).range ≃ₐ[F]
        Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) F :=
      (AlgEquiv.ofInjective (Algebra.ofId F (CliffordAlgebra Q)) hinj).symm.trans
        ((Matrix.finOneAlgEquiv F F).trans
          (Matrix.reindexAlgEquiv F F (finCongr (pow_zero 2).symm)))
    exact ⟨(Algebra.ofId F (CliffordAlgebra Q)).range, ⟨e0⟩⟩
  | k + 1 => by
    obtain ⟨U, b, hnorm, hortho⟩ :=
      QuadraticForm.exists_orthonormalFrame_two_mul F hV hQ (k := k + 1) (by omega)
    exact ⟨(CliffordAlgebra.map (inclIsometry Q U)).range,
      ⟨rangeMapAlgEquivMatrix Q U b hnorm hortho⟩⟩

end LocallyMatrix

end CliffordAlgebra
