module

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quadratic Matrix Pencils and First Companion Linearization

This module develops the ring- and field-general theory of quadratic matrix pencils
`P(λ) = λ² • L₂ + λ • L₁ + L₀` and their first companion linearization
`L(λ) = λ • B - A`, deliberately avoiding any invertibility hypothesis on the leading coefficient
`L₂` for evaluation, eigenvector equivalence, unimodular equivalence factorization, determinant
identity, and unit equivalence. This generality covers differential-algebraic and waveguide
collocation pencils where algebraic/interface rows carry zero `λ²` terms and `L₂` is singular.

1. **Quadratic matrix pencil evaluation (`Matrix.quadPencilEval`)**:
   definition `lam ^ 2 • L₂ + lam • L₁ + L₀` over any semiring, entrywise/evaluation identities at
   `0` and `1`, action on vectors, ring-homomorphism and `Complex.ofReal` naturality, and
   transpose/conjugate-transpose laws.
2. **First companion linearization (`Matrix.quadPencilCompanionB`, `Matrix.quadPencilCompanionA`,
   `Matrix.quadPencilLinearize`)**:
   the `2 × 2` block matrices `B = fromBlocks L₂ 0 0 1`, `A = fromBlocks (-L₁) (-L₀) 1 0`, and
   `lam • B - A = fromBlocks (lam • L₂ + L₁) L₀ (-1) (lam • 1)`, with block/entrywise `simp` APIs
   and ring-homomorphism / `Complex.ofReal` naturality.
3. **Eigenvector and kernel equivalence without `IsUnit L₂`**:
   over any commutative ring, `L(lam) *ᵥ Sum.elim v u = 0 ↔ v = lam • u ∧ P(lam) *ᵥ u = 0`,
   general-vector characterization `L(lam) *ᵥ w = 0`, existential nontrivial-kernel equivalence
   `exists_mulVec_eq_zero_quadPencilLinearize_iff`, and bundled `LinearEquiv` on kernels
   `quadPencilLinearizeKerEquiv`.
4. **Unimodular equivalence factorization, determinant equality, and unit equivalence without
   `IsUnit L₂`**:
   explicit unitriangular block-shear factorization `quadPencilLinearize_unimodular_eq` via
   `Matrix.blockUpperShear` and `Matrix.blockLowerShear`, yielding
   `(quadPencilLinearize L₂ L₁ L₀ lam).det = (quadPencilEval L₂ L₁ L₀ lam).det`,
   `IsUnit (quadPencilLinearize L₂ L₁ L₀ lam) ↔ IsUnit (quadPencilEval L₂ L₁ L₀ lam)`, field
   singularity equivalences, and real-to-complex unit descent.
5. **Invertible-`L₂` standard eigenproblem reduction**:
   determinant and unit characterizations of `quadPencilCompanionB L₂`, explicit block inverse
   `fromBlocks L₂⁻¹ 0 0 1`, reduction of `L(lam) *ᵥ w = 0` to the standard eigenproblem
   `(B⁻¹ * A) *ᵥ w = lam • w`, and spectral characterization
   `lam ∈ spectrum F ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀)` over fields.
6. **Concrete `Fin 2` witnesses**:
   a singular-`L₂` differential-algebraic witness (`L₂ = diag(1, 0)`) exhibiting degree drop to `3`,
   explicit eigenvalues at `2` and `-2`, and invertibility at `0`, together with a regular
   `L₂ = 1` witness exhibiting spectrum membership and exclusion.

## Main declarations

* `Matrix.quadPencilEval`, `Matrix.quadPencilEval_def`, `Matrix.quadPencilEval_apply`,
  `Matrix.quadPencilEval_zero`, `Matrix.quadPencilEval_one`, `Matrix.quadPencilEval_zero_leading`,
  `Matrix.quadPencilEval_mulVec`, `Matrix.quadPencilEval_map`, `Matrix.quadPencilEval_map_ofReal`,
  `Matrix.transpose_quadPencilEval`, `Matrix.conjTranspose_quadPencilEval`.
* `Matrix.quadPencilCompanionB`, `Matrix.quadPencilCompanionB_def`, `Matrix.quadPencilCompanionA`,
  `Matrix.quadPencilCompanionA_def`, `Matrix.quadPencilLinearize`, `Matrix.quadPencilLinearize_def`,
  `Matrix.quadPencilLinearize_eq_fromBlocks`, `Matrix.quadPencilCompanionB_map`,
  `Matrix.quadPencilCompanionA_map`, `Matrix.quadPencilLinearize_map`,
  `Matrix.quadPencilLinearize_map_ofReal`.
* `Matrix.quadPencilLinearize_mulVec_elim_iff`, `Matrix.quadPencilLinearize_mulVec_iff`,
  `Matrix.exists_mulVec_eq_zero_quadPencilLinearize_iff`, `Matrix.quadPencilLinearizeKerEquiv`.
* `Matrix.quadPencilLinearize_unimodular_eq`, `Matrix.det_quadPencilLinearize`,
  `Matrix.isUnit_quadPencilLinearize_iff`,
  `Matrix.exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero`,
  `Matrix.exists_mulVec_eq_zero_quadPencilEval_iff_det_quadPencilLinearize_eq_zero`,
  `Matrix.isUnit_quadPencilLinearize_map_ofReal_iff`,
  `Matrix.isUnit_quadPencilLinearize_ofReal_iff`.
* `Matrix.det_quadPencilCompanionB`, `Matrix.isUnit_quadPencilCompanionB_iff`,
  `Matrix.inv_quadPencilCompanionB`, `Matrix.inv_quadPencilCompanionB_mul_quadPencilCompanionA`,
  `Matrix.quadPencilLinearize_mulVec_iff_standard`,
  `Matrix.exists_mulVec_eq_zero_quadPencilEval_iff_mem_spectrum`.
* `Matrix.exists_quadPencil_singular_witness_fin_two`,
  `Matrix.exists_quadPencil_regular_witness_fin_two`.

## References

* Evripides Georgiades, Michael J. S. Lowe, Richard V. Craster, *Computing leaky Lamb waves for
  waveguides between elastic half-spaces using spectral collocation*, arXiv:2306.10064 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Quadratic matrix pencil evaluation -/

section QuadPencilEval

variable {n R : Type*} [Semiring R]

/-- Evaluation of the quadratic matrix pencil `lam ^ 2 • L₂ + lam • L₁ + L₀` at `lam : R`. -/
def quadPencilEval (L₂ L₁ L₀ : Matrix n n R) (lam : R) : Matrix n n R :=
  lam ^ 2 • L₂ + lam • L₁ + L₀

/-- Definitional equation for `Matrix.quadPencilEval`. -/
theorem quadPencilEval_def (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    quadPencilEval L₂ L₁ L₀ lam = lam ^ 2 • L₂ + lam • L₁ + L₀ :=
  rfl

/-- Entrywise evaluation formula for `Matrix.quadPencilEval`. -/
@[simp, grind =]
theorem quadPencilEval_apply (L₂ L₁ L₀ : Matrix n n R) (lam : R) (i j : n) :
    quadPencilEval L₂ L₁ L₀ lam i j = lam ^ 2 * L₂ i j + lam * L₁ i j + L₀ i j :=
  rfl

/-- Evaluating a quadratic matrix pencil at `0` recovers the constant coefficient `L₀`. -/
@[simp, grind =]
theorem quadPencilEval_zero (L₂ L₁ L₀ : Matrix n n R) :
    quadPencilEval L₂ L₁ L₀ 0 = L₀ := by
  simp [quadPencilEval]

/-- Evaluating a quadratic matrix pencil at `1` yields `L₂ + L₁ + L₀`. -/
@[simp, grind =]
theorem quadPencilEval_one (L₂ L₁ L₀ : Matrix n n R) :
    quadPencilEval L₂ L₁ L₀ 1 = L₂ + L₁ + L₀ := by
  simp [quadPencilEval]

/-- When the leading coefficient `L₂` vanishes, `quadPencilEval 0 L₁ L₀ lam` reduces to the linear
pencil `lam • L₁ + L₀`. -/
@[simp, grind =]
theorem quadPencilEval_zero_leading (L₁ L₀ : Matrix n n R) (lam : R) :
    quadPencilEval 0 L₁ L₀ lam = lam • L₁ + L₀ := by
  simp [quadPencilEval]

/-- Matrix-vector action of `quadPencilEval L₂ L₁ L₀ lam` on `u : n → R`. -/
theorem quadPencilEval_mulVec [Fintype n] (L₂ L₁ L₀ : Matrix n n R) (lam : R) (u : n → R) :
    quadPencilEval L₂ L₁ L₀ lam *ᵥ u =
      lam ^ 2 • (L₂ *ᵥ u) + lam • (L₁ *ᵥ u) + L₀ *ᵥ u := by
  simp [quadPencilEval, add_mulVec, smul_mulVec]

/-- Entrywise application of a ring homomorphism commutes with `quadPencilEval`. -/
theorem quadPencilEval_map {S : Type*} [Semiring S] (f : R →+* S)
    (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilEval L₂ L₁ L₀ lam).map f =
      quadPencilEval (L₂.map f) (L₁.map f) (L₀.map f) (f lam) := by
  ext i j
  simp [quadPencilEval]

/-- Transposition commutes with `quadPencilEval`. -/
theorem transpose_quadPencilEval (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilEval L₂ L₁ L₀ lam)ᵀ = quadPencilEval L₂ᵀ L₁ᵀ L₀ᵀ lam := by
  simp [quadPencilEval, transpose_add, transpose_smul]

end QuadPencilEval

section QuadPencilEvalStar

variable {n R : Type*} [CommSemiring R] [StarRing R]

/-- Over a commutative `*`-semiring, conjugate transposition conjugates the spectral parameter in
`quadPencilEval`. -/
theorem conjTranspose_quadPencilEval (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilEval L₂ L₁ L₀ lam)ᴴ = quadPencilEval L₂ᴴ L₁ᴴ L₀ᴴ (star lam) := by
  simp [quadPencilEval, conjTranspose_add, conjTranspose_smul]

end QuadPencilEvalStar

section QuadPencilEvalComplex

variable {n : Type*}

/-- Complexification via `Complex.ofReal` commutes with `quadPencilEval`. -/
theorem quadPencilEval_map_ofReal (L₂ L₁ L₀ : Matrix n n ℝ) (lam : ℝ) :
    (quadPencilEval L₂ L₁ L₀ lam).map Complex.ofReal =
      quadPencilEval (L₂.map Complex.ofReal) (L₁.map Complex.ofReal) (L₀.map Complex.ofReal)
        (lam : ℂ) :=
  quadPencilEval_map Complex.ofRealHom L₂ L₁ L₀ lam

end QuadPencilEvalComplex

/-! ### 2. First companion linearization -/

section CompanionLinearization

variable {n R : Type*} [Ring R] [DecidableEq n]

/-- First companion leading block matrix `fromBlocks L₂ 0 0 1` for a quadratic matrix pencil,
without assuming `L₂` is invertible. -/
def quadPencilCompanionB (L₂ : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks L₂ 0 0 1

/-- Definitional equation for `Matrix.quadPencilCompanionB`. -/
theorem quadPencilCompanionB_def (L₂ : Matrix n n R) :
    quadPencilCompanionB L₂ = fromBlocks L₂ 0 0 1 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_quadPencilCompanionB (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).toBlocks₁₁ = L₂ := rfl

@[simp, grind =]
theorem toBlocks₁₂_quadPencilCompanionB (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).toBlocks₁₂ = 0 := rfl

@[simp, grind =]
theorem toBlocks₂₁_quadPencilCompanionB (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).toBlocks₂₁ = 0 := rfl

@[simp, grind =]
theorem toBlocks₂₂_quadPencilCompanionB (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).toBlocks₂₂ = 1 := rfl

@[simp, grind =]
theorem quadPencilCompanionB_apply_inl_inl (L₂ : Matrix n n R) (i j : n) :
    quadPencilCompanionB L₂ (Sum.inl i) (Sum.inl j) = L₂ i j := rfl

@[simp, grind =]
theorem quadPencilCompanionB_apply_inl_inr (L₂ : Matrix n n R) (i j : n) :
    quadPencilCompanionB L₂ (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem quadPencilCompanionB_apply_inr_inl (L₂ : Matrix n n R) (i j : n) :
    quadPencilCompanionB L₂ (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem quadPencilCompanionB_apply_inr_inr (L₂ : Matrix n n R) (i j : n) :
    quadPencilCompanionB L₂ (Sum.inr i) (Sum.inr j) = (1 : Matrix n n R) i j := rfl

/-- First companion constant block matrix `fromBlocks (-L₁) (-L₀) 1 0`. -/
def quadPencilCompanionA (L₁ L₀ : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks (-L₁) (-L₀) 1 0

/-- Definitional equation for `Matrix.quadPencilCompanionA`. -/
theorem quadPencilCompanionA_def (L₁ L₀ : Matrix n n R) :
    quadPencilCompanionA L₁ L₀ = fromBlocks (-L₁) (-L₀) 1 0 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_quadPencilCompanionA (L₁ L₀ : Matrix n n R) :
    (quadPencilCompanionA L₁ L₀).toBlocks₁₁ = -L₁ := rfl

@[simp, grind =]
theorem toBlocks₁₂_quadPencilCompanionA (L₁ L₀ : Matrix n n R) :
    (quadPencilCompanionA L₁ L₀).toBlocks₁₂ = -L₀ := rfl

@[simp, grind =]
theorem toBlocks₂₁_quadPencilCompanionA (L₁ L₀ : Matrix n n R) :
    (quadPencilCompanionA L₁ L₀).toBlocks₂₁ = 1 := rfl

@[simp, grind =]
theorem toBlocks₂₂_quadPencilCompanionA (L₁ L₀ : Matrix n n R) :
    (quadPencilCompanionA L₁ L₀).toBlocks₂₂ = 0 := rfl

@[simp, grind =]
theorem quadPencilCompanionA_apply_inl_inl (L₁ L₀ : Matrix n n R) (i j : n) :
    quadPencilCompanionA L₁ L₀ (Sum.inl i) (Sum.inl j) = -L₁ i j := rfl

@[simp, grind =]
theorem quadPencilCompanionA_apply_inl_inr (L₁ L₀ : Matrix n n R) (i j : n) :
    quadPencilCompanionA L₁ L₀ (Sum.inl i) (Sum.inr j) = -L₀ i j := rfl

@[simp, grind =]
theorem quadPencilCompanionA_apply_inr_inl (L₁ L₀ : Matrix n n R) (i j : n) :
    quadPencilCompanionA L₁ L₀ (Sum.inr i) (Sum.inl j) = (1 : Matrix n n R) i j := rfl

@[simp, grind =]
theorem quadPencilCompanionA_apply_inr_inr (L₁ L₀ : Matrix n n R) (i j : n) :
    quadPencilCompanionA L₁ L₀ (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- First companion linear matrix pencil `lam • quadPencilCompanionB L₂ - quadPencilCompanionA`
associated with `lam ^ 2 • L₂ + lam • L₁ + L₀`, valid without assuming `IsUnit L₂`. -/
def quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  lam • quadPencilCompanionB L₂ - quadPencilCompanionA L₁ L₀

/-- Definitional equation for `Matrix.quadPencilLinearize`. -/
theorem quadPencilLinearize_def (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    quadPencilLinearize L₂ L₁ L₀ lam =
      lam • quadPencilCompanionB L₂ - quadPencilCompanionA L₁ L₀ :=
  rfl

/-- Block-matrix presentation of the first companion linearization:
`quadPencilLinearize L₂ L₁ L₀ lam = fromBlocks (lam • L₂ + L₁) L₀ (-1) (lam • 1)`. -/
theorem quadPencilLinearize_eq_fromBlocks (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    quadPencilLinearize L₂ L₁ L₀ lam =
      fromBlocks (lam • L₂ + L₁) L₀ (-1) (lam • 1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [quadPencilLinearize, quadPencilCompanionB, quadPencilCompanionA, sub_eq_add_neg]

/-- Evaluating the first companion linearization at `0` yields `-quadPencilCompanionA L₁ L₀`. -/
@[simp, grind =]
theorem quadPencilLinearize_zero (L₂ L₁ L₀ : Matrix n n R) :
    quadPencilLinearize L₂ L₁ L₀ 0 = -quadPencilCompanionA L₁ L₀ := by
  simp [quadPencilLinearize]

@[simp, grind =]
theorem toBlocks₁₁_quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).toBlocks₁₁ = lam • L₂ + L₁ := by
  rw [quadPencilLinearize_eq_fromBlocks, toBlocks_fromBlocks₁₁]

@[simp, grind =]
theorem toBlocks₁₂_quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).toBlocks₁₂ = L₀ := by
  rw [quadPencilLinearize_eq_fromBlocks, toBlocks_fromBlocks₁₂]

@[simp, grind =]
theorem toBlocks₂₁_quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).toBlocks₂₁ = -1 := by
  rw [quadPencilLinearize_eq_fromBlocks, toBlocks_fromBlocks₂₁]

@[simp, grind =]
theorem toBlocks₂₂_quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).toBlocks₂₂ = lam • 1 := by
  rw [quadPencilLinearize_eq_fromBlocks, toBlocks_fromBlocks₂₂]

@[simp, grind =]
theorem quadPencilLinearize_apply_inl_inl (L₂ L₁ L₀ : Matrix n n R) (lam : R) (i j : n) :
    quadPencilLinearize L₂ L₁ L₀ lam (Sum.inl i) (Sum.inl j) = lam * L₂ i j + L₁ i j := by
  simp [quadPencilLinearize_eq_fromBlocks]

@[simp, grind =]
theorem quadPencilLinearize_apply_inl_inr (L₂ L₁ L₀ : Matrix n n R) (lam : R) (i j : n) :
    quadPencilLinearize L₂ L₁ L₀ lam (Sum.inl i) (Sum.inr j) = L₀ i j := by
  simp [quadPencilLinearize_eq_fromBlocks]

@[simp, grind =]
theorem quadPencilLinearize_apply_inr_inl (L₂ L₁ L₀ : Matrix n n R) (lam : R) (i j : n) :
    quadPencilLinearize L₂ L₁ L₀ lam (Sum.inr i) (Sum.inl j) = -(1 : Matrix n n R) i j := by
  simp [quadPencilLinearize_eq_fromBlocks]

@[simp, grind =]
theorem quadPencilLinearize_apply_inr_inr (L₂ L₁ L₀ : Matrix n n R) (lam : R) (i j : n) :
    quadPencilLinearize L₂ L₁ L₀ lam (Sum.inr i) (Sum.inr j) = lam * (1 : Matrix n n R) i j := by
  simp [quadPencilLinearize_eq_fromBlocks]

/-- Entrywise application of a ring homomorphism commutes with `quadPencilCompanionB`. -/
theorem quadPencilCompanionB_map {S : Type*} [Ring S] (f : R →+* S) (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).map f = quadPencilCompanionB (L₂.map f) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [quadPencilCompanionB, Matrix.one_apply, apply_ite f]

/-- Entrywise application of a ring homomorphism commutes with `quadPencilCompanionA`. -/
theorem quadPencilCompanionA_map {S : Type*} [Ring S] (f : R →+* S) (L₁ L₀ : Matrix n n R) :
    (quadPencilCompanionA L₁ L₀).map f = quadPencilCompanionA (L₁.map f) (L₀.map f) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [quadPencilCompanionA, Matrix.one_apply, apply_ite f]

/-- Entrywise application of a ring homomorphism commutes with `quadPencilLinearize`. -/
theorem quadPencilLinearize_map {S : Type*} [Ring S] (f : R →+* S)
    (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).map f =
      quadPencilLinearize (L₂.map f) (L₁.map f) (L₀.map f) (f lam) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply, apply_ite f]

/-- Complexification via `Complex.ofReal` commutes with `quadPencilLinearize`. -/
theorem quadPencilLinearize_map_ofReal (L₂ L₁ L₀ : Matrix n n ℝ) (lam : ℝ) :
    (quadPencilLinearize L₂ L₁ L₀ lam).map Complex.ofReal =
      quadPencilLinearize (L₂.map Complex.ofReal) (L₁.map Complex.ofReal)
        (L₀.map Complex.ofReal) (lam : ℂ) :=
  quadPencilLinearize_map Complex.ofRealHom L₂ L₁ L₀ lam

end CompanionLinearization

/-! ### 3. Eigenvector and kernel equivalence without `IsUnit L₂` -/

section EigenvectorEquivalence

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private theorem quadPencilLinearize_mulVec_elim (L₂ L₁ L₀ : Matrix n n R) (lam : R)
    (v u : n → R) :
    quadPencilLinearize L₂ L₁ L₀ lam *ᵥ Sum.elim v u =
      Sum.elim ((lam • L₂ + L₁) *ᵥ v + L₀ *ᵥ u) (-v + lam • u) := by
  rw [quadPencilLinearize_eq_fromBlocks, fromBlocks_mulVec]
  simp [Function.comp_def, smul_mulVec, neg_mulVec, one_mulVec]

omit [DecidableEq n] in
private theorem top_mulVec_smul_add (L₂ L₁ L₀ : Matrix n n R) (lam : R) (u : n → R) :
    (lam • L₂ + L₁) *ᵥ (lam • u) + L₀ *ᵥ u = quadPencilEval L₂ L₁ L₀ lam *ᵥ u := by
  rw [add_mulVec, mulVec_smul, mulVec_smul, smul_mulVec, smul_smul, ← sq,
    ← quadPencilEval_mulVec]

/-- **Block-vector kernel equivalence for the first companion linearization** (without assuming
`IsUnit L₂`): `Sum.elim v u` lies in the kernel of `quadPencilLinearize L₂ L₁ L₀ lam` if and only
if `v = lam • u` and `u` lies in the kernel of `quadPencilEval L₂ L₁ L₀ lam`. -/
theorem quadPencilLinearize_mulVec_elim_iff (L₂ L₁ L₀ : Matrix n n R) (lam : R) (v u : n → R) :
    quadPencilLinearize L₂ L₁ L₀ lam *ᵥ Sum.elim v u = 0 ↔
      v = lam • u ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ u = 0 := by
  rw [quadPencilLinearize_mulVec_elim]
  have hzero :
      Sum.elim ((lam • L₂ + L₁) *ᵥ v + L₀ *ᵥ u) (-v + lam • u) = 0 ↔
        (lam • L₂ + L₁) *ᵥ v + L₀ *ᵥ u = 0 ∧ -v + lam • u = 0 := by
    rw [funext_iff, Sum.forall]
    simp [funext_iff]
  rw [hzero]
  constructor
  · rintro ⟨h1, h2⟩
    have hv : v = lam • u := neg_add_eq_zero.mp h2
    refine ⟨hv, ?_⟩
    rwa [hv, top_mulVec_smul_add] at h1
  · rintro ⟨rfl, hu⟩
    exact ⟨(top_mulVec_smul_add L₂ L₁ L₀ lam u).trans hu, neg_add_cancel _⟩

/-- **General-vector kernel equivalence for the first companion linearization**: a block vector
`w : n ⊕ n → R` satisfies `quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w = 0` if and only if its top
block satisfies `w ∘ Sum.inl = lam • (w ∘ Sum.inr)` and its bottom block `w ∘ Sum.inr` lies in the
kernel of `quadPencilEval L₂ L₁ L₀ lam`. -/
theorem quadPencilLinearize_mulVec_iff (L₂ L₁ L₀ : Matrix n n R) (lam : R) (w : n ⊕ n → R) :
    quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w = 0 ↔
      w ∘ Sum.inl = lam • (w ∘ Sum.inr) ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ (w ∘ Sum.inr) = 0 := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr w]
  exact quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ lam (w ∘ Sum.inl) (w ∘ Sum.inr)

/-- **Existential eigenvector equivalence without `IsUnit L₂`**: the first companion linearization
has a nontrivial kernel vector at `lam` if and only if `quadPencilEval L₂ L₁ L₀ lam` has a
nontrivial kernel vector. -/
theorem exists_mulVec_eq_zero_quadPencilLinearize_iff (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (∃ w : n ⊕ n → R, w ≠ 0 ∧ quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w = 0) ↔
      (∃ u : n → R, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ u = 0) := by
  constructor
  · rintro ⟨w, hw_ne, hw⟩
    obtain ⟨htop, hbot⟩ := (quadPencilLinearize_mulVec_iff L₂ L₁ L₀ lam w).mp hw
    refine ⟨w ∘ Sum.inr, ?_, hbot⟩
    intro hu0
    apply hw_ne
    ext x
    rcases x with i | i
    · have htop' := congrFun htop i
      have hu0' : w (Sum.inr i) = 0 := congrFun hu0 i
      simpa [Function.comp_def, hu0'] using htop'
    · exact congrFun hu0 i
  · rintro ⟨u, hu_ne, hu⟩
    refine ⟨Sum.elim (lam • u) u, ?_, ?_⟩
    · intro h0
      apply hu_ne
      ext i
      simpa using congrFun h0 (Sum.inr i)
    · exact (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ lam (lam • u) u).mpr ⟨rfl, hu⟩

/-- Explicit `R`-linear isomorphism between `LinearMap.ker (quadPencilEval L₂ L₁ L₀ lam).mulVecLin`
and `LinearMap.ker (quadPencilLinearize L₂ L₁ L₀ lam).mulVecLin`, without assuming `IsUnit L₂`. -/
def quadPencilLinearizeKerEquiv (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    LinearMap.ker (quadPencilEval L₂ L₁ L₀ lam).mulVecLin ≃ₗ[R]
      LinearMap.ker (quadPencilLinearize L₂ L₁ L₀ lam).mulVecLin where
  toFun u :=
    ⟨Sum.elim (lam • u.val) u.val, by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      have hu : quadPencilEval L₂ L₁ L₀ lam *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
      exact (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ lam (lam • u.val) u.val).mpr ⟨rfl, hu⟩⟩
  invFun w :=
    ⟨w.val ∘ Sum.inr, by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      have hw : quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w.val = 0 := LinearMap.mem_ker.mp w.property
      exact ((quadPencilLinearize_mulVec_iff L₂ L₁ L₀ lam w.val).mp hw).2⟩
  map_add' u v := by
    ext x
    rcases x with i | i <;> simp [smul_add]
  map_smul' c u := by
    ext x
    rcases x with i | i
    · simp only [SetLike.val_smul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]
      ring
    · rfl
  left_inv u := by
    ext i
    rfl
  right_inv w := by
    have hw : quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w.val = 0 := LinearMap.mem_ker.mp w.property
    have htop := ((quadPencilLinearize_mulVec_iff L₂ L₁ L₀ lam w.val).mp hw).1
    ext x
    rcases x with i | i
    · exact (congrFun htop i).symm
    · rfl

end EigenvectorEquivalence

/-! ### 4. Unimodular equivalence, determinant identity, and unit equivalence without `IsUnit L₂` -/

section UnimodularDeterminant

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- **Unimodular block-shear equivalence factorization without `IsUnit L₂`**: unitriangular block
shears conjugate `quadPencilLinearize L₂ L₁ L₀ lam` to
`fromBlocks (quadPencilEval L₂ L₁ L₀ lam) 0 0 1` up to the unimodular signed block-swap product
`blockLowerShear (-1) * blockUpperShear 1 * blockLowerShear (-1)`. -/
theorem quadPencilLinearize_unimodular_eq (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    blockUpperShear (lam • L₂ + L₁) * quadPencilLinearize L₂ L₁ L₀ lam *
        blockUpperShear (lam • 1) =
      fromBlocks (quadPencilEval L₂ L₁ L₀ lam) 0 0 1 *
        (blockLowerShear (-1) * blockUpperShear 1 * blockLowerShear (-1)) := by
  rw [blockUpperShear_def, blockUpperShear_def, blockLowerShear_def, blockUpperShear_def,
    quadPencilLinearize_eq_fromBlocks]
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, add_neg_cancel, neg_add_cancel, neg_zero]
  have htop : L₀ + (lam • L₂ + L₁) * (lam • (1 : Matrix n n R)) = quadPencilEval L₂ L₁ L₀ lam := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, ← sq, add_comm L₀, quadPencilEval_def]
  rw [htop]

/-- **Determinant identity without `IsUnit L₂`**: the first companion linearization has the exact
same determinant as the quadratic matrix pencil `quadPencilEval L₂ L₁ L₀ lam`. -/
theorem det_quadPencilLinearize (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    (quadPencilLinearize L₂ L₁ L₀ lam).det = (quadPencilEval L₂ L₁ L₀ lam).det := by
  have hdet := congrArg Matrix.det (quadPencilLinearize_unimodular_eq L₂ L₁ L₀ lam)
  simpa [det_mul, det_fromBlocks_zero₁₂] using hdet

/-- **Unit equivalence without `IsUnit L₂`**: over any commutative ring, the first companion
linearization is invertible at `lam` if and only if `quadPencilEval L₂ L₁ L₀ lam` is invertible. -/
theorem isUnit_quadPencilLinearize_iff (L₂ L₁ L₀ : Matrix n n R) (lam : R) :
    IsUnit (quadPencilLinearize L₂ L₁ L₀ lam) ↔ IsUnit (quadPencilEval L₂ L₁ L₀ lam) := by
  rw [isUnit_iff_isUnit_det, det_quadPencilLinearize, ← isUnit_iff_isUnit_det]

end UnimodularDeterminant

section UnimodularField

variable {n F : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Over a field, `quadPencilEval L₂ L₁ L₀ lam` has a nontrivial kernel vector if and only if its
determinant vanishes. -/
theorem exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero (L₂ L₁ L₀ : Matrix n n F) (lam : F) :
    (∃ u : n → F, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ u = 0) ↔
      (quadPencilEval L₂ L₁ L₀ lam).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

/-- Over a field (without assuming `IsUnit L₂`), `quadPencilEval L₂ L₁ L₀ lam` has a nontrivial
kernel vector if and only if `(quadPencilLinearize L₂ L₁ L₀ lam).det = 0`. -/
theorem exists_mulVec_eq_zero_quadPencilEval_iff_det_quadPencilLinearize_eq_zero
    (L₂ L₁ L₀ : Matrix n n F) (lam : F) :
    (∃ u : n → F, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ u = 0) ↔
      (quadPencilLinearize L₂ L₁ L₀ lam).det = 0 := by
  rw [exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero, det_quadPencilLinearize]

end UnimodularField

section UnimodularComplex

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem isUnit_map_ofReal_iff {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) : IsUnit (M.map Complex.ofReal) ↔ IsUnit M := by
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) :=
    (Complex.ofRealHom.map_det M).symm
  rw [isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero, Complex.ofReal_ne_zero,
    ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]

/-- For real matrices and a real parameter `lam`, invertibility of the complexified companion
linearization `(quadPencilLinearize L₂ L₁ L₀ lam).map Complex.ofReal` is equivalent to
invertibility of `quadPencilEval L₂ L₁ L₀ lam` over `ℝ`. -/
theorem isUnit_quadPencilLinearize_map_ofReal_iff (L₂ L₁ L₀ : Matrix n n ℝ) (lam : ℝ) :
    IsUnit ((quadPencilLinearize L₂ L₁ L₀ lam).map Complex.ofReal) ↔
      IsUnit (quadPencilEval L₂ L₁ L₀ lam) :=
  (isUnit_map_ofReal_iff _).trans (isUnit_quadPencilLinearize_iff L₂ L₁ L₀ lam)

/-- Complexifying real pencil coefficients and evaluating at `(lam : ℂ)` preserves and reflects
invertibility of the companion linearization against `quadPencilEval L₂ L₁ L₀ lam`. -/
theorem isUnit_quadPencilLinearize_ofReal_iff (L₂ L₁ L₀ : Matrix n n ℝ) (lam : ℝ) :
    IsUnit (quadPencilLinearize (L₂.map Complex.ofReal) (L₁.map Complex.ofReal)
      (L₀.map Complex.ofReal) (lam : ℂ)) ↔ IsUnit (quadPencilEval L₂ L₁ L₀ lam) := by
  rw [← quadPencilLinearize_map_ofReal]
  exact isUnit_quadPencilLinearize_map_ofReal_iff L₂ L₁ L₀ lam

end UnimodularComplex

/-! ### 5. Invertible-`L₂` standard eigenproblem reduction -/

section StandardReduction

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The determinant of `quadPencilCompanionB L₂` equals `L₂.det`. -/
@[simp, grind =]
theorem det_quadPencilCompanionB (L₂ : Matrix n n R) :
    (quadPencilCompanionB L₂).det = L₂.det := by
  simp [quadPencilCompanionB_def]

/-- `quadPencilCompanionB L₂` is a unit if and only if `L₂` is a unit. -/
theorem isUnit_quadPencilCompanionB_iff (L₂ : Matrix n n R) :
    IsUnit (quadPencilCompanionB L₂) ↔ IsUnit L₂ := by
  rw [isUnit_iff_isUnit_det, det_quadPencilCompanionB, ← isUnit_iff_isUnit_det]

/-- When `L₂` is a unit, the inverse of `quadPencilCompanionB L₂` is `fromBlocks L₂⁻¹ 0 0 1`. -/
theorem inv_quadPencilCompanionB {L₂ : Matrix n n R} (hL₂ : IsUnit L₂) :
    (quadPencilCompanionB L₂)⁻¹ = fromBlocks L₂⁻¹ 0 0 1 := by
  have hL₂det : IsUnit L₂.det := (isUnit_iff_isUnit_det L₂).mp hL₂
  refine inv_eq_right_inv ?_
  rw [quadPencilCompanionB_def, fromBlocks_multiply]
  simp [mul_nonsing_inv L₂ hL₂det, fromBlocks_one]

/-- Explicit block form of `(quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀` when
`L₂` is a unit. -/
theorem inv_quadPencilCompanionB_mul_quadPencilCompanionA {L₂ : Matrix n n R} (L₁ L₀ : Matrix n n R)
    (hL₂ : IsUnit L₂) :
    (quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀ =
      fromBlocks (-(L₂⁻¹ * L₁)) (-(L₂⁻¹ * L₀)) 1 0 := by
  rw [inv_quadPencilCompanionB hL₂, quadPencilCompanionA_def, fromBlocks_multiply]
  simp

/-- **Standard eigenproblem reduction when `IsUnit L₂`**:
`quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w = 0` if and only if `w` is an eigenvector of
`(quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀` with eigenvalue `lam`. -/
theorem quadPencilLinearize_mulVec_iff_standard {L₂ : Matrix n n R} (L₁ L₀ : Matrix n n R)
    (lam : R) (w : n ⊕ n → R) (hL₂ : IsUnit L₂) :
    quadPencilLinearize L₂ L₁ L₀ lam *ᵥ w = 0 ↔
      ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) *ᵥ w = lam • w := by
  set B := quadPencilCompanionB L₂
  set A := quadPencilCompanionA L₁ L₀
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp
    ((isUnit_quadPencilCompanionB_iff L₂).mpr hL₂)
  rw [quadPencilLinearize_def, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]
  constructor
  · intro h
    rw [← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, nonsing_inv_mul B hBdet, one_mulVec]
  · intro h
    have hmul := congrArg (B *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv B hBdet, Matrix.one_mul,
      mulVec_smul] at hmul

end StandardReduction

section StandardSpectrum

variable {n F : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- **Spectral characterization when `IsUnit L₂`**: over a field, `quadPencilEval L₂ L₁ L₀ lam`
has a nontrivial kernel vector if and only if `lam` lies in the spectrum of the first companion
matrix `(quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀`. -/
theorem exists_mulVec_eq_zero_quadPencilEval_iff_mem_spectrum {L₂ : Matrix n n F}
    (L₁ L₀ : Matrix n n F) (lam : F) (hL₂ : IsUnit L₂) :
    (∃ u : n → F, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ lam *ᵥ u = 0) ↔
      lam ∈ spectrum F ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) := by
  rw [← exists_mulVec_eq_zero_quadPencilLinearize_iff L₂ L₁ L₀ lam,
    mem_spectrum_iff_exists_mulVec_eq_smul]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  exact quadPencilLinearize_mulVec_iff_standard L₁ L₀ lam w hL₂

end StandardSpectrum

/-! ### 6. Concrete `Fin 2` witnesses (singular-`L₂` and regular-`L₂`) -/

section Witnesses

/-- **Singular-`L₂` differential-algebraic witness on `Fin 2`**: over `ℝ`, for
`L₂ = diag(1, 0)`, `L₁ = diag(0, 1)`, and `L₀ = diag(-4, -2)`:
- `L₂` is singular (`¬ IsUnit L₂`), so standard `(B⁻¹ * A)` reduction is unavailable;
- `det (quadPencilLinearize L₂ L₁ L₀ lam) = (lam ^ 2 - 4) * (lam - 2)` for every `lam : ℝ` (degree
  drop from `4` to `3`);
- `lam = 2` and `lam = -2` admit explicit nonzero kernel vectors in both `quadPencilLinearize` and
  `quadPencilEval`;
- at `lam = 0`, both `quadPencilLinearize L₂ L₁ L₀ 0` and its complexification are invertible, and
  `quadPencilEval L₂ L₁ L₀ 0` has trivial kernel. -/
theorem exists_quadPencil_singular_witness_fin_two :
    let L₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-4, -2]
    ¬ IsUnit L₂ ∧
      (∀ lam : ℝ, (quadPencilLinearize L₂ L₁ L₀ lam).det = (lam ^ 2 - 4) * (lam - 2)) ∧
      (Sum.elim ![2, 0] ![1, 0] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 ∧
      quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![2, 0] ![1, 0] = 0 ∧
      (Sum.elim ![0, 2] ![0, 1] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 ∧
      quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![0, 2] ![0, 1] = 0 ∧
      (Sum.elim ![-2, 0] ![1, 0] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 ∧
      quadPencilLinearize L₂ L₁ L₀ (-2) *ᵥ Sum.elim ![-2, 0] ![1, 0] = 0 ∧
      (∃ u : Fin 2 → ℝ, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ 2 *ᵥ u = 0) ∧
      (∃ u : Fin 2 → ℝ, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ (-2) *ᵥ u = 0) ∧
      IsUnit (quadPencilLinearize L₂ L₁ L₀ 0) ∧
      IsUnit ((quadPencilLinearize L₂ L₁ L₀ 0).map Complex.ofReal) ∧
      ¬ ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ 0 *ᵥ u = 0 := by
  dsimp only
  set L₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  set L₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  set L₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-4, -2]
  have hL₂_sing : ¬ IsUnit L₂ := by
    rw [isUnit_iff_isUnit_det]
    have hdet : L₂.det = 0 := by simp [L₂, Fin.prod_univ_two]
    rw [hdet]
    exact not_isUnit_zero
  have heval_eq (lam : ℝ) :
      quadPencilEval L₂ L₁ L₀ lam = diagonal ![lam ^ 2 - 4, lam - 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L₂, L₁, L₀] <;> ring
  have hdet_eq (lam : ℝ) :
      (quadPencilLinearize L₂ L₁ L₀ lam).det = (lam ^ 2 - 4) * (lam - 2) := by
    rw [det_quadPencilLinearize, heval_eq, det_diagonal, Fin.prod_univ_two]
    rfl
  have hu1_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hu2_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hu1_ev2 : quadPencilEval L₂ L₁ L₀ 2 *ᵥ (![1, 0] : Fin 2 → ℝ) = 0 := by
    rw [heval_eq]
    ext i
    fin_cases i <;> simp [mulVec_diagonal]; norm_num
  have hu2_ev2 : quadPencilEval L₂ L₁ L₀ 2 *ᵥ (![0, 1] : Fin 2 → ℝ) = 0 := by
    rw [heval_eq]
    ext i
    fin_cases i <;> simp [mulVec_diagonal]
  have hu1_evm2 : quadPencilEval L₂ L₁ L₀ (-2) *ᵥ (![1, 0] : Fin 2 → ℝ) = 0 := by
    rw [heval_eq]
    ext i
    fin_cases i <;> simp [mulVec_diagonal]; norm_num
  have hw1_ne : (Sum.elim ![2, 0] ![1, 0] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 := fun h ↦
    hu1_ne (by ext i; simpa using congrFun h (Sum.inr i))
  have hw2_ne : (Sum.elim ![0, 2] ![0, 1] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 := fun h ↦
    hu2_ne (by ext i; simpa using congrFun h (Sum.inr i))
  have hw3_ne : (Sum.elim ![-2, 0] ![1, 0] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 := fun h ↦
    hu1_ne (by ext i; simpa using congrFun h (Sum.inr i))
  have hw1_smul : (2 : ℝ) • (![1, 0] : Fin 2 → ℝ) = ![2, 0] := by
    ext i; fin_cases i <;> simp
  have hw2_smul : (2 : ℝ) • (![0, 1] : Fin 2 → ℝ) = ![0, 2] := by
    ext i; fin_cases i <;> simp
  have hw3_smul : (-2 : ℝ) • (![1, 0] : Fin 2 → ℝ) = ![-2, 0] := by
    ext i; fin_cases i <;> simp
  have hw1 : quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![2, 0] ![1, 0] = 0 :=
    (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ 2 ![2, 0] ![1, 0]).mpr
      ⟨hw1_smul.symm, hu1_ev2⟩
  have hw2 : quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![0, 2] ![0, 1] = 0 :=
    (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ 2 ![0, 2] ![0, 1]).mpr
      ⟨hw2_smul.symm, hu2_ev2⟩
  have hw3 : quadPencilLinearize L₂ L₁ L₀ (-2) *ᵥ Sum.elim ![-2, 0] ![1, 0] = 0 :=
    (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ (-2) ![-2, 0] ![1, 0]).mpr
      ⟨hw3_smul.symm, hu1_evm2⟩
  have hunit0_eval : IsUnit (quadPencilEval L₂ L₁ L₀ 0) := by
    rw [isUnit_iff_isUnit_det, heval_eq, det_diagonal, Fin.prod_univ_two]
    norm_num
  have hunit0 : IsUnit (quadPencilLinearize L₂ L₁ L₀ 0) :=
    (isUnit_quadPencilLinearize_iff L₂ L₁ L₀ 0).mpr hunit0_eval
  have hunit0_c : IsUnit ((quadPencilLinearize L₂ L₁ L₀ 0).map Complex.ofReal) :=
    (isUnit_quadPencilLinearize_map_ofReal_iff L₂ L₁ L₀ 0).mpr hunit0_eval
  have hno0 : ¬ ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ quadPencilEval L₂ L₁ L₀ 0 *ᵥ u = 0 := by
    rw [exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero, heval_eq, det_diagonal,
      Fin.prod_univ_two]
    norm_num
  exact ⟨hL₂_sing, hdet_eq, hw1_ne, hw1, hw2_ne, hw2, hw3_ne, hw3,
    ⟨![1, 0], hu1_ne, hu1_ev2⟩, ⟨![1, 0], hu1_ne, hu1_evm2⟩, hunit0, hunit0_c, hno0⟩

/-- **Regular-`L₂` witness on `Fin 2`**: over `ℝ`, for `L₂ = 1`, `L₁ = 0`, and
`L₀ = -diagonal ![1, 4]`, `L₂` is a unit, the companion matrix simplifies explicitly to
`fromBlocks 0 (diagonal ![1, 4]) 1 0`, `2` lies in its spectrum with explicit block eigenvector, and
`0` is outside its spectrum with invertible linearization at `lam = 0`. -/
theorem exists_quadPencil_regular_witness_fin_two :
    let L₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := -diagonal ![1, 4]
    IsUnit L₂ ∧
      (quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀ =
        fromBlocks 0 (diagonal ![1, 4]) 1 0 ∧
      (2 : ℝ) ∈ spectrum ℝ ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) ∧
      (Sum.elim ![0, 2] ![0, 1] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 ∧
      quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![0, 2] ![0, 1] = 0 ∧
      (0 : ℝ) ∉ spectrum ℝ ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) ∧
      IsUnit (quadPencilLinearize L₂ L₁ L₀ 0) := by
  dsimp only
  set L₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set L₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  set L₀ : Matrix (Fin 2) (Fin 2) ℝ := -diagonal ![1, 4]
  have hL₂ : IsUnit L₂ := isUnit_one
  have hcomp :
      (quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀ =
        fromBlocks 0 (diagonal ![1, 4]) 1 0 := by
    rw [inv_quadPencilCompanionB_mul_quadPencilCompanionA L₁ L₀ hL₂]
    simp [L₂, L₁, L₀]
  have heval2 : quadPencilEval L₂ L₁ L₀ 2 *ᵥ (![0, 1] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [L₂, L₁, L₀, quadPencilEval, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hu2_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hspec2 :
      (2 : ℝ) ∈ spectrum ℝ ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) :=
    (exists_mulVec_eq_zero_quadPencilEval_iff_mem_spectrum L₁ L₀ 2 hL₂).mp
      ⟨![0, 1], hu2_ne, heval2⟩
  have hw2_ne : (Sum.elim ![0, 2] ![0, 1] : Fin 2 ⊕ Fin 2 → ℝ) ≠ 0 := fun h ↦
    hu2_ne (by ext i; simpa using congrFun h (Sum.inr i))
  have hw2_smul : (2 : ℝ) • (![0, 1] : Fin 2 → ℝ) = ![0, 2] := by
    ext i; fin_cases i <;> simp
  have hw2 : quadPencilLinearize L₂ L₁ L₀ 2 *ᵥ Sum.elim ![0, 2] ![0, 1] = 0 :=
    (quadPencilLinearize_mulVec_elim_iff L₂ L₁ L₀ 2 ![0, 2] ![0, 1]).mpr
      ⟨hw2_smul.symm, heval2⟩
  have hdet0 : (quadPencilEval L₂ L₁ L₀ 0).det = 4 := by
    simp [L₀, det_diagonal, Fin.prod_univ_two]
  have hspec0 :
      (0 : ℝ) ∉ spectrum ℝ ((quadPencilCompanionB L₂)⁻¹ * quadPencilCompanionA L₁ L₀) := by
    rw [← exists_mulVec_eq_zero_quadPencilEval_iff_mem_spectrum L₁ L₀ 0 hL₂,
      exists_mulVec_eq_zero_quadPencilEval_iff_det_eq_zero, hdet0]
    norm_num
  have hunit0 : IsUnit (quadPencilLinearize L₂ L₁ L₀ 0) := by
    rw [isUnit_quadPencilLinearize_iff, isUnit_iff_isUnit_det, hdet0]
    norm_num
  exact ⟨hL₂, hcomp, hspec2, hw2_ne, hw2, hspec0, hunit0⟩

end Witnesses

end Matrix
