module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Spectral Power Formulas and Projection Limits for `2 × 2` Matrices

This module develops explicit Cayley–Hamilton power formulas, complementary spectral idempotents,
asymptotic power convergence when one eigenvalue is `1` and the other has modulus strictly less
than `1`, and concrete positive witnesses and hypothesis-sharpness counterexamples on
`Matrix (Fin 2) (Fin 2)`:

1. **Characteristic polynomial, spectral idempotents, and distinct-root powers (`Fin 2`)**:
   unconditional trace-determinant expansion of `M.charpoly` over any commutative ring, equivalence
   between split characteristic polynomial factorization `(X - C μ₁) * (X - C μ₂)` and Vieta's
   formulas `M.trace = μ₁ + μ₂ ∧ M.det = μ₁ * μ₂`, and closed-form power identities and orthogonal
   spectral idempotents `Matrix.planarSpectralProj` over any field when `μ₁ ≠ μ₂` (building on
   `TauCeti`'s planar Cayley–Hamilton identity `Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two`).
2. **Spectral projection and `n → ∞` power convergence over `ℝ`**: the rank-one idempotent
   `Matrix.spectralProjFinTwo` associated with eigenvalue `1` and secondary eigenvalue `μ₂`, its
   algebraic projection, invariance, trace, and determinant identities when `μ₂ ≠ 1`, and
   topological convergence `M ^ n → spectralProjFinTwo M μ₂` and
   `(M ^ n) *ᵥ v₀ → spectralProjFinTwo M μ₂ *ᵥ v₀` whenever `M.trace = 1 + μ₂`, `M.det = μ₂`, and
   `|μ₂| < 1`.
3. **Concrete witnesses and sharpness counterexamples**: the strictly positive column-stochastic
   contracting `2 × 2` matrix `[[3/4, 1/2], [1/4, 1/2]]` (`μ₁ = 1`, `μ₂ = 1 / 4`) converging to
   `[[2/3, 2/3], [1/3, 1/3]]` and sending any initial vector `v₀` to `(v₀ 0 + v₀ 1) • ![2/3, 1/3]`,
   the boundary swap matrix (`μ₁ = 1`, `μ₂ = -1`, `|μ₂| = 1`) whose even/odd powers and vector
   orbits oscillate without converging, and the repeated-root Jordan shear matrix (`μ₁ = μ₂ = 1`)
   with characteristic polynomial `(X - 1) ^ 2` whose matrix powers and vector orbits diverge
   linearly in `n`.

## Main declarations

- `Matrix.charpoly_fin_two_eq`, `Matrix.charpoly_fin_two_eq_mul_iff`: characteristic polynomial and
  Vieta factorization equivalence for `2 × 2` matrices over commutative rings.
- `Matrix.pow_fin_two_of_trace_det`, `Matrix.pow_fin_two_of_charpoly_eq_mul`,
  `Matrix.planarSpectralProj`, `Matrix.planarSpectralProj_def`, `Matrix.planarSpectralProj_apply`,
  `Matrix.planarSpectralProj_add_symm`, `Matrix.planarSpectralProj_sq`,
  `Matrix.planarSpectralProj_mul_symm`, `Matrix.planarSpectralProj_symm_mul`,
  `Matrix.pow_fin_two_eq_planarSpectralProj`, `Matrix.pow_fin_two_of_one_and_eigenvalue`,
  `Matrix.pow_fin_two_eq_spectralProj_add`: exact closed-form expressions for `M ^ n` and general
  spectral idempotents over a field when the two eigenvalues are distinct.
- `Matrix.spectralProjFinTwo`, `Matrix.spectralProjFinTwo_def`,
  `Matrix.spectralProjFinTwo_eq_planarSpectralProj`, `Matrix.spectralProjFinTwo_apply`,
  `Matrix.sub_smul_eq_spectralProjFinTwo`, `Matrix.pow_fin_two_eq_spectralProjFinTwo_add`,
  `Matrix.pow_fin_two_eq_spectralProjFinTwo_add_one_sub`: spectral projection
  `(1 - μ₂)⁻¹ • (M - μ₂ • 1)` and its entrywise and power-decomposition APIs.
- `Matrix.spectralProjFinTwo_sq`, `Matrix.mul_spectralProjFinTwo`, `Matrix.spectralProjFinTwo_mul`,
  `Matrix.mulVec_spectralProjFinTwo_fixed`, `Matrix.trace_spectralProjFinTwo`,
  `Matrix.det_spectralProjFinTwo`: idempotence, left/right `M`-invariance, fixed-vector property,
  unit trace, and zero determinant of `Matrix.spectralProjFinTwo` when `μ₂ ≠ 1`.
- `Matrix.tendsto_pow_fin_two_of_one_and_abs_lt_one`,
  `Matrix.tendsto_pow_mulVec_fin_two_of_one_and_abs_lt_one`: matrix-power and orbit convergence as
  `n → ∞` when `|μ₂| < 1`.
- `Matrix.finTwoContractingWitness`, `Matrix.finTwoContractingWitness_def`,
  `Matrix.finTwoContractingWitness_pos`, `Matrix.finTwoContractingWitness_col_sum`,
  `Matrix.trace_finTwoContractingWitness`, `Matrix.det_finTwoContractingWitness`,
  `Matrix.charpoly_finTwoContractingWitness`,
  `Matrix.spectralProjFinTwo_finTwoContractingWitness`,
  `Matrix.tendsto_pow_finTwoContractingWitness`,
  `Matrix.tendsto_pow_mulVec_finTwoContractingWitness`: strictly positive column-stochastic
  contracting witness and its matrix and vector-orbit limits.
- `Matrix.finTwoSwapMatrix`, `Matrix.finTwoSwapMatrix_def`, `Matrix.trace_finTwoSwapMatrix`,
  `Matrix.det_finTwoSwapMatrix`, `Matrix.abs_det_finTwoSwapMatrix`,
  `Matrix.pow_two_mul_finTwoSwapMatrix`, `Matrix.pow_two_mul_add_one_finTwoSwapMatrix`,
  `Matrix.not_exists_tendsto_pow_mulVec_finTwoSwapMatrix`,
  `Matrix.not_exists_tendsto_pow_finTwoSwapMatrix`, `Matrix.finTwoSwapMatrix_sharpness`: boundary
  `|μ₂| = 1` sharpness counterexample.
- `Matrix.finTwoShearMatrix`, `Matrix.finTwoShearMatrix_def`, `Matrix.trace_finTwoShearMatrix`,
  `Matrix.det_finTwoShearMatrix`, `Matrix.charpoly_finTwoShearMatrix`,
  `Matrix.pow_finTwoShearMatrix_eq`, `Matrix.pow_finTwoShearMatrix_zero_one`,
  `Matrix.pow_finTwoShearMatrix_mulVec_e1`,
  `Matrix.not_exists_tendsto_pow_mulVec_finTwoShearMatrix`,
  `Matrix.not_exists_tendsto_pow_finTwoShearMatrix`, `Matrix.finTwoShearMatrix_sharpness`:
  repeated-eigenvalue `μ₁ = μ₂ = 1` Jordan shear counterexample.

## References

* A. M. Diyorov, U. A. Rozikov, *Evolutionary behavior in a two-locus system*, arXiv:2210.00247
  (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

/-! ### Characteristic polynomial and distinct-eigenvalue powers on `Fin 2` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of any `2 × 2` matrix `M` over a commutative ring equals
`X ^ 2 - C M.trace * X + C M.det`. -/
theorem charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · exact M.charpoly_fin_two

/-- The characteristic polynomial of a `2 × 2` matrix `M` over a commutative ring factors as
`(X - C μ₁) * (X - C μ₂)` if and only if `M.trace = μ₁ + μ₂` and `M.det = μ₁ * μ₂`. -/
theorem charpoly_fin_two_eq_mul_iff (M : Matrix (Fin 2) (Fin 2) R) (μ₁ μ₂ : R) :
    M.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ↔
      M.trace = μ₁ + μ₂ ∧ M.det = μ₁ * μ₂ := by
  rw [charpoly_fin_two_eq]
  have hmul :
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) =
        Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
    rw [map_add, map_mul]
    ring
  rw [hmul]
  constructor
  · intro h
    have h1 : M.trace = μ₁ + μ₂ := by
      simpa using congr_arg (fun p : Polynomial R ↦ -p.coeff 1) h
    have h0 : M.det = μ₁ * μ₂ := by
      simpa using congr_arg (fun p : Polynomial R ↦ p.coeff 0) h
    exact ⟨h1, h0⟩
  · rintro ⟨htr, hdet⟩
    rw [htr, hdet]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Closed-form Cayley–Hamilton power formula for a `2 × 2` matrix `M` over a field whose trace and
determinant match two distinct scalars `μ₁` and `μ₂` (`μ₂ ≠ μ₁`). -/
theorem pow_fin_two_of_trace_det {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_tr : M.trace = μ₁ + μ₂) (hM_det : M.det = μ₁ * μ₂) (h_ne : μ₂ ≠ μ₁) (n : ℕ) :
    M ^ n =
      ((μ₂ * μ₁ ^ n - μ₁ * μ₂ ^ n) / (μ₂ - μ₁)) • (1 : Matrix (Fin 2) (Fin 2) K) +
        ((μ₂ ^ n - μ₁ ^ n) / (μ₂ - μ₁)) • M := by
  have hsub : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr h_ne
  induction n with
  | zero =>
    simp [div_self hsub]
  | succ n ih =>
    have h_one :
        -((μ₂ ^ n - μ₁ ^ n) / (μ₂ - μ₁) * (μ₁ * μ₂)) =
          (μ₂ * μ₁ ^ (n + 1) - μ₁ * μ₂ ^ (n + 1)) / (μ₂ - μ₁) := by
      field_simp [hsub]
      ring
    have h_mat :
        (μ₂ * μ₁ ^ n - μ₁ * μ₂ ^ n) / (μ₂ - μ₁) +
            (μ₂ ^ n - μ₁ ^ n) / (μ₂ - μ₁) * (μ₁ + μ₂) =
          (μ₂ ^ (n + 1) - μ₁ ^ (n + 1)) / (μ₂ - μ₁) := by
      field_simp [hsub]
      ring
    rw [pow_succ, ih, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq,
      sq_eq_trace_smul_sub_det_smul_one_fin_two, hM_tr, hM_det, smul_sub, smul_smul, smul_smul,
      ← h_one, ← h_mat, add_smul, neg_smul]
    abel

/-- Closed-form Cayley–Hamilton power formula for a `2 × 2` matrix `M` over a field whose
characteristic polynomial factors as `(X - C μ₁) * (X - C μ₂)` with `μ₂ ≠ μ₁`. -/
theorem pow_fin_two_of_charpoly_eq_mul {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_char : M.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂))
    (h_ne : μ₂ ≠ μ₁) (n : ℕ) :
    M ^ n =
      ((μ₂ * μ₁ ^ n - μ₁ * μ₂ ^ n) / (μ₂ - μ₁)) • (1 : Matrix (Fin 2) (Fin 2) K) +
        ((μ₂ ^ n - μ₁ ^ n) / (μ₂ - μ₁)) • M := by
  obtain ⟨hM_tr, hM_det⟩ := (charpoly_fin_two_eq_mul_iff M μ₁ μ₂).mp hM_char
  exact pow_fin_two_of_trace_det hM_tr hM_det h_ne n

/-- The spectral idempotent `(μ₁ - μ₂)⁻¹ • (M - μ₂ • 1)` of a `2 × 2` matrix `M` over a field `K`
onto its `μ₁`-eigenspace along a distinct complementary eigenvalue `μ₂`. -/
def planarSpectralProj (M : Matrix (Fin 2) (Fin 2) K) (μ₁ μ₂ : K) : Matrix (Fin 2) (Fin 2) K :=
  (μ₁ - μ₂)⁻¹ • (M - μ₂ • 1)

/-- Definitional unfolding of `Matrix.planarSpectralProj`. -/
theorem planarSpectralProj_def (M : Matrix (Fin 2) (Fin 2) K) (μ₁ μ₂ : K) :
    planarSpectralProj M μ₁ μ₂ = (μ₁ - μ₂)⁻¹ • (M - μ₂ • 1) :=
  rfl

/-- Entrywise evaluation of `Matrix.planarSpectralProj`. -/
@[simp, grind =]
theorem planarSpectralProj_apply (M : Matrix (Fin 2) (Fin 2) K) (μ₁ μ₂ : K) (i j : Fin 2) :
    planarSpectralProj M μ₁ μ₂ i j = (μ₁ - μ₂)⁻¹ * (M i j - if i = j then μ₂ else 0) := by
  simp [planarSpectralProj, Matrix.one_apply, mul_ite]

/-- Complementary spectral idempotents `planarSpectralProj M μ₁ μ₂` and
`planarSpectralProj M μ₂ μ₁` sum to the identity matrix whenever `μ₁ ≠ μ₂`. -/
theorem planarSpectralProj_add_symm {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (h_ne : μ₁ ≠ μ₂) :
    planarSpectralProj M μ₁ μ₂ + planarSpectralProj M μ₂ μ₁ = 1 := by
  have h12 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne
  have hinv : (μ₂ - μ₁)⁻¹ = -(μ₁ - μ₂)⁻¹ := by
    rw [← neg_sub μ₁ μ₂, inv_neg]
  calc
    planarSpectralProj M μ₁ μ₂ + planarSpectralProj M μ₂ μ₁
      = (μ₁ - μ₂)⁻¹ • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) +
          (-(μ₁ - μ₂)⁻¹) • (M - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K)) := by
          rw [planarSpectralProj_def, planarSpectralProj_def, hinv]
    _ = (μ₁ - μ₂)⁻¹ • ((M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) -
          (M - μ₁ • (1 : Matrix (Fin 2) (Fin 2) K))) := by
          rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
    _ = (μ₁ - μ₂)⁻¹ • ((μ₁ - μ₂) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
          congr 1
          rw [sub_sub_sub_cancel_left, sub_smul]
    _ = 1 := by
          rw [smul_smul, inv_mul_cancel₀ h12, one_smul]

/-- Idempotence `(planarSpectralProj M μ₁ μ₂) ^ 2 = planarSpectralProj M μ₁ μ₂` for a `2 × 2`
matrix `M` over a field with `M.trace = μ₁ + μ₂`, `M.det = μ₁ * μ₂`, and `μ₁ ≠ μ₂`. -/
theorem planarSpectralProj_sq {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_tr : M.trace = μ₁ + μ₂) (hM_det : M.det = μ₁ * μ₂) (h_ne : μ₁ ≠ μ₂) :
    (planarSpectralProj M μ₁ μ₂) ^ 2 = planarSpectralProj M μ₁ μ₂ := by
  have h12 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne
  have hsub_sq :
      (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) =
        (μ₁ - μ₂) • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) := by
    calc
      (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K))
        = M ^ 2 - μ₂ • M - μ₂ • M + (μ₂ * μ₂) • (1 : Matrix (Fin 2) (Fin 2) K) := by
            rw [sub_mul, mul_sub, mul_sub, ← sq, Matrix.mul_smul, mul_one, smul_mul_assoc, one_mul,
              smul_mul_assoc, Matrix.mul_smul, mul_one, smul_smul, sub_sub_eq_add_sub]
            abel
      _ = ((μ₁ + μ₂) • M - (μ₁ * μ₂) • (1 : Matrix (Fin 2) (Fin 2) K)) - μ₂ • M - μ₂ • M +
            (μ₂ * μ₂) • (1 : Matrix (Fin 2) (Fin 2) K) := by
            rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, hM_tr, hM_det]
      _ = (μ₁ - μ₂) • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) := by
            rw [add_smul, smul_sub, sub_smul, sub_smul, smul_smul, smul_smul]
            abel
  calc
    (planarSpectralProj M μ₁ μ₂) ^ 2
      = ((μ₁ - μ₂)⁻¹ • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K))) *
          ((μ₁ - μ₂)⁻¹ • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K))) := by
          rw [sq, planarSpectralProj_def]
    _ = ((μ₁ - μ₂)⁻¹ * (μ₁ - μ₂)⁻¹) •
          ((M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) *
            (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K))) := by
          rw [smul_mul_assoc, Matrix.mul_smul, smul_smul]
    _ = ((μ₁ - μ₂)⁻¹ * ((μ₁ - μ₂)⁻¹ * (μ₁ - μ₂))) •
          (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) := by
          rw [hsub_sq, smul_smul, mul_assoc]
    _ = planarSpectralProj M μ₁ μ₂ := by
          rw [inv_mul_cancel₀ h12, mul_one, ← planarSpectralProj_def]

/-- Mutual orthogonality `planarSpectralProj M μ₁ μ₂ * planarSpectralProj M μ₂ μ₁ = 0` for a
`2 × 2` matrix `M` over a field with `M.trace = μ₁ + μ₂`, `M.det = μ₁ * μ₂`, and `μ₁ ≠ μ₂`. -/
theorem planarSpectralProj_mul_symm {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_tr : M.trace = μ₁ + μ₂) (hM_det : M.det = μ₁ * μ₂) (h_ne : μ₁ ≠ μ₂) :
    planarSpectralProj M μ₁ μ₂ * planarSpectralProj M μ₂ μ₁ = 0 := by
  have hP₂ : planarSpectralProj M μ₂ μ₁ = 1 - planarSpectralProj M μ₁ μ₂ :=
    eq_sub_of_add_eq' (planarSpectralProj_add_symm (M := M) h_ne)
  rw [hP₂, mul_sub, mul_one, ← sq, planarSpectralProj_sq hM_tr hM_det h_ne, sub_self]

/-- Reversed-order orthogonality `planarSpectralProj M μ₂ μ₁ * planarSpectralProj M μ₁ μ₂ = 0` for
a `2 × 2` matrix `M` over a field with `M.trace = μ₁ + μ₂`, `M.det = μ₁ * μ₂`, and `μ₁ ≠ μ₂`. -/
theorem planarSpectralProj_symm_mul {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_tr : M.trace = μ₁ + μ₂) (hM_det : M.det = μ₁ * μ₂) (h_ne : μ₁ ≠ μ₂) :
    planarSpectralProj M μ₂ μ₁ * planarSpectralProj M μ₁ μ₂ = 0 := by
  have htr' : M.trace = μ₂ + μ₁ := by rw [add_comm, hM_tr]
  have hdet' : M.det = μ₂ * μ₁ := by rw [mul_comm, hM_det]
  exact planarSpectralProj_mul_symm htr' hdet' h_ne.symm

/-- Spectral idempotent power decomposition `M ^ n = μ₁ ^ n • P₁ + μ₂ ^ n • P₂` for a `2 × 2`
matrix `M` over a field with distinct eigenvalues `μ₁ ≠ μ₂`. -/
theorem pow_fin_two_eq_planarSpectralProj {M : Matrix (Fin 2) (Fin 2) K} {μ₁ μ₂ : K}
    (hM_tr : M.trace = μ₁ + μ₂) (hM_det : M.det = μ₁ * μ₂) (h_ne : μ₁ ≠ μ₂) (n : ℕ) :
    M ^ n = μ₁ ^ n • planarSpectralProj M μ₁ μ₂ + μ₂ ^ n • planarSpectralProj M μ₂ μ₁ := by
  have h12 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne
  have h21 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr h_ne.symm
  have hc_one :
      (μ₂ * μ₁ ^ n - μ₁ * μ₂ ^ n) / (μ₂ - μ₁) =
        -(μ₁ ^ n * ((μ₁ - μ₂)⁻¹ * μ₂)) - μ₂ ^ n * ((μ₂ - μ₁)⁻¹ * μ₁) := by
    field_simp [h12, h21]
    ring
  have hc_mat :
      (μ₂ ^ n - μ₁ ^ n) / (μ₂ - μ₁) =
        μ₁ ^ n * (μ₁ - μ₂)⁻¹ + μ₂ ^ n * (μ₂ - μ₁)⁻¹ := by
    field_simp [h12, h21]
    ring
  rw [pow_fin_two_of_trace_det hM_tr hM_det h_ne.symm n, hc_one, hc_mat,
    planarSpectralProj_def, planarSpectralProj_def]
  simp only [smul_sub, sub_smul, add_smul, neg_smul, smul_smul]
  abel

/-- Specialization of `Matrix.pow_fin_two_of_trace_det` to unit eigenvalue `μ₁ = 1` and distinct
secondary eigenvalue `μ₂ ≠ 1`. -/
theorem pow_fin_two_of_one_and_eigenvalue {M : Matrix (Fin 2) (Fin 2) K} {μ₂ : K}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) (n : ℕ) :
    M ^ n =
      ((μ₂ - μ₂ ^ n) / (μ₂ - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) +
        ((μ₂ ^ n - 1) / (μ₂ - 1)) • M := by
  have hdet' : M.det = 1 * μ₂ := by rw [one_mul, hM_det]
  simpa using pow_fin_two_of_trace_det hM_tr hdet' h_ne n

/-- Spectral-projection decomposition of `M ^ n` for a `2 × 2` matrix `M` over a field with
`M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`, isolating the `n`-independent projection term
`(1 - μ₂)⁻¹ • (M - μ₂ • 1)` and the transient mode `(μ₂ ^ n / (1 - μ₂)) • (1 - M)`. -/
theorem pow_fin_two_eq_spectralProj_add {M : Matrix (Fin 2) (Fin 2) K} {μ₂ : K}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) (n : ℕ) :
    M ^ n =
      (1 - μ₂)⁻¹ • (M - μ₂ • (1 : Matrix (Fin 2) (Fin 2) K)) +
        (μ₂ ^ n / (1 - μ₂)) • ((1 : Matrix (Fin 2) (Fin 2) K) - M) := by
  have h1 : μ₂ - 1 ≠ 0 := sub_ne_zero.mpr h_ne
  have h2 : 1 - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne.symm
  have hc1 : (μ₂ - μ₂ ^ n) / (μ₂ - 1) = -((1 - μ₂)⁻¹ * μ₂) + μ₂ ^ n / (1 - μ₂) := by
    field_simp [h1, h2]
    ring
  have hc2 : (μ₂ ^ n - 1) / (μ₂ - 1) = (1 - μ₂)⁻¹ - μ₂ ^ n / (1 - μ₂) := by
    field_simp [h1, h2]
    ring
  rw [pow_fin_two_of_one_and_eigenvalue hM_tr hM_det h_ne n, hc1, hc2, smul_sub, smul_smul,
    smul_sub, add_smul, neg_smul, sub_smul]
  abel

end Field

/-! ### Spectral projection and `n → ∞` power limit over `ℝ` -/

section Real

/-- The spectral projection `(1 - μ₂)⁻¹ • (M - μ₂ • 1)` of a real `2 × 2` matrix `M` onto its
fixed-point eigenspace along a complementary eigenvalue `μ₂`. -/
noncomputable def spectralProjFinTwo (M : Matrix (Fin 2) (Fin 2) ℝ) (μ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - μ₂)⁻¹ • (M - μ₂ • 1)

/-- Definitional unfolding of `Matrix.spectralProjFinTwo`. -/
theorem spectralProjFinTwo_def (M : Matrix (Fin 2) (Fin 2) ℝ) (μ₂ : ℝ) :
    spectralProjFinTwo M μ₂ = (1 - μ₂)⁻¹ • (M - μ₂ • 1) :=
  rfl

/-- `Matrix.spectralProjFinTwo M μ₂` coincides with the unit-eigenvalue specialization
`Matrix.planarSpectralProj M 1 μ₂`. -/
theorem spectralProjFinTwo_eq_planarSpectralProj (M : Matrix (Fin 2) (Fin 2) ℝ) (μ₂ : ℝ) :
    spectralProjFinTwo M μ₂ = planarSpectralProj M 1 μ₂ :=
  rfl

/-- Entrywise evaluation of `Matrix.spectralProjFinTwo`. -/
@[simp, grind =]
theorem spectralProjFinTwo_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (μ₂ : ℝ) (i j : Fin 2) :
    spectralProjFinTwo M μ₂ i j = (1 - μ₂)⁻¹ * (M i j - if i = j then μ₂ else 0) := by
  simp [spectralProjFinTwo, Matrix.one_apply, mul_ite]

/-- Whenever `μ₂ ≠ 1`, the linear combination `(μ₂ / (μ₂ - 1)) • 1 - (1 / (μ₂ - 1)) • M` equals
`Matrix.spectralProjFinTwo M μ₂`. -/
theorem sub_smul_eq_spectralProjFinTwo (M : Matrix (Fin 2) (Fin 2) ℝ) {μ₂ : ℝ} (h_ne : μ₂ ≠ 1) :
    (μ₂ / (μ₂ - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / (μ₂ - 1)) • M =
      spectralProjFinTwo M μ₂ := by
  have h1 : μ₂ - 1 ≠ 0 := sub_ne_zero.mpr h_ne
  have h2 : 1 - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne.symm
  have hc1 : μ₂ / (μ₂ - 1) = -((1 - μ₂)⁻¹ * μ₂) := by
    field_simp [h1, h2]
    ring
  have hc2 : 1 / (μ₂ - 1) = -(1 - μ₂)⁻¹ := by
    field_simp [h1, h2]
    ring
  rw [spectralProjFinTwo_def, hc1, hc2, smul_sub, smul_smul, neg_smul, neg_smul]
  abel

/-- Decomposition of `M ^ n` over `ℝ` into `Matrix.spectralProjFinTwo M μ₂` plus the geometric
transient `(μ₂ ^ n / (1 - μ₂)) • (1 - M)` when `M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem pow_fin_two_eq_spectralProjFinTwo_add {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) (n : ℕ) :
    M ^ n =
      spectralProjFinTwo M μ₂ +
        (μ₂ ^ n / (1 - μ₂)) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) := by
  rw [spectralProjFinTwo_def]
  exact pow_fin_two_eq_spectralProj_add hM_tr hM_det h_ne n

/-- Exact power decomposition `M ^ n = P + μ₂ ^ n • (1 - P)` in terms of
`P = Matrix.spectralProjFinTwo M μ₂` when `M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem pow_fin_two_eq_spectralProjFinTwo_add_one_sub {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) (n : ℕ) :
    M ^ n =
      spectralProjFinTwo M μ₂ +
        μ₂ ^ n • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - spectralProjFinTwo M μ₂) := by
  have hdet' : M.det = 1 * μ₂ := by rw [one_mul, hM_det]
  have hP₂ : planarSpectralProj M μ₂ 1 = 1 - spectralProjFinTwo M μ₂ := by
    rw [spectralProjFinTwo_eq_planarSpectralProj]
    exact eq_sub_of_add_eq' (planarSpectralProj_add_symm (M := M) h_ne.symm)
  rw [pow_fin_two_eq_planarSpectralProj hM_tr hdet' h_ne.symm n, one_pow, one_smul,
    ← spectralProjFinTwo_eq_planarSpectralProj, hP₂]

/-- Idempotence `(spectralProjFinTwo M μ₂) ^ 2 = spectralProjFinTwo M μ₂` for a real `2 × 2`
matrix with `M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem spectralProjFinTwo_sq {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) :
    (spectralProjFinTwo M μ₂) ^ 2 = spectralProjFinTwo M μ₂ := by
  rw [spectralProjFinTwo_eq_planarSpectralProj]
  exact planarSpectralProj_sq hM_tr (by rw [one_mul, hM_det]) h_ne.symm

/-- Left invariance `M * spectralProjFinTwo M μ₂ = spectralProjFinTwo M μ₂` for a real `2 × 2`
matrix with `M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem mul_spectralProjFinTwo {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) :
    M * spectralProjFinTwo M μ₂ = spectralProjFinTwo M μ₂ := by
  have hdet' : M.det = 1 * μ₂ := by rw [one_mul, hM_det]
  have hM1 := pow_fin_two_eq_planarSpectralProj hM_tr hdet' h_ne.symm 1
  rw [pow_one, one_pow, pow_one, one_smul] at hM1
  calc
    M * spectralProjFinTwo M μ₂
      = (planarSpectralProj M 1 μ₂ + μ₂ • planarSpectralProj M μ₂ 1) *
          planarSpectralProj M 1 μ₂ := by
          rw [spectralProjFinTwo_eq_planarSpectralProj]
          nth_rw 1 [hM1]
    _ = (planarSpectralProj M 1 μ₂) ^ 2 +
          μ₂ • (planarSpectralProj M μ₂ 1 * planarSpectralProj M 1 μ₂) := by
          rw [add_mul, smul_mul_assoc, sq]
    _ = spectralProjFinTwo M μ₂ := by
          rw [planarSpectralProj_sq hM_tr hdet' h_ne.symm,
            planarSpectralProj_symm_mul hM_tr hdet' h_ne.symm, smul_zero, add_zero,
            ← spectralProjFinTwo_eq_planarSpectralProj]

/-- Right invariance `spectralProjFinTwo M μ₂ * M = spectralProjFinTwo M μ₂` for a real `2 × 2`
matrix with `M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem spectralProjFinTwo_mul {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) :
    spectralProjFinTwo M μ₂ * M = spectralProjFinTwo M μ₂ := by
  have hdet' : M.det = 1 * μ₂ := by rw [one_mul, hM_det]
  have hM1 := pow_fin_two_eq_planarSpectralProj hM_tr hdet' h_ne.symm 1
  rw [pow_one, one_pow, pow_one, one_smul] at hM1
  calc
    spectralProjFinTwo M μ₂ * M
      = planarSpectralProj M 1 μ₂ *
          (planarSpectralProj M 1 μ₂ + μ₂ • planarSpectralProj M μ₂ 1) := by
          rw [spectralProjFinTwo_eq_planarSpectralProj]
          nth_rw 2 [hM1]
    _ = (planarSpectralProj M 1 μ₂) ^ 2 +
          μ₂ • (planarSpectralProj M 1 μ₂ * planarSpectralProj M μ₂ 1) := by
          rw [mul_add, Matrix.mul_smul, sq]
    _ = spectralProjFinTwo M μ₂ := by
          rw [planarSpectralProj_sq hM_tr hdet' h_ne.symm,
            planarSpectralProj_mul_symm hM_tr hdet' h_ne.symm, smul_zero, add_zero,
            ← spectralProjFinTwo_eq_planarSpectralProj]

/-- Every image vector `spectralProjFinTwo M μ₂ *ᵥ v₀` is fixed by `M *ᵥ ·` whenever
`M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem mulVec_spectralProjFinTwo_fixed {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) (v₀ : Fin 2 → ℝ) :
    M *ᵥ (spectralProjFinTwo M μ₂ *ᵥ v₀) = spectralProjFinTwo M μ₂ *ᵥ v₀ := by
  rw [mulVec_mulVec, mul_spectralProjFinTwo hM_tr hM_det h_ne]

/-- The spectral projection `spectralProjFinTwo M μ₂` has unit trace whenever `M.trace = 1 + μ₂`
and `μ₂ ≠ 1`. -/
theorem trace_spectralProjFinTwo {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (h_ne : μ₂ ≠ 1) :
    (spectralProjFinTwo M μ₂).trace = 1 := by
  have h1 : 1 - μ₂ ≠ 0 := sub_ne_zero.mpr h_ne.symm
  rw [spectralProjFinTwo_def, trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, smul_eq_mul, hM_tr,
    show 1 + μ₂ - μ₂ * 2 = 1 - μ₂ by ring, inv_mul_cancel₀ h1]

/-- The spectral projection `spectralProjFinTwo M μ₂` has determinant zero whenever
`M.trace = 1 + μ₂`, `M.det = μ₂`, and `μ₂ ≠ 1`. -/
theorem det_spectralProjFinTwo {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_ne : μ₂ ≠ 1) :
    (spectralProjFinTwo M μ₂).det = 0 := by
  have hsq := spectralProjFinTwo_sq hM_tr hM_det h_ne
  rw [sq_eq_trace_smul_sub_det_smul_one_fin_two, trace_spectralProjFinTwo hM_tr h_ne,
    one_smul] at hsq
  have hsub : (spectralProjFinTwo M μ₂).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
    sub_eq_self.mp hsq
  simpa using congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hsub

/-- **Planar spectral power convergence**: if a real `2 × 2` matrix `M` satisfies
`M.trace = 1 + μ₂` and `M.det = μ₂` with `|μ₂| < 1`, then `M ^ n` converges to
`spectralProjFinTwo M μ₂` as `n → ∞`. -/
theorem tendsto_pow_fin_two_of_one_and_abs_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_lt : |μ₂| < 1) :
    Filter.Tendsto (fun n : ℕ ↦ M ^ n) Filter.atTop (nhds (spectralProjFinTwo M μ₂)) := by
  have h_ne : μ₂ ≠ 1 := by
    rintro rfl
    norm_num at h_lt
  have h_scalar : Filter.Tendsto (fun n : ℕ ↦ μ₂ ^ n / (1 - μ₂)) Filter.atTop (nhds 0) := by
    simpa [zero_div] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h_lt).div_const (1 - μ₂)
  have h_trans :
      Filter.Tendsto
        (fun n : ℕ ↦ (μ₂ ^ n / (1 - μ₂)) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M))
        Filter.atTop (nhds 0) := by
    simpa using h_scalar.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M)
  have h_sum :
      Filter.Tendsto
        (fun n : ℕ ↦
          spectralProjFinTwo M μ₂ +
            (μ₂ ^ n / (1 - μ₂)) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M))
        Filter.atTop (nhds (spectralProjFinTwo M μ₂)) := by
    simpa using h_trans.const_add (spectralProjFinTwo M μ₂)
  exact h_sum.congr fun n ↦ (pow_fin_two_eq_spectralProjFinTwo_add hM_tr hM_det h_ne n).symm

/-- **Planar linear orbit convergence**: if a real `2 × 2` matrix `M` satisfies
`M.trace = 1 + μ₂` and `M.det = μ₂` with `|μ₂| < 1`, then `(M ^ n) *ᵥ v₀` converges to the fixed
point `spectralProjFinTwo M μ₂ *ᵥ v₀` for every initial vector `v₀ : Fin 2 → ℝ`. -/
theorem tendsto_pow_mulVec_fin_two_of_one_and_abs_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₂ : ℝ}
    (hM_tr : M.trace = 1 + μ₂) (hM_det : M.det = μ₂) (h_lt : |μ₂| < 1) (v₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (M ^ n) *ᵥ v₀) Filter.atTop
      (nhds (spectralProjFinTwo M μ₂ *ᵥ v₀)) := by
  have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A *ᵥ v₀) :=
    continuous_id.matrix_mulVec continuous_const
  exact (hcont.tendsto (spectralProjFinTwo M μ₂)).comp
    (tendsto_pow_fin_two_of_one_and_abs_lt_one hM_tr hM_det h_lt)

end Real

/-! ### Concrete contracting witness and hypothesis-sharpness counterexamples -/

section Examples

/-- Strictly positive column-stochastic `2 × 2` contracting witness matrix
`[[3/4, 1/2], [1/4, 1/2]]` with eigenvalues `μ₁ = 1` and `μ₂ = 1 / 4`. -/
noncomputable def finTwoContractingWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 2], ![1 / 4, 1 / 2]]

/-- Definitional unfolding of `Matrix.finTwoContractingWitness`. -/
theorem finTwoContractingWitness_def :
    finTwoContractingWitness = Matrix.of ![![3 / 4, 1 / 2], ![1 / 4, 1 / 2]] :=
  rfl

/-- Every entry of `Matrix.finTwoContractingWitness` is strictly positive. -/
theorem finTwoContractingWitness_pos (i j : Fin 2) : 0 < finTwoContractingWitness i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finTwoContractingWitness]

/-- Every column of `Matrix.finTwoContractingWitness` sums to `1`. -/
theorem finTwoContractingWitness_col_sum (j : Fin 2) :
    ∑ i : Fin 2, finTwoContractingWitness i j = 1 := by
  fin_cases j <;> norm_num [finTwoContractingWitness, Fin.sum_univ_two]

/-- `Matrix.finTwoContractingWitness` has trace `1 + 1 / 4`. -/
theorem trace_finTwoContractingWitness : finTwoContractingWitness.trace = 1 + 1 / 4 := by
  norm_num [finTwoContractingWitness, trace_fin_two]

/-- `Matrix.finTwoContractingWitness` has determinant `1 / 4`. -/
theorem det_finTwoContractingWitness : finTwoContractingWitness.det = 1 / 4 := by
  norm_num [finTwoContractingWitness, det_fin_two]

/-- The characteristic polynomial of `Matrix.finTwoContractingWitness` factors as
`(X - 1) * (X - C (1 / 4))`. -/
theorem charpoly_finTwoContractingWitness :
    finTwoContractingWitness.charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 4)) := by
  rw [← Polynomial.C_1]
  refine (charpoly_fin_two_eq_mul_iff finTwoContractingWitness 1 (1 / 4)).mpr ?_
  exact ⟨trace_finTwoContractingWitness, by simpa using det_finTwoContractingWitness⟩

/-- The spectral projection of `Matrix.finTwoContractingWitness` at `μ₂ = 1 / 4` is the rank-one
stationary matrix `[[2/3, 2/3], [1/3, 1/3]]`. -/
theorem spectralProjFinTwo_finTwoContractingWitness :
    spectralProjFinTwo finTwoContractingWitness (1 / 4) =
      Matrix.of ![![2 / 3, 2 / 3], ![1 / 3, 1 / 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [finTwoContractingWitness]

/-- The powers `finTwoContractingWitness ^ n` converge to `[[2/3, 2/3], [1/3, 1/3]]` as `n → ∞`. -/
theorem tendsto_pow_finTwoContractingWitness :
    Filter.Tendsto (fun n : ℕ ↦ finTwoContractingWitness ^ n) Filter.atTop
      (nhds (Matrix.of ![![2 / 3, 2 / 3], ![1 / 3, 1 / 3]])) := by
  rw [← spectralProjFinTwo_finTwoContractingWitness]
  exact tendsto_pow_fin_two_of_one_and_abs_lt_one trace_finTwoContractingWitness
    det_finTwoContractingWitness (by norm_num)

/-- Every planar orbit `(finTwoContractingWitness ^ n) *ᵥ v₀` converges to
`(v₀ 0 + v₀ 1) • ![2 / 3, 1 / 3]` as `n → ∞`. -/
theorem tendsto_pow_mulVec_finTwoContractingWitness (v₀ : Fin 2 → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (finTwoContractingWitness ^ n) *ᵥ v₀) Filter.atTop
      (nhds ((v₀ 0 + v₀ 1) • ![2 / 3, 1 / 3])) := by
  have hproj :
      spectralProjFinTwo finTwoContractingWitness (1 / 4) *ᵥ v₀ =
        (v₀ 0 + v₀ 1) • ![2 / 3, 1 / 3] := by
    rw [spectralProjFinTwo_finTwoContractingWitness]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [← hproj]
  exact tendsto_pow_mulVec_fin_two_of_one_and_abs_lt_one trace_finTwoContractingWitness
    det_finTwoContractingWitness (by norm_num) v₀

/-- The `2 × 2` coordinate-swap permutation matrix `[[0, 1], [1, 0]]`, serving as the boundary
sharpness counterexample with `μ₁ = 1` and `μ₂ = -1` (`|μ₂| = 1`). -/
def finTwoSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `Matrix.finTwoSwapMatrix`. -/
theorem finTwoSwapMatrix_def : finTwoSwapMatrix = Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

/-- `Matrix.finTwoSwapMatrix` has trace `1 + (-1)`. -/
theorem trace_finTwoSwapMatrix : finTwoSwapMatrix.trace = 1 + (-1) := by
  norm_num [finTwoSwapMatrix, trace_fin_two]

/-- `Matrix.finTwoSwapMatrix` has determinant `-1`. -/
theorem det_finTwoSwapMatrix : finTwoSwapMatrix.det = -1 := by
  norm_num [finTwoSwapMatrix, det_fin_two]

/-- The determinant of `Matrix.finTwoSwapMatrix` has unit modulus `|det| = 1`. -/
theorem abs_det_finTwoSwapMatrix : |finTwoSwapMatrix.det| = 1 := by
  rw [det_finTwoSwapMatrix]
  norm_num

private lemma sq_finTwoSwapMatrix :
    finTwoSwapMatrix ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sq, finTwoSwapMatrix, mul_apply, Fin.sum_univ_two]

/-- Every even power `finTwoSwapMatrix ^ (2 * k)` equals the `2 × 2` identity matrix `1`. -/
@[simp, grind =]
theorem pow_two_mul_finTwoSwapMatrix (k : ℕ) :
    finTwoSwapMatrix ^ (2 * k) = 1 := by
  rw [pow_mul, sq_finTwoSwapMatrix, one_pow]

/-- Every odd power `finTwoSwapMatrix ^ (2 * k + 1)` equals `finTwoSwapMatrix`. -/
@[simp, grind =]
theorem pow_two_mul_add_one_finTwoSwapMatrix (k : ℕ) :
    finTwoSwapMatrix ^ (2 * k + 1) = finTwoSwapMatrix := by
  rw [pow_add, pow_two_mul_finTwoSwapMatrix, one_mul, pow_one]

/-- The vector orbit `(finTwoSwapMatrix ^ n) *ᵥ ![1, 0]` alternates between `![1, 0]` and `![0, 1]`
and does not converge in `ℝ²` as `n → ∞`. -/
theorem not_exists_tendsto_pow_mulVec_finTwoSwapMatrix :
    ¬ ∃ v : Fin 2 → ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (finTwoSwapMatrix ^ n) *ᵥ ![1, 0]) Filter.atTop (nhds v) := by
  rintro ⟨v, hv⟩
  have h2k : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by dsimp; lia) Filter.tendsto_id
  have h2k1 : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by dsimp; lia) Filter.tendsto_id
  have heven : Filter.Tendsto (fun _ : ℕ ↦ (![1, 0] : Fin 2 → ℝ)) Filter.atTop (nhds v) := by
    refine (hv.comp h2k).congr fun k ↦ ?_
    simp [pow_two_mul_finTwoSwapMatrix]
  have hodd : Filter.Tendsto (fun _ : ℕ ↦ (![0, 1] : Fin 2 → ℝ)) Filter.atTop (nhds v) := by
    refine (hv.comp h2k1).congr fun k ↦ ?_
    dsimp
    rw [pow_two_mul_add_one_finTwoSwapMatrix]
    ext i
    fin_cases i <;> simp [finTwoSwapMatrix]
  have h_eq : (![1, 0] : Fin 2 → ℝ) = ![0, 1] :=
    (tendsto_nhds_unique tendsto_const_nhds heven).trans
      (tendsto_nhds_unique hodd tendsto_const_nhds)
  have h0 := congr_fun h_eq 0
  norm_num at h0

/-- The powers `finTwoSwapMatrix ^ n` do not converge to any limit matrix as `n → ∞`, showing
sharpness of the strict spectral-gap hypothesis `|μ₂| < 1` at the boundary `|μ₂| = 1`. -/
theorem not_exists_tendsto_pow_finTwoSwapMatrix :
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Filter.Tendsto (fun n : ℕ ↦ finTwoSwapMatrix ^ n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  exact not_exists_tendsto_pow_mulVec_finTwoSwapMatrix
    ⟨L *ᵥ ![1, 0], ((continuous_id.matrix_mulVec continuous_const).tendsto L).comp hL⟩

/-- Combined boundary sharpness package for `Matrix.finTwoSwapMatrix` (`μ₁ = 1`, `μ₂ = -1`,
`|μ₂| = 1`, and non-convergence of `finTwoSwapMatrix ^ n`). -/
theorem finTwoSwapMatrix_sharpness :
    finTwoSwapMatrix.trace = 1 + (-1) ∧
      finTwoSwapMatrix.det = -1 ∧
      |(-1 : ℝ)| = 1 ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        Filter.Tendsto (fun n : ℕ ↦ finTwoSwapMatrix ^ n) Filter.atTop (nhds L) :=
  ⟨trace_finTwoSwapMatrix, det_finTwoSwapMatrix, by norm_num,
    not_exists_tendsto_pow_finTwoSwapMatrix⟩

/-- The `2 × 2` Jordan shear matrix `[[1, 1], [0, 1]]`, serving as the repeated-eigenvalue
sharpness counterexample with `μ₁ = μ₂ = 1`. -/
def finTwoShearMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- Definitional unfolding of `Matrix.finTwoShearMatrix`. -/
theorem finTwoShearMatrix_def : finTwoShearMatrix = Matrix.of ![![1, 1], ![0, 1]] :=
  rfl

/-- `Matrix.finTwoShearMatrix` has trace `1 + 1`. -/
theorem trace_finTwoShearMatrix : finTwoShearMatrix.trace = 1 + 1 := by
  norm_num [finTwoShearMatrix, trace_fin_two]

/-- `Matrix.finTwoShearMatrix` has determinant `1 * 1`. -/
theorem det_finTwoShearMatrix : finTwoShearMatrix.det = 1 * 1 := by
  norm_num [finTwoShearMatrix, det_fin_two]

/-- `Matrix.finTwoShearMatrix` has repeated-unit-root characteristic polynomial `(X - 1) ^ 2`. -/
theorem charpoly_finTwoShearMatrix :
    finTwoShearMatrix.charpoly = (Polynomial.X - 1) ^ 2 := by
  rw [sq, ← Polynomial.C_1]
  exact (charpoly_fin_two_eq_mul_iff finTwoShearMatrix 1 1).mpr
    ⟨trace_finTwoShearMatrix, det_finTwoShearMatrix⟩

/-- Every `n`-th power of `Matrix.finTwoShearMatrix` equals `[[1, n], [0, 1]]`. -/
theorem pow_finTwoShearMatrix_eq (n : ℕ) :
    finTwoShearMatrix ^ n = Matrix.of ![![1, (n : ℝ)], ![0, 1]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finTwoShearMatrix, Nat.cast_add, add_comm]

/-- The `(0, 1)` entry of `finTwoShearMatrix ^ n` equals `n`. -/
theorem pow_finTwoShearMatrix_zero_one (n : ℕ) :
    (finTwoShearMatrix ^ n) 0 1 = n := by
  simp [pow_finTwoShearMatrix_eq]

/-- Acting on the second standard basis vector `![0, 1]`, `finTwoShearMatrix ^ n` produces the
unbounded shear trajectory `![(n : ℝ), 1]`. -/
theorem pow_finTwoShearMatrix_mulVec_e1 (n : ℕ) :
    (finTwoShearMatrix ^ n) *ᵥ ![0, 1] = ![(n : ℝ), 1] := by
  rw [pow_finTwoShearMatrix_eq]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The vector orbit `(finTwoShearMatrix ^ n) *ᵥ ![0, 1]` grows linearly in `n` and does not
converge in `ℝ²` as `n → ∞`. -/
theorem not_exists_tendsto_pow_mulVec_finTwoShearMatrix :
    ¬ ∃ v : Fin 2 → ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (finTwoShearMatrix ^ n) *ᵥ ![0, 1]) Filter.atTop (nhds v) := by
  rintro ⟨v, hv⟩
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop (nhds (v 0)) := by
    have h_coord := ((continuous_apply (0 : Fin 2)).tendsto v).comp hv
    exact h_coord.congr fun n ↦ by simp [pow_finTwoShearMatrix_mulVec_e1]
  have h_shift : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop (nhds (v 0)) := by
    refine ((Filter.tendsto_add_atTop_iff_nat 1).mpr h0).congr fun n ↦ ?_
    push_cast
    rfl
  have h_eq : v 0 = v 0 + 1 :=
    tendsto_nhds_unique h_shift (h0.add_const 1)
  linarith

/-- The powers `finTwoShearMatrix ^ n` do not converge to any limit matrix as `n → ∞`, showing
sharpness of the distinct-eigenvalue hypothesis `μ₂ ≠ 1` when `μ₁ = μ₂ = 1`. -/
theorem not_exists_tendsto_pow_finTwoShearMatrix :
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Filter.Tendsto (fun n : ℕ ↦ finTwoShearMatrix ^ n) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  exact not_exists_tendsto_pow_mulVec_finTwoShearMatrix
    ⟨L *ᵥ ![0, 1], ((continuous_id.matrix_mulVec continuous_const).tendsto L).comp hL⟩

/-- Combined repeated-eigenvalue sharpness package for `Matrix.finTwoShearMatrix`
(`μ₁ = μ₂ = 1`, linear `(0, 1)` entry growth, and non-convergence of `finTwoShearMatrix ^ n`). -/
theorem finTwoShearMatrix_sharpness :
    finTwoShearMatrix.trace = 1 + 1 ∧
      finTwoShearMatrix.det = 1 * 1 ∧
      (∀ n : ℕ, (finTwoShearMatrix ^ n) 0 1 = n) ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
        Filter.Tendsto (fun n : ℕ ↦ finTwoShearMatrix ^ n) Filter.atTop (nhds L) :=
  ⟨trace_finTwoShearMatrix, det_finTwoShearMatrix, pow_finTwoShearMatrix_zero_one,
    not_exists_tendsto_pow_finTwoShearMatrix⟩

end Examples

end Matrix
