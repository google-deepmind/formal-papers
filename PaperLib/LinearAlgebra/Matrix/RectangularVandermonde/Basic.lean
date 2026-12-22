module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Rectangular Power Vandermonde Matrices and Full-Rank Criteria

This module develops rectangular power Vandermonde matrices `Matrix.powerVandermonde L z` of size
`L × K` over a commutative ring `R`, whose `(ℓ, k)` entry is `z k ^ (ℓ : ℕ)` for `ℓ : Fin L` and
`k : Fin K`. Extracting the leading `K × K` block whenever `K ≤ L` identifies a submatrix with
`(vandermonde z)ᵀ`, yielding full column rank over any field and positive definiteness of the
Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z` over any `RCLike` field (`ℝ` or `ℂ`)
whenever the nodes `z` are pairwise distinct.

## Main declarations

* `Matrix.powerVandermonde`, `Matrix.powerVandermonde_def`, `Matrix.powerVandermonde_apply`:
  definition, definitional equation, and `@[simp, grind =]` entrywise evaluation of the `L × K`
  rectangular power Vandermonde matrix.
* `Matrix.powerVandermonde_transpose_self`, `Matrix.submatrix_powerVandermonde_castLE`,
  `Matrix.det_submatrix_powerVandermonde`, `Matrix.det_submatrix_powerVandermonde_ne_zero`:
  identification of the square case `L = K` and the leading `K × K` submatrix for `K ≤ L` with
  `(vandermonde z)ᵀ`, together with nonvanishing of the leading `K × K` minor over an integral
  domain when `z` is injective.
* `Matrix.linearIndependent_cols_powerVandermonde`, `Matrix.mulVec_powerVandermonde_injective`,
  `Matrix.rank_powerVandermonde`: linear independence of the columns, injectivity of `mulVec`, and
  exact rank `K` over a field when `K ≤ L` and `z` is injective.
* `Matrix.conjTranspose_mul_powerVandermonde_apply`,
  `Matrix.isHermitian_conjTranspose_mul_powerVandermonde`,
  `Matrix.posSemidef_conjTranspose_mul_powerVandermonde`,
  `Matrix.posDef_conjTranspose_mul_powerVandermonde`,
  `Matrix.isUnit_det_conjTranspose_mul_powerVandermonde`: Hermitian symmetry, positive
  semidefiniteness, strict positive definiteness, and unit determinant of the Gram matrix
  `(powerVandermonde L z)ᴴ * powerVandermonde L z` over `[RCLike 𝕜]`.
* `Matrix.conjTranspose_mul_powerVandermonde_one_unit`,
  `Matrix.inv_conjTranspose_mul_powerVandermonde_one_unit`: closed-form Gram matrix `(L : 𝕜) • 1`
  and inverse `((L : 𝕜)⁻¹) • 1` in the single-node unit-modulus case `K = 1`, `‖z 0‖ = 1`.
* `Matrix.powerVandermonde_three_two_complex_witness`,
  `Matrix.powerVandermonde_repeated_node_witness`,
  `Matrix.powerVandermonde_short_height_witness`,
  `Matrix.powerVandermonde_one_unit_complex_witness`: concrete `3 × 2` and `1 × 2` complex
  witnesses and sharpness counterexamples for node injectivity and height `K ≤ L`, plus a `4 × 1`
  unit-circle witness.

## References

* Juha Park, Ian P. Roberts, Wonjae Shin, *Beyond Beam Sweeping: One-Shot Satellite Acquisition
  with Doppler-Aware Rainbow Beamforming*, arXiv:2512.22828 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

/-! ### 1. Definition and leading square minor -/

section CommRing

/-- The `L × K` rectangular power Vandermonde matrix over a commutative ring `R` associated with
nodes `z : Fin K → R`, whose `(ℓ, k)` entry is `z k ^ (ℓ : ℕ)`. -/
def powerVandermonde {R : Type*} [CommRing R] (L : ℕ) {K : ℕ} (z : Fin K → R) :
    Matrix (Fin L) (Fin K) R :=
  Matrix.of fun (ℓ : Fin L) (k : Fin K) ↦ z k ^ (ℓ : ℕ)

/-- Definitional equation for `Matrix.powerVandermonde`. -/
theorem powerVandermonde_def {R : Type*} [CommRing R] (L : ℕ) {K : ℕ} (z : Fin K → R) :
    powerVandermonde L z = Matrix.of fun (ℓ : Fin L) (k : Fin K) ↦ z k ^ (ℓ : ℕ) :=
  rfl

/-- Entrywise evaluation of `Matrix.powerVandermonde`. -/
@[simp, grind =]
theorem powerVandermonde_apply {R : Type*} [CommRing R] (L : ℕ) {K : ℕ} (z : Fin K → R)
    (ℓ : Fin L) (k : Fin K) :
    powerVandermonde L z ℓ k = z k ^ (ℓ : ℕ) :=
  rfl

/-- For `L = K`, the transpose of `powerVandermonde K z` equals `vandermonde z`. -/
theorem powerVandermonde_transpose_self {R : Type*} [CommRing R] {K : ℕ} (z : Fin K → R) :
    (powerVandermonde K z)ᵀ = vandermonde z := by
  ext i j
  rfl

/-- For `K ≤ L`, restricting `powerVandermonde L z` to its first `K` rows yields
`(vandermonde z)ᵀ`. -/
theorem submatrix_powerVandermonde_castLE {R : Type*} [CommRing R] {L K : ℕ} (hKL : K ≤ L)
    (z : Fin K → R) :
    (powerVandermonde L z).submatrix (Fin.castLE hKL) id = (vandermonde z)ᵀ := by
  ext i j
  simp

/-- For `K ≤ L`, the leading `K × K` submatrix of `powerVandermonde L z` has determinant equal to
`(vandermonde z).det`. -/
theorem det_submatrix_powerVandermonde {R : Type*} [CommRing R] {L K : ℕ} (hKL : K ≤ L)
    (z : Fin K → R) :
    ((powerVandermonde L z).submatrix (Fin.castLE hKL) id).det = (vandermonde z).det := by
  rw [submatrix_powerVandermonde_castLE hKL z, det_transpose]

/-- Over an integral domain `R`, if `K ≤ L` and the node map `z : Fin K → R` is injective, then
the leading `K × K` submatrix of `powerVandermonde L z` has nonzero determinant. -/
theorem det_submatrix_powerVandermonde_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {L K : ℕ} (hKL : K ≤ L) {z : Fin K → R} (hz : Function.Injective z) :
    ((powerVandermonde L z).submatrix (Fin.castLE hKL) id).det ≠ 0 := by
  rw [det_submatrix_powerVandermonde hKL z]
  exact det_vandermonde_ne_zero_iff.mpr hz

end CommRing

/-! ### 2. Full column rank and injectivity over a field -/

section Field

/-- Over a field `F`, if `K ≤ L` and `z : Fin K → F` is injective, then the `K` columns of
`powerVandermonde L z` are `F`-linearly independent. -/
theorem linearIndependent_cols_powerVandermonde {F : Type*} [Field F] {L K : ℕ} (hKL : K ≤ L)
    {z : Fin K → F} (hz : Function.Injective z) :
    LinearIndependent F (fun k : Fin K ↦ fun ℓ : Fin L ↦ powerVandermonde L z ℓ k) := by
  change LinearIndependent F (powerVandermonde L z).col
  rw [← Matrix.mulVec_injective_iff]
  intro x y hxy
  refine mulVec_injective_of_det_ne_zero (det_submatrix_powerVandermonde_ne_zero hKL hz) ?_
  ext i
  exact congr_fun hxy (Fin.castLE hKL i)

/-- Over a field `F`, if `K ≤ L` and `z : Fin K → F` is injective, then left multiplication
`(powerVandermonde L z).mulVec` is injective. -/
theorem mulVec_powerVandermonde_injective {F : Type*} [Field F] {L K : ℕ} (hKL : K ≤ L)
    {z : Fin K → F} (hz : Function.Injective z) :
    Function.Injective (powerVandermonde L z).mulVec :=
  Matrix.mulVec_injective_iff.mpr (linearIndependent_cols_powerVandermonde hKL hz)

/-- Over a field `F`, if `K ≤ L` and `z : Fin K → F` is injective, then `powerVandermonde L z`
has full column rank `K`. -/
theorem rank_powerVandermonde {F : Type*} [Field F] {L K : ℕ} (hKL : K ≤ L) {z : Fin K → F}
    (hz : Function.Injective z) :
    (powerVandermonde L z).rank = K := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (mulVec_powerVandermonde_injective hKL hz),
    Module.finrank_fin_fun]

end Field

/-! ### 3. Gram matrix positivity and unit-modulus `K = 1` formulas -/

section RCLike

/-- Entrywise formula for the Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z` over
any commutative star ring. -/
theorem conjTranspose_mul_powerVandermonde_apply {R : Type*} [CommRing R] [StarRing R]
    (L : ℕ) {K : ℕ} (z : Fin K → R) (i j : Fin K) :
    ((powerVandermonde L z)ᴴ * powerVandermonde L z) i j =
      ∑ ℓ : Fin L, (star (z i) * z j) ^ (ℓ : ℕ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, powerVandermonde_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [star_pow, mul_pow]

/-- Over an `RCLike` field `𝕜`, the Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z`
is Hermitian. -/
theorem isHermitian_conjTranspose_mul_powerVandermonde {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) {K : ℕ}
    (z : Fin K → 𝕜) :
    ((powerVandermonde L z)ᴴ * powerVandermonde L z).IsHermitian :=
  isHermitian_conjTranspose_mul_self (powerVandermonde L z)

/-- Over an `RCLike` field `𝕜`, the Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z`
is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_powerVandermonde {𝕜 : Type*} [RCLike 𝕜] (L : ℕ) {K : ℕ}
    (z : Fin K → 𝕜) :
    ((powerVandermonde L z)ᴴ * powerVandermonde L z).PosSemidef :=
  posSemidef_conjTranspose_mul_self (powerVandermonde L z)

/-- Over an `RCLike` field `𝕜`, if `K ≤ L` and `z : Fin K → 𝕜` is injective, then the Gram matrix
`(powerVandermonde L z)ᴴ * powerVandermonde L z` is positive definite. -/
theorem posDef_conjTranspose_mul_powerVandermonde {𝕜 : Type*} [RCLike 𝕜] {L K : ℕ}
    (hKL : K ≤ L) {z : Fin K → 𝕜} (hz : Function.Injective z) :
    ((powerVandermonde L z)ᴴ * powerVandermonde L z).PosDef :=
  PosDef.conjTranspose_mul_self (powerVandermonde L z) (mulVec_powerVandermonde_injective hKL hz)

/-- Over an `RCLike` field `𝕜`, if `K ≤ L` and `z : Fin K → 𝕜` is injective, then the Gram matrix
`(powerVandermonde L z)ᴴ * powerVandermonde L z` has a unit determinant. -/
theorem isUnit_det_conjTranspose_mul_powerVandermonde {𝕜 : Type*} [RCLike 𝕜] {L K : ℕ}
    (hKL : K ≤ L) {z : Fin K → 𝕜} (hz : Function.Injective z) :
    IsUnit ((powerVandermonde L z)ᴴ * powerVandermonde L z).det :=
  (isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_powerVandermonde hKL hz).isUnit

/-- For a single node `z : Fin 1 → 𝕜` of unit modulus `‖z 0‖ = 1` over an `RCLike` field `𝕜`,
the Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z` equals `(L : 𝕜) • 1`. -/
theorem conjTranspose_mul_powerVandermonde_one_unit {𝕜 : Type*} [RCLike 𝕜] (L : ℕ)
    {z : Fin 1 → 𝕜} (hz : ‖z 0‖ = 1) :
    (powerVandermonde L z)ᴴ * powerVandermonde L z = (L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  ext i j
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : j = 0 := Fin.eq_zero j
  have hunit : star (z 0) * z 0 = 1 := by
    rw [RCLike.star_def, RCLike.conj_mul, hz, RCLike.ofReal_one, one_pow]
  rw [conjTranspose_mul_powerVandermonde_apply]
  simp only [hunit, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]

/-- For a single node `z : Fin 1 → 𝕜` of unit modulus `‖z 0‖ = 1` and `0 < L`, the inverse of
the Gram matrix `(powerVandermonde L z)ᴴ * powerVandermonde L z` equals `((L : 𝕜)⁻¹) • 1`. -/
theorem inv_conjTranspose_mul_powerVandermonde_one_unit {𝕜 : Type*} [RCLike 𝕜] {L : ℕ}
    (hL : 0 < L) {z : Fin 1 → 𝕜} (hz : ‖z 0‖ = 1) :
    ((powerVandermonde L z)ᴴ * powerVandermonde L z)⁻¹ =
      ((L : 𝕜)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  rw [conjTranspose_mul_powerVandermonde_one_unit L hz]
  have hL_ne : (L : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hmul :
      ((L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)) *
        (((L : 𝕜)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hL_ne,
      one_smul]
  have hdet := isUnit_det_of_right_inverse hmul
  calc
    ((L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜))⁻¹
      = ((L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = ((L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜))⁻¹ *
          (((L : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)) *
            (((L : 𝕜)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜))) := by rw [hmul]
    _ = ((L : 𝕜)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) :=
          nonsing_inv_mul_cancel_left _ _ hdet

end RCLike

/-! ### 4. Concrete witnesses and sharpness counterexamples -/

section Witnesses

/-- Concrete `3 × 2` complex witness: for distinct nodes `z = ![1, Complex.I]`, the matrix
`powerVandermonde 3 z` has full column rank `2` and a positive definite Gram matrix with unit
determinant. -/
theorem powerVandermonde_three_two_complex_witness :
    let z : Fin 2 → ℂ := ![1, Complex.I]
    (powerVandermonde 3 z).rank = 2 ∧
      ((powerVandermonde 3 z)ᴴ * powerVandermonde 3 z).PosDef ∧
      IsUnit ((powerVandermonde 3 z)ᴴ * powerVandermonde 3 z).det := by
  intro z
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have him := congr_arg Complex.im hij
      norm_num [z] at him
    · have him := congr_arg Complex.im hij
      norm_num [z] at him
    · rfl
  exact ⟨rank_powerVandermonde (by omega : 2 ≤ 3) hz,
    posDef_conjTranspose_mul_powerVandermonde (by omega : 2 ≤ 3) hz,
    isUnit_det_conjTranspose_mul_powerVandermonde (by omega : 2 ≤ 3) hz⟩

/-- Node-injectivity sharpness witness: for `L = 3`, `K = 2`, and repeated nodes `z = ![1, 1]` over
`ℂ`, the leading `2 × 2` minor vanishes and the Gram matrix fails to be positive definite. -/
theorem powerVandermonde_repeated_node_witness :
    let z : Fin 2 → ℂ := ![1, 1]
    ((powerVandermonde 3 z).submatrix (Fin.castLE (by omega : 2 ≤ 3)) id).det = 0 ∧
      ¬ ((powerVandermonde 3 z)ᴴ * powerVandermonde 3 z).PosDef := by
  intro z
  have hdet_sub :
      ((powerVandermonde 3 z).submatrix (Fin.castLE (by omega : 2 ≤ 3)) id).det = 0 := by
    rw [det_submatrix_powerVandermonde (by omega : 2 ≤ 3) z, det_vandermonde_eq_zero_iff]
    exact ⟨0, 1, rfl, by decide⟩
  have hnot_pd : ¬ ((powerVandermonde 3 z)ᴴ * powerVandermonde 3 z).PosDef := by
    intro hpd
    have hinj := hpd.mulVec_injective
    have hv : ((powerVandermonde 3 z)ᴴ * powerVandermonde 3 z) *ᵥ (![1, -1] : Fin 2 → ℂ) = 0 := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, conjTranspose_mul_powerVandermonde_apply, z]
    have h0 := hinj (hv.trans (mulVec_zero _).symm)
    have h00 := congr_fun h0 0
    norm_num at h00
  exact ⟨hdet_sub, hnot_pd⟩

/-- Height sharpness witness: for `L = 1 < K = 2` and distinct nodes `z = ![1, Complex.I]` over `ℂ`,
the rank of `powerVandermonde 1 z` is strictly less than `2` and the Gram matrix is not positive
definite. -/
theorem powerVandermonde_short_height_witness :
    let z : Fin 2 → ℂ := ![1, Complex.I]
    (powerVandermonde 1 z).rank < 2 ∧
      ¬ ((powerVandermonde 1 z)ᴴ * powerVandermonde 1 z).PosDef := by
  intro z
  have hrank : (powerVandermonde 1 z).rank < 2 :=
    lt_of_le_of_lt (Matrix.rank_le_height (powerVandermonde 1 z)) (by omega)
  have hnot_pd : ¬ ((powerVandermonde 1 z)ᴴ * powerVandermonde 1 z).PosDef := by
    intro hpd
    have hinj := hpd.mulVec_injective
    have hv : ((powerVandermonde 1 z)ᴴ * powerVandermonde 1 z) *ᵥ (![1, -1] : Fin 2 → ℂ) = 0 := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, conjTranspose_mul_powerVandermonde_apply, z]
    have h0 := hinj (hv.trans (mulVec_zero _).symm)
    have h00 := congr_fun h0 0
    norm_num at h00
  exact ⟨hrank, hnot_pd⟩

/-- Single-node unit-circle witness: for `L = 4`, `K = 1`, and `z = ![Complex.I]` over `ℂ`, the Gram
matrix equals `4 • 1` and its inverse equals `(4⁻¹ : ℂ) • 1`. -/
theorem powerVandermonde_one_unit_complex_witness :
    let z : Fin 1 → ℂ := ![Complex.I]
    (powerVandermonde 4 z)ᴴ * powerVandermonde 4 z =
        (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      ((powerVandermonde 4 z)ᴴ * powerVandermonde 4 z)⁻¹ =
        ((4 : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro z
  have hz : ‖z 0‖ = 1 := by simp [z]
  exact ⟨conjTranspose_mul_powerVandermonde_one_unit 4 hz,
    inv_conjTranspose_mul_powerVandermonde_one_unit (by omega : 0 < 4) hz⟩

end Witnesses

end Matrix
