module

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Carathéodory–Fejér Vandermonde Decomposition of Hermitian Toeplitz Matrices

This module develops the Carathéodory–Fejér Vandermonde representation, noise-plus-Vandermonde
decomposition, and sub-full-rank uniqueness theory for complex positive semidefinite Toeplitz
matrices `T : Matrix (Fin n) (Fin n) ℂ`:

- **First-row Hermitian Toeplitz constructor (`Matrix.toeplitzFromFirstRow`)**: constructs the
  `n × n` Toeplitz matrix with first row `v : Fin n → ℂ` and conjugate-symmetric lower triangle,
  together with entrywise `@[simp, grind =]` formulas, Hermitian characterization, reconstruction
  from `T.IsToeplitz` and `T.IsHermitian`, and leading principal submatrix compression.
- **Steering vectors, unit-circle phase parametrization, and Vandermonde rank**:
  `Matrix.toeplitzSteeringVec n z = fun i ↦ z ^ (i : ℕ)`, rank-1 Toeplitz and PSD identities on
  the unit circle `‖z‖ = 1`, unique phase parametrization `u ↦ Complex.exp (-u * π * I)` on
  `Set.Ico (-1 : ℝ) 1`, full column rank of rectangular Vandermonde matrices for `r ≤ n`
  distinct nodes, `PosDef` for `r = n` positive weights, and non-`PosDef` for `r < n`.
- **Carathéodory–Fejér decomposition and uniqueness**:
  - `Matrix.exists_vandermonde_decomposition_of_not_posDef`: every singular PSD Toeplitz matrix of
    order `n > 0` decomposes into `r < n` positive-weighted rank-1 steering outer products at
    distinct unit-circle nodes.
  - `Matrix.exists_vandermonde_decomposition`: every PSD Toeplitz matrix of order `n > 0`
    decomposes into `r ≤ n` positive-weighted rank-1 steering outer products at distinct
    unit-circle nodes.
  - `Matrix.exists_noise_plus_vandermonde_decomposition`: noise-plus-Vandermonde decomposition
    `T = λ • 1 + ∑_{k < r} p_k • a(z_k) a(z_k)^*` with `0 ≤ λ` and `r < n`.
  - `Matrix.vandermonde_decomposition_unique`: uniqueness up to permutation of nodes and weights
    whenever `r₁ < n` and `r₂ < n`, together with `Fin 2` rank-1, noise-plus-Vandermonde, and
    full-rank non-uniqueness witnesses.

## Main declarations

- `Matrix.toeplitzFromFirstRow`, `Matrix.toeplitzFromFirstRow_def`,
  `Matrix.toeplitzFromFirstRow_apply_le`, `Matrix.toeplitzFromFirstRow_apply_lt`,
  `Matrix.toeplitzFromFirstRow_diag`, `Matrix.isToeplitz_toeplitzFromFirstRow`,
  `Matrix.isHermitian_toeplitzFromFirstRow_iff`,
  `Matrix.eq_toeplitzFromFirstRow_of_isToeplitz_of_isHermitian`,
  `Matrix.toeplitzFromFirstRow_submatrix`.
- `Matrix.toeplitzSteeringVec`, `Matrix.toeplitzSteeringVec_def`,
  `Matrix.toeplitzSteeringVec_apply`, `Matrix.isToeplitz_vecMulVec_toeplitzSteeringVec`,
  `Matrix.vecMulVec_toeplitzSteeringVec_eq_toeplitzFromFirstRow`,
  `Matrix.posSemidef_smul_vecMulVec_toeplitzSteeringVec`,
  `Matrix.isToeplitz_sum_smul_vecMulVec_toeplitzSteeringVec`,
  `Matrix.posSemidef_sum_smul_vecMulVec_toeplitzSteeringVec`.
- `Matrix.norm_exp_neg_pi_mul_I`, `Matrix.injOn_exp_neg_pi_mul_I`,
  `Matrix.existsUnique_mem_Ico_exp_neg_pi_mul_I`.
- `Matrix.vandermonde_mulVec_injective`,
  `Matrix.posDef_sum_vecMulVec_toeplitzSteeringVec_of_card_eq`,
  `Matrix.not_posDef_sum_vecMulVec_toeplitzSteeringVec_of_lt`.
- `Matrix.exists_vandermonde_decomposition_of_not_posDef`,
  `Matrix.exists_vandermonde_decomposition`,
  `Matrix.exists_noise_plus_vandermonde_decomposition`,
  `Matrix.vandermonde_decomposition_unique`.
- `Matrix.vandermonde_rankOne_finTwo_witness`,
  `Matrix.noisePlusVandermonde_identity_finTwo_witness`,
  `Matrix.vandermonde_nonunique_fullRank_finTwo_witness`.

## References

* Rohan R. Pote, Bhaskar D. Rao, *Maximum Likelihood-based Gridless DoA Estimation Using
  Structured Covariance Matrix Recovery and SBL with Grid Refinement*, arXiv:2210.03266 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

open scoped ComplexOrder

/-! ### 1. First-Row Hermitian Toeplitz Constructor and Submatrix Compression -/

section FirstRowToeplitz

/-- Construct an `n × n` complex Toeplitz matrix from its first row `v : Fin n → ℂ` by setting
`(i, j)` to `v (j - i)` for `i ≤ j` and `star (v (i - j))` for `j < i`. -/
def toeplitzFromFirstRow (n : ℕ) (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if h : i ≤ j then v ⟨j.val - i.val, by omega⟩ else star (v ⟨i.val - j.val, by omega⟩)

/-- Definitional expansion of `Matrix.toeplitzFromFirstRow`. -/
theorem toeplitzFromFirstRow_def (n : ℕ) (v : Fin n → ℂ) :
    toeplitzFromFirstRow n v = Matrix.of fun i j ↦
      if h : i ≤ j then v ⟨j.val - i.val, by omega⟩ else star (v ⟨i.val - j.val, by omega⟩) :=
  rfl

/-- Upper-triangular and diagonal entry formula for `Matrix.toeplitzFromFirstRow`. -/
@[simp, grind =]
theorem toeplitzFromFirstRow_apply_le {n : ℕ} (v : Fin n → ℂ) {i j : Fin n} (hij : i ≤ j) :
    toeplitzFromFirstRow n v i j = v ⟨j.val - i.val, by omega⟩ := by
  rw [toeplitzFromFirstRow_def, of_apply]; split_ifs; rfl

/-- Strict lower-triangular entry formula for `Matrix.toeplitzFromFirstRow`. -/
@[simp, grind =]
theorem toeplitzFromFirstRow_apply_lt {n : ℕ} (v : Fin n → ℂ) {i j : Fin n} (hij : j < i) :
    toeplitzFromFirstRow n v i j = star (v ⟨i.val - j.val, by omega⟩) := by
  rw [toeplitzFromFirstRow_def, of_apply]; split_ifs with h
  · exact absurd h (not_le.mpr hij)
  · rfl

/-- Diagonal entry formula for `Matrix.toeplitzFromFirstRow`. -/
theorem toeplitzFromFirstRow_diag {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    toeplitzFromFirstRow n v i i = v ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  rw [toeplitzFromFirstRow_apply_le v le_rfl]; congr 1; exact Fin.ext (Nat.sub_self i.val)

/-- Every matrix constructed by `Matrix.toeplitzFromFirstRow` is Toeplitz. -/
theorem isToeplitz_toeplitzFromFirstRow {n : ℕ} (v : Fin n → ℂ) :
    (toeplitzFromFirstRow n v).IsToeplitz := by
  intro i j i' j' hij; by_cases h : i ≤ j
  · have h' : i' ≤ j' := Fin.le_def.mpr (by omega)
    rw [toeplitzFromFirstRow_apply_le v h, toeplitzFromFirstRow_apply_le v h']
    congr 1; exact Fin.ext (by dsimp; omega)
  · have hlt : j < i := lt_of_not_ge h
    have hlt' : j' < i' := Fin.lt_def.mpr (by omega)
    rw [toeplitzFromFirstRow_apply_lt v hlt, toeplitzFromFirstRow_apply_lt v hlt']
    congr 2; exact Fin.ext (by dsimp; omega)

/-- A matrix `toeplitzFromFirstRow n v` is Hermitian if and only if its `(0, 0)` entry is
self-adjoint (real) whenever `0 < n`. -/
theorem isHermitian_toeplitzFromFirstRow_iff {n : ℕ} (v : Fin n → ℂ) :
    (toeplitzFromFirstRow n v).IsHermitian ↔ ∀ h : 0 < n, star (v ⟨0, h⟩) = v ⟨0, h⟩ := by
  rw [IsHermitian, ← Matrix.ext_iff]; constructor
  · intro hH h; simpa [conjTranspose_apply] using hH ⟨0, h⟩ ⟨0, h⟩
  · intro hv i j; rw [conjTranspose_apply]; rcases lt_trichotomy i j with hij | rfl | hij
    · rw [toeplitzFromFirstRow_apply_lt v hij, toeplitzFromFirstRow_apply_le v hij.le, star_star]
    · simp [hv (Nat.zero_lt_of_lt i.isLt)]
    · rw [toeplitzFromFirstRow_apply_le v hij.le, toeplitzFromFirstRow_apply_lt v hij]

/-- Every Hermitian Toeplitz matrix is reconstructed from its first row by
`Matrix.toeplitzFromFirstRow`. -/
theorem eq_toeplitzFromFirstRow_of_isToeplitz_of_isHermitian {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hH : T.IsHermitian) :
    T = toeplitzFromFirstRow n (fun j ↦ T ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) := by
  ext i j; let z₀ : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩; by_cases hij : i ≤ j
  · rw [toeplitzFromFirstRow_apply_le _ hij]
    exact hT i j z₀ ⟨j.val - i.val, by omega⟩ (by dsimp [z₀]; omega)
  · have hlt : j < i := lt_of_not_ge hij; rw [toeplitzFromFirstRow_apply_lt _ hlt]
    have h1 : T j i = T z₀ ⟨i.val - j.val, by omega⟩ :=
      hT j i z₀ ⟨i.val - j.val, by omega⟩ (by dsimp [z₀]; omega)
    have h2 : star (T j i) = T i j := by
      simpa [conjTranspose_apply] using congrFun (congrFun hH.eq i) j
    rw [← h1, h2]

/-- Leading `m × m` principal submatrix compression of `Matrix.toeplitzFromFirstRow`. -/
theorem toeplitzFromFirstRow_submatrix {m n : ℕ} (hmn : m ≤ n) (v : Fin n → ℂ) :
    (toeplitzFromFirstRow n v).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      toeplitzFromFirstRow m (v ∘ Fin.castLE hmn) := by
  ext i j; rw [submatrix_apply]; by_cases hij : i ≤ j
  · have hij' : Fin.castLE hmn i ≤ Fin.castLE hmn j := hij
    rw [toeplitzFromFirstRow_apply_le _ hij', toeplitzFromFirstRow_apply_le _ hij]; rfl
  · have hlt : j < i := lt_of_not_ge hij
    have hlt' : Fin.castLE hmn j < Fin.castLE hmn i := hlt
    rw [toeplitzFromFirstRow_apply_lt _ hlt', toeplitzFromFirstRow_apply_lt _ hlt]; rfl

end FirstRowToeplitz

/-! ### 2. Steering Vectors, Unit-Circle Phase Parametrization, and Vandermonde Rank -/

section SteeringAndVandermonde

/-- Complex Vandermonde / steering vector `(1, z, z ^ 2, ..., z ^ (n - 1))` of length `n`. -/
def toeplitzSteeringVec (n : ℕ) (z : ℂ) : Fin n → ℂ := fun i ↦ z ^ (i : ℕ)

/-- Definitional expansion of `Matrix.toeplitzSteeringVec`. -/
theorem toeplitzSteeringVec_def (n : ℕ) (z : ℂ) :
    toeplitzSteeringVec n z = fun i : Fin n ↦ z ^ (i : ℕ) := rfl

/-- Entrywise evaluation of `Matrix.toeplitzSteeringVec`. -/
@[simp, grind =]
theorem toeplitzSteeringVec_apply (n : ℕ) (z : ℂ) (i : Fin n) :
    toeplitzSteeringVec n z i = z ^ (i : ℕ) := rfl

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

/-- When `‖z‖ = 1`, the rank-1 outer product `a(z) a(z)^*` equals the Toeplitz matrix with first
row `j ↦ (star z) ^ j`. -/
theorem vecMulVec_toeplitzSteeringVec_eq_toeplitzFromFirstRow {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    vecMulVec (toeplitzSteeringVec n z) (star (toeplitzSteeringVec n z)) =
      toeplitzFromFirstRow n (fun j ↦ (star z) ^ (j : ℕ)) := by
  have hzz : z * star z = 1 := mul_star_eq_one_of_norm_eq_one hz; ext i j
  rw [vecMulVec_apply, toeplitzSteeringVec_apply, Pi.star_apply, toeplitzSteeringVec_apply,
    star_pow]
  by_cases hij : i ≤ j
  · rw [toeplitzFromFirstRow_apply_le (v := fun k : Fin n ↦ (star z) ^ (k : ℕ)) hij]
    have hj : j.val = i.val + (j.val - i.val) := (Nat.add_sub_cancel' hij).symm
    conv_lhs => rw [hj, pow_add, ← mul_assoc, ← mul_pow, hzz, one_pow, one_mul]
  · have hlt : j < i := lt_of_not_ge hij
    rw [toeplitzFromFirstRow_apply_lt (v := fun k : Fin n ↦ (star z) ^ (k : ℕ)) hlt,
      star_pow, star_star]
    have hi : i.val = j.val + (i.val - j.val) := (Nat.add_sub_cancel' hlt.le).symm
    conv_lhs => rw [hi, pow_add, mul_right_comm, ← mul_pow, hzz, one_pow, one_mul]

/-- When `‖z‖ = 1`, the rank-1 outer product `a(z) a(z)^*` is Toeplitz. -/
theorem isToeplitz_vecMulVec_toeplitzSteeringVec {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    (vecMulVec (toeplitzSteeringVec n z) (star (toeplitzSteeringVec n z))).IsToeplitz := by
  rw [vecMulVec_toeplitzSteeringVec_eq_toeplitzFromFirstRow hz]
  exact isToeplitz_toeplitzFromFirstRow _

/-- For `0 ≤ p`, `p • a(z) a(z)^*` is positive semidefinite. -/
theorem posSemidef_smul_vecMulVec_toeplitzSteeringVec {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (z : ℂ) :
    ((p : ℂ) • vecMulVec (toeplitzSteeringVec n z)
      (star (toeplitzSteeringVec n z))).PosSemidef := by
  simpa [Complex.real_smul] using (posSemidef_vecMulVec_self_star (toeplitzSteeringVec n z)).smul hp

private lemma isToeplitz_sum_smul_vecMulVec_complex {n r : ℕ} (p : Fin r → ℂ)
    {z : Fin r → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    (∑ k : Fin r, p k • vecMulVec (toeplitzSteeringVec n (z k))
      (star (toeplitzSteeringVec n (z k)))).IsToeplitz := by
  classical
  refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.IsToeplitz)
    (fun _ _ hA hB ↦ hA.add hB) isToeplitz_zero fun k _ ↦ ?_
  exact (isToeplitz_vecMulVec_toeplitzSteeringVec (hz k)).smul (p k)

/-- Any real linear combination of rank-1 outer products `a(z_k) a(z_k)^*` with `‖z_k‖ = 1` is
Toeplitz. -/
theorem isToeplitz_sum_smul_vecMulVec_toeplitzSteeringVec {n r : ℕ} (p : Fin r → ℝ)
    {z : Fin r → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    (∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
      (star (toeplitzSteeringVec n (z k)))).IsToeplitz :=
  isToeplitz_sum_smul_vecMulVec_complex (fun k ↦ (p k : ℂ)) hz

/-- Any nonnegative real linear combination of rank-1 outer products `a(z_k) a(z_k)^*` is positive
semidefinite. -/
theorem posSemidef_sum_smul_vecMulVec_toeplitzSteeringVec {n r : ℕ} {p : Fin r → ℝ}
    (hp : ∀ k, 0 ≤ p k) (z : Fin r → ℂ) :
    (∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
      (star (toeplitzSteeringVec n (z k)))).PosSemidef :=
  posSemidef_sum Finset.univ fun k _ ↦ posSemidef_smul_vecMulVec_toeplitzSteeringVec (hp k) (z k)

/-- Every point `exp (-u * π * I)` lies on the complex unit circle. -/
theorem norm_exp_neg_pi_mul_I (u : ℝ) :
    ‖Complex.exp (-(u : ℂ) * Real.pi * Complex.I)‖ = 1 := by
  have h : -(u : ℂ) * Real.pi * Complex.I = ((-u * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (-u * Real.pi)

/-- The unit-circle parametrization `u ↦ exp (-u * π * I)` is injective on `Set.Ico (-1 : ℝ) 1`. -/
theorem injOn_exp_neg_pi_mul_I :
    Set.InjOn (fun u : ℝ ↦ Complex.exp (-(u : ℂ) * Real.pi * Complex.I))
      (Set.Ico (-1 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hexp
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero,
    zero_add] at him
  have hm_real : (m : ℝ) = (u₂ - u₁) / 2 := by
    have hmul : (u₂ - u₁) * Real.pi = (2 * (m : ℝ)) * Real.pi := by linarith
    have hdiv := mul_right_cancel₀ Real.pi_ne_zero hmul; linarith
  have hm_int_gt : (-1 : ℤ) < m :=
    by exact_mod_cast (by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2] : (-1 : ℝ) < m)
  have hm_int_lt : m < (1 : ℤ) :=
    by exact_mod_cast (by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2] : (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  subst hm0; simp only [Int.cast_zero] at hm_real; linarith

private lemma exp_neg_arg_div_pi_eq {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (-((-Complex.arg z / Real.pi : ℝ) : ℂ) * Real.pi * Complex.I) = z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : -((-Complex.arg z / Real.pi : ℝ) : ℂ) * Real.pi * Complex.I =
      (Complex.arg z : ℂ) * Complex.I := by push_cast; field_simp [hpi]
  rw [harg]
  have hnorm := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at hnorm

/-- Every `z : ℂ` with `‖z‖ = 1` admits a unique normalized phase `u ∈ Set.Ico (-1 : ℝ) 1` such
that `Complex.exp (-u * π * I) = z`. -/
theorem existsUnique_mem_Ico_exp_neg_pi_mul_I {z : ℂ} (hz : ‖z‖ = 1) :
    ∃! u : ℝ, u ∈ Set.Ico (-1 : ℝ) 1 ∧
      Complex.exp (-(u : ℂ) * Real.pi * Complex.I) = z := by
  refine ⟨-Complex.arg z / Real.pi, ⟨⟨?_, ?_⟩, exp_neg_arg_div_pi_eq hz⟩,
    fun u' ⟨hu', hexp'⟩ ↦ ?_⟩
  · rw [le_div_iff₀ Real.pi_pos]; linarith [Complex.arg_le_pi z]
  · rw [div_lt_one Real.pi_pos]; linarith [Complex.neg_pi_lt_arg z]
  · refine injOn_exp_neg_pi_mul_I hu' ⟨?_, ?_⟩ ?_
    · rw [le_div_iff₀ Real.pi_pos]; linarith [Complex.arg_le_pi z]
    · rw [div_lt_one Real.pi_pos]; linarith [Complex.neg_pi_lt_arg z]
    · dsimp only; rw [hexp', exp_neg_arg_div_pi_eq hz]

private def steeringMatrix (n r : ℕ) (z : Fin r → ℂ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun i k ↦ z k ^ (i : ℕ)

private lemma steeringMatrix_submatrix_castLE {n r : ℕ} (hr : r ≤ n) (z : Fin r → ℂ) :
    (steeringMatrix n r z).submatrix (Fin.castLE hr) id = (Matrix.vandermonde z)ᵀ := by
  ext i k; simp [steeringMatrix]

private lemma sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose (n r : ℕ)
    (p : Fin r → ℂ) (z : Fin r → ℂ) :
    ∑ k : Fin r, p k • vecMulVec (toeplitzSteeringVec n (z k))
        (star (toeplitzSteeringVec n (z k))) =
      steeringMatrix n r z * Matrix.diagonal p * (steeringMatrix n r z)ᴴ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, toeplitzSteeringVec_apply,
    Pi.star_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
    steeringMatrix, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- For `r ≤ n` and injective nodes `z : Fin r → ℂ`, the `n × r` Vandermonde matrix has full
column rank (injective `mulVec`). -/
theorem vandermonde_mulVec_injective {n r : ℕ} (hr : r ≤ n) {z : Fin r → ℂ}
    (hz : Function.Injective z) :
    Function.Injective
      (fun c : Fin r → ℂ ↦ (Matrix.of fun (i : Fin n) (k : Fin r) ↦ z k ^ (i : ℕ)) *ᵥ c) := by
  change Function.Injective (steeringMatrix n r z).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hsub : (Matrix.vandermonde z)ᵀ *ᵥ c = 0 := by
    rw [← steeringMatrix_submatrix_castLE hr z]
    ext i; simpa [mulVec, submatrix_apply, dotProduct] using congrFun hc (Fin.castLE hr i)
  have hdet : ((Matrix.vandermonde z)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hunit : IsUnit (Matrix.vandermonde z)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  exact (Matrix.mulVec_injective_of_isUnit hunit).eq_iff.mp (by simpa using hsub)

/-- When `r = n`, all weights `p k` are strictly positive, and `z` is injective, the Vandermonde
sum is positive definite. -/
theorem posDef_sum_vecMulVec_toeplitzSteeringVec_of_card_eq {n r : ℕ} (hr : r = n)
    {p : Fin r → ℝ} (hp : ∀ k, 0 < p k) {z : Fin r → ℂ} (hz : Function.Injective z) :
    (∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
      (star (toeplitzSteeringVec n (z k)))).PosDef := by
  subst hr
  rw [sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose]
  have hD : (Matrix.diagonal (fun k : Fin r ↦ (p k : ℂ))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun k ↦ by simpa [Complex.lt_def] using hp k
  have hV_inj : Function.Injective (steeringMatrix r r z).vecMul := by
    have hV_eq : (steeringMatrix r r z)ᵀ = Matrix.vandermonde z := by
      ext k i; simp [steeringMatrix]
    have hdet : (steeringMatrix r r z).det ≠ 0 := by
      rw [← Matrix.det_transpose, hV_eq]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
    rw [Matrix.vecMul_injective_iff_isUnit]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  exact hD.mul_mul_conjTranspose_same hV_inj

/-- Any Vandermonde sum with `r < n` terms has rank at most `r < n` and is therefore never
positive definite. -/
theorem not_posDef_sum_vecMulVec_toeplitzSteeringVec_of_lt {n r : ℕ} (hr : r < n)
    (p : Fin r → ℝ) (z : Fin r → ℂ) :
    ¬ (∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
      (star (toeplitzSteeringVec n (z k)))).PosDef := by
  rw [sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose]
  intro hPD
  have hker_ne : LinearMap.ker (steeringMatrix n r z)ᴴ.mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (steeringMatrix n r z)ᴴ.mulVecLin :=
      LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_mem
  have hmul : (steeringMatrix n r z * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
      (steeringMatrix n r z)ᴴ) *ᵥ x = 0 := by
    rw [← mulVec_mulVec, hx_mem, mulVec_zero]
  have hpos := hPD.dotProduct_mulVec_pos hx_ne
  rw [hmul, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

end SteeringAndVandermonde

/-! ### 3. Carathéodory–Fejér Vandermonde Decomposition and Uniqueness -/

section CaratheodoryFejer

private lemma fin_snoc_cases {n : ℕ} {P : Fin (n + 1) → Prop}
    (hlast : P (Fin.last n)) (hcast : ∀ j : Fin n, P (Fin.castSucc j)) :
    ∀ k : Fin (n + 1), P k := fun k ↦ by
  by_cases hk : k = Fin.last n
  · subst hk; exact hlast
  · obtain ⟨j, rfl⟩ : ∃ j : Fin n, Fin.castSucc j = k :=
      ⟨⟨k.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (Fin.val_ne_of_ne hk)⟩, Fin.ext rfl⟩
    exact hcast j

private lemma fin_cons_cases {n : ℕ} {P : Fin (n + 1) → Prop}
    (hzero : P 0) (hsucc : ∀ j : Fin n, P j.succ) :
    ∀ k : Fin (n + 1), P k := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; exact hzero
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.succ = k :=
      ⟨⟨k.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    exact hsucc j

private lemma mulVec_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) (v : n → ℂ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rcases hM with ⟨u, rfl⟩; simp

private lemma star_dotProduct_mulVec_im_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 :=
  Complex.conj_eq_iff_im.mp (hM.star_dotProduct_mulVec_comm x x)

private lemma sum_fin_eq_sum_castLE {m k : ℕ} (hmk : m ≤ k) (f : Fin k → ℂ)
    (hf : ∀ i : Fin k, m ≤ i.val → f i = 0) :
    ∑ i : Fin k, f i = ∑ j : Fin m, f (Fin.castLE hmk j) := by
  rw [← Finset.sum_image (f := f) (g := Fin.castLE hmk) (fun a _ b _ h ↦ Fin.castLE_inj.mp h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  refine hf i ?_
  by_contra hlt
  exact hi (Finset.mem_image.mpr ⟨⟨i.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma poly_from_vec_coeff {m : ℕ} (c : Fin m → ℂ) :
    (∀ j : Fin m, (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j.val = c j) ∧
    (∀ k : ℕ, m ≤ k →
      (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val).coeff k = 0) := by
  constructor
  · intro j
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Fin.val_ne_of_ne (Ne.symm hi)]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro k hk
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.val := by omega
    simp [hne]

private lemma poly_eq_finsetSum_of_natDegree_lt {m : ℕ} {Q : Polynomial ℂ} (hQ : Q.natDegree < m) :
    Q = ∑ j : Fin m, Polynomial.C (Q.coeff j.val) * Polynomial.X ^ j.val := by
  ext k; by_cases hk : k < m
  · exact ((poly_from_vec_coeff (fun j : Fin m ↦ Q.coeff j.val)).1 ⟨k, hk⟩).symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact ((poly_from_vec_coeff (fun j : Fin m ↦ Q.coeff j.val)).2 k (by omega)).symm

private lemma poly_factor_vec {r : ℕ} (c : Fin (r + 1) → ℂ) {z : ℂ} {Q : Polynomial ℂ}
    (hPQ : (∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val) =
      (Polynomial.X - Polynomial.C z) * Q)
    (hQ_deg : Q.natDegree < r) :
    let q : Fin r → ℂ := fun j ↦ Q.coeff j.val
    c = Fin.cons 0 q - z • Fin.snoc q 0 := by
  intro q; have hP_coeff := (poly_from_vec_coeff c).1; ext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hP_coeff j, hPQ, sub_mul,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  induction j using fin_cons_cases with
  | hzero =>
    simp only [Fin.val_zero, Polynomial.coeff_X_mul_zero, Fin.cons_zero, zero_sub]
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hQ_deg
    have h1 : (0 : Fin (r + 1)) = Fin.castSucc ⟨0, hr⟩ := Fin.ext rfl
    rw [h1, Fin.snoc_castSucc]
  | hsucc m =>
    simp only [Fin.val_succ, Polynomial.coeff_X_mul, Fin.cons_succ]; congr 1
    by_cases hm : m.val + 1 < r
    · have hcast : m.succ = Fin.castSucc ⟨m.val + 1, hm⟩ := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hlast : m.succ = Fin.last r := Fin.ext (by dsimp; omega)
      have hQ0 : Q.coeff (m.val + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hlast, Fin.snoc_last, hQ0]

private lemma dotProduct_snoc_snoc_zero {r : ℕ} (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (a b : Fin r → ℂ) :
    star (Fin.snoc a 0) ⬝ᵥ (T *ᵥ Fin.snoc b 0) =
      star a ⬝ᵥ ((T.submatrix Fin.castSucc Fin.castSucc) *ᵥ b) := by
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply]
  rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, star_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_castSucc]; simp

private lemma dotProduct_cons_cons_zero {r : ℕ} (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hT : T.IsToeplitz) (a b : Fin r → ℂ) :
    star (Fin.cons 0 a) ⬝ᵥ (T *ᵥ Fin.cons 0 b) =
      star a ⬝ᵥ ((T.submatrix Fin.castSucc Fin.castSucc) *ᵥ b) := by
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply]
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, star_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
  congr 1; refine Finset.sum_congr rfl fun (j : Fin r) _ ↦ ?_
  rw [hT i.succ j.succ i.castSucc j.castSucc (by dsimp; omega)]

private lemma snoc_cons_zero_eq {r : ℕ} (w : Fin r → ℂ) :
    (Fin.snoc (Fin.cons (0 : ℂ) w) (0 : ℂ) : Fin ((r + 1) + 1) → ℂ) =
      Fin.cons (0 : ℂ) (Fin.snoc w (0 : ℂ)) := by
  ext i; induction i using fin_snoc_cases with
  | hlast => simp
  | hcast j =>
    rw [Fin.snoc_castSucc]; induction j using fin_cons_cases with
    | hzero => simp
    | hsucc k => rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

private lemma root_kernel_poly_norm_and_simple {r : ℕ}
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hT : T.IsToeplitz) (hH : T.IsHermitian)
    (hTr_PD : (T.submatrix Fin.castSucc Fin.castSucc).PosDef)
    {c : Fin (r + 1) → ℂ} (hc : T *ᵥ c = 0) (hc_last : c (Fin.last r) ≠ 0) :
    let P : Polynomial ℂ := ∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
    P.natDegree = r ∧ P.roots.Nodup ∧ ∀ z ∈ P.roots, ‖z‖ = 1 := by
  intro P
  have hP_deg : P.natDegree = r := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        (fun k hk ↦ (poly_from_vec_coeff c).2 k (Nat.succ_le_of_lt hk))) ?_
    rw [← Fin.val_last r, (poly_from_vec_coeff c).1 (Fin.last r)]; exact hc_last
  have hP_ne : P ≠ 0 := by
    intro h0; have hcoeff : P.coeff (Fin.last r).val = c (Fin.last r) :=
      (poly_from_vec_coeff c).1 (Fin.last r)
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact hc_last hcoeff.symm
  have hnorm : ∀ z ∈ P.roots, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP_ne).mp hz)
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP_ne)
    have hdeg_sum : P.natDegree = (Polynomial.X - Polynomial.C z).natDegree + Q.natDegree :=
      hPQ ▸ Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ_ne
    rw [hP_deg, Polynomial.natDegree_X_sub_C] at hdeg_sum
    have hQ_deg : Q.natDegree < r := by omega
    let q : Fin r → ℂ := fun j ↦ Q.coeff j.val
    have hq_ne : q ≠ 0 := by
      intro hq0; have hQ0 : Q.coeff Q.natDegree = 0 := by
        change q ⟨Q.natDegree, hQ_deg⟩ = 0; rw [hq0, Pi.zero_apply]
      exact (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hQ0
    have hc_eq : c = Fin.cons 0 q - z • Fin.snoc q 0 := poly_factor_vec c hPQ hQ_deg
    let q_lo : Fin (r + 1) → ℂ := Fin.snoc q 0
    let q_hi : Fin (r + 1) → ℂ := Fin.cons 0 q
    have hmul_eq : T *ᵥ q_hi = z • (T *ᵥ q_lo) := by
      have h0 : T *ᵥ (q_hi - z • q_lo) = 0 := hc_eq ▸ hc
      rwa [mulVec_sub, mulVec_smul, sub_eq_zero] at h0
    let α : ℂ := star q ⬝ᵥ ((T.submatrix Fin.castSucc Fin.castSucc) *ᵥ q)
    have hlo : star q_lo ⬝ᵥ (T *ᵥ q_lo) = α := dotProduct_snoc_snoc_zero T q q
    have hhi : star q_hi ⬝ᵥ (T *ᵥ q_hi) = α := dotProduct_cons_cons_zero T hT q q
    have hα_pos : 0 < Complex.re α := hTr_PD.re_dotProduct_pos hq_ne
    have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_pos
    have hα_star : star α = α := hTr_PD.isHermitian.star_dotProduct_mulVec_comm q q
    have h1 : α = z * (star q_hi ⬝ᵥ (T *ᵥ q_lo)) := by
      rw [← hhi, hmul_eq, dotProduct_smul, smul_eq_mul]
    have h2 : star q_lo ⬝ᵥ (T *ᵥ q_hi) = z * α := by
      rw [hmul_eq, dotProduct_smul, smul_eq_mul, hlo]
    have h3 : star q_hi ⬝ᵥ (T *ᵥ q_lo) = star z * α := by
      rw [← hH.star_dotProduct_mulVec_comm q_lo q_hi, h2, star_mul, hα_star, mul_comm]
    have hzz : z * star z = 1 := by
      have hmul : α = (z * star z) * α := by
        calc α = z * (star q_hi ⬝ᵥ (T *ᵥ q_lo)) := h1
          _ = z * (star z * α) := by rw [h3]
          _ = (z * star z) * α := (mul_assoc z (star z) α).symm
      have hmul' := congrArg (· * α⁻¹) hmul
      rw [mul_assoc, mul_inv_cancel₀ hα_ne, mul_one] at hmul'
      exact hmul'.symm
    have hsq : ‖z‖ ^ 2 = 1 := by
      have hc : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hzz,
          Complex.ofReal_one]
      exact Complex.ofReal_inj.mp hc
    nlinarith [norm_nonneg z]
  refine ⟨hP_deg, Multiset.nodup_iff_count_le_one.mpr fun z ↦ ?_, hnorm⟩
  by_contra hgt
  have hz_mem : z ∈ P.roots := Multiset.count_pos.mp (by omega)
  have hzz : z * star z = 1 := mul_star_eq_one_of_norm_eq_one (hnorm z hz_mem)
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP_ne).mp hz_mem)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP_ne)
  have hroots_mul : P.roots = (Polynomial.X - Polynomial.C z).roots + Q.roots := by
    rw [hPQ]; exact Polynomial.roots_mul (hPQ ▸ hP_ne)
  have hz_Q : z ∈ Q.roots := by
    have hcnt := congrArg (Multiset.count z) hroots_mul
    rw [Multiset.count_add, Polynomial.roots_X_sub_C, Multiset.count_singleton_self] at hcnt
    exact Multiset.count_pos.mp (by omega)
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hQ_ne).mp hz_Q)
  have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hQ_ne)
  have hdeg1 : P.natDegree = 1 + Q.natDegree := by
    rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ_ne,
      Polynomial.natDegree_X_sub_C]
  have hdeg2 : Q.natDegree = 1 + R.natDegree := by
    rw [hQR, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hR_ne,
      Polynomial.natDegree_X_sub_C]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨R.natDegree, by omega⟩
  have hQ_deg : Q.natDegree < r' + 2 := by omega
  have hR_deg : R.natDegree < r' + 1 := by omega
  let q : Fin (r' + 2) → ℂ := fun j ↦ Q.coeff j.val
  let w : Fin (r' + 1) → ℂ := fun j ↦ R.coeff j.val
  have hq_ne : q ≠ 0 := by
    intro hq0; have hQ0 : Q.coeff Q.natDegree = 0 := by
      change q ⟨Q.natDegree, hQ_deg⟩ = 0; rw [hq0, Pi.zero_apply]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) hQ0
  have hc_eq : c = Fin.cons 0 q - z • Fin.snoc q 0 := poly_factor_vec c hPQ hQ_deg
  have hQ_sum : (∑ j : Fin (r' + 2), Polynomial.C (q j) * Polynomial.X ^ j.val) =
      (Polynomial.X - Polynomial.C z) * R :=
    (poly_eq_finsetSum_of_natDegree_lt hQ_deg).symm.trans hQR
  have hq_eq : q = Fin.cons 0 w - z • Fin.snoc w 0 := poly_factor_vec q hQ_sum hR_deg
  let u₀ : Fin ((r' + 2) + 1) → ℂ := Fin.snoc (Fin.snoc w 0) 0
  let u₁ : Fin ((r' + 2) + 1) → ℂ := Fin.cons 0 (Fin.snoc w 0)
  let u₂ : Fin ((r' + 2) + 1) → ℂ := Fin.cons 0 (Fin.cons 0 w)
  have hu₁_alt : u₁ = Fin.snoc (Fin.cons 0 w) 0 := (snoc_cons_zero_eq w).symm
  have hq_lo : Fin.snoc q 0 = u₁ - z • u₀ := by
    ext i; induction i using fin_snoc_cases with
    | hlast => simp [u₀, u₁]
    | hcast j =>
      rw [Fin.snoc_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq_eq]
      induction j using fin_cons_cases with
      | hzero => simp [u₀, u₁]
      | hsucc k =>
        dsimp [u₀, u₁]
        rw [Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ k,
          Fin.snoc_castSucc]
  have hq_hi : Fin.cons 0 q = u₂ - z • u₁ := by
    ext i; induction i using fin_cons_cases with
    | hzero => simp [u₁, u₂]
    | hsucc j => simp [u₁, u₂, hq_eq]
  have hmul_eq : T *ᵥ (u₂ - z • u₁) = z • (T *ᵥ (u₁ - z • u₀)) := by
    rw [← hq_hi, ← hq_lo]; have h0 : T *ᵥ (Fin.cons 0 q - z • Fin.snoc q 0) = 0 := hc_eq ▸ hc
    rwa [mulVec_sub, mulVec_smul, sub_eq_zero] at h0
  let γ : ℂ := star u₁ ⬝ᵥ (T *ᵥ u₁)
  let β : ℂ := star u₀ ⬝ᵥ (T *ᵥ u₁)
  have hu₀u₀ : star u₀ ⬝ᵥ (T *ᵥ u₀) = γ := by
    dsimp only [γ, u₀, u₁]; rw [dotProduct_snoc_snoc_zero, dotProduct_cons_cons_zero T hT]
  have hu₁u₂ : star u₁ ⬝ᵥ (T *ᵥ u₂) = β := by
    dsimp only [β, u₀, u₂]
    conv_lhs => rw [dotProduct_cons_cons_zero T hT (Fin.snoc w 0) (Fin.cons 0 w)]
    conv_rhs => rw [hu₁_alt, dotProduct_snoc_snoc_zero T (Fin.snoc w 0) (Fin.cons 0 w)]
  have hu₁u₀ : star u₁ ⬝ᵥ (T *ᵥ u₀) = star β := (hH.star_dotProduct_mulVec_comm u₀ u₁).symm
  have hrel : β - z * γ = z * (γ - z * star β) := by
    have hdot := congrArg (star u₁ ⬝ᵥ ·) hmul_eq
    simpa [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hu₁u₂, hu₁u₀, γ] using hdot
  have hcancel : star z * β + z * star β = 2 * γ := by
    have hmul := congrArg (star z * ·) hrel
    have h1 : star z * (β - z * γ) = star z * β - γ := by
      calc star z * (β - z * γ) = star z * β - (z * star z) * γ := by ring
        _ = star z * β - γ := by rw [hzz, one_mul]
    have h2 : star z * (z * (γ - z * star β)) = γ - z * star β := by
      calc star z * (z * (γ - z * star β)) = (z * star z) * (γ - z * star β) := by ring
        _ = γ - z * star β := by rw [hzz, one_mul]
    rw [h1, h2] at hmul; linear_combination hmul
  have hzero : star (Fin.snoc q 0) ⬝ᵥ (T *ᵥ Fin.snoc q 0) = 0 := by
    rw [hq_lo]
    calc star (u₁ - z • u₀) ⬝ᵥ (T *ᵥ (u₁ - z • u₀))
        = (star u₁ - star z • star u₀) ⬝ᵥ (T *ᵥ u₁ - z • (T *ᵥ u₀)) := by
          rw [star_sub, star_smul, mulVec_sub, mulVec_smul]
      _ = star u₁ ⬝ᵥ (T *ᵥ u₁) - z * (star u₁ ⬝ᵥ (T *ᵥ u₀)) -
            star z * (star u₀ ⬝ᵥ (T *ᵥ u₁)) + (z * star z) * (star u₀ ⬝ᵥ (T *ᵥ u₀)) := by
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]; ring
      _ = 2 * γ - (star z * β + z * star β) := by rw [hu₁u₀, hu₀u₀, hzz]; ring
      _ = 0 := by rw [hcancel, sub_self]
  rw [dotProduct_snoc_snoc_zero] at hzero
  have hpos := hTr_PD.re_dotProduct_pos hq_ne
  rw [hzero, map_zero] at hpos; exact lt_irrefl 0 hpos

private lemma eq_zero_of_isToeplitz_of_lower_zero_of_mulVec_eq_zero {r : ℕ}
    {E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hE_toep : E.IsToeplitz)
    (hE_lower : ∀ i j : Fin (r + 1), j ≤ i → E i j = 0)
    {c : Fin (r + 1) → ℂ} (hEc : E *ᵥ c = 0) (hc_last : c (Fin.last r) ≠ 0) :
    E = 0 := by
  have hdiag : ∀ d : ℕ, ∀ i j : Fin (r + 1), j.val - i.val = d → E i j = 0 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij; by_cases hle : j ≤ i
      · exact hE_lower i j hle
      · have hlt : i < j := lt_of_not_ge hle
        have hd_pos : 0 < d := by omega
        have hd_le : d ≤ r := by omega
        let i₀ : Fin (r + 1) := ⟨r - d, by omega⟩; let j₀ : Fin (r + 1) := Fin.last r
        have hE_eq : E i j = E i₀ j₀ := hE_toep i j i₀ j₀ (by dsimp [i₀, j₀]; omega)
        have hrow : (E *ᵥ c) i₀ = 0 := congrFun hEc i₀; rw [mulVec, dotProduct] at hrow
        have hsingle : ∑ k : Fin (r + 1), E i₀ k * c k = E i₀ j₀ * c j₀ := by
          refine Finset.sum_eq_single j₀ (fun k _ hk ↦ ?_)
            (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)
          by_cases hk_le : k ≤ i₀
          · rw [hE_lower i₀ k hk_le, zero_mul]
          · have hk_lt : i₀ < k := lt_of_not_ge hk_le
            have hk_ne : k.val ≠ r := fun hkr ↦ hk (Fin.ext hkr)
            have hkd_lt : k.val - i₀.val < d := by dsimp [i₀]; omega
            rw [ih (k.val - i₀.val) hkd_lt i₀ k rfl, zero_mul]
        rw [hsingle, mul_eq_zero] at hrow
        rcases hrow with hE0 | hc0
        · exact hE_eq.trans hE0
        · exact absurd hc0 hc_last
  ext i j; exact hdiag (j.val - i.val) i j rfl

private lemma vandermonde_submatrix_decomp {r : ℕ}
    {Tm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hTm_toep : Tm.IsToeplitz)
    (hTm_psd : Tm.PosSemidef) (hTr_PD : (Tm.submatrix Fin.castSucc Fin.castSucc).PosDef)
    {c : Fin (r + 1) → ℂ} (hc_mul : Tm *ᵥ c = 0)
    (hc_zero : c 0 ≠ 0) (hc_last : c (Fin.last r) ≠ 0) :
    ∃ (p : Fin r → ℝ) (w : Fin r → ℂ),
      (∀ k, 0 < p k) ∧ Function.Injective w ∧ (∀ k, ‖w k‖ = 1) ∧
      (∀ k,
        (∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).eval (star (w k)) = 0) ∧
      Tm = ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec (r + 1) (w k))
        (star (toeplitzSteeringVec (r + 1) (w k))) := by
  classical
  let Tr : Matrix (Fin r) (Fin r) ℂ := Tm.submatrix Fin.castSucc Fin.castSucc
  let P : Polynomial ℂ := ∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  obtain ⟨hP_deg, hP_nodup, hP_norm⟩ :=
    root_kernel_poly_norm_and_simple hTm_toep hTm_psd.isHermitian hTr_PD hc_mul hc_last
  have hP_ne : P ≠ 0 := by
    intro h0; have hcoeff : P.coeff (Fin.last r).val = c (Fin.last r) :=
      (poly_from_vec_coeff c).1 (Fin.last r)
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact hc_last hcoeff.symm
  have hP_card : P.roots.toFinset.card = r := by
    rw [Multiset.toFinset_card_of_nodup hP_nodup,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hP_deg]
  let eRoot : Fin r ≃ P.roots.toFinset := (P.roots.toFinset.equivFinOfCardEq hP_card).symm
  let z : Fin r → ℂ := fun k ↦ (eRoot k).val
  have hz_inj : Function.Injective z := Subtype.val_injective.comp eRoot.injective
  have hz_mem : ∀ k : Fin r, z k ∈ P.roots := fun k ↦ Multiset.mem_toFinset.mp (eRoot k).property
  have hz_eval : ∀ k : Fin r, P.eval (z k) = 0 :=
    fun k ↦ (Polynomial.mem_roots hP_ne).mp (hz_mem k)
  have hz_norm : ∀ k : Fin r, ‖z k‖ = 1 := fun k ↦ hP_norm (z k) (hz_mem k)
  let w : Fin r → ℂ := fun k ↦ star (z k)
  have hw_inj : Function.Injective w := star_injective.comp hz_inj
  have hw_norm : ∀ k : Fin r, ‖w k‖ = 1 := fun k ↦ by simpa [w] using hz_norm k
  have hw_star : ∀ k : Fin r, star (w k) = z k := fun k ↦ star_star (z k)
  let Vr : Matrix (Fin r) (Fin r) ℂ := (Matrix.vandermonde w)ᵀ
  have hVr_unit : IsUnit Vr := by
    have hdet : Vr.det ≠ 0 := by
      rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj
    exact (Matrix.isUnit_iff_isUnit_det Vr).mpr hdet.isUnit
  let tCol : Fin r → ℂ := fun i ↦ Tr i ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  let pC : Fin r → ℂ := Vr⁻¹ *ᵥ tCol
  have hpC_mul : Vr *ᵥ pC = tCol := mulVec_inv_of_isUnit hVr_unit tCol
  have hpC_eq : ∀ i : Fin r, ∑ k : Fin r, pC k * (w k) ^ i.val =
      Tr i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
    intro i; have hi := congrFun hpC_mul i
    simp only [Vr, mulVec, dotProduct, transpose_apply, vandermonde_apply] at hi
    exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans hi
  let Sm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ∑ k : Fin r, pC k • vecMulVec (toeplitzSteeringVec (r + 1) (w k))
      (star (toeplitzSteeringVec (r + 1) (w k)))
  have hSm_toep : Sm.IsToeplitz := isToeplitz_sum_smul_vecMulVec_complex pC hw_norm
  have hSm_mul : Sm *ᵥ c = 0 := by
    ext i
    simp only [Sm, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, star_pow, hw_star, Pi.zero_apply]
    have hswap : ∑ j : Fin (r + 1), (∑ k : Fin r, pC k * (w k ^ i.val * z k ^ j.val)) * c j =
        ∑ k : Fin r, pC k * w k ^ i.val * (∑ j : Fin (r + 1), c j * z k ^ j.val) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hswap]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hPzk : ∑ j : Fin (r + 1), c j * z k ^ j.val = 0 := by
      have hev := hz_eval k
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [← hev]
    rw [hPzk, mul_zero]
  have hSm_lt_r : ∀ i j : Fin (r + 1), j ≤ i → i.val - j.val < r → Tm i j = Sm i j := by
    intro i j hij hdiff
    let d : Fin r := ⟨i.val - j.val, hdiff⟩
    let d0 : Fin r := ⟨0, Nat.zero_lt_of_lt d.isLt⟩
    have hTm_eq : Tm i j = Tr d d0 := by
      change Tm i j = Tm d.castSucc d0.castSucc
      exact hTm_toep i j d.castSucc d0.castSucc (by dsimp [d, d0]; omega)
    rw [hTm_eq, ← hpC_eq d]
    simp only [Sm, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, toeplitzSteeringVec_apply,
      Pi.star_apply, smul_eq_mul, star_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hww : w k * star (w k) = 1 := mul_star_eq_one_of_norm_eq_one (hw_norm k)
    have hi_eq : i.val = j.val + (i.val - j.val) := (Nat.add_sub_cancel' hij).symm
    conv_rhs => rw [hi_eq, pow_add]
    calc pC k * w k ^ (i.val - j.val)
        = pC k * ((w k * star (w k)) ^ j.val * w k ^ (i.val - j.val)) := by
          rw [hww, one_pow, one_mul]
      _ = pC k * (w k ^ j.val * w k ^ (i.val - j.val) * star (w k) ^ j.val) := by
          rw [mul_pow]; ring
  have hSm_last_zero : Tm (Fin.last r) 0 = Sm (Fin.last r) 0 := by
    have hrow : ((Tm - Sm) *ᵥ c) (Fin.last r) = 0 := by
      rw [sub_mulVec, hc_mul, hSm_mul, sub_zero, Pi.zero_apply]
    rw [mulVec, dotProduct, Fin.sum_univ_succ] at hrow
    have hrest : ∑ j : Fin r, (Tm - Sm) (Fin.last r) j.succ * c j.succ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hle : j.succ ≤ Fin.last r := Fin.le_last j.succ
      have hlt : (Fin.last r).val - j.succ.val < r := by
          simp only [Fin.val_last, Fin.val_succ]; omega
      rw [Matrix.sub_apply, hSm_lt_r (Fin.last r) j.succ hle hlt, sub_self, zero_mul]
    rw [hrest, add_zero, Matrix.sub_apply, mul_eq_zero] at hrow
    rcases hrow with hsub | hc0
    · exact sub_eq_zero.mp hsub
    · exact absurd hc0 hc_zero
  have hSm_lower : ∀ i j : Fin (r + 1), j ≤ i → (Tm - Sm) i j = 0 := by
    intro i j hij; rw [Matrix.sub_apply, sub_eq_zero]
    by_cases hdiff : i.val - j.val < r
    · exact hSm_lt_r i j hij hdiff
    · have hij' : j.val ≤ i.val := hij
      have hi_le : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
      have hi : i = Fin.last r := Fin.ext (le_antisymm hi_le (by omega))
      have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by omega))
      subst hi hj; exact hSm_last_zero
  have hTm_eq_Sm : Tm = Sm :=
    sub_eq_zero.mp (eq_zero_of_isToeplitz_of_lower_zero_of_mulVec_eq_zero
      (hTm_toep.sub hSm_toep) hSm_lower (by rw [sub_mulVec, hc_mul, hSm_mul, sub_self]) hc_last)
  have hpC_real : ∀ k : Fin r, star (pC k) = pC k := by
    let Vz : Matrix (Fin r) (Fin r) ℂ := (Matrix.vandermonde z)ᵀ
    have hVz_unit : IsUnit Vz := by
      have hdet : Vz.det ≠ 0 := by
        rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hz_inj
      exact (Matrix.isUnit_iff_isUnit_det Vz).mpr hdet.isUnit
    have hmul_zero : Vz *ᵥ (fun k ↦ pC k - star (pC k)) = 0 := by
      ext j
      have hHerm : Sm (0 : Fin (r + 1)) j.castSucc = star (Sm j.castSucc (0 : Fin (r + 1))) := by
        rw [← hTm_eq_Sm]
        simpa [conjTranspose_apply] using
          (congrFun (congrFun hTm_psd.isHermitian.eq 0) j.castSucc).symm
      simp only [Sm, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, Fin.val_zero, pow_zero, one_mul,
        star_sum, star_mul, star_pow, hw_star, Fin.val_castSucc, star_one] at hHerm
      simp only [Vz, mulVec, dotProduct, transpose_apply, vandermonde_apply, mul_sub, Pi.zero_apply]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      have hL : ∑ k : Fin r, z k ^ j.val * pC k = ∑ k : Fin r, pC k * z k ^ j.val :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hL, hHerm]
    have hdiff0 : (fun k ↦ pC k - star (pC k)) = 0 := by
      apply Matrix.mulVec_injective_of_isUnit hVz_unit; simpa using hmul_zero
    intro k; exact (sub_eq_zero.mp (congrFun hdiff0 k)).symm
  let p : Fin r → ℝ := fun k ↦ (pC k).re
  have hp_eq : ∀ k : Fin r, (p k : ℂ) = pC k := fun k ↦
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (hpC_real k)).symm
  have hTr_eq : Tr = steeringMatrix r r w * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
      (steeringMatrix r r w)ᴴ := by
    rw [← sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose]; ext i j
    have hij := congrFun (congrFun hTm_eq_Sm i.castSucc) j.castSucc
    simp only [Tr, submatrix_apply, Sm, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, hp_eq] at hij ⊢
    exact hij
  have hp_pos : ∀ k : Fin r, 0 < p k := by
    intro k₀
    let W : Matrix (Fin r) (Fin r) ℂ := steeringMatrix r r w
    have hW_det : W.det ≠ 0 := by
      rw [← Matrix.det_transpose]
      have hW_eq : Wᵀ = Matrix.vandermonde w := by ext k i; simp [W, steeringMatrix]
      rw [hW_eq]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj
    have hWH_unit : IsUnit Wᴴ := by
      have hdetH : Wᴴ.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hW_det
      exact (Matrix.isUnit_iff_isUnit_det Wᴴ).mpr hdetH.isUnit
    let x : Fin r → ℂ := (Wᴴ)⁻¹ *ᵥ Pi.single k₀ 1
    have hWHx : Wᴴ *ᵥ x = Pi.single k₀ 1 := mulVec_inv_of_isUnit hWH_unit (Pi.single k₀ 1)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h1 : (Pi.single k₀ (1 : ℂ) : Fin r → ℂ) = 0 := by
        calc Pi.single k₀ (1 : ℂ) = Wᴴ *ᵥ x := hWHx.symm
          _ = 0 := by rw [hx0, mulVec_zero]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h1 k₀)
    have hquad : star x ⬝ᵥ (Tr *ᵥ x) = (p k₀ : ℂ) := by
      rw [hTr_eq]
      let Dp : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (p k : ℂ))
      change star x ⬝ᵥ (((W * Dp) * Wᴴ) *ᵥ x) = (p k₀ : ℂ)
      rw [← mulVec_mulVec, hWHx, ← mulVec_mulVec, dotProduct_mulVec]
      have hstar_xW : star x ᵥ* W = star (Pi.single k₀ (1 : ℂ)) := by
        ext j; have hj := congrFun hWHx j
        simpa [W, vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm] using congrArg star hj
      rw [hstar_xW]; simp [Dp, mulVec_single]
    have hpos := hTr_PD.re_dotProduct_pos hx_ne
    rw [hquad] at hpos; simpa using hpos
  have hTm_final : Tm = ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec (r + 1) (w k))
      (star (toeplitzSteeringVec (r + 1) (w k))) := by
    rw [hTm_eq_Sm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hp_eq k]
  refine ⟨p, w, hp_pos, hw_inj, hw_norm, fun k ↦ ?_, hTm_final⟩
  simpa [w] using hz_eval k

private lemma vandermonde_extend_to_ambient {n r : ℕ} (hn : 0 < n) (hr_lt : r < n)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hPSD : T.PosSemidef)
    {c : Fin (r + 1) → ℂ} (hc_zero : c 0 ≠ 0)
    (hc_mul : (T.submatrix (Fin.castLE hr_lt) (Fin.castLE hr_lt)) *ᵥ c = 0)
    {p : Fin r → ℝ} (hp_pos : ∀ k, 0 < p k) {w : Fin r → ℂ} (hw_norm : ∀ k, ‖w k‖ = 1)
    (hw_eval : ∀ k,
      (∑ j : Fin (r + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).eval (star (w k)) = 0)
    (hTm_eq : T.submatrix (Fin.castLE hr_lt) (Fin.castLE hr_lt) =
      ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec (r + 1) (w k))
        (star (toeplitzSteeringVec (r + 1) (w k)))) :
    T = ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (w k))
      (star (toeplitzSteeringVec n (w k))) := by
  let Sn : Matrix (Fin n) (Fin n) ℂ :=
    ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (w k))
      (star (toeplitzSteeringVec n (w k)))
  have hSn_toep : Sn.IsToeplitz := isToeplitz_sum_smul_vecMulVec_toeplitzSteeringVec p hw_norm
  have hSn_herm : Sn.IsHermitian :=
    (posSemidef_sum_smul_vecMulVec_toeplitzSteeringVec (fun k ↦ (hp_pos k).le) w).isHermitian
  have hcol_eq : ∀ d : ℕ, ∀ hd : d < n, T ⟨d, hd⟩ ⟨0, hn⟩ = Sn ⟨d, hd⟩ ⟨0, hn⟩ := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd; by_cases hdr : d ≤ r
      · have hij := congrFun (congrFun hTm_eq ⟨d, Nat.lt_succ_of_le hdr⟩) 0
        have hL : T ⟨d, hd⟩ ⟨0, hn⟩ =
            (T.submatrix (Fin.castLE hr_lt) (Fin.castLE hr_lt)) ⟨d, Nat.lt_succ_of_le hdr⟩ 0 :=
          rfl
        rw [hL, hij]
        simp only [Sn, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
          toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, Fin.val_zero, pow_zero, star_one,
          mul_one]
      · have hrd : r + 1 ≤ d := by omega
        let Td : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
          T.submatrix (Fin.castLE hd) (Fin.castLE hd)
        have hTd_psd : Td.PosSemidef := hPSD.submatrix (Fin.castLE hd)
        let cPad : Fin (d + 1) → ℂ := fun j ↦ if hj : j.val < r + 1 then c ⟨j.val, hj⟩ else 0
        have hpad_zero : ∀ j : Fin (d + 1), r + 1 ≤ j.val → cPad j = 0 := fun j hj ↦ by
          dsimp [cPad]; split_ifs with h
          · exact absurd h (by omega)
          · rfl
        have hpad_lt : ∀ j : Fin (r + 1), cPad (Fin.castLE (by omega : r + 1 ≤ d + 1) j) = c j :=
          fun j ↦ by simp only [cPad, Fin.val_castLE, Fin.isLt, ↓reduceDIte]
        have hquad0 : star cPad ⬝ᵥ (Td *ᵥ cPad) = 0 := by
          have hinner : ∀ i : Fin (r + 1),
              (∑ j : Fin (d + 1), Td (Fin.castLE (by omega : r + 1 ≤ d + 1) i) j * cPad j) =
              ((T.submatrix (Fin.castLE hr_lt) (Fin.castLE hr_lt)) *ᵥ c) i := by
            intro i
            rw [sum_fin_eq_sum_castLE (by omega : r + 1 ≤ d + 1) _ fun j hj ↦ by
              rw [hpad_zero j hj, mul_zero]]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hpad_lt j]; rfl
          have houter : star cPad ⬝ᵥ (Td *ᵥ cPad) =
              star c ⬝ᵥ ((T.submatrix (Fin.castLE hr_lt) (Fin.castLE hr_lt)) *ᵥ c) := by
            rw [dotProduct, sum_fin_eq_sum_castLE (by omega : r + 1 ≤ d + 1) _ fun i hi ↦ by
              rw [Pi.star_apply, hpad_zero i hi, star_zero, zero_mul]]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Pi.star_apply, hpad_lt i, mulVec]; exact congrArg (star (c i) * ·) (hinner i)
          rw [houter, hc_mul, dotProduct_zero]
        have hTd_mul0 : Td *ᵥ cPad = 0 := hTd_psd.dotProduct_mulVec_zero_iff.mp hquad0
        have hT_row : ∑ j : Fin (r + 1), T ⟨d, hd⟩ ⟨j.val, by omega⟩ * c j = 0 := by
          have hlast := congrFun hTd_mul0 (Fin.last d)
          rw [Pi.zero_apply, mulVec, dotProduct,
            sum_fin_eq_sum_castLE (by omega : r + 1 ≤ d + 1) _ fun j hj ↦ by
              rw [hpad_zero j hj, mul_zero]] at hlast
          rw [← hlast]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hpad_lt j]; rfl
        have hSn_row : ∑ j : Fin (r + 1), Sn ⟨d, hd⟩ ⟨j.val, by omega⟩ * c j = 0 := by
          simp only [Sn, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
            toeplitzSteeringVec_apply, Pi.star_apply, smul_eq_mul, star_pow]
          have hswap : ∑ j : Fin (r + 1),
              (∑ k : Fin r, (p k : ℂ) * (w k ^ d * (star (w k)) ^ j.val)) * c j =
              ∑ k : Fin r, (p k : ℂ) * w k ^ d * (∑ j : Fin (r +
                  1), c j * (star (w k)) ^ j.val) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [hswap]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hPzk : ∑ j : Fin (r + 1), c j * (star (w k)) ^ j.val = 0 := by
            have hev := hw_eval k
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X] at hev
            simpa [mul_comm] using hev
          rw [hPzk, mul_zero]
        have hdiff_row : ∑ j : Fin (r + 1),
            (T ⟨d, hd⟩ ⟨j.val, by omega⟩ - Sn ⟨d, hd⟩ ⟨j.val, by omega⟩) * c j = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, hT_row, hSn_row, sub_zero]
        rw [Fin.sum_univ_succ] at hdiff_row
        have htail : ∑ j : Fin r,
            (T ⟨d, hd⟩ ⟨j.succ.val, by omega⟩ - Sn ⟨d, hd⟩ ⟨j.succ.val, by omega⟩) * c j.succ =
                0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hdj : d - j.succ.val < d := by simp only [Fin.val_succ]; omega
          have hT_shift : T ⟨d, hd⟩ ⟨j.succ.val, by omega⟩ = T ⟨d - j.succ.val, by omega⟩ ⟨0, hn⟩ :=
            hT ⟨d, hd⟩ ⟨j.succ.val, by omega⟩ ⟨d - j.succ.val, by omega⟩ ⟨0, hn⟩ (by dsimp; omega)
          have hSn_shift : Sn ⟨d, hd⟩ ⟨j.succ.val, by omega⟩ =
              Sn ⟨d - j.succ.val, by omega⟩ ⟨0, hn⟩ :=
            hSn_toep ⟨d, hd⟩ ⟨j.succ.val, by omega⟩ ⟨d - j.succ.val, by omega⟩ ⟨0, hn⟩
              (by dsimp; omega)
          rw [hT_shift, hSn_shift, ih (d - j.succ.val) hdj (by omega), sub_self, zero_mul]
        rw [htail, add_zero, mul_eq_zero] at hdiff_row
        rcases hdiff_row with hsub | hc0
        · exact sub_eq_zero.mp hsub
        · exact absurd hc0 hc_zero
  calc T = toeplitzFromFirstRow n (fun j ↦ T ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) :=
        eq_toeplitzFromFirstRow_of_isToeplitz_of_isHermitian hT hPSD.isHermitian
    _ = toeplitzFromFirstRow n (fun j ↦ Sn ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j) := by
        congr 1; ext j
        have hT0 : T ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = star (T j ⟨0, hn⟩) := by
          simpa [conjTranspose_apply] using
            (congrFun (congrFun hPSD.isHermitian.eq ⟨0, Nat.zero_lt_of_lt j.isLt⟩) j).symm
        have hSn0 : Sn ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = star (Sn j ⟨0, hn⟩) := by
          simpa [conjTranspose_apply] using
            (congrFun (congrFun hSn_herm.eq ⟨0, Nat.zero_lt_of_lt j.isLt⟩) j).symm
        rw [hT0, hSn0, hcol_eq j.val j.isLt]
    _ = Sn := (eq_toeplitzFromFirstRow_of_isToeplitz_of_isHermitian hSn_toep hSn_herm).symm

/-- **Carathéodory–Fejér Vandermonde decomposition (singular case)**: every singular positive
semidefinite complex Toeplitz matrix of order `n > 0` decomposes into `r < n` positive-weighted
rank-1 steering outer products at distinct unit-circle nodes. -/
theorem exists_vandermonde_decomposition_of_not_posDef {n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hPSD : T.PosSemidef)
    (hNotPD : ¬ T.PosDef) :
    ∃ (r : ℕ) (p : Fin r → ℝ) (z : Fin r → ℂ),
      r < n ∧ (∀ k, 0 < p k) ∧ Function.Injective z ∧ (∀ k, ‖z k‖ = 1) ∧
        T = ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
          (star (toeplitzSteeringVec n (z k))) := by
  classical
  let Tsub : (m : ℕ) → m ≤ n → Matrix (Fin m) (Fin m) ℂ :=
    fun m hm ↦ T.submatrix (Fin.castLE hm) (Fin.castLE hm)
  have hTsub_toep : ∀ m (hm : m ≤ n), (Tsub m hm).IsToeplitz :=
    fun m hm i j i' j' hij ↦
      hT (Fin.castLE hm i) (Fin.castLE hm j) (Fin.castLE hm i') (Fin.castLE hm j')
        (by simpa using hij)
  have hTsub_psd : ∀ m (hm : m ≤ n), (Tsub m hm).PosSemidef :=
    fun m hm ↦ hPSD.submatrix (Fin.castLE hm)
  have hTsub_zero_pd : ∀ hm : 0 ≤ n, (Tsub 0 hm).PosDef := fun hm ↦
    PosDef.of_dotProduct_mulVec_pos (hTsub_psd 0 hm).isHermitian
      fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))
  have hTn_eq : Tsub n le_rfl = T := by ext i j; simp [Tsub]
  have hex : ∃ m : ℕ, ∃ hm : m ≤ n, ¬ (Tsub m hm).PosDef :=
    ⟨n, le_rfl, by simpa [hTn_eq] using hNotPD⟩
  generalize hm_eq : Nat.find hex = m
  have hm_spec : ∃ hm : m ≤ n, ¬ (Tsub m hm).PosDef := hm_eq ▸ Nat.find_spec hex
  obtain ⟨hm_le, hm_notPD⟩ := hm_spec
  have hm_ne_zero : m ≠ 0 := by intro hm0; subst hm0; exact hm_notPD (hTsub_zero_pd hm_le)
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr_lt : r < n := by omega
  have hr_le : r ≤ n := hr_lt.le
  have hTr_PD : (Tsub r hr_le).PosDef := by
    by_contra hnot; exact Nat.find_min hex (hm_eq.symm ▸ Nat.lt_succ_self r) ⟨hr_le, hnot⟩
  let Tm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Tsub (r + 1) hm_le
  have hTm_sub : Tm.submatrix Fin.castSucc Fin.castSucc = Tsub r hr_le := rfl
  have hTr_PD' : (Tm.submatrix Fin.castSucc Fin.castSucc).PosDef := hTm_sub ▸ hTr_PD
  have hTm_toep : Tm.IsToeplitz := hTsub_toep (r + 1) hm_le
  have hTm_psd : Tm.PosSemidef := hTsub_psd (r + 1) hm_le
  have hnot_inj : ¬ Function.Injective Tm.mulVec :=
    fun hinj ↦ hm_notPD (hTm_psd.posDef_iff_mulVec_injective.mpr hinj)
  obtain ⟨c₁, c₂, hceq, hcne⟩ := Function.not_injective_iff.mp hnot_inj
  obtain ⟨c, hc_mul, hc_ne⟩ : ∃ c : Fin (r + 1) → ℂ, Tm *ᵥ c = 0 ∧ c ≠ 0 :=
    ⟨c₁ - c₂, by rw [mulVec_sub, hceq, sub_self], sub_ne_zero.mpr hcne⟩
  have hc_last : c (Fin.last r) ≠ 0 := by
    intro hlast; let c' : Fin r → ℂ := fun i ↦ c i.castSucc
    have hc'_ne : c' ≠ 0 := by
      intro hc'0; apply hc_ne; ext i; induction i using fin_snoc_cases with
      | hlast => exact hlast
      | hcast j => exact congrFun hc'0 j
    have hmul' : (Tsub r hr_le) *ᵥ c' = 0 := by
      ext i; have hi := congrFun hc_mul i.castSucc
      rw [mulVec, dotProduct, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero] at hi
      simpa [mulVec, dotProduct, c', Tm, Tsub] using hi
    exact hc'_ne ((hTr_PD.mulVec_injective).eq_iff.mp (by simpa using hmul'))
  have hc_zero : c 0 ≠ 0 := by
    intro hzero; let c'' : Fin r → ℂ := fun i ↦ c i.succ
    have hc''_ne : c'' ≠ 0 := by
      intro hc''0; apply hc_ne; ext i; induction i using fin_cons_cases with
      | hzero => exact hzero
      | hsucc j => exact congrFun hc''0 j
    have hmul'' : (Tsub r hr_le) *ᵥ c'' = 0 := by
      ext i; have hi := congrFun hc_mul i.succ
      rw [mulVec, dotProduct, Fin.sum_univ_succ, hzero, mul_zero, zero_add] at hi
      have hsum : ∑ j : Fin r, Tm i.succ j.succ * c j.succ =
          ∑ j : Fin r, (Tsub r hr_le) i j * c'' j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hTm_toep i.succ j.succ i.castSucc j.castSucc (by dsimp; omega)]; rfl
      rwa [hsum] at hi
    exact hc''_ne ((hTr_PD.mulVec_injective).eq_iff.mp (by simpa using hmul''))
  obtain ⟨p, w, hp_pos, hw_inj, hw_norm, hw_eval, hTm_eq⟩ :=
    vandermonde_submatrix_decomp hTm_toep hTm_psd hTr_PD' hc_mul hc_zero hc_last
  exact ⟨r, p, w, hr_lt, hp_pos, hw_inj, hw_norm,
    vandermonde_extend_to_ambient hn hr_lt hT hPSD hc_zero hc_mul hp_pos hw_norm hw_eval hTm_eq⟩

private lemma posDef_sub_rankOne_steering_one {n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hPD : T.PosDef) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      (T - (t₀ : ℂ) • vecMulVec (toeplitzSteeringVec n 1)
        (star (toeplitzSteeringVec n 1))).IsToeplitz ∧
      (T - (t₀ : ℂ) • vecMulVec (toeplitzSteeringVec n 1)
        (star (toeplitzSteeringVec n 1))).PosSemidef ∧
      ¬ (T - (t₀ : ℂ) • vecMulVec (toeplitzSteeringVec n 1)
        (star (toeplitzSteeringVec n 1))).PosDef := by
  let a : Fin n → ℂ := toeplitzSteeringVec n 1
  have ha_ne : a ≠ 0 := by
    intro ha0; have h0 : a ⟨0, hn⟩ = 0 := congrFun ha0 ⟨0, hn⟩; simp [a] at h0
  let y : Fin n → ℂ := T⁻¹ *ᵥ a
  have hTy : T *ᵥ y = a := mulVec_inv_of_isUnit hPD.isUnit a
  have hy_ne : y ≠ 0 := by
    intro hy0; apply ha_ne
    calc a = T *ᵥ y := hTy.symm
      _ = 0 := by rw [hy0, mulVec_zero]
  let s : ℝ := Complex.re (star a ⬝ᵥ y)
  have hs_pos : 0 < s := hPD.inv.re_dotProduct_pos ha_ne
  have hs_eq : (s : ℂ) = star a ⬝ᵥ y :=
    Complex.ext rfl (star_dotProduct_mulVec_im_zero hPD.inv.isHermitian a).symm
  let t₀ : ℝ := s⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hs_pos
  let A₁ : Matrix (Fin n) (Fin n) ℂ := vecMulVec a (star a)
  let T' : Matrix (Fin n) (Fin n) ℂ := T - (t₀ : ℂ) • A₁
  have hT'_toep : T'.IsToeplitz :=
    hT.sub ((isToeplitz_vecMulVec_toeplitzSteeringVec norm_one).smul (t₀ : ℂ))
  have hT'_herm : T'.IsHermitian :=
    hPD.isHermitian.sub ((posSemidef_smul_vecMulVec_toeplitzSteeringVec ht₀_pos.le 1).isHermitian)
  have hT'_psd : T'.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hT'_herm fun x ↦ ?_
    have hxy : star x ⬝ᵥ (T *ᵥ y) = star x ⬝ᵥ a := by rw [hTy]
    have hyy : star y ⬝ᵥ (T *ᵥ y) = (s : ℂ) := by
      calc star y ⬝ᵥ (T *ᵥ y) = star y ⬝ᵥ a := by rw [hTy]
        _ = star (star a ⬝ᵥ y) := by simp [dotProduct, mul_comm]
        _ = star (s : ℂ) := by rw [hs_eq]
        _ = (s : ℂ) := Complex.conj_ofReal s
    have hcs := hPD.star_dotProduct_mulVec_mul_le x y
    rw [hxy, hyy] at hcs
    have hcs_re : Complex.re (star (star x ⬝ᵥ a) * (star x ⬝ᵥ a)) ≤
        Complex.re ((star x ⬝ᵥ (T *ᵥ x)) * (s : ℂ)) := (Complex.le_def.mp hcs).1
    have hprod_re : Complex.re ((star x ⬝ᵥ (T *ᵥ x)) * (s : ℂ)) =
        Complex.re (star x ⬝ᵥ (T *ᵥ x)) * s := by
      simp [star_dotProduct_mulVec_im_zero hPD.isHermitian x]
    rw [hprod_re] at hcs_re
    have hdiv_re : t₀ * Complex.re (star (star x ⬝ᵥ a) * (star x ⬝ᵥ a)) ≤
        Complex.re (star x ⬝ᵥ (T *ᵥ x)) := by
      have hmul := mul_le_mul_of_nonneg_left hcs_re ht₀_pos.le
      have hts : t₀ * (Complex.re (star x ⬝ᵥ (T *ᵥ x)) * s) =
          Complex.re (star x ⬝ᵥ (T *ᵥ x)) := by dsimp [t₀]; field_simp [hs_pos.ne']
      linarith
    have hquad_eq : star x ⬝ᵥ (T' *ᵥ x) =
        star x ⬝ᵥ (T *ᵥ x) - (t₀ : ℂ) * (star (star x ⬝ᵥ a) * (star x ⬝ᵥ a)) := by
      simp only [T', A₁, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      congr 1
      have hvec : vecMulVec a (star a) *ᵥ x = (star a ⬝ᵥ x) • a := by
        ext i; simp only [mulVec, vecMulVec_apply, Pi.star_apply, dotProduct, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hvec, dotProduct_smul, smul_eq_mul]
      have hstar_xa : star (star x ⬝ᵥ a) = star a ⬝ᵥ x := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
      rw [hstar_xa]
    have hre_nonneg : 0 ≤ Complex.re (star x ⬝ᵥ (T' *ᵥ x)) := by
      have him_zero : (star (star x ⬝ᵥ a) * (star x ⬝ᵥ a)).im = 0 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [hquad_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        him_zero, zero_mul, sub_zero]; linarith
    exact Complex.le_def.mpr ⟨hre_nonneg, (star_dotProduct_mulVec_im_zero hT'_herm x).symm⟩
  have hT'_notPD : ¬ T'.PosDef := by
    intro hPD'
    have hT'y : T' *ᵥ y = 0 := by
      have hvec : A₁ *ᵥ y = (s : ℂ) • a := by
        ext i; simp only [A₁, mulVec, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
        rw [hs_eq]; simp only [dotProduct, Finset.sum_mul, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      change (T - (t₀ : ℂ) • A₁) *ᵥ y = 0
      rw [sub_mulVec, smul_mulVec, hTy, hvec, smul_smul, ← Complex.ofReal_mul]
      have hts1 : (t₀ * s : ℝ) = 1 := inv_mul_cancel₀ hs_pos.ne'
      rw [hts1, Complex.ofReal_one, one_smul, sub_self]
    exact hy_ne ((hPD'.mulVec_injective).eq_iff.mp (by simpa using hT'y))
  exact ⟨t₀, ht₀_pos, hT'_toep, hT'_psd, hT'_notPD⟩

/-- **Carathéodory–Fejér Vandermonde decomposition**: every positive semidefinite complex Toeplitz
matrix of order `n > 0` decomposes into `r ≤ n` positive-weighted rank-1 steering outer products
at distinct unit-circle nodes. -/
theorem exists_vandermonde_decomposition {n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hPSD : T.PosSemidef) :
    ∃ (r : ℕ) (p : Fin r → ℝ) (z : Fin r → ℂ),
      r ≤ n ∧ (∀ k, 0 < p k) ∧ Function.Injective z ∧ (∀ k, ‖z k‖ = 1) ∧
        T = ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
          (star (toeplitzSteeringVec n (z k))) := by
  classical
  by_cases hPD : T.PosDef
  · obtain ⟨t₀, ht₀_pos, hT'_toep, hT'_psd, hT'_notPD⟩ := posDef_sub_rankOne_steering_one hn hT hPD
    let A₁ : Matrix (Fin n) (Fin n) ℂ :=
      vecMulVec (toeplitzSteeringVec n 1) (star (toeplitzSteeringVec n 1))
    let T' : Matrix (Fin n) (Fin n) ℂ := T - (t₀ : ℂ) • A₁
    obtain ⟨r₀, p₀, z₀, hr₀_lt, hp₀_pos, hz₀_inj, hz₀_norm, hT'_eq⟩ :=
      exists_vandermonde_decomposition_of_not_posDef hn hT'_toep hT'_psd hT'_notPD
    by_cases h1 : ∃ k₁ : Fin r₀, z₀ k₁ = 1
    · obtain ⟨k₁, hk₁⟩ := h1
      let p : Fin r₀ → ℝ := fun k ↦ if k = k₁ then p₀ k₁ + t₀ else p₀ k
      have hp_pos : ∀ k : Fin r₀, 0 < p k := fun k ↦ by
        dsimp [p]; split_ifs; exacts [add_pos (hp₀_pos k₁) ht₀_pos, hp₀_pos k]
      have hT_eq : T = ∑ k : Fin r₀, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z₀ k))
          (star (toeplitzSteeringVec n (z₀ k))) := by
        have hterm : ∀ k : Fin r₀, ((p k : ℝ) : ℂ) • vecMulVec (toeplitzSteeringVec n (z₀ k))
              (star (toeplitzSteeringVec n (z₀ k))) =
            ((p₀ k : ℝ) : ℂ) • vecMulVec (toeplitzSteeringVec n (z₀ k))
              (star (toeplitzSteeringVec n (z₀ k))) +
            (if k = k₁ then ((t₀ : ℝ) : ℂ) • vecMulVec (toeplitzSteeringVec n (z₀ k₁))
              (star (toeplitzSteeringVec n (z₀ k₁))) else 0) := by
          intro k; by_cases hk : k = k₁
          · subst hk; simp only [p, ↓reduceIte, Complex.ofReal_add, add_smul]
          · simp only [p, hk, ↓reduceIte, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte, ← hT'_eq, hk₁]
        exact (sub_add_cancel T ((t₀ : ℂ) • A₁)).symm
      exact ⟨r₀, p, z₀, hr₀_lt.le, hp_pos, hz₀_inj, hz₀_norm, hT_eq⟩
    · push Not at h1
      let p : Fin (r₀ + 1) → ℝ := Fin.snoc p₀ t₀
      let z : Fin (r₀ + 1) → ℂ := Fin.snoc z₀ 1
      have hp_pos : ∀ k : Fin (r₀ + 1), 0 < p k := fun k ↦ by
        induction k using fin_snoc_cases with
        | hlast => simp [p, ht₀_pos]
        | hcast j => simp [p, hp₀_pos j]
      have hz_inj : Function.Injective z := by
        intro i j hij; induction i using fin_snoc_cases with
        | hlast => induction j using fin_snoc_cases with
          | hlast => rfl
          | hcast j' => exact False.elim (h1 j' (by simpa [z] using hij.symm))
        | hcast i' => induction j using fin_snoc_cases with
          | hlast => exact False.elim (h1 i' (by simpa [z] using hij))
          | hcast j' => exact congrArg Fin.castSucc (hz₀_inj (by simpa [z] using hij))
      have hz_norm : ∀ k : Fin (r₀ + 1), ‖z k‖ = 1 := fun k ↦ by
        induction k using fin_snoc_cases with
        | hlast => simp [z]
        | hcast j => simpa [z] using hz₀_norm j
      have hT_eq : T = ∑ k : Fin (r₀ + 1), (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
          (star (toeplitzSteeringVec n (z k))) := by
        rw [Fin.sum_univ_castSucc]
        have hcast : ∑ k : Fin r₀, (p k.castSucc : ℂ) •
              vecMulVec (toeplitzSteeringVec n (z k.castSucc))
                (star (toeplitzSteeringVec n (z k.castSucc))) = T' := by
          change _ = T - (t₀ : ℂ) • A₁
          rw [hT'_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [p, z]
        have hlast : (p (Fin.last r₀) : ℂ) •
              vecMulVec (toeplitzSteeringVec n (z (Fin.last r₀)))
                (star (toeplitzSteeringVec n (z (Fin.last r₀)))) = (t₀ : ℂ) • A₁ := by
          simp [p, z, A₁]
        rw [hcast, hlast]; exact (sub_add_cancel T ((t₀ : ℂ) • A₁)).symm
      exact ⟨r₀ + 1, p, z, hr₀_lt, hp_pos, hz_inj, hz_norm, hT_eq⟩
  · obtain ⟨r, p, z, hr_lt, hp_pos, hz_inj, hz_norm, hT_eq⟩ :=
      exists_vandermonde_decomposition_of_not_posDef hn hT hPSD hPD
    exact ⟨r, p, z, hr_lt.le, hp_pos, hz_inj, hz_norm, hT_eq⟩

/-- **Noise-plus-Vandermonde decomposition**: every positive semidefinite complex Toeplitz
matrix `T` of order `n > 0` decomposes as `T = λ • 1 + ∑_{k < r} p_k • a(z_k) a(z_k)^*` with
`0 ≤ λ`, `r < n`, `p_k > 0`, and distinct unit-circle nodes `z_k`. -/
theorem exists_noise_plus_vandermonde_decomposition {n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsToeplitz) (hPSD : T.PosSemidef) :
    ∃ (lam : ℝ) (r : ℕ) (p : Fin r → ℝ) (z : Fin r → ℂ),
      0 ≤ lam ∧ r < n ∧ (∀ k, 0 < p k) ∧ Function.Injective z ∧ (∀ k, ‖z k‖ = 1) ∧
        T = (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
          ∑ k : Fin r, (p k : ℂ) • vecMulVec (toeplitzSteeringVec n (z k))
            (star (toeplitzSteeringVec n (z k))) := by
  classical
  have hH : T.IsHermitian := hPSD.isHermitian
  let eCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let i₀ : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using hn) zero_lt_one⟩
  let lam : ℝ := hH.eigenvalues₀ i₀
  let j₀ : Fin n := eCard i₀
  have hlam_eq : hH.eigenvalues j₀ = lam := by simp [IsHermitian.eigenvalues, j₀, eCard, lam]
  have hlam_nonneg : 0 ≤ lam := by rw [← hlam_eq]; exact hPSD.eigenvalues_nonneg j₀
  have hlam_le : ∀ j : Fin n, lam ≤ hH.eigenvalues j := fun j ↦
    hH.eigenvalues₀_antitone (by
      have hj_lt : (eCard.symm j).val < Fintype.card (Fin n) := (eCard.symm j).isLt
      have hi0_eq : i₀.val = Fintype.card (Fin n) - 1 := rfl
      change (eCard.symm j).val ≤ i₀.val; omega)
  let T' : Matrix (Fin n) (Fin n) ℂ := T - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hT'_toep : T'.IsToeplitz := hT.sub (isToeplitz_smul_one (lam : ℂ))
  let B : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ :=
    diagonal (fun j : Fin n ↦ ((hH.eigenvalues j - lam : ℝ) : ℂ))
  have hT'_eq_BDB : T' = B * D * Bᴴ := by
    have hspec : T = B * diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) * Bᴴ :=
      hH.spectral_theorem
    have hBB : B * Bᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have h1 : (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        B * diagonal (fun _ : Fin n ↦ (lam : ℂ)) * Bᴴ := by
      have hdiag1 : diagonal (fun _ : Fin n ↦ (lam : ℂ)) =
          (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, mul_one, hBB]
    have hD_sub : diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) -
        diagonal (fun _ : Fin n ↦ (lam : ℂ)) = D := by
      ext a b; by_cases hab : a = b <;> simp [D, hab, Complex.ofReal_sub]
    calc T' = T - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl
      _ = B * diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) * Bᴴ -
          B * diagonal (fun _ : Fin n ↦ (lam : ℂ)) * Bᴴ := by rw [← hspec, ← h1]
      _ = B * (diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) * Bᴴ) -
          B * (diagonal (fun _ : Fin n ↦ (lam : ℂ)) * Bᴴ) := by
        rw [Matrix.mul_assoc B _ Bᴴ, Matrix.mul_assoc B _ Bᴴ]
      _ = B * (diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) * Bᴴ -
          diagonal (fun _ : Fin n ↦ (lam : ℂ)) * Bᴴ) := (Matrix.mul_sub _ _ _).symm
      _ = B * (diagonal (fun j : Fin n ↦ (hH.eigenvalues j : ℂ)) -
          diagonal (fun _ : Fin n ↦ (lam : ℂ))) * Bᴴ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_assoc]
      _ = B * D * Bᴴ := by rw [hD_sub]
  have hT'_psd : T'.PosSemidef := by
    rw [hT'_eq_BDB]
    exact (posSemidef_diagonal_iff.mpr fun j ↦ by
      simpa [Complex.le_def] using sub_nonneg.mpr (hlam_le j)).mul_mul_conjTranspose_same B
  have hT'_notPD : ¬ T'.PosDef := by
    intro hPD'
    have hv_ne : (⇑(hH.eigenvectorBasis j₀) : Fin n → ℂ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 <| hH.eigenvectorBasis.orthonormal.ne_zero j₀
    have hT'v : T' *ᵥ ⇑(hH.eigenvectorBasis j₀) = 0 := by
      change (T - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
        ⇑(hH.eigenvectorBasis j₀) = 0
      rw [sub_mulVec, smul_mulVec, one_mulVec, hH.mulVec_eigenvectorBasis j₀, hlam_eq]
      ext i; simp [Complex.real_smul]
    exact hv_ne ((hPD'.mulVec_injective).eq_iff.mp (by simpa using hT'v))
  obtain ⟨r, p, z, hr_lt, hp_pos, hz_inj, hz_norm, hT'_eq⟩ :=
    exists_vandermonde_decomposition_of_not_posDef hn hT'_toep hT'_psd hT'_notPD
  refine ⟨lam, r, p, z, hlam_nonneg, hr_lt, hp_pos, hz_inj, hz_norm, ?_⟩
  rw [← hT'_eq]; exact (add_sub_cancel ((lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) T).symm

private lemma vandermonde_mem_range_of_sum_eq {n s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ < n)
    {q₁ : Fin s₁ → ℝ} {q₂ : Fin s₂ → ℝ} (hq₁ : ∀ k, 0 < q₁ k)
    {w₁ : Fin s₁ → ℂ} {w₂ : Fin s₂ → ℂ}
    (hw₁ : Function.Injective w₁) (hw₂ : Function.Injective w₂)
    (hsum : ∑ k : Fin s₁, (q₁ k : ℂ) • vecMulVec (toeplitzSteeringVec n (w₁ k))
        (star (toeplitzSteeringVec n (w₁ k))) =
      ∑ k : Fin s₂, (q₂ k : ℂ) • vecMulVec (toeplitzSteeringVec n (w₂ k))
        (star (toeplitzSteeringVec n (w₂ k))))
    (k₀ : Fin s₁) : w₁ k₀ ∈ Set.range w₂ := by
  classical
  let V₁ : Matrix (Fin n) (Fin s₁) ℂ := steeringMatrix n s₁ w₁
  let D₁ : Matrix (Fin s₁) (Fin s₁) ℂ := Matrix.diagonal (fun k ↦ (q₁ k : ℂ))
  let V₂ : Matrix (Fin n) (Fin s₂) ℂ := steeringMatrix n s₂ w₂
  let D₂ : Matrix (Fin s₂) (Fin s₂) ℂ := Matrix.diagonal (fun k ↦ (q₂ k : ℂ))
  have hV₁_inj : Function.Injective V₁.mulVec := vandermonde_mulVec_injective hs₁ hw₁
  have hG₁_unit : IsUnit (V₁ᴴ * V₁) := (PosDef.conjTranspose_mul_self V₁ hV₁_inj).isUnit
  have hD₁_unit : IsUnit D₁ :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun k ↦
      (Complex.ofReal_ne_zero.mpr (hq₁ k).ne').isUnit)
  let x : Fin n → ℂ := V₁ *ᵥ ((V₁ᴴ * V₁)⁻¹ *ᵥ (D₁⁻¹ *ᵥ Pi.single k₀ 1))
  have hVHx : V₁ᴴ *ᵥ x = D₁⁻¹ *ᵥ Pi.single k₀ 1 := by
    dsimp [x]; rw [mulVec_mulVec, mulVec_inv_of_isUnit hG₁_unit]
  have hMx : (V₁ * D₁ * V₁ᴴ) *ᵥ x = toeplitzSteeringVec n (w₁ k₀) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hVHx, mulVec_inv_of_isUnit hD₁_unit]
    ext i; simp [V₁, steeringMatrix, mulVec_single]
  have hmat_eq : V₁ * D₁ * V₁ᴴ = V₂ * D₂ * V₂ᴴ := by
    rw [← sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose,
      ← sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose]; exact hsum
  rw [hmat_eq] at hMx
  let c : Fin s₂ → ℂ := (D₂ * V₂ᴴ) *ᵥ x
  have hV₂c : V₂ *ᵥ c = toeplitzSteeringVec n (w₁ k₀) := by
    dsimp [c]; rw [mulVec_mulVec, ← Matrix.mul_assoc]; exact hMx
  by_contra hnot
  let w' : Fin (s₂ + 1) → ℂ := Fin.snoc w₂ (w₁ k₀)
  have hw'_inj : Function.Injective w' := by
    intro i j hij; induction i using fin_snoc_cases with
    | hlast => induction j using fin_snoc_cases with
      | hlast => rfl
      | hcast j' => exact False.elim (hnot ⟨j', by simpa [w'] using hij.symm⟩)
    | hcast i' => induction j using fin_snoc_cases with
      | hlast => exact False.elim (hnot ⟨i', by simpa [w'] using hij⟩)
      | hcast j' => exact congrArg Fin.castSucc (hw₂ (by simpa [w'] using hij))
  let c' : Fin (s₂ + 1) → ℂ := Fin.snoc c (-1)
  have hmul0 : (steeringMatrix n (s₂ + 1) w') *ᵥ c' = 0 := by
    ext i; have hi := congrFun hV₂c i; rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hcast : ∑ j : Fin s₂, steeringMatrix n (s₂ + 1) w' i j.castSucc * c' j.castSucc =
        (V₂ *ᵥ c) i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [V₂, steeringMatrix, w', c']
    have hlast : steeringMatrix n (s₂ + 1) w' i (Fin.last s₂) * c' (Fin.last s₂) =
        -(toeplitzSteeringVec n (w₁ k₀) i) := by
      simp [steeringMatrix, w', c']
    rw [hcast, hlast, hi, add_neg_cancel, Pi.zero_apply]
  have hc'0 : c' = 0 := by
    apply vandermonde_mulVec_injective hs₂ hw'_inj; simpa [steeringMatrix] using hmul0
  have hlast0 : (-1 : ℂ) = 0 := by simpa [c'] using congrFun hc'0 (Fin.last s₂)
  exact one_ne_zero (neg_eq_zero.mp hlast0)

/-- **Uniqueness of sub-full-rank Vandermonde decompositions**: if two positive-weighted
Vandermonde sums of orders `r₁ < n` and `r₂ < n` with injective nodes are equal, then `r₁ = r₂`
and the nodes and weights coincide up to a unique permutation `e : Fin r₁ ≃ Fin r₂`. -/
theorem vandermonde_decomposition_unique {n r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n)
    {p₁ : Fin r₁ → ℝ} {p₂ : Fin r₂ → ℝ} (hp₁ : ∀ k, 0 < p₁ k) (hp₂ : ∀ k, 0 < p₂ k)
    {z₁ : Fin r₁ → ℂ} {z₂ : Fin r₂ → ℂ}
    (hz₁ : Function.Injective z₁) (hz₂ : Function.Injective z₂)
    (heq : ∑ k : Fin r₁, (p₁ k : ℂ) • vecMulVec (toeplitzSteeringVec n (z₁ k))
        (star (toeplitzSteeringVec n (z₁ k))) =
      ∑ k : Fin r₂, (p₂ k : ℂ) • vecMulVec (toeplitzSteeringVec n (z₂ k))
        (star (toeplitzSteeringVec n (z₂ k)))) :
    ∃ e : Fin r₁ ≃ Fin r₂, (∀ k, z₂ (e k) = z₁ k) ∧ (∀ k, p₂ (e k) = p₁ k) := by
  classical
  have h12 : ∀ k : Fin r₁, ∃ l : Fin r₂, z₂ l = z₁ k :=
    fun k ↦ vandermonde_mem_range_of_sum_eq hr₁.le hr₂ hp₁ hz₁ hz₂ heq k
  have h21 : ∀ l : Fin r₂, ∃ k : Fin r₁, z₁ k = z₂ l :=
    fun l ↦ vandermonde_mem_range_of_sum_eq hr₂.le hr₁ hp₂ hz₂ hz₁ heq.symm l
  let f : Fin r₁ → Fin r₂ := fun k ↦ Classical.choose (h12 k)
  have hf_eq : ∀ k : Fin r₁, z₂ (f k) = z₁ k := fun k ↦ Classical.choose_spec (h12 k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk; apply hz₁; rw [← hf_eq k₁, ← hf_eq k₂, hk]
  have hf_surj : Function.Surjective f := by
    intro l; obtain ⟨k, hk⟩ := h21 l; refine ⟨k, hz₂ ?_⟩; rw [hf_eq k, hk]
  let e : Fin r₁ ≃ Fin r₂ := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_z : ∀ k : Fin r₁, z₂ (e k) = z₁ k := hf_eq
  refine ⟨e, he_z, fun k ↦ ?_⟩
  have heq_reindexed : ∑ k : Fin r₁, ((p₁ k - p₂ (e k) : ℝ) : ℂ) •
      vecMulVec (toeplitzSteeringVec n (z₁ k)) (star (toeplitzSteeringVec n (z₁ k))) = 0 := by
    have hsum2 : ∑ l : Fin r₂, (p₂ l : ℂ) • vecMulVec (toeplitzSteeringVec n (z₂ l))
          (star (toeplitzSteeringVec n (z₂ l))) =
        ∑ k : Fin r₁, (p₂ (e k) : ℂ) • vecMulVec (toeplitzSteeringVec n (z₁ k))
          (star (toeplitzSteeringVec n (z₁ k))) := by
      refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm; rw [he_z k]
    rw [hsum2] at heq; have hsub := sub_eq_zero.mpr heq; rw [← Finset.sum_sub_distrib] at hsub
    refine Eq.trans ?_ hsub; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_sub, sub_smul]
  let V₁ : Matrix (Fin n) (Fin r₁) ℂ := steeringMatrix n r₁ z₁
  let Ddiff : Matrix (Fin r₁) (Fin r₁) ℂ :=
    Matrix.diagonal (fun k ↦ ((p₁ k - p₂ (e k) : ℝ) : ℂ))
  have hVDV : V₁ * Ddiff * V₁ᴴ = 0 := by
    rw [← sum_smul_vecMulVec_eq_mul_diagonal_mul_conjTranspose]; exact heq_reindexed
  have hV₁_inj : Function.Injective V₁.mulVec := vandermonde_mulVec_injective hr₁.le hz₁
  obtain ⟨u, hu⟩ := (PosDef.conjTranspose_mul_self V₁ hV₁_inj).isUnit
  have hu_inv : (V₁ᴴ * V₁)⁻¹ = ↑u⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  have hleft1 : (V₁ᴴ * V₁)⁻¹ * (V₁ᴴ * V₁) = 1 := by rw [hu_inv, ← hu]; simp
  have hright1 : (V₁ᴴ * V₁) * (V₁ᴴ * V₁)⁻¹ = 1 := by rw [hu_inv, ← hu]; simp
  have hzero_mul : ((V₁ᴴ * V₁)⁻¹ * V₁ᴴ) * (V₁ * Ddiff * V₁ᴴ) * (V₁ * (V₁ᴴ * V₁)⁻¹) = 0 := by
    simp [hVDV]
  have hDdiff0 : Ddiff = 0 := by
    calc Ddiff = 1 * Ddiff * 1 := by rw [one_mul, mul_one]
      _ = ((V₁ᴴ * V₁)⁻¹ * (V₁ᴴ * V₁)) * Ddiff * ((V₁ᴴ * V₁) * (V₁ᴴ * V₁)⁻¹) := by
        rw [hleft1, hright1]
      _ = ((V₁ᴴ * V₁)⁻¹ * V₁ᴴ) * (V₁ * Ddiff * V₁ᴴ) * (V₁ * (V₁ᴴ * V₁)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := hzero_mul
  have hk0 : ((p₁ k - p₂ (e k) : ℝ) : ℂ) = 0 := by
    simpa [Ddiff] using congrFun (congrFun hDdiff0 k) k
  exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hk0)).symm

end CaratheodoryFejer

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete rank-1 singular Hermitian Toeplitz PSD witness on `Fin 2`:
`toeplitzFromFirstRow 2 ![1, -Complex.I]` decomposes with `r = 1 < 2`, weight `1`, and node
`Complex.I`. -/
theorem vandermonde_rankOne_finTwo_witness :
    let T : Matrix (Fin 2) (Fin 2) ℂ := toeplitzFromFirstRow 2 ![1, -Complex.I]
    T.IsToeplitz ∧ T.PosSemidef ∧ ¬ T.PosDef ∧
      T = ∑ k : Fin 1, ((![(1 : ℝ)] k : ℝ) : ℂ) •
        vecMulVec (toeplitzSteeringVec 2 (![Complex.I] k))
          (star (toeplitzSteeringVec 2 (![Complex.I] k))) := by
  intro T
  have hsum : T = ∑ k : Fin 1, ((![(1 : ℝ)] k : ℝ) : ℂ) •
      vecMulVec (toeplitzSteeringVec 2 (![Complex.I] k))
        (star (toeplitzSteeringVec 2 (![Complex.I] k))) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, vecMulVec_apply, toeplitzSteeringVec_apply]
  refine ⟨isToeplitz_toeplitzFromFirstRow _, ?_, ?_, hsum⟩
  · rw [hsum]
    exact posSemidef_sum_smul_vecMulVec_toeplitzSteeringVec (fun _ ↦ zero_le_one) ![Complex.I]
  · rw [hsum]
    exact not_posDef_sum_vecMulVec_toeplitzSteeringVec_of_lt (by norm_num : 1 < 2)
      ![(1 : ℝ)] ![Complex.I]

/-- Concrete noise-plus-Vandermonde witness on `Fin 2`: the `2 × 2` identity matrix decomposes as
`1 • 1 + 0` (`λ = 1`, `r = 0 < 2`). -/
theorem noisePlusVandermonde_identity_finTwo_witness :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).IsToeplitz ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ∑ k : Fin 0, ((Fin.elim0 k : ℝ) : ℂ) •
            vecMulVec (toeplitzSteeringVec 2 (Fin.elim0 k))
              (star (toeplitzSteeringVec 2 (Fin.elim0 k))) := by
  refine ⟨isToeplitz_one, PosDef.one, ?_⟩; simp

/-- Concrete full-rank (`r = n = 2`) non-uniqueness witness: the `2 × 2` identity matrix admits
two distinct `2`-node unit-circle Vandermonde decompositions with nodes `{1, -1}` and `{I, -I}`,
showing sharpness of `r₁ < n, r₂ < n` in `Matrix.vandermonde_decomposition_unique`. -/
theorem vandermonde_nonunique_fullRank_finTwo_witness :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z₁ : Fin 2 → ℂ := ![1, -1]
    let z₂ : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    (∀ k, 0 < p k) ∧ Function.Injective z₁ ∧ Function.Injective z₂ ∧
      (∀ k, ‖z₁ k‖ = 1) ∧ (∀ k, ‖z₂ k‖ = 1) ∧
      (∑ k : Fin 2, (p k : ℂ) • vecMulVec (toeplitzSteeringVec 2 (z₁ k))
        (star (toeplitzSteeringVec 2 (z₁ k)))) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∑ k : Fin 2, (p k : ℂ) • vecMulVec (toeplitzSteeringVec 2 (z₂ k))
        (star (toeplitzSteeringVec 2 (z₂ k)))) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ ∃ e : Fin 2 ≃ Fin 2, ∀ k, z₂ (e k) = z₁ k := by
  intro p z₁ z₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [p]
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [z₁] at hij ⊢ <;> norm_num at hij
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [z₂] at hij ⊢
    · have h0 : (2 : ℂ) * Complex.I = 0 := by linear_combination hij
      simp at h0
    · have h0 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hij
      simp at h0
  · intro k; fin_cases k <;> simp [z₁]
  · intro k; fin_cases k <;> simp [z₂]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [p, z₁, Fin.sum_univ_two, vecMulVec_apply, toeplitzSteeringVec_apply] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [p, z₂, Fin.sum_univ_two, vecMulVec_apply, toeplitzSteeringVec_apply] <;> norm_num
  · rintro ⟨e, he⟩; have h0 := he 0
    have hval : e 0 = 0 ∨ e 0 = 1 := by simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    rcases hval with h00 | h01
    · rw [h00] at h0; have him := congrArg Complex.im h0; simp [z₁, z₂] at him
    · rw [h01] at h0; have him := congrArg Complex.im h0; simp [z₁, z₂] at him

end Witnesses

end Matrix
