module

public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Theory of Tridiagonal Toeplitz Matrices

This module develops the closed-form DST-I diagonalization, ordered real spectra, definiteness
criteria, complex characteristic polynomials, and zero-diagonal PSD projection obstructions for
tridiagonal Toeplitz matrices `(n; 1; σ₁, δ, τ₁)`:

- **Tridiagonal Toeplitz API (`Matrix.tridiagToeplitz`)**: specialization of `Matrix.bandedToeplitz`
  at bandwidth `k = 1`, entrywise `@[simp]` evaluation, transpose, identity-shift laws, and the
  Laplacian decomposition `(n; 1; s, δ, s) = (δ + 2 s) • 1 - s • poissonTridiag n`.
- **DST-I diagonalization and exact spectrum (`Matrix.tridiagSymmEig`)**:
  `(n; 1; s, δ, s) = Q_n * diagonal (fun j ↦ δ + 2 s cos((j + 1) π / (n + 1))) * Q_n`,
  giving decreasing ordered eigenvalues `δ + 2 |s| cos((j + 1) π / (n + 1))`, strict decrease when
  `s ≠ 0`, and sharp `PosSemidef` / `PosDef` thresholds `2 |s| cos(π / (n + 1)) ≤ δ` (`< δ`).
- **Complex characteristic polynomial**: for any `σ₁, δ, τ₁, s : ℂ` with `s² = σ₁ τ₁`,
  `(n; 1; σ₁, δ, τ₁).charpoly = ∏ j, (X - C (δ + 2 s cos((j + 1) π / (n + 1))))`.
- **Zero-diagonal spectra and PSD projection obstructions**: spectral negation symmetry
  `λ_{n-1-j} = -λ_j`, middle zero for odd `n` vs nonvanishing for even `n`, exact negative-part
  Frobenius energy `(n - 1) s²`, impossibility of realizing `(n; 1; s, 0, s)_+` as a symmetric
  tridiagonal Toeplitz spectrum for `3 ≤ n` (`s ≠ 0`), and the `n = 2` witness
  `(2; 1; s, 0, s)_+ = (2; 1; s / 2, |s| / 2, s / 2)`.

## Main declarations

- `Matrix.tridiagToeplitz`, `Matrix.tridiagToeplitz_def`,
  `Matrix.bandedToeplitz_one_eq_tridiagToeplitz`.
- `Matrix.tridiagToeplitz_symm_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.isHermitian_tridiagToeplitz_symm`.
- `Matrix.tridiagSymmEig`, `Matrix.antitone_tridiagSymmEig`, `Matrix.strictAnti_tridiagSymmEig`,
  `Matrix.charpoly_tridiagToeplitz_symm`, `Matrix.eigenvalues₀_tridiagToeplitz_symm`.
- `Matrix.posSemidef_tridiagToeplitz_iff`, `Matrix.posDef_tridiagToeplitz_iff`,
  `Matrix.charpoly_tridiagToeplitz_complex`.
- `Matrix.eigenvalues₀_tridiagToeplitz_zero_diag_rev`,
  `Matrix.eigenvalues₀_tridiagToeplitz_zero_diag_mid`,
  `Matrix.eigenvalues₀_tridiagToeplitz_zero_diag_ne_zero`,
  `Matrix.sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag`,
  `Matrix.psdDist_tridiagToeplitz_zero_diag_sq`,
  `Matrix.not_exists_tridiagToeplitz_eigenvalues₀_eq_posSemidefPart_zero_diag`,
  `Matrix.posSemidefPart_tridiagToeplitz_two_zero_diag`.

## References

* Silvia Noschese, Lothar Reichel, *On the banded Toeplitz structured distance to symmetric
  positive semidefiniteness*, arXiv:2204.05812 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

/-! ### 1. Tridiagonal Toeplitz Constructor and DST-I Spectral Factorization -/

section TridiagBasic

/-- The `n × n` tridiagonal Toeplitz matrix `(n; 1; σ₁, δ, τ₁)` with subdiagonal `σ₁`,
main diagonal `δ`, and superdiagonal `τ₁`. -/
def tridiagToeplitz (n : ℕ) {R : Type*} [Zero R] (σ₁ δ τ₁ : R) :
    Matrix (Fin n) (Fin n) R :=
  bandedToeplitz n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁)

theorem tridiagToeplitz_def (n : ℕ) {R : Type*} [Zero R] (σ₁ δ τ₁ : R) :
    tridiagToeplitz n σ₁ δ τ₁ = bandedToeplitz n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) := rfl

@[simp] theorem bandedToeplitz_one_eq_tridiagToeplitz (n : ℕ) {R : Type*} [Zero R]
    (σ : Fin 1 → R) (δ : R) (τ : Fin 1 → R) :
    bandedToeplitz n 1 σ δ τ = tridiagToeplitz n (σ 0) δ (τ 0) := by
  have hσ : σ = fun _ ↦ σ 0 := funext fun j ↦ by rw [Fin.eq_zero j]
  have hτ : τ = fun _ ↦ τ 0 := funext fun j ↦ by rw [Fin.eq_zero j]
  rw [tridiagToeplitz_def]
  conv_lhs => rw [hσ, hτ]

@[simp, grind =] theorem tridiagToeplitz_apply_self (n : ℕ) {R : Type*} [Zero R]
    (σ₁ δ τ₁ : R) (i : Fin n) :
    tridiagToeplitz n σ₁ δ τ₁ i i = δ :=
  bandedToeplitz_apply_self _ δ _ i

theorem tridiagToeplitz_apply_upper {n : ℕ} {R : Type*} [Zero R] (σ₁ δ τ₁ : R)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    tridiagToeplitz n σ₁ δ τ₁ i j = τ₁ :=
  bandedToeplitz_apply_upper _ δ _ (by omega) (by omega)

theorem tridiagToeplitz_apply_lower {n : ℕ} {R : Type*} [Zero R] (σ₁ δ τ₁ : R)
    {i j : Fin n} (hij : j.val + 1 = i.val) :
    tridiagToeplitz n σ₁ δ τ₁ i j = σ₁ :=
  bandedToeplitz_apply_lower _ δ _ (by omega) (by omega)

theorem tridiagToeplitz_apply_of_dist_gt {n : ℕ} {R : Type*} [Zero R] (σ₁ δ τ₁ : R)
    {i j : Fin n} (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    tridiagToeplitz n σ₁ δ τ₁ i j = 0 :=
  bandedToeplitz_apply_of_dist_gt _ δ _ hij

@[simp] theorem tridiagToeplitz_transpose (n : ℕ) {R : Type*} [Zero R] (σ₁ δ τ₁ : R) :
    (tridiagToeplitz n σ₁ δ τ₁)ᵀ = tridiagToeplitz n τ₁ δ σ₁ :=
  bandedToeplitz_transpose _ δ _

theorem tridiagToeplitz_add_smul_one (n : ℕ) {R : Type*} [NonAssocSemiring R]
    (σ₁ δ τ₁ c : R) :
    tridiagToeplitz n σ₁ δ τ₁ + c • (1 : Matrix (Fin n) (Fin n) R) =
      tridiagToeplitz n σ₁ (δ + c) τ₁ :=
  bandedToeplitz_add_smul_one _ δ _ c

theorem tridiagToeplitz_sub_smul_one (n : ℕ) {R : Type*} [Ring R] (σ₁ δ τ₁ c : R) :
    tridiagToeplitz n σ₁ δ τ₁ - c • (1 : Matrix (Fin n) (Fin n) R) =
      tridiagToeplitz n σ₁ (δ - c) τ₁ :=
  bandedToeplitz_sub_smul_one _ δ _ c

/-- `(n; 1; s, δ, s)` is symmetric for every `s, δ : R`. -/
theorem isSymm_tridiagToeplitz_symm (n : ℕ) {R : Type*} [Zero R] (s δ : R) :
    (tridiagToeplitz n s δ s).IsSymm :=
  isSymm_bandedToeplitz_of_eq (fun _ ↦ s) δ

/-- Real Hermitian certificate for `(n; 1; s, δ, s)`. -/
theorem isHermitian_tridiagToeplitz_symm (n : ℕ) (s δ : ℝ) :
    (tridiagToeplitz n s δ s).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_tridiagToeplitz_symm n s δ).eq]

/-- Relation between `(n; 1; s, δ, s)` and the 1D Dirichlet Laplacian stencil `poissonTridiag n`. -/
theorem tridiagToeplitz_symm_eq_smul_one_sub_smul_poissonTridiag (n : ℕ) (s δ : ℝ) :
    tridiagToeplitz n s δ s =
      (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℝ) - s • poissonTridiag n := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    poissonTridiag_apply]
  by_cases h0 : i = j
  · subst h0
    simp [Matrix.one_apply_eq]
    ring
  · rw [Matrix.one_apply_ne h0, mul_zero, zero_sub]
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne h0
    by_cases hup : i.val + 1 = j.val
    · rw [tridiagToeplitz_apply_upper s δ s hup]
      simp [hne, hup]
    · by_cases hlo : j.val + 1 = i.val
      · rw [tridiagToeplitz_apply_lower s δ s hlo]
        simp [hne, hup, hlo]
      · have hgt : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
        rw [tridiagToeplitz_apply_of_dist_gt s δ s hgt]
        simp [hne, hup, hlo]

/-- **DST-I spectral diagonalization of symmetric tridiagonal Toeplitz matrices**:
`(n; 1; s, δ, s) = Q_n * diagonal (fun j ↦ δ + 2 s cos((j + 1) π / (n + 1))) * Q_n`. -/
theorem tridiagToeplitz_symm_eq_dstOneMatrix_mul_diagonal (n : ℕ) (s δ : ℝ) :
    tridiagToeplitz n s δ s =
      dstOneMatrix n *
        diagonal (fun j : Fin n ↦
          δ + 2 * s * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) *
        dstOneMatrix n := by
  rw [tridiagToeplitz_symm_eq_smul_one_sub_smul_poissonTridiag,
    poissonTridiag_eq_dstOneMatrix_mul_diagonal]
  have h1 : (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      dstOneMatrix n * diagonal (fun _ : Fin n ↦ δ + 2 * s) * dstOneMatrix n := by
    have hD : diagonal (fun _ : Fin n ↦ δ + 2 * s) =
        (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hD, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, dstOneMatrix_mul_self]
  have h2 : s • (dstOneMatrix n * diagonal (poissonTridiagEig n) * dstOneMatrix n) =
      dstOneMatrix n * diagonal (fun j : Fin n ↦ s * poissonTridiagEig n j) * dstOneMatrix n := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  congr 2
  refine congrArg diagonal (funext fun j ↦ ?_)
  rw [poissonTridiagEig_eq_two_sub_two_cos,
    show ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
      (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) by push_cast; rfl]
  ring

end TridiagBasic

/-! ### 2. Ordered Real Spectra and Definiteness Thresholds -/

section RealSpectrum

/-- Decreasingly ordered `j`-th eigenvalue `δ + 2 |s| cos((j + 1) π / (n + 1))` of a real
symmetric tridiagonal Toeplitz matrix `(n; 1; s, δ, s)`. -/
def tridiagSymmEig (n : ℕ) (s δ : ℝ) (j : Fin n) : ℝ :=
  δ + 2 * |s| * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

theorem tridiagSymmEig_def (n : ℕ) (s δ : ℝ) (j : Fin n) :
    tridiagSymmEig n s δ j =
      δ + 2 * |s| * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := rfl

@[simp] theorem tridiagSymmEig_zero_offdiag (n : ℕ) (δ : ℝ) (j : Fin n) :
    tridiagSymmEig n 0 δ j = δ := by
  simp [tridiagSymmEig_def]

private lemma cos_rev_eq_neg_cos (n : ℕ) (j : Fin n) :
    Real.cos ((((Fin.rev j).val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      -Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  have hjlt : j.val < n := j.isLt
  have hrev : (Fin.rev j).val = n - (j.val + 1) := Fin.val_rev j
  have hnum : ((((Fin.rev j).val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      Real.pi - (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    rw [hrev, show n - (j.val + 1) + 1 = n - j.val by omega, Nat.cast_sub hjlt.le]
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hnum, Real.cos_pi_sub]

/-- Spectral symmetry around `0` when the main diagonal vanishes (`δ = 0`). -/
theorem tridiagSymmEig_zero_diag_rev (n : ℕ) (s : ℝ) (j : Fin n) :
    tridiagSymmEig n s 0 (Fin.rev j) = -tridiagSymmEig n s 0 j := by
  rw [tridiagSymmEig_def, tridiagSymmEig_def, cos_rev_eq_neg_cos]
  ring

/-- For odd `n = 2 m + 1`, the middle eigenvalue at `δ = 0` vanishes. -/
theorem tridiagSymmEig_zero_diag_mid (m : ℕ) (s : ℝ) :
    tridiagSymmEig (2 * m + 1) s 0 ⟨m, by omega⟩ = 0 := by
  rw [tridiagSymmEig_def]
  have harg : (((m + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) = Real.pi / 2 := by
    push_cast
    have hden : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [harg, Real.cos_pi_div_two]
  ring

/-- For even `n` and `s ≠ 0`, no eigenvalue of `(n; 1; s, 0, s)` vanishes. -/
theorem tridiagSymmEig_zero_diag_ne_zero {n : ℕ} (hn : Even n) {s : ℝ} (hs : s ≠ 0)
    (j : Fin n) : tridiagSymmEig n s 0 j ≠ 0 := by
  rw [tridiagSymmEig_def, zero_add]
  intro h0
  have hs_nz : 2 * |s| ≠ 0 := by positivity
  have hcos : Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hs_nz
  let θ : ℝ := ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    refine ⟨by dsimp [θ]; positivity, ?_⟩
    dsimp [θ]
    rw [div_le_iff₀ (by positivity)]
    have hlt : ((j.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : j.val + 1 ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : θ = Real.pi / 2 :=
    Real.strictAntiOn_cos.injOn hθ_mem hpi2 (by simpa [θ, Real.cos_pi_div_two] using hcos)
  have hpi_nz : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_nz : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcross : (2 : ℝ) * ((j.val + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    dsimp [θ] at heq
    have h1 := congrArg (fun t ↦ t * (2 * ((n : ℝ) + 1))) heq
    field_simp at h1
    linarith
  have hnat : 2 * (j.val + 1) = n + 1 := by exact_mod_cast hcross
  obtain ⟨m, hm⟩ := hn
  omega

/-- `tridiagSymmEig n s δ` is nonincreasing (`Antitone`) on `Fin n`. -/
theorem antitone_tridiagSymmEig (n : ℕ) (s δ : ℝ) : Antitone (tridiagSymmEig n s δ) := by
  intro j₁ j₂ hj
  rw [tridiagSymmEig_def, tridiagSymmEig_def]
  have hmem₁ : (((j₁.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : ((j₁.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : j₁.val + 1 ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hmem₂ : (((j₂.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : ((j₂.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : j₂.val + 1 ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hle : (((j₁.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ≤
      (((j₂.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    gcongr
    exact Fin.val_le_of_le hj
  have hcos := Real.strictAntiOn_cos.antitoneOn hmem₁ hmem₂ hle
  have h2s : 0 ≤ 2 * |s| := by positivity
  linarith [mul_le_mul_of_nonneg_left hcos h2s]

/-- When `s ≠ 0`, `tridiagSymmEig n s δ` is strictly decreasing (`StrictAnti`) on `Fin n`, so all
eigenvalues of `(n; 1; s, δ, s)` are distinct. -/
theorem strictAnti_tridiagSymmEig (n : ℕ) {s : ℝ} (hs : s ≠ 0) (δ : ℝ) :
    StrictAnti (tridiagSymmEig n s δ) := by
  intro j₁ j₂ hj
  rw [tridiagSymmEig_def, tridiagSymmEig_def]
  have hmem₁ : (((j₁.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : ((j₁.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : j₁.val + 1 ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hmem₂ : (((j₂.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hlt : ((j₂.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : j₂.val + 1 ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hlt : (((j₁.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) <
      (((j₂.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    gcongr
    exact Fin.lt_def.mp hj
  have hcos := Real.strictAntiOn_cos hmem₁ hmem₂ hlt
  have h2s : 0 < 2 * |s| := by positivity
  linarith [mul_lt_mul_of_pos_left hcos h2s]

/-- Exact characteristic polynomial of `(n; 1; s, δ, s)` over `ℝ`. -/
theorem charpoly_tridiagToeplitz_symm (n : ℕ) (s δ : ℝ) :
    (tridiagToeplitz n s δ s).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (tridiagSymmEig n s δ j)) := by
  rw [tridiagToeplitz_symm_eq_dstOneMatrix_mul_diagonal, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, dstOneMatrix_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal]
  rcases le_or_gt 0 s with hs | hs
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [tridiagSymmEig_def, abs_of_nonneg hs]
  · symm
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
    change Polynomial.X - Polynomial.C (tridiagSymmEig n s δ j) =
      Polynomial.X - Polynomial.C (δ + 2 * s *
        Real.cos ((((Fin.rev j).val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)))
    rw [tridiagSymmEig_def, cos_rev_eq_neg_cos, abs_of_neg hs]
    congr 2
    ring

/-- Decreasingly sorted eigenvalues `(isHermitian_tridiagToeplitz_symm n s δ).eigenvalues₀` match
`tridiagSymmEig n s δ`. -/
theorem eigenvalues₀_tridiagToeplitz_symm (n : ℕ) (s δ : ℝ)
    (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n s δ).eigenvalues₀ j =
      tridiagSymmEig n s δ (Fin.cast (Fintype.card_fin n) j) := by
  set hT := isHermitian_tridiagToeplitz_symm n s δ
  let f : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦
    tridiagSymmEig n s δ (Fin.cast (Fintype.card_fin n) k)
  have hanti : Antitone f := fun a b hab ↦
    antitone_tridiagSymmEig n s δ (Fin.le_def.mpr (Fin.le_def.mp hab))
  have hroots : (tridiagToeplitz n s δ s).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [charpoly_tridiagToeplitz_symm, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    let e := Fin.castOrderIso (Fintype.card_fin n)
    have hfun : tridiagSymmEig n s δ = f ∘ e.symm.toEquiv := funext fun i ↦ rfl
    have hmap : Multiset.map e.symm.toEquiv (Finset.univ : Finset (Fin n)).val =
        (Finset.univ.map e.symm.toEquiv.toEmbedding).val := rfl
    rw [hfun, ← Multiset.map_map, hmap, Finset.map_univ_equiv]
  have hlist : List.ofFn hT.eigenvalues₀ = List.ofFn f := by
    have hsort := hT.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort] at hsort
    simp only [Function.comp_def, RCLike.re_to_real] at hsort
    rw [← hsort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq]
    exact List.sortedGE_iff_pairwise.mp hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_injective hlist) j

/-- Sharp positive semidefiniteness criterion for `1 ≤ n`:
`(n; 1; s, δ, s).PosSemidef ↔ 2 * |s| * cos(π / (n + 1)) ≤ δ`. -/
theorem posSemidef_tridiagToeplitz_iff {n : ℕ} (hn : 1 ≤ n) (s δ : ℝ) :
    (tridiagToeplitz n s δ s).PosSemidef ↔
      2 * |s| * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ δ := by
  set hT := isHermitian_tridiagToeplitz_symm n s δ
  rw [hT.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp only [Pi.zero_apply]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hiff : (∀ i : Fin n, 0 ≤ hT.eigenvalues i) ↔ ∀ j : Fin n, 0 ≤ tridiagSymmEig n s δ j := by
    constructor
    · intro h j
      have h1 := h (e ⟨j.val, by simp⟩)
      rw [hT.eigenvalues_apply_equivOfCardEq, eigenvalues₀_tridiagToeplitz_symm] at h1
      exact h1
    · intro h i
      rw [← Equiv.apply_symm_apply e i, hT.eigenvalues_apply_equivOfCardEq,
        eigenvalues₀_tridiagToeplitz_symm]
      exact h _
  rw [hiff]
  have hlast : tridiagSymmEig n s δ ⟨n - 1, by omega⟩ =
      δ - 2 * |s| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rw [tridiagSymmEig_def]
    have hnum : ((((n - 1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) =
        Real.pi - Real.pi / ((n : ℝ) + 1) := by
      have hn1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [hn1]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hnum, Real.cos_pi_sub]
    ring
  constructor
  · intro h
    have hmin := h ⟨n - 1, by omega⟩
    rw [hlast] at hmin
    linarith
  · intro h j
    have hj : j ≤ ⟨n - 1, by omega⟩ := by simp only [Fin.le_def]; omega
    have hanti := antitone_tridiagSymmEig n s δ hj
    rw [hlast] at hanti
    linarith

/-- Sharp positive definiteness criterion for `1 ≤ n`:
`(n; 1; s, δ, s).PosDef ↔ 2 * |s| * cos(π / (n + 1)) < δ`. -/
theorem posDef_tridiagToeplitz_iff {n : ℕ} (hn : 1 ≤ n) (s δ : ℝ) :
    (tridiagToeplitz n s δ s).PosDef ↔
      2 * |s| * Real.cos (Real.pi / ((n : ℝ) + 1)) < δ := by
  set hT := isHermitian_tridiagToeplitz_symm n s δ
  rw [hT.posDef_iff_eigenvalues_pos]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hiff : (∀ i : Fin n, 0 < hT.eigenvalues i) ↔ ∀ j : Fin n, 0 < tridiagSymmEig n s δ j := by
    constructor
    · intro h j
      have h1 := h (e ⟨j.val, by simp⟩)
      rw [hT.eigenvalues_apply_equivOfCardEq, eigenvalues₀_tridiagToeplitz_symm] at h1
      exact h1
    · intro h i
      rw [← Equiv.apply_symm_apply e i, hT.eigenvalues_apply_equivOfCardEq,
        eigenvalues₀_tridiagToeplitz_symm]
      exact h _
  rw [hiff]
  have hlast : tridiagSymmEig n s δ ⟨n - 1, by omega⟩ =
      δ - 2 * |s| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rw [tridiagSymmEig_def]
    have hnum : ((((n - 1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) =
        Real.pi - Real.pi / ((n : ℝ) + 1) := by
      have hn1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [hn1]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hnum, Real.cos_pi_sub]
    ring
  constructor
  · intro h
    have hmin := h ⟨n - 1, by omega⟩
    rw [hlast] at hmin
    linarith
  · intro h j
    have hj : j ≤ ⟨n - 1, by omega⟩ := by simp only [Fin.le_def]; omega
    have hanti := antitone_tridiagSymmEig n s δ hj
    rw [hlast] at hanti
    linarith

end RealSpectrum

/-! ### 3. Complex Characteristic Polynomial of General Tridiagonal Toeplitz Matrices -/

section ComplexCharpoly

private lemma tridiagToeplitz_isUpperTriangular {n : ℕ} {R : Type*} [Zero R] (δ τ₁ : R) :
    (tridiagToeplitz n 0 δ τ₁).IsUpperTriangular := by
  intro i j hij
  have hij' : j.val < i.val := hij
  by_cases h1 : j.val + 1 = i.val
  · exact tridiagToeplitz_apply_lower 0 δ τ₁ h1
  · exact tridiagToeplitz_apply_of_dist_gt 0 δ τ₁ (Or.inr (by omega))

/-- **Complex characteristic polynomial of a general tridiagonal Toeplitz matrix**:
for any `σ₁, δ, τ₁, s : ℂ` with `s² = σ₁ * τ₁`,
`charpoly (n; 1; σ₁, δ, τ₁) = ∏ j, (X - C (δ + 2 s cos((j + 1) π / (n + 1))))`. -/
theorem charpoly_tridiagToeplitz_complex (n : ℕ) (σ₁ δ τ₁ s : ℂ) (hs : s ^ 2 = σ₁ * τ₁) :
    (tridiagToeplitz n σ₁ δ τ₁).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (δ + 2 * s *
        ((Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ))) := by
  by_cases hprod0 : σ₁ * τ₁ = 0
  · have hs0 : s = 0 := by
      have : s ^ 2 = 0 := hs.trans hprod0
      exact sq_eq_zero_iff.mp this
    subst hs0
    simp only [mul_zero, zero_mul, add_zero]
    rcases mul_eq_zero.mp hprod0 with rfl | rfl
    · rw [Matrix.charpoly_of_isUpperTriangular _ (tridiagToeplitz_isUpperTriangular δ τ₁)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [tridiagToeplitz_apply_self]
    · rw [← Matrix.charpoly_transpose, tridiagToeplitz_transpose,
        Matrix.charpoly_of_isUpperTriangular _ (tridiagToeplitz_isUpperTriangular δ σ₁)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [tridiagToeplitz_apply_self]
  · have hσ_ne : σ₁ ≠ 0 := left_ne_zero_of_mul hprod0
    have hτ_ne : τ₁ ≠ 0 := right_ne_zero_of_mul hprod0
    have hs_ne : s ≠ 0 := fun h ↦ hprod0 (by rw [← hs, h, zero_pow two_ne_zero])
    let r : ℂ := s / σ₁
    have hr_ne : r ≠ 0 := div_ne_zero hs_ne hσ_ne
    have hσr : σ₁ * r = s := by dsimp [r]; exact mul_div_cancel₀ s hσ_ne
    have hτr : τ₁ * r⁻¹ = s := by
      dsimp [r]
      rw [inv_div]
      calc τ₁ * (σ₁ / s) = (σ₁ * τ₁) / s := by ring
        _ = s ^ 2 / s := by rw [← hs]
        _ = s := by rw [sq, mul_div_cancel_right₀ s hs_ne]
    let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j : Fin n ↦ r ^ j.val)
    let Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j : Fin n ↦ (r⁻¹) ^ j.val)
    have hDDinv : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun j ↦ ?_)
      rw [← mul_pow, mul_inv_cancel₀ hr_ne, one_pow]
    have hconj : D * tridiagToeplitz n σ₁ δ τ₁ * Dinv = tridiagToeplitz n s δ s := by
      ext i j
      rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]
      by_cases h0 : i = j
      · subst h0
        simp only [tridiagToeplitz_apply_self]
        rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hr_ne, one_pow, mul_one]
      · by_cases hup : i.val + 1 = j.val
        · rw [tridiagToeplitz_apply_upper σ₁ δ τ₁ hup, tridiagToeplitz_apply_upper s δ s hup]
          have hpow : (r⁻¹) ^ j.val = r⁻¹ * (r⁻¹) ^ i.val := by
            rw [← hup, pow_succ']
          rw [hpow]
          calc r ^ i.val * (τ₁ * (r⁻¹ * (r⁻¹) ^ i.val))
              = (τ₁ * r⁻¹) * (r * r⁻¹) ^ i.val := by rw [mul_pow]; ring
            _ = s * 1 ^ i.val := by rw [hτr, mul_inv_cancel₀ hr_ne]
            _ = s := by simp
        · by_cases hlo : j.val + 1 = i.val
          · rw [tridiagToeplitz_apply_lower σ₁ δ τ₁ hlo, tridiagToeplitz_apply_lower s δ s hlo]
            have hpow : r ^ i.val = r * r ^ j.val := by
              rw [← hlo, pow_succ']
            rw [hpow]
            calc r * r ^ j.val * (σ₁ * (r⁻¹) ^ j.val)
                = (σ₁ * r) * (r * r⁻¹) ^ j.val := by rw [mul_pow]; ring
              _ = s * 1 ^ j.val := by rw [hσr, mul_inv_cancel₀ hr_ne]
              _ = s := by simp
          · have hgt : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
              have hne : i.val ≠ j.val := Fin.val_ne_of_ne h0
              omega
            rw [tridiagToeplitz_apply_of_dist_gt σ₁ δ τ₁ hgt,
              tridiagToeplitz_apply_of_dist_gt s δ s hgt]
            simp
    have hcp1 : (tridiagToeplitz n σ₁ δ τ₁).charpoly = (tridiagToeplitz n s δ s).charpoly := by
      rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        show Dinv * D = D * Dinv from by
          simp [D, Dinv, diagonal_mul_diagonal, mul_comm],
        hDDinv, Matrix.one_mul]
    let Q : Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix (dstOneMatrix n)
    have hQQ : Q * Q = 1 := by
      rw [← map_mul, dstOneMatrix_mul_self, map_one]
    have hP_c : Complex.ofRealHom.mapMatrix (poissonTridiag n) =
        Q * diagonal (fun j : Fin n ↦ (poissonTridiagEig n j : ℂ)) * Q := by
      have h := congrArg Complex.ofRealHom.mapMatrix (poissonTridiag_eq_dstOneMatrix_mul_diagonal n)
      have hdiag : Complex.ofRealHom.mapMatrix (diagonal (poissonTridiagEig n)) =
          diagonal (fun j : Fin n ↦ (poissonTridiagEig n j : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      simpa only [map_mul, ← hdiag] using h
    have hT_c : tridiagToeplitz n s δ s =
        Q * diagonal (fun j : Fin n ↦ δ + 2 * s *
          ((Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ)) * Q := by
      have hsplit : tridiagToeplitz n s δ s =
          (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℂ) -
            s • Complex.ofRealHom.mapMatrix (poissonTridiag n) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, poissonTridiag_apply]
        by_cases h0 : i = j
        · subst h0; simp [Matrix.one_apply_eq]; ring
        · rw [Matrix.one_apply_ne h0, mul_zero, zero_sub]
          have hne : i.val ≠ j.val := Fin.val_ne_of_ne h0
          by_cases hup : i.val + 1 = j.val
          · rw [tridiagToeplitz_apply_upper s δ s hup]; simp [hne, hup]
          · by_cases hlo : j.val + 1 = i.val
            · rw [tridiagToeplitz_apply_lower s δ s hlo]; simp [hne, hup, hlo]
            · have hgt : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
              rw [tridiagToeplitz_apply_of_dist_gt s δ s hgt]; simp [hne, hup, hlo]
      have h1_c : (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          Q * diagonal (fun _ : Fin n ↦ δ + 2 * s) * Q := by
        have hD : diagonal (fun _ : Fin n ↦ δ + 2 * s) =
            (δ + 2 * s) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hD, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hQQ]
      have h2_c : s • (Q * diagonal (fun j : Fin n ↦ (poissonTridiagEig n j : ℂ)) * Q) =
          Q * diagonal (fun j : Fin n ↦ s * (poissonTridiagEig n j : ℂ)) * Q := by
        rw [← smul_mul_assoc, ← mul_smul_comm]
        congr 2
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsplit, hP_c, h1_c, h2_c, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 2
      refine congrArg diagonal (funext fun j ↦ ?_)
      rw [poissonTridiagEig_eq_two_sub_two_cos,
        show ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
          (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) by push_cast; rfl]
      push_cast
      ring
    rw [hcp1, hT_c, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul,
      Matrix.charpoly_diagonal]

end ComplexCharpoly

/-! ### 4. Zero-Diagonal Tridiagonal Spectra and Projection Obstructions -/

section ZeroDiagObstruction

open scoped Matrix.Norms.Frobenius

/-- Spectral negation symmetry for `(n; 1; s, 0, s)`: `λ_{n-1-j} = -λ_j`. -/
theorem eigenvalues₀_tridiagToeplitz_zero_diag_rev {n : ℕ} (s : ℝ)
    (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n s 0).eigenvalues₀ (Fin.rev j) =
      -(isHermitian_tridiagToeplitz_symm n s 0).eigenvalues₀ j := by
  rw [eigenvalues₀_tridiagToeplitz_symm, eigenvalues₀_tridiagToeplitz_symm]
  have hcast : Fin.cast (Fintype.card_fin n) (Fin.rev j) =
      Fin.rev (Fin.cast (Fintype.card_fin n) j) := Fin.ext (by simp)
  rw [hcast, tridiagSymmEig_zero_diag_rev]

/-- For odd `n = 2 m + 1`, the middle eigenvalue of `(n; 1; s, 0, s)` vanishes. -/
theorem eigenvalues₀_tridiagToeplitz_zero_diag_mid {m : ℕ} (s : ℝ) :
    (isHermitian_tridiagToeplitz_symm (2 * m + 1) s 0).eigenvalues₀
      ⟨m, by simp only [Fintype.card_fin]; omega⟩ = 0 := by
  rw [eigenvalues₀_tridiagToeplitz_symm]
  exact tridiagSymmEig_zero_diag_mid m s

/-- For even `n` and `s ≠ 0`, no eigenvalue of `(n; 1; s, 0, s)` vanishes. -/
theorem eigenvalues₀_tridiagToeplitz_zero_diag_ne_zero {n : ℕ} (hn : Even n) {s : ℝ}
    (hs : s ≠ 0) (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n s 0).eigenvalues₀ j ≠ 0 := by
  rw [eigenvalues₀_tridiagToeplitz_symm]
  exact tridiagSymmEig_zero_diag_ne_zero hn hs _

/-- Exact negative-eigenvalue squared Frobenius energy of `(n; 1; s, 0, s)`:
`∑_{λ_j < 0} λ_j² = (n - 1) s²`. -/
theorem sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag (n : ℕ) (s : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
        (isHermitian_tridiagToeplitz_symm n s 0).eigenvalues j < 0),
      (isHermitian_tridiagToeplitz_symm n s 0).eigenvalues j ^ 2 =
      ((n - 1 : ℕ) : ℝ) * s ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    let n' := m + 1
    set S := tridiagToeplitz n' s 0 s
    set hS := isHermitian_tridiagToeplitz_symm n' s 0
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n')))
    have hnorm_sq : ‖S‖ ^ 2 = 2 * ((n' - 1 : ℕ) : ℝ) * s ^ 2 := by
      have h1 : S = bandedToeplitz n' 1 (fun _ ↦ s) 0 (fun _ ↦ s) := rfl
      rw [h1, frobenius_norm_sq_bandedToeplitz (by omega : 1 ≤ n')]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
      ring
    have hspec : ‖S‖ ^ 2 = ∑ k : Fin (Fintype.card (Fin n')), hS.eigenvalues₀ k ^ 2 :=
      frobenius_norm_sq_eq_sum_sq_eigenvalues₀ hS
    have hpart : ∑ k : Fin (Fintype.card (Fin n')), hS.eigenvalues₀ k ^ 2 =
        (∑ k ∈ Finset.univ.filter (fun k ↦ hS.eigenvalues₀ k < 0), hS.eigenvalues₀ k ^ 2) +
        (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < hS.eigenvalues₀ k), hS.eigenvalues₀ k ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin (Fintype.card (Fin n')) ↦ hS.eigenvalues₀ k < 0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun k : Fin (Fintype.card (Fin n')) ↦ ¬hS.eigenvalues₀ k < 0))
        (p := fun k : Fin (Fintype.card (Fin n')) ↦ 0 < hS.eigenvalues₀ k)]
      have hfilt1 : (Finset.univ.filter (fun k ↦ ¬hS.eigenvalues₀ k < 0)).filter
            (fun k ↦ 0 < hS.eigenvalues₀ k) =
          Finset.univ.filter (fun k ↦ 0 < hS.eigenvalues₀ k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
      have hzero : ∑ k ∈ (Finset.univ.filter (fun k ↦ ¬hS.eigenvalues₀ k < 0)).filter
            (fun k ↦ ¬0 < hS.eigenvalues₀ k), hS.eigenvalues₀ k ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have heq0 : hS.eigenvalues₀ k = 0 := le_antisymm hk.2 hk.1
        rw [heq0, zero_pow two_ne_zero]
      rw [hfilt1, hzero, add_zero]
    have hpos_eq :
        (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < hS.eigenvalues₀ k), hS.eigenvalues₀ k ^ 2) =
          ∑ k ∈ Finset.univ.filter (fun k ↦ hS.eigenvalues₀ k < 0), hS.eigenvalues₀ k ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ Fin.rev k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [eigenvalues₀_tridiagToeplitz_zero_diag_rev]
        linarith
      · intro k₁ _ k₂ _ hEq
        exact Fin.rev_injective hEq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨Fin.rev k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev k⟩
        rw [eigenvalues₀_tridiagToeplitz_zero_diag_rev]
        linarith
      · intro k _
        rw [eigenvalues₀_tridiagToeplitz_zero_diag_rev, neg_sq]
    have hreidx :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n' ↦ hS.eigenvalues j < 0),
            hS.eigenvalues j ^ 2) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n')) ↦ hS.eigenvalues₀ k < 0),
            hS.eigenvalues₀ k ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have h1 := hS.eigenvalues_apply_equivOfCardEq (e.symm j)
        rw [Equiv.apply_symm_apply] at h1
        rwa [← h1]
      · intro j₁ _ j₂ _ hEq
        exact e.symm.injective hEq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.symm_apply_apply e k⟩
        rwa [hS.eigenvalues_apply_equivOfCardEq]
      · intro j _
        conv_lhs => rw [← Equiv.apply_symm_apply e j, hS.eigenvalues_apply_equivOfCardEq]
    rw [hreidx]
    linarith

/-- Exact squared unstructured PSD distance for a zero-diagonal tridiagonal Toeplitz matrix:
`δ_F^+((n; 1; σ₁, 0, τ₁))² = ((n - 1) / 4)(3 σ₁² + 3 τ₁² - 2 σ₁ τ₁)` (`1 ≤ n`). -/
theorem psdDist_tridiagToeplitz_zero_diag_sq {n : ℕ} (hn : 1 ≤ n) (σ₁ τ₁ : ℝ) :
    psdDist (tridiagToeplitz n σ₁ 0 τ₁) ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 4 * (3 * σ₁ ^ 2 + 3 * τ₁ ^ 2 - 2 * σ₁ * τ₁) := by
  have h1 : tridiagToeplitz n σ₁ 0 τ₁ = bandedToeplitz n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁) := rfl
  rw [h1, psdDist_bandedToeplitz_sq hn]
  have hsym : bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁) =
      tridiagToeplitz n ((σ₁ + τ₁) / 2) 0 ((σ₁ + τ₁) / 2) := by
    rw [bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz]
  have heig :
      (isHermitian_bandedToeplitzSymPart (n := n) (k := 1) (fun _ ↦ σ₁) 0
          (fun _ ↦ τ₁)).eigenvalues =
        (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0).eigenvalues := by
    congr 1
  simp only [heig]
  rw [sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
  ring

/-- Spectral obstruction for `3 ≤ n` and `s ≠ 0`: no symmetric tridiagonal Toeplitz matrix
`(n; 1; s', δ', s')` has the same sorted eigenvalues as `(n; 1; s, 0, s)_+`. -/
theorem not_exists_tridiagToeplitz_eigenvalues₀_eq_posSemidefPart_zero_diag {n : ℕ}
    (hn : 3 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ s' δ' : ℝ,
      (isHermitian_tridiagToeplitz_symm n s' δ').eigenvalues₀ =
        (isHermitian_tridiagToeplitz_symm n s 0).isHermitian_posSemidefPart.eigenvalues₀ := by
  rintro ⟨s', δ', hEq⟩
  set hS := isHermitian_tridiagToeplitz_symm n s 0
  set hT := isHermitian_tridiagToeplitz_symm n s' δ'
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp only [Fintype.card_fin]; omega⟩
  let k1 : Fin (Fintype.card (Fin n)) := ⟨n - 2, by simp only [Fintype.card_fin]; omega⟩
  let k2 : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hS0 : 0 < hS.eigenvalues₀ k0 := by
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def, zero_add]
    have hcos : 0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have hpi := Real.pi_pos
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        nlinarith [div_pos hpi hn_pos]
      · rw [div_lt_div_iff₀ (by positivity) two_pos]
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    have harg : ((((Fin.cast (Fintype.card_fin n) k0).val + 1 : ℕ) : ℝ) * Real.pi /
        ((n : ℝ) + 1)) = Real.pi / ((n : ℝ) + 1) := by
      simp [k0]
    rw [harg]
    exact mul_pos (mul_pos two_pos (abs_pos.mpr hs)) hcos
  have hS1 : hS.eigenvalues₀ k1 ≤ 0 := by
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def, zero_add]
    have hle : Real.pi / 2 ≤ ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      nlinarith [Real.pi_pos]
    have hlt_pi : ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) ≤ Real.pi + Real.pi / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      nlinarith [Real.pi_pos]
    have hcos : Real.cos (((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle hlt_pi
    have harg : ((((Fin.cast (Fintype.card_fin n) k1).val + 1 : ℕ) : ℝ) * Real.pi /
        ((n : ℝ) + 1)) = ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      simp only [k1, Fin.val_cast]
      have : n - 2 + 1 = n - 1 := by omega
      rw [this]
    rw [harg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
  have hS2 : hS.eigenvalues₀ k2 ≤ 0 :=
    le_trans (hS.eigenvalues₀_antitone (by simp only [Fin.le_def, k1, k2]; omega)) hS1
  have hp0 : 0 < hT.eigenvalues₀ k0 := by
    rw [congrFun hEq k0, hS.eigenvalues₀_posSemidefPart]
    exact lt_max_of_lt_left hS0
  have hp1 : hT.eigenvalues₀ k1 = 0 := by
    rw [congrFun hEq k1, hS.eigenvalues₀_posSemidefPart, max_eq_right hS1]
  have hp2 : hT.eigenvalues₀ k2 = 0 := by
    rw [congrFun hEq k2, hS.eigenvalues₀_posSemidefPart, max_eq_right hS2]
  by_cases hs' : s' = 0
  · subst hs'
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_zero_offdiag] at hp0 hp2
    linarith
  · have hlt : Fin.cast (Fintype.card_fin n) k1 < Fin.cast (Fintype.card_fin n) k2 := by
      simp only [Fin.lt_def, Fin.val_cast, k1, k2]; omega
    have hstrict := strictAnti_tridiagSymmEig n hs' δ' hlt
    rw [← eigenvalues₀_tridiagToeplitz_symm n s' δ' k1,
      ← eigenvalues₀_tridiagToeplitz_symm n s' δ' k2, hp1, hp2] at hstrict
    exact lt_irrefl 0 hstrict

/-- Concrete `n = 2` witness: `(2; 1; s, 0, s)_+ = (2; 1; s / 2, |s| / 2, s / 2)` is itself
symmetric tridiagonal Toeplitz. -/
theorem posSemidefPart_tridiagToeplitz_two_zero_diag (s : ℝ) :
    (isHermitian_tridiagToeplitz_symm 2 s 0).posSemidefPart =
      tridiagToeplitz 2 (s / 2) (|s| / 2) (s / 2) := by
  set S := tridiagToeplitz 2 s 0 s
  set hS := isHermitian_tridiagToeplitz_symm 2 s 0
  let X := tridiagToeplitz 2 (s / 2) (|s| / 2) (s / 2)
  have hX_psd : X.PosSemidef := by
    rw [posSemidef_tridiagToeplitz_iff (by norm_num : 1 ≤ 2)]
    have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
    rw [harg, Real.cos_pi_div_three, abs_div, abs_two]
    linarith
  have hSX : ‖S - X‖ ^ 2 = s ^ 2 := by
    have hsub : S - X = bandedToeplitz 2 1 (fun _ ↦ s / 2) (-(|s| / 2)) (fun _ ↦ s / 2) := by
      change bandedToeplitz 2 1 (fun _ ↦ s) 0 (fun _ ↦ s) -
          bandedToeplitz 2 1 (fun _ ↦ s / 2) (|s| / 2) (fun _ ↦ s / 2) = _
      rw [bandedToeplitz_sub]
      congr 1
      · ext j; simp only [Pi.sub_apply]; ring
      · ring
      · ext j; simp only [Pi.sub_apply]; ring
    rw [hsub, frobenius_norm_sq_bandedToeplitz (by norm_num : 1 ≤ 2)]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    norm_num
    nlinarith [hsq]
  have hSpos : ‖S - hS.posSemidefPart‖ ^ 2 = s ^ 2 := by
    rw [frobenius_norm_sq_sub_posSemidefPart hS,
      sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag]
    norm_num
  have hnorm_eq : ‖S - X‖ = ‖S - hS.posSemidefPart‖ := by
    refine le_antisymm
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  exact ((hS.frobenius_norm_sub_posSemidefPart_eq_iff hX_psd).mp hnorm_eq).symm

end ZeroDiagObstruction

end Matrix
