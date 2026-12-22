module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bipartite Quantum States, Purity, Linear Entropy, and Pure-State Entanglement

For finite-dimensional matrix algebras `Matrix m m 𝕜` and bipartite tensor-product algebras
`Matrix (m × n) (m × n) 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module develops purity, linear
entropy, base-2 von Neumann entropy, bipartite quantum mutual information, rank-one pure-state
density matrices, Schmidt spectral symmetry of bipartite pure states, product-state
disentanglement, and a concrete maximally entangled two-qubit Bell-state witness.

## Main declarations

- `Matrix.purity`, `Matrix.purity_def`, `Matrix.purity_apply`, `Matrix.purity_zero`,
  `Matrix.purity_conjTranspose`, `Matrix.purity_transpose`, `Matrix.purity_submatrix_equiv`,
  `Matrix.linearEntropy`, `Matrix.linearEntropy_def`, `Matrix.linearEntropy_add_purity`,
  `Matrix.purity_add_linearEntropy`, `Matrix.IsHermitian.purity_eq_sum_sq_eigenvalues`,
  `Matrix.PosSemidef.purity_nonneg`, `Matrix.IsDensityMatrix.purity_le_one`,
  `Matrix.IsDensityMatrix.inv_card_le_purity`, `Matrix.IsDensityMatrix.linearEntropy_nonneg`,
  `Matrix.IsDensityMatrix.linearEntropy_le`, `Matrix.purity_inv_card_smul_one`,
  `Matrix.linearEntropy_inv_card_smul_one`, `Matrix.purity_kronecker`.
- `Matrix.vonNeumannEntropyTwo`, `Matrix.vonNeumannEntropyTwo_def`,
  `Matrix.vonNeumannEntropyTwo_zero`, `Matrix.vonNeumannEntropyTwo_one`,
  `Matrix.IsDensityMatrix.vonNeumannEntropyTwo_nonneg`, `Matrix.vonNeumannEntropyTwo_nonneg`,
  `Matrix.IsDensityMatrix.vonNeumannEntropyTwo_le_log_card`,
  `Matrix.vonNeumannEntropyTwo_le_log_card`, `Matrix.vonNeumannEntropyTwo_inv_card_smul_one`,
  `Matrix.vonNeumannEntropyTwo_submatrix_equiv`, `Matrix.IsDensityMatrix.partialTraceRight`,
  `Matrix.IsDensityMatrix.partialTraceLeft`, `Matrix.quantumMutualInfo`,
  `Matrix.quantumMutualInfo_def`, `Matrix.quantumMutualInfoTwo`, `Matrix.quantumMutualInfoTwo_def`,
  `Matrix.quantumMutualInfoTwo_eq_div_log_two`, `Matrix.IsDensityMatrix.quantumMutualInfo_nonneg`,
  `Matrix.IsDensityMatrix.quantumMutualInfoTwo_nonneg`,
  `Matrix.IsDensityMatrix.quantumMutualInfo_le`, `Matrix.IsDensityMatrix.quantumMutualInfoTwo_le`.
- `Matrix.pureVecDensity`, `Matrix.pureVecDensity_def`, `Matrix.pureVecDensity_apply`,
  `Matrix.pureStateDensity`, `Matrix.pureStateDensity_def`, `Matrix.pureStateDensity_apply`,
  `Matrix.pureVecDensity_isHermitian`, `Matrix.pureStateDensity_isHermitian`,
  `Matrix.pureVecDensity_posSemidef`, `Matrix.pureStateDensity_posSemidef`,
  `Matrix.trace_pureVecDensity`, `Matrix.re_trace_pureVecDensity`, `Matrix.trace_pureStateDensity`,
  `Matrix.isDensityMatrix_pureVecDensity`, `Matrix.isDensityMatrix_pureStateDensity`,
  `Matrix.pureVecDensity_mul_self`, `Matrix.pureVecDensity_mul_self_of_norm_eq_one`,
  `Matrix.pureStateDensity_mul_self`, `Matrix.pureStateDensity_mul_self_of_norm_eq_one`,
  `Matrix.purity_pureVecDensity`, `Matrix.purity_pureVecDensity_of_norm_eq_one`,
  `Matrix.purity_pureStateDensity`, `Matrix.purity_pureStateDensity_of_norm_eq_one`,
  `Matrix.linearEntropy_pureVecDensity`, `Matrix.linearEntropy_pureVecDensity_of_norm_eq_one`,
  `Matrix.linearEntropy_pureStateDensity`, `Matrix.linearEntropy_pureStateDensity_of_norm_eq_one`,
  `Matrix.IsHermitian.vonNeumannEntropy_eq_zero_of_mul_self`,
  `Matrix.vonNeumannEntropy_pureVecDensity`, `Matrix.vonNeumannEntropyTwo_pureVecDensity`,
  `Matrix.vonNeumannEntropy_pureStateDensity`, `Matrix.vonNeumannEntropyTwo_pureStateDensity`.
- `Matrix.unflattenBipartite`, `Matrix.unflattenBipartite_def`, `Matrix.unflattenBipartite_apply`,
  `Matrix.partialTraceRight_pureVecDensity`, `Matrix.partialTraceLeft_pureVecDensity`,
  `Matrix.trace_mul_conjTranspose_pow_eq`, `Matrix.purity_mul_conjTranspose_eq`,
  `Matrix.purity_partialTraceRight_pureVecDensity`,
  `Matrix.purity_partialTraceRight_pureStateDensity`,
  `Matrix.linearEntropy_partialTraceRight_pureVecDensity`,
  `Matrix.IsHermitian.vonNeumannEntropy_transpose`, `Matrix.vonNeumannEntropy_mul_conjTranspose_eq`,
  `Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity`,
  `Matrix.vonNeumannEntropy_partialTraceRight_pureStateDensity`,
  `Matrix.vonNeumannEntropyTwo_partialTraceRight_pureVecDensity`,
  `Matrix.quantumMutualInfo_pureVecDensity`, `Matrix.quantumMutualInfo_pureStateDensity`,
  `Matrix.quantumMutualInfoTwo_pureVecDensity`, `Matrix.quantumMutualInfoTwo_pureStateDensity`,
  `Matrix.pureVecDensity_prod`, `Matrix.partialTraceRight_pureVecDensity_prod`,
  `Matrix.partialTraceLeft_pureVecDensity_prod`,
  `Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity_prod`,
  `Matrix.quantumMutualInfo_pureVecDensity_prod`,
  `Matrix.purity_partialTraceRight_pureVecDensity_prod`,
  `Matrix.linearEntropy_partialTraceRight_pureVecDensity_prod`.
- `Matrix.bellState`, `Matrix.bellState_def`, `Matrix.bellState_apply`,
  `Matrix.sum_norm_sq_bellState`, `Matrix.isDensityMatrix_pureVecDensity_bellState`,
  `Matrix.partialTraceRight_pureVecDensity_bellState`,
  `Matrix.partialTraceLeft_pureVecDensity_bellState`,
  `Matrix.vonNeumannEntropy_partialTraceRight_bellState`,
  `Matrix.vonNeumannEntropyTwo_partialTraceRight_bellState`,
  `Matrix.purity_partialTraceRight_bellState`, `Matrix.linearEntropy_partialTraceRight_bellState`,
  `Matrix.quantumMutualInfo_bellState`, `Matrix.quantumMutualInfoTwo_bellState`,
  `Matrix.exists_bellState_maximally_entangled`.

## References

* Cyrille Yetuyetu Kesiku, Begonya Garcia-Zapirain, *How Quantum Circuits Actually Learn: A
  Causal Identification of Genuine Quantum Contributions*, arXiv:2603.16321 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### Section 1: Purity and Linear Entropy -/

section PurityBasic

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- The *purity* `Tr (ρ^2)` of a square matrix `ρ` over an `RCLike` field, defined as the real
part of `Tr (ρ * ρ)`. For a density matrix `ρ`, `purity ρ` lies in `[(card m)⁻¹, 1]`, equaling
`1` on pure states and `(card m)⁻¹` on the maximally mixed state. -/
def purity (ρ : Matrix m m 𝕜) : ℝ := RCLike.re (ρ * ρ).trace

/-- Definitional expansion of `Matrix.purity`. -/
theorem purity_def (ρ : Matrix m m 𝕜) : ρ.purity = RCLike.re (ρ * ρ).trace := by rfl

/-- Simp-normal expansion of `Matrix.purity`. -/
@[simp, grind =]
theorem purity_apply (ρ : Matrix m m 𝕜) : ρ.purity = RCLike.re (ρ * ρ).trace := by rfl

/-- The zero matrix has purity `0`. -/
theorem purity_zero : (0 : Matrix m m 𝕜).purity = 0 := by simp

/-- Conjugate transposition preserves purity. -/
theorem purity_conjTranspose (ρ : Matrix m m 𝕜) : ρᴴ.purity = ρ.purity := by
  rw [purity_def, purity_def, ← conjTranspose_mul, trace_conjTranspose, RCLike.star_def,
    RCLike.conj_re]

/-- Transposition preserves purity. -/
theorem purity_transpose (ρ : Matrix m m 𝕜) : ρᵀ.purity = ρ.purity := by
  rw [purity_def, purity_def, ← transpose_mul, trace_transpose]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves purity. -/
theorem purity_submatrix_equiv {n : Type*} [Fintype n] (e : n ≃ m) (ρ : Matrix m m 𝕜) :
    (ρ.submatrix e e).purity = ρ.purity := by
  have hmul : ρ.submatrix e e * ρ.submatrix e e = (ρ * ρ).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply]
    exact Equiv.sum_comp e fun k ↦ ρ (e i) k * ρ k (e j)
  rw [purity_def, purity_def, hmul]
  congr 1
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ (ρ * ρ) i i

/-- The *linear entropy* `1 - Tr (ρ^2)` of a square matrix `ρ`, measuring mixedness as the
complement of purity. -/
def linearEntropy (ρ : Matrix m m 𝕜) : ℝ := 1 - ρ.purity

/-- Definitional expansion of `Matrix.linearEntropy`. -/
theorem linearEntropy_def (ρ : Matrix m m 𝕜) : ρ.linearEntropy = 1 - ρ.purity := by rfl

/-- Linear entropy and purity sum to `1`. -/
theorem linearEntropy_add_purity (ρ : Matrix m m 𝕜) : ρ.linearEntropy + ρ.purity = 1 :=
  sub_add_cancel 1 ρ.purity

/-- Purity and linear entropy sum to `1`. -/
theorem purity_add_linearEntropy (ρ : Matrix m m 𝕜) : ρ.purity + ρ.linearEntropy = 1 := by
  linarith [linearEntropy_def ρ]

end PurityBasic

section PuritySpectral

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- For a Hermitian matrix `ρ`, the purity `Tr (ρ^2)` equals the sum of the squares of its real
eigenvalues. -/
theorem IsHermitian.purity_eq_sum_sq_eigenvalues [DecidableEq m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) :
    ρ.purity = ∑ i, hρ.eigenvalues i ^ 2 := by
  rw [purity_def, ← sq, hρ.trace_pow_eq_sum_eigenvalues_pow 2]
  simp only [← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re]

/-- The purity of any positive semidefinite matrix is nonnegative. -/
theorem PosSemidef.purity_nonneg {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) : 0 ≤ ρ.purity := by
  classical
  rw [hρ.isHermitian.purity_eq_sum_sq_eigenvalues]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (hρ.1.eigenvalues i)

private lemma IsDensityMatrix.sum_eigenvalues [DecidableEq m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
  have htr := hρ.isHermitian.trace_eq_sum_eigenvalues
  have hre := congrArg RCLike.re htr
  rw [hρ.re_trace, map_sum] at hre
  simpa only [RCLike.ofReal_re] using hre.symm

/-- Every density matrix has purity at most `1`. -/
theorem IsDensityMatrix.purity_le_one {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.purity ≤ 1 := by
  classical
  rw [hρ.isHermitian.purity_eq_sum_sq_eigenvalues, ← hρ.sum_eigenvalues]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ hρ.isHermitian.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
  have h1 : hρ.isHermitian.eigenvalues i ≤ 1 := by
    calc hρ.isHermitian.eigenvalues i
        ≤ ∑ j, hρ.isHermitian.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
      _ = 1 := hρ.sum_eigenvalues
  nlinarith

/-- For any density matrix `ρ` on `m`, `(card m)⁻¹ ≤ ρ.purity` (Cauchy–Schwarz lower bound). -/
theorem IsDensityMatrix.inv_card_le_purity {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    (Fintype.card m : ℝ)⁻¹ ≤ ρ.purity := by
  classical
  have : Nonempty m := hρ.nonempty
  have hcard : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : m ↦ (1 : ℝ))
    hρ.isHermitian.eigenvalues
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hρ.sum_eigenvalues, ← hρ.isHermitian.purity_eq_sum_sq_eigenvalues] at hcs
  rw [inv_eq_one_div, div_le_iff₀' hcard]
  linarith

/-- Every density matrix has nonnegative linear entropy. -/
theorem IsDensityMatrix.linearEntropy_nonneg {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.linearEntropy :=
  sub_nonneg.mpr hρ.purity_le_one

/-- For any density matrix `ρ` on `m`, `ρ.linearEntropy ≤ 1 - (card m)⁻¹`. -/
theorem IsDensityMatrix.linearEntropy_le {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.linearEntropy ≤ 1 - (Fintype.card m : ℝ)⁻¹ :=
  sub_le_sub_left hρ.inv_card_le_purity 1

/-- On a nonempty index type `m`, the maximally mixed state `(card m)⁻¹ • 1` has purity
`(card m)⁻¹`. -/
theorem purity_inv_card_smul_one [DecidableEq m] [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).purity = (Fintype.card m : ℝ)⁻¹ := by
  have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [purity_def, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, trace_smul, trace_one,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, RCLike.natCast_re]
  field_simp [hcard]

/-- On a nonempty index type `m`, the maximally mixed state `(card m)⁻¹ • 1` has linear entropy
`1 - (card m)⁻¹`. -/
theorem linearEntropy_inv_card_smul_one [DecidableEq m] [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).linearEntropy =
      1 - (Fintype.card m : ℝ)⁻¹ := by
  rw [linearEntropy_def, purity_inv_card_smul_one]

private lemma IsHermitian.ofReal_purity {M : Matrix m m 𝕜} (hM : M.IsHermitian) :
    ((M.purity : ℝ) : 𝕜) = (M * M).trace := by
  have hMM : (M * M).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hM.eq]
  have hconj : star (M * M).trace = (M * M).trace := by
    rw [← trace_conjTranspose, hMM.eq]
  exact RCLike.conj_eq_iff_re.mp hconj

/-- Purity is multiplicative under Kronecker products of Hermitian matrices. -/
theorem purity_kronecker {n : Type*} [Fintype n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).purity = A.purity * B.purity := by
  rw [purity_def, ← mul_kronecker_mul, trace_kronecker, ← hA.ofReal_purity, ← hB.ofReal_purity,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

end PuritySpectral

/-! ### Section 2: Base-2 von Neumann Entropy and Quantum Mutual Information -/

section EntropyTwoAndMutualInfo

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The base-2 *von Neumann entropy* `S₂(ρ) = S(ρ) / log 2` (in bits) of a square matrix `ρ`. -/
def vonNeumannEntropyTwo (ρ : Matrix m m 𝕜) : ℝ := ρ.vonNeumannEntropy / Real.log 2

/-- Definitional expansion of `Matrix.vonNeumannEntropyTwo`. -/
theorem vonNeumannEntropyTwo_def (ρ : Matrix m m 𝕜) :
    ρ.vonNeumannEntropyTwo = ρ.vonNeumannEntropy / Real.log 2 := by rfl

/-- The base-2 von Neumann entropy of the zero matrix is `0`. -/
@[simp]
theorem vonNeumannEntropyTwo_zero : (0 : Matrix m m 𝕜).vonNeumannEntropyTwo = 0 := by
  simp [vonNeumannEntropyTwo_def]

/-- The base-2 von Neumann entropy of the identity matrix is `0`. -/
@[simp]
theorem vonNeumannEntropyTwo_one : (1 : Matrix m m 𝕜).vonNeumannEntropyTwo = 0 := by
  simp [vonNeumannEntropyTwo_def]

/-- The base-2 von Neumann entropy of a density matrix is nonnegative. -/
theorem IsDensityMatrix.vonNeumannEntropyTwo_nonneg {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.vonNeumannEntropyTwo :=
  div_nonneg hρ.vonNeumannEntropy_nonneg (Real.log_pos one_lt_two).le

/-- The base-2 von Neumann entropy of a density matrix is nonnegative. -/
theorem vonNeumannEntropyTwo_nonneg {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.vonNeumannEntropyTwo :=
  hρ.vonNeumannEntropyTwo_nonneg

/-- The base-2 von Neumann entropy of a density matrix is bounded above by `log (card m) / log 2`.
-/
theorem IsDensityMatrix.vonNeumannEntropyTwo_le_log_card {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropyTwo ≤ Real.log (Fintype.card m) / Real.log 2 :=
  div_le_div_of_nonneg_right hρ.vonNeumannEntropy_le_log_card (Real.log_pos one_lt_two).le

/-- The base-2 von Neumann entropy of a density matrix is bounded above by `log (card m) / log 2`.
-/
theorem vonNeumannEntropyTwo_le_log_card {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropyTwo ≤ Real.log (Fintype.card m) / Real.log 2 :=
  hρ.vonNeumannEntropyTwo_le_log_card

/-- On a nonempty index type `m`, the maximally mixed state `(card m)⁻¹ • 1` has base-2 von Neumann
entropy `log (card m) / log 2`. -/
theorem vonNeumannEntropyTwo_inv_card_smul_one [Nonempty m] :
    ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)).vonNeumannEntropyTwo =
      Real.log (Fintype.card m) / Real.log 2 := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropy_inv_card_smul_one]

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves base-2 von Neumann
entropy. -/
@[simp, grind =]
theorem vonNeumannEntropyTwo_submatrix_equiv [Fintype n] [DecidableEq n] (e : n ≃ m)
    (ρ : Matrix m m 𝕜) :
    (ρ.submatrix e e).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropyTwo_def, vonNeumannEntropy_submatrix_equiv]

omit [DecidableEq m] in
/-- Tracing out the second subsystem of a bipartite density matrix yields a density matrix on the
first subsystem. -/
theorem IsDensityMatrix.partialTraceRight [Fintype n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.partialTraceRight, (trace_partialTraceRight ρ).trans hρ.trace⟩

omit [DecidableEq m] in
/-- Tracing out the first subsystem of a bipartite density matrix yields a density matrix on the
second subsystem. -/
theorem IsDensityMatrix.partialTraceLeft [Fintype n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.partialTraceLeft, (trace_partialTraceLeft ρ).trans hρ.trace⟩

variable [Fintype n] [DecidableEq n]

/-- The *bipartite quantum mutual information* `I(A : B)_ρ = S(Tr₂ ρ) + S(Tr₁ ρ) - S(ρ)` (in nats)
of a matrix `ρ` indexed by `m × n`. -/
def quantumMutualInfo (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
    ρ.vonNeumannEntropy

/-- Definitional expansion of `Matrix.quantumMutualInfo`. -/
theorem quantumMutualInfo_def (ρ : Matrix (m × n) (m × n) 𝕜) :
    ρ.quantumMutualInfo =
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy := by rfl

/-- The *base-2 bipartite quantum mutual information* `I₂(A : B)_ρ = S₂(Tr₂ ρ) + S₂(Tr₁ ρ) - S₂(ρ)`
(in bits) of a matrix `ρ` indexed by `m × n`. -/
def quantumMutualInfoTwo (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  ρ.partialTraceRight.vonNeumannEntropyTwo + ρ.partialTraceLeft.vonNeumannEntropyTwo -
    ρ.vonNeumannEntropyTwo

/-- Definitional expansion of `Matrix.quantumMutualInfoTwo`. -/
theorem quantumMutualInfoTwo_def (ρ : Matrix (m × n) (m × n) 𝕜) :
    ρ.quantumMutualInfoTwo =
      ρ.partialTraceRight.vonNeumannEntropyTwo + ρ.partialTraceLeft.vonNeumannEntropyTwo -
        ρ.vonNeumannEntropyTwo := by rfl

/-- Base-2 quantum mutual information equals natural-logarithm quantum mutual information divided
by `log 2`. -/
theorem quantumMutualInfoTwo_eq_div_log_two (ρ : Matrix (m × n) (m × n) 𝕜) :
    ρ.quantumMutualInfoTwo = ρ.quantumMutualInfo / Real.log 2 := by
  simp only [quantumMutualInfoTwo_def, quantumMutualInfo_def, vonNeumannEntropyTwo_def]
  ring

/-- **Nonnegativity of quantum mutual information** (subadditivity of von Neumann entropy): for
any bipartite density matrix `ρ`, `0 ≤ I(A : B)_ρ`. -/
theorem IsDensityMatrix.quantumMutualInfo_nonneg {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.quantumMutualInfo :=
  sub_nonneg.mpr
    (hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hρ.trace)

/-- **Nonnegativity of base-2 quantum mutual information**: for any bipartite density matrix `ρ`,
`0 ≤ I₂(A : B)_ρ`. -/
theorem IsDensityMatrix.quantumMutualInfoTwo_nonneg {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.quantumMutualInfoTwo := by
  rw [quantumMutualInfoTwo_eq_div_log_two]
  exact div_nonneg hρ.quantumMutualInfo_nonneg (Real.log_pos one_lt_two).le

/-- Upper bound on bipartite quantum mutual information:
`I(A : B)_ρ ≤ log (card m) + log (card n)`. -/
theorem IsDensityMatrix.quantumMutualInfo_le {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.quantumMutualInfo ≤ Real.log (Fintype.card m) + Real.log (Fintype.card n) := by
  rw [quantumMutualInfo_def]
  linarith [hρ.partialTraceRight.vonNeumannEntropy_le_log_card,
    hρ.partialTraceLeft.vonNeumannEntropy_le_log_card, hρ.vonNeumannEntropy_nonneg]

/-- Upper bound on base-2 bipartite quantum mutual information:
`I₂(A : B)_ρ ≤ (log (card m) + log (card n)) / log 2`. -/
theorem IsDensityMatrix.quantumMutualInfoTwo_le {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.quantumMutualInfoTwo ≤
      (Real.log (Fintype.card m) + Real.log (Fintype.card n)) / Real.log 2 := by
  rw [quantumMutualInfoTwo_eq_div_log_two]
  exact div_le_div_of_nonneg_right hρ.quantumMutualInfo_le (Real.log_pos one_lt_two).le

end EntropyTwoAndMutualInfo

/-! ### Section 3: Pure-State Rank-One Density Matrices -/

section PureStates

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- The rank-one outer-product matrix `|v⟩⟨v|` with `(i, j)` entry `v i * star (v j)` associated
to a coordinate vector `v : m → 𝕜`. -/
def pureVecDensity (v : m → 𝕜) : Matrix m m 𝕜 :=
  Matrix.of fun i j ↦ v i * star (v j)

/-- Definitional expansion of `Matrix.pureVecDensity`. -/
theorem pureVecDensity_def (v : m → 𝕜) :
    pureVecDensity v = Matrix.of fun i j ↦ v i * star (v j) := by rfl

/-- Entrywise evaluation of `Matrix.pureVecDensity`. -/
@[simp, grind =]
theorem pureVecDensity_apply (v : m → 𝕜) (i j : m) :
    pureVecDensity v i j = v i * star (v j) := by rfl

/-- The rank-one outer-product matrix `|ψ⟩⟨ψ|` associated to a vector `ψ : EuclideanSpace 𝕜 m`.
-/
def pureStateDensity (ψ : EuclideanSpace 𝕜 m) : Matrix m m 𝕜 :=
  pureVecDensity ψ.ofLp

/-- Definitional expansion of `Matrix.pureStateDensity`. -/
theorem pureStateDensity_def (ψ : EuclideanSpace 𝕜 m) :
    pureStateDensity ψ = pureVecDensity ψ.ofLp := by rfl

/-- Entrywise evaluation of `Matrix.pureStateDensity`. -/
@[simp, grind =]
theorem pureStateDensity_apply (ψ : EuclideanSpace 𝕜 m) (i j : m) :
    pureStateDensity ψ i j = ψ i * star (ψ j) := by rfl

/-- The outer-product matrix `pureVecDensity v` is Hermitian for every `v : m → 𝕜`. -/
theorem pureVecDensity_isHermitian (v : m → 𝕜) : (pureVecDensity v).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, pureVecDensity_apply, star_mul]

/-- The outer-product matrix `pureStateDensity ψ` is Hermitian for every `ψ`. -/
theorem pureStateDensity_isHermitian (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).IsHermitian :=
  pureVecDensity_isHermitian ψ.ofLp

private lemma mul_star_eq_ofReal_norm_sq (z : 𝕜) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]

/-- The outer-product matrix `pureVecDensity v` is positive semidefinite for every `v : m → 𝕜`. -/
theorem pureVecDensity_posSemidef (v : m → 𝕜) : (pureVecDensity v).PosSemidef := by
  refine ⟨pureVecDensity_isHermitian v, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * pureVecDensity v i j * xj) =
      (x.sum fun i xi ↦ star xi * v i) * star (x.sum fun j xj ↦ star xj * v j) := by
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star,
      pureVecDensity_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, mul_star_eq_ofReal_norm_sq]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The outer-product matrix `pureStateDensity ψ` is positive semidefinite for every `ψ`. -/
theorem pureStateDensity_posSemidef (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).PosSemidef :=
  pureVecDensity_posSemidef ψ.ofLp

variable [Fintype m]

/-- The trace of `pureVecDensity v` equals `∑ i, ‖v i‖ ^ 2` coerced into `𝕜`. -/
theorem trace_pureVecDensity (v : m → 𝕜) :
    (pureVecDensity v).trace = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [trace, diag_apply, pureVecDensity_apply, mul_star_eq_ofReal_norm_sq, RCLike.ofReal_sum]

/-- The real part of the trace of `pureVecDensity v` equals `∑ i, ‖v i‖ ^ 2`. -/
theorem re_trace_pureVecDensity (v : m → 𝕜) :
    RCLike.re (pureVecDensity v).trace = ∑ i, ‖v i‖ ^ 2 := by
  rw [trace_pureVecDensity, RCLike.ofReal_re]

/-- The trace of `pureStateDensity ψ` equals `‖ψ‖ ^ 2` coerced into `𝕜`. -/
theorem trace_pureStateDensity (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : 𝕜) := by
  rw [pureStateDensity_def, trace_pureVecDensity, EuclideanSpace.norm_sq_eq]

/-- For any unit vector `v : m → 𝕜` (`∑ i, ‖v i‖ ^ 2 = 1`), `pureVecDensity v` is a density matrix.
-/
theorem isDensityMatrix_pureVecDensity {v : m → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity v).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨pureVecDensity_posSemidef v, by rw [trace_pureVecDensity, hv, RCLike.ofReal_one]⟩

/-- For any unit vector `ψ : EuclideanSpace 𝕜 m` (`‖ψ‖ = 1`), `pureStateDensity ψ` is a density
matrix. -/
theorem isDensityMatrix_pureStateDensity {ψ : EuclideanSpace 𝕜 m} (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨pureStateDensity_posSemidef ψ, by rw [trace_pureStateDensity, hψ, one_pow, RCLike.ofReal_one]⟩

/-- Squaring `pureVecDensity v` scales it by `∑ i, ‖v i‖ ^ 2`. -/
theorem pureVecDensity_mul_self (v : m → 𝕜) :
    pureVecDensity v * pureVecDensity v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) • pureVecDensity v := by
  ext i j
  simp only [Matrix.mul_apply, pureVecDensity_apply]
  calc ∑ k, (v i * star (v k)) * (v k * star (v j))
      = ∑ k, (v k * star (v k)) * (v i * star (v j)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k, v k * star (v k)) * (v i * star (v j)) := (Finset.sum_mul _ _ _).symm
    _ = ((∑ k, ‖v k‖ ^ 2 : ℝ) : 𝕜) * (v i * star (v j)) := by
        simp only [mul_star_eq_ofReal_norm_sq, RCLike.ofReal_sum]

/-- For a normalized vector `v` (`∑ i, ‖v i‖ ^ 2 = 1`), `pureVecDensity v` is idempotent. -/
theorem pureVecDensity_mul_self_of_norm_eq_one {v : m → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    pureVecDensity v * pureVecDensity v = pureVecDensity v := by
  rw [pureVecDensity_mul_self, hv, RCLike.ofReal_one, one_smul]

/-- Squaring `pureStateDensity ψ` scales it by `‖ψ‖ ^ 2`. -/
theorem pureStateDensity_mul_self (ψ : EuclideanSpace 𝕜 m) :
    pureStateDensity ψ * pureStateDensity ψ = ((‖ψ‖ ^ 2 : ℝ) : 𝕜) • pureStateDensity ψ := by
  rw [pureStateDensity_def, pureVecDensity_mul_self, EuclideanSpace.norm_sq_eq]

/-- For a unit vector `ψ : EuclideanSpace 𝕜 m` (`‖ψ‖ = 1`), `pureStateDensity ψ` is idempotent. -/
theorem pureStateDensity_mul_self_of_norm_eq_one {ψ : EuclideanSpace 𝕜 m} (hψ : ‖ψ‖ = 1) :
    pureStateDensity ψ * pureStateDensity ψ = pureStateDensity ψ := by
  rw [pureStateDensity_mul_self, hψ, one_pow, RCLike.ofReal_one, one_smul]

/-- The purity of `pureVecDensity v` equals `(∑ i, ‖v i‖ ^ 2) ^ 2`. -/
theorem purity_pureVecDensity (v : m → 𝕜) :
    (pureVecDensity v).purity = (∑ i, ‖v i‖ ^ 2) ^ 2 := by
  rw [purity_def, pureVecDensity_mul_self, trace_smul, trace_pureVecDensity, smul_eq_mul,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, sq]

/-- A normalized pure state `pureVecDensity v` (`∑ i, ‖v i‖ ^ 2 = 1`) has purity `1`. -/
theorem purity_pureVecDensity_of_norm_eq_one {v : m → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity v).purity = 1 := by
  rw [purity_pureVecDensity, hv, one_pow]

/-- The purity of `pureStateDensity ψ` equals `‖ψ‖ ^ 4`. -/
theorem purity_pureStateDensity (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).purity = ‖ψ‖ ^ 4 := by
  rw [pureStateDensity_def, purity_pureVecDensity]
  have hnorm : ∑ i, ‖ψ.ofLp i‖ ^ 2 = ‖ψ‖ ^ 2 := EuclideanSpace.norm_sq_eq ψ |>.symm
  rw [hnorm]
  ring

/-- A normalized pure state `pureStateDensity ψ` (`‖ψ‖ = 1`) has purity `1`. -/
theorem purity_pureStateDensity_of_norm_eq_one {ψ : EuclideanSpace 𝕜 m} (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).purity = 1 := by
  rw [purity_pureStateDensity, hψ, one_pow]

/-- The linear entropy of `pureVecDensity v` equals `1 - (∑ i, ‖v i‖ ^ 2) ^ 2`. -/
theorem linearEntropy_pureVecDensity (v : m → 𝕜) :
    (pureVecDensity v).linearEntropy = 1 - (∑ i, ‖v i‖ ^ 2) ^ 2 := by
  rw [linearEntropy_def, purity_pureVecDensity]

/-- A normalized pure state `pureVecDensity v` (`∑ i, ‖v i‖ ^ 2 = 1`) has linear entropy `0`. -/
theorem linearEntropy_pureVecDensity_of_norm_eq_one {v : m → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity v).linearEntropy = 0 := by
  rw [linearEntropy_def, purity_pureVecDensity_of_norm_eq_one hv, sub_self]

/-- The linear entropy of `pureStateDensity ψ` equals `1 - ‖ψ‖ ^ 4`. -/
theorem linearEntropy_pureStateDensity (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).linearEntropy = 1 - ‖ψ‖ ^ 4 := by
  rw [linearEntropy_def, purity_pureStateDensity]

/-- A normalized pure state `pureStateDensity ψ` (`‖ψ‖ = 1`) has linear entropy `0`. -/
theorem linearEntropy_pureStateDensity_of_norm_eq_one {ψ : EuclideanSpace 𝕜 m} (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).linearEntropy = 0 := by
  rw [linearEntropy_def, purity_pureStateDensity_of_norm_eq_one hψ, sub_self]

/-- Every Hermitian projection (`ρ * ρ = ρ`) has zero von Neumann entropy. -/
theorem IsHermitian.vonNeumannEntropy_eq_zero_of_mul_self [DecidableEq m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) (hidem : ρ * ρ = ρ) :
    ρ.vonNeumannEntropy = 0 := by
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set μ : ℝ := hρ.eigenvalues i
  set u : EuclideanSpace 𝕜 m := hρ.eigenvectorBasis i
  have hu : ρ *ᵥ ⇑u = (μ : 𝕜) • ⇑u := by
    rw [← RCLike.real_smul_eq_coe_smul]
    exact hρ.mulVec_eigenvectorBasis i
  have hu2 : (ρ * ρ) *ᵥ ⇑u = ((μ * μ : ℝ) : 𝕜) • ⇑u := by
    rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, ← RCLike.ofReal_mul]
  rw [hidem, hu] at hu2
  have hne : (⇑u : m → 𝕜) ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 i
    have hu0 : u = 0 := PiLp.ext fun j ↦ congrFun h0 j
    rw [hu0] at hnorm
    simp at hnorm
  have hμK : ((μ * μ : ℝ) : 𝕜) = (μ : 𝕜) := smul_left_injective 𝕜 hne hu2.symm
  have hμ : μ * μ = μ := RCLike.ofReal_injective hμK
  rcases eq_or_ne μ 0 with h0 | h0
  · simp [h0]
  · have h1 : μ = 1 := by
      have hmul : μ * μ = μ * 1 := by simpa [mul_one] using hμ
      exact mul_left_cancel₀ h0 hmul
    simp [h1]

/-- Every normalized rank-one pure state `pureVecDensity v` (`∑ i, ‖v i‖ ^ 2 = 1`) has zero von
Neumann entropy. -/
theorem vonNeumannEntropy_pureVecDensity [DecidableEq m] {v : m → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity v).vonNeumannEntropy = 0 :=
  (pureVecDensity_isHermitian v).vonNeumannEntropy_eq_zero_of_mul_self
    (pureVecDensity_mul_self_of_norm_eq_one hv)

/-- Every normalized rank-one pure state `pureVecDensity v` (`∑ i, ‖v i‖ ^ 2 = 1`) has zero
base-2 von Neumann entropy. -/
theorem vonNeumannEntropyTwo_pureVecDensity [DecidableEq m] {v : m → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity v).vonNeumannEntropyTwo = 0 := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropy_pureVecDensity hv, zero_div]

/-- Every normalized pure state `pureStateDensity ψ` (`‖ψ‖ = 1`) has zero von Neumann entropy. -/
theorem vonNeumannEntropy_pureStateDensity [DecidableEq m] {ψ : EuclideanSpace 𝕜 m}
    (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).vonNeumannEntropy = 0 :=
  (pureStateDensity_isHermitian ψ).vonNeumannEntropy_eq_zero_of_mul_self
    (pureStateDensity_mul_self_of_norm_eq_one hψ)

/-- Every normalized pure state `pureStateDensity ψ` (`‖ψ‖ = 1`) has zero base-2 von Neumann
entropy. -/
theorem vonNeumannEntropyTwo_pureStateDensity [DecidableEq m] {ψ : EuclideanSpace 𝕜 m}
    (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).vonNeumannEntropyTwo = 0 := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropy_pureStateDensity hψ, zero_div]

end PureStates

/-! ### Section 4: Bipartite Pure States, Schmidt Symmetry, and Product States -/

section BipartitePureStates

/-- Reshape a bipartite state vector `ψ : m × n → 𝕜` into its `m × n` coefficient matrix
`A i j = ψ (i, j)`. -/
def unflattenBipartite {𝕜 m n : Type*} (ψ : m × n → 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ ψ (i, j)

/-- Definitional expansion of `Matrix.unflattenBipartite`. -/
theorem unflattenBipartite_def {𝕜 m n : Type*} (ψ : m × n → 𝕜) :
    unflattenBipartite ψ = Matrix.of fun i j ↦ ψ (i, j) := by rfl

/-- Entrywise evaluation of `Matrix.unflattenBipartite`. -/
@[simp, grind =]
theorem unflattenBipartite_apply {𝕜 m n : Type*} (ψ : m × n → 𝕜) (i : m) (j : n) :
    unflattenBipartite ψ i j = ψ (i, j) := by rfl

section BipartiteTrace

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Tracing out the second subsystem of a bipartite pure state `|ψ⟩⟨ψ|` produces `A * Aᴴ` where
`A = unflattenBipartite ψ`. -/
theorem partialTraceRight_pureVecDensity [Fintype n] (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight =
      unflattenBipartite ψ * (unflattenBipartite ψ)ᴴ := by
  ext i₁ i₂
  simp [partialTraceRight_apply, Matrix.mul_apply]

/-- Tracing out the first subsystem of a bipartite pure state `|ψ⟩⟨ψ|` produces `(Aᴴ * A)ᵀ` where
`A = unflattenBipartite ψ`. -/
theorem partialTraceLeft_pureVecDensity [Fintype m] (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceLeft =
      ((unflattenBipartite ψ)ᴴ * unflattenBipartite ψ)ᵀ := by
  ext j₁ j₂
  simp [partialTraceLeft_apply, Matrix.mul_apply, mul_comm]

private lemma conjTranspose_mul_pow_mul_conjTranspose [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) :
    Aᴴ * (A * Aᴴ) ^ k = (Aᴴ * A) ^ k * Aᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Aᴴ * (A * Aᴴ) ^ (k + 1)
        = (Aᴴ * (A * Aᴴ) ^ k) * (A * Aᴴ) := by rw [pow_succ, ← Matrix.mul_assoc]
      _ = ((Aᴴ * A) ^ k * Aᴴ) * (A * Aᴴ) := by rw [ih]
      _ = ((Aᴴ * A) ^ k * (Aᴴ * A)) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A) ^ (k + 1) * Aᴴ := by rw [← pow_succ]

/-- For any rectangular matrix `A : Matrix m n 𝕜` and `k ≥ 1`, `Tr ((A * Aᴴ)^k) = Tr ((Aᴴ * A)^k)`.
-/
theorem trace_mul_conjTranspose_pow_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ∀ k ≥ 1, ((A * Aᴴ) ^ k).trace = ((Aᴴ * A) ^ k).trace
  | 0, hk => absurd hk (by omega)
  | k + 1, _ => by
    calc ((A * Aᴴ) ^ (k + 1)).trace
        = ((A * Aᴴ) ^ k * (A * Aᴴ)).trace := by rw [pow_succ]
      _ = ((A * Aᴴ) * (A * Aᴴ) ^ k).trace := by rw [trace_mul_comm]
      _ = (A * (Aᴴ * (A * Aᴴ) ^ k)).trace := by rw [Matrix.mul_assoc]
      _ = (A * ((Aᴴ * A) ^ k * Aᴴ)).trace := by
          rw [conjTranspose_mul_pow_mul_conjTranspose]
      _ = (((Aᴴ * A) ^ k * Aᴴ) * A).trace := by rw [trace_mul_comm]
      _ = ((Aᴴ * A) ^ (k + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]

/-- For any rectangular matrix `A : Matrix m n 𝕜`, `(A * Aᴴ).purity = (Aᴴ * A).purity`. -/
theorem purity_mul_conjTranspose_eq [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    (A * Aᴴ).purity = (Aᴴ * A).purity := by
  classical
  rw [purity_def, purity_def, ← sq, ← sq, trace_mul_conjTranspose_pow_eq A 2 (by omega)]

/-- **Schmidt purity symmetry**: for any bipartite pure state `ψ : m × n → 𝕜`, its two reduced
states have identical purity: `purity (Tr₂ |ψ⟩⟨ψ|) = purity (Tr₁ |ψ⟩⟨ψ|)`. -/
theorem purity_partialTraceRight_pureVecDensity [Fintype m] [Fintype n] (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.purity =
      (pureVecDensity ψ).partialTraceLeft.purity := by
  rw [partialTraceRight_pureVecDensity, partialTraceLeft_pureVecDensity, purity_transpose,
    purity_mul_conjTranspose_eq]

/-- **Schmidt purity symmetry** for a bipartite `EuclideanSpace` state `ψ`. -/
theorem purity_partialTraceRight_pureStateDensity [Fintype m] [Fintype n]
    (ψ : EuclideanSpace 𝕜 (m × n)) :
    (pureStateDensity ψ).partialTraceRight.purity =
      (pureStateDensity ψ).partialTraceLeft.purity :=
  purity_partialTraceRight_pureVecDensity ψ.ofLp

/-- For any bipartite pure state `ψ : m × n → 𝕜`, its two reduced states have identical linear
entropy. -/
theorem linearEntropy_partialTraceRight_pureVecDensity [Fintype m] [Fintype n] (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.linearEntropy =
      (pureVecDensity ψ).partialTraceLeft.linearEntropy := by
  rw [linearEntropy_def, linearEntropy_def, purity_partialTraceRight_pureVecDensity]

end BipartiteTrace

section SchmidtEntropy

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Transposition preserves the von Neumann entropy of a Hermitian matrix. -/
theorem IsHermitian.vonNeumannEntropy_transpose {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) :
    ρᵀ.vonNeumannEntropy = ρ.vonNeumannEntropy := by
  have hρT : ρᵀ.IsHermitian := by
    ext i j
    exact hρ.apply j i
  have hchar : ρᵀ.charpoly = Polynomial.X ^ 0 * ρ.charpoly := by
    simp [Matrix.charpoly_transpose]
  have hsum := hρT.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hρ hchar Real.negMulLog
  rw [hρT.vonNeumannEntropy_eq_sum_negMulLog, hρ.vonNeumannEntropy_eq_sum_negMulLog]
  simpa using hsum

variable [Fintype n] [DecidableEq n]

/-- **Schmidt spectral symmetry of von Neumann entropy**: for any rectangular matrix
`A : Matrix m n 𝕜`, `(A * Aᴴ).vonNeumannEntropy = (Aᴴ * A).vonNeumannEntropy`. -/
theorem vonNeumannEntropy_mul_conjTranspose_eq (A : Matrix m n 𝕜) :
    (A * Aᴴ).vonNeumannEntropy = (Aᴴ * A).vonNeumannEntropy := by
  rw [(isHermitian_mul_conjTranspose_self A).vonNeumannEntropy_eq_sum_negMulLog,
    (isHermitian_conjTranspose_mul_self A).vonNeumannEntropy_eq_sum_negMulLog]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · have hsum :=
      (isHermitian_conjTranspose_mul_self A).sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
        (isHermitian_mul_conjTranspose_self A) (charpoly_mul_comm_of_le Aᴴ A hle) Real.negMulLog
    simpa using hsum.symm
  · have hsum :=
      (isHermitian_mul_conjTranspose_self A).sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
        (isHermitian_conjTranspose_mul_self A) (charpoly_mul_comm_of_le A Aᴴ hle) Real.negMulLog
    simpa using hsum

/-- **Schmidt entropy symmetry**: for any bipartite pure state `ψ : m × n → 𝕜`, its two reduced
states have identical von Neumann entropy:
`S(Tr₂ |ψ⟩⟨ψ|) = S(Tr₁ |ψ⟩⟨ψ|)`. -/
theorem vonNeumannEntropy_partialTraceRight_pureVecDensity (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.vonNeumannEntropy =
      (pureVecDensity ψ).partialTraceLeft.vonNeumannEntropy := by
  rw [partialTraceRight_pureVecDensity, partialTraceLeft_pureVecDensity,
    (isHermitian_conjTranspose_mul_self (unflattenBipartite ψ)).vonNeumannEntropy_transpose,
    vonNeumannEntropy_mul_conjTranspose_eq]

/-- **Schmidt entropy symmetry** for a bipartite `EuclideanSpace` state `ψ`. -/
theorem vonNeumannEntropy_partialTraceRight_pureStateDensity
    (ψ : EuclideanSpace 𝕜 (m × n)) :
    (pureStateDensity ψ).partialTraceRight.vonNeumannEntropy =
      (pureStateDensity ψ).partialTraceLeft.vonNeumannEntropy :=
  vonNeumannEntropy_partialTraceRight_pureVecDensity ψ.ofLp

/-- Base-2 Schmidt entropy symmetry for any bipartite pure state `ψ : m × n → 𝕜`. -/
theorem vonNeumannEntropyTwo_partialTraceRight_pureVecDensity (ψ : m × n → 𝕜) :
    (pureVecDensity ψ).partialTraceRight.vonNeumannEntropyTwo =
      (pureVecDensity ψ).partialTraceLeft.vonNeumannEntropyTwo := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropyTwo_def,
    vonNeumannEntropy_partialTraceRight_pureVecDensity]

/-- For a normalized bipartite pure state `ψ : m × n → 𝕜`, the quantum mutual information equals
twice the entanglement entropy: `I(A : B) = 2 * S(Tr₂ |ψ⟩⟨ψ|)`. -/
theorem quantumMutualInfo_pureVecDensity {ψ : m × n → 𝕜} (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) :
    (pureVecDensity ψ).quantumMutualInfo =
      2 * (pureVecDensity ψ).partialTraceRight.vonNeumannEntropy := by
  rw [quantumMutualInfo_def, vonNeumannEntropy_partialTraceRight_pureVecDensity,
    vonNeumannEntropy_pureVecDensity hψ, sub_zero, two_mul]

/-- For a unit bipartite state `ψ : EuclideanSpace 𝕜 (m × n)`, quantum mutual information equals
twice the entanglement entropy. -/
theorem quantumMutualInfo_pureStateDensity {ψ : EuclideanSpace 𝕜 (m × n)} (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).quantumMutualInfo =
      2 * (pureStateDensity ψ).partialTraceRight.vonNeumannEntropy := by
  have hnorm : ∑ p, ‖ψ.ofLp p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow]
  exact quantumMutualInfo_pureVecDensity hnorm

/-- For a normalized bipartite pure state `ψ : m × n → 𝕜`, the base-2 quantum mutual information
equals twice the base-2 entanglement entropy: `I₂(A : B) = 2 * S₂(Tr₂ |ψ⟩⟨ψ|)`. -/
theorem quantumMutualInfoTwo_pureVecDensity {ψ : m × n → 𝕜} (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) :
    (pureVecDensity ψ).quantumMutualInfoTwo =
      2 * (pureVecDensity ψ).partialTraceRight.vonNeumannEntropyTwo := by
  rw [quantumMutualInfoTwo_def, vonNeumannEntropyTwo_partialTraceRight_pureVecDensity,
    vonNeumannEntropyTwo_pureVecDensity hψ, sub_zero, two_mul]

/-- For a unit bipartite state `ψ : EuclideanSpace 𝕜 (m × n)`, base-2 quantum mutual information
equals twice the base-2 entanglement entropy. -/
theorem quantumMutualInfoTwo_pureStateDensity {ψ : EuclideanSpace 𝕜 (m × n)} (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ).quantumMutualInfoTwo =
      2 * (pureStateDensity ψ).partialTraceRight.vonNeumannEntropyTwo := by
  have hnorm : ∑ p, ‖ψ.ofLp p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow]
  exact quantumMutualInfoTwo_pureVecDensity hnorm

end SchmidtEntropy

section ProductStates

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- The rank-one density matrix of a product vector `p ↦ v p.1 * w p.2` factors as the Kronecker
product `pureVecDensity v ⊗ₖ pureVecDensity w`. -/
theorem pureVecDensity_prod (v : m → 𝕜) (w : n → 𝕜) :
    pureVecDensity (fun p : m × n ↦ v p.1 * w p.2) =
      pureVecDensity v ⊗ₖ pureVecDensity w := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [pureVecDensity_apply, kronecker_apply, star_mul]
  ring

private lemma sum_norm_sq_prod [Fintype m] [Fintype n] (v : m → 𝕜) (w : n → 𝕜) :
    ∑ p : m × n, ‖v p.1 * w p.2‖ ^ 2 = (∑ i, ‖v i‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 := by
  simp only [norm_mul, mul_pow, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Tracing out the second subsystem of a normalized product pure state `v ⊗ w` recovers
`pureVecDensity v`. -/
theorem partialTraceRight_pureVecDensity_prod [Fintype n] {v : m → 𝕜} (w : n → 𝕜)
    (hw : ∑ j, ‖w j‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).partialTraceRight = pureVecDensity v := by
  rw [pureVecDensity_prod, partialTraceRight_kronecker, trace_pureVecDensity, hw,
    RCLike.ofReal_one, one_smul]

/-- Tracing out the first subsystem of a normalized product pure state `v ⊗ w` recovers
`pureVecDensity w`. -/
theorem partialTraceLeft_pureVecDensity_prod [Fintype m] (v : m → 𝕜) {w : n → 𝕜}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).partialTraceLeft = pureVecDensity w := by
  rw [pureVecDensity_prod, partialTraceLeft_kronecker, trace_pureVecDensity, hv,
    RCLike.ofReal_one, one_smul]

/-- A normalized product pure state has zero entanglement entropy. -/
theorem vonNeumannEntropy_partialTraceRight_pureVecDensity_prod [Fintype m] [DecidableEq m]
    [Fintype n] {v : m → 𝕜} {w : n → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hw : ∑ j, ‖w j‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).partialTraceRight.vonNeumannEntropy = 0 := by
  rw [partialTraceRight_pureVecDensity_prod w hw, vonNeumannEntropy_pureVecDensity hv]

/-- A normalized product pure state has zero quantum mutual information. -/
theorem quantumMutualInfo_pureVecDensity_prod [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {v : m → 𝕜} {w : n → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hw : ∑ j, ‖w j‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).quantumMutualInfo = 0 := by
  have hprod : ∑ p : m × n, ‖v p.1 * w p.2‖ ^ 2 = 1 := by
    rw [sum_norm_sq_prod, hv, hw, one_mul]
  rw [quantumMutualInfo_pureVecDensity hprod,
    vonNeumannEntropy_partialTraceRight_pureVecDensity_prod hv hw, mul_zero]

/-- A normalized product pure state has reduced purity `1`. -/
theorem purity_partialTraceRight_pureVecDensity_prod [Fintype m] [Fintype n] {v : m → 𝕜}
    {w : n → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hw : ∑ j, ‖w j‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).partialTraceRight.purity = 1 := by
  rw [partialTraceRight_pureVecDensity_prod w hw, purity_pureVecDensity_of_norm_eq_one hv]

/-- A normalized product pure state has reduced linear entropy `0`. -/
theorem linearEntropy_partialTraceRight_pureVecDensity_prod [Fintype m] [Fintype n] {v : m → 𝕜}
    {w : n → 𝕜} (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hw : ∑ j, ‖w j‖ ^ 2 = 1) :
    (pureVecDensity (fun p : m × n ↦ v p.1 * w p.2)).partialTraceRight.linearEntropy = 0 := by
  rw [partialTraceRight_pureVecDensity_prod w hw, linearEntropy_pureVecDensity_of_norm_eq_one hv]

end ProductStates

end BipartitePureStates

/-! ### Section 5: Two-Qubit Bell-State Entanglement Witness -/

section BellStateWitness

/-- The canonical two-qubit Bell state `(|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2` over `ℂ`. -/
def bellState : Fin 2 × Fin 2 → ℂ := fun p ↦
  if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- Definitional expansion of `Matrix.bellState`. -/
theorem bellState_def :
    bellState = fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.bellState`. -/
@[simp, grind =]
theorem bellState_apply (p : Fin 2 × Fin 2) :
    bellState p = if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by rfl

private lemma inv_ofReal_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Bell state `bellState` is normalized (`∑ p, ‖bellState p‖ ^ 2 = 1`). -/
theorem sum_norm_sq_bellState : ∑ p : Fin 2 × Fin 2, ‖bellState p‖ ^ 2 = 1 := by
  have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellState_apply]
  norm_num [hnorm]

/-- The outer-product matrix `pureVecDensity bellState` is a density matrix. -/
theorem isDensityMatrix_pureVecDensity_bellState :
    (pureVecDensity bellState).IsDensityMatrix :=
  isDensityMatrix_pureVecDensity sum_norm_sq_bellState

/-- Tracing out the second qubit of the Bell state yields the maximally mixed qubit state
`(2 : ℝ)⁻¹ • 1`. -/
theorem partialTraceRight_pureVecDensity_bellState :
    (pureVecDensity bellState).partialTraceRight =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellState, Complex.real_smul, inv_ofReal_sqrt_two_mul_self]

/-- Tracing out the first qubit of the Bell state yields the maximally mixed qubit state
`(2 : ℝ)⁻¹ • 1`. -/
theorem partialTraceLeft_pureVecDensity_bellState :
    (pureVecDensity bellState).partialTraceLeft =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bellState, Complex.real_smul, inv_ofReal_sqrt_two_mul_self]

/-- The reduced density matrix of the Bell state has von Neumann entropy `log 2` nats. -/
theorem vonNeumannEntropy_partialTraceRight_bellState :
    (pureVecDensity bellState).partialTraceRight.vonNeumannEntropy = Real.log 2 := by
  rw [partialTraceRight_pureVecDensity_bellState]
  have h := vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  simpa using h

/-- The reduced density matrix of the Bell state has base-2 von Neumann entropy `1` bit. -/
theorem vonNeumannEntropyTwo_partialTraceRight_bellState :
    (pureVecDensity bellState).partialTraceRight.vonNeumannEntropyTwo = 1 := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropy_partialTraceRight_bellState,
    div_self (Real.log_pos one_lt_two).ne']

/-- The reduced density matrix of the Bell state has purity `1 / 2`. -/
theorem purity_partialTraceRight_bellState :
    (pureVecDensity bellState).partialTraceRight.purity = 1 / 2 := by
  rw [partialTraceRight_pureVecDensity_bellState]
  have h := purity_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
  simp [one_div]

/-- The reduced density matrix of the Bell state has linear entropy `1 / 2`. -/
theorem linearEntropy_partialTraceRight_bellState :
    (pureVecDensity bellState).partialTraceRight.linearEntropy = 1 / 2 := by
  rw [linearEntropy_def, purity_partialTraceRight_bellState]
  norm_num

/-- The Bell state has quantum mutual information `2 * log 2` nats. -/
theorem quantumMutualInfo_bellState :
    (pureVecDensity bellState).quantumMutualInfo = 2 * Real.log 2 := by
  rw [quantumMutualInfo_pureVecDensity sum_norm_sq_bellState,
    vonNeumannEntropy_partialTraceRight_bellState]

/-- The Bell state has base-2 quantum mutual information `2` bits. -/
theorem quantumMutualInfoTwo_bellState :
    (pureVecDensity bellState).quantumMutualInfoTwo = 2 := by
  rw [quantumMutualInfoTwo_pureVecDensity sum_norm_sq_bellState,
    vonNeumannEntropyTwo_partialTraceRight_bellState, mul_one]

/-- **Maximal two-qubit entanglement witness**: `pureVecDensity bellState` is a pure density matrix
(`S₂ = 0`, `purity = 1`) whose reduced state `(pureVecDensity bellState).partialTraceRight` is the
maximally mixed qubit state `(2 : ℝ)⁻¹ • 1` achieving `S₂ = 1` bit, `purity = 1 / 2`,
`linearEntropy = 1 / 2`, and `I₂ = 2` bits. -/
theorem exists_bellState_maximally_entangled :
    ∃ ψ : Fin 2 × Fin 2 → ℂ,
      (pureVecDensity ψ).IsDensityMatrix ∧
      (pureVecDensity ψ).vonNeumannEntropyTwo = 0 ∧
      (pureVecDensity ψ).purity = 1 ∧
      (pureVecDensity ψ).partialTraceRight = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (pureVecDensity ψ).partialTraceRight.vonNeumannEntropyTwo = 1 ∧
      (pureVecDensity ψ).partialTraceRight.purity = 1 / 2 ∧
      (pureVecDensity ψ).partialTraceRight.linearEntropy = 1 / 2 ∧
      (pureVecDensity ψ).quantumMutualInfoTwo = 2 :=
  ⟨bellState, isDensityMatrix_pureVecDensity_bellState,
    vonNeumannEntropyTwo_pureVecDensity sum_norm_sq_bellState,
    purity_pureVecDensity_of_norm_eq_one sum_norm_sq_bellState,
    partialTraceRight_pureVecDensity_bellState,
    vonNeumannEntropyTwo_partialTraceRight_bellState,
    purity_partialTraceRight_bellState,
    linearEntropy_partialTraceRight_bellState,
    quantumMutualInfoTwo_bellState⟩

end BellStateWitness

end Matrix

end

end
