module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Diffusion Maps and Truncated Positive Eigendecompositions

This module develops the linear-algebraic and spectral theory of anisotropic diffusion maps
on finite state spaces indexed by `Fin N`. Given a kernel matrix `K : Matrix (Fin N) (Fin N) ℝ`
and an anisotropy parameter `a : ℝ`, it defines:

- `Matrix.kernelRowSums K`: the row-sum weight vector `q(i) = ∑ j, K i j`;
- `Matrix.alphaNormalizedKernel K a`: the `a`-normalized kernel
  `K^(a)_{ij} = K_{ij} / (q(i)^a * q(j)^a)`;
- `Matrix.diffusionTransitionMatrix K a`: the row-stochastic diffusion transition matrix
  `P^(a)_{ij} = K^(a)_{ij} / d^(a)(i)` where `d^(a)(i) = ∑ j, K^(a)_{ij}`;
- `Matrix.diffusionNormalizedSymmMatrix K a`: the symmetric conjugate
  `A^(a)_{ij} = K^(a)_{ij} / (√d^(a)(i) * √d^(a)(j))`;
- `Matrix.IsPosEigendecomp K V lam`: truncated positive eigendecomposition
  `K * V = V * diagonal lam` with orthonormal columns `Vᵀ * V = 1` and `0 < lam i`.

We establish symmetry and positive semidefiniteness preservation under `a`-normalization and
symmetric conjugation, similarity `P^(a) = D^{-1/2} A^(a) D^{1/2}`, biorthonormal spectral
decomposition of `P^(a)` with sign control under `PosSemidef`/`PosDef`, existence of truncated
positive eigendecompositions for positive definite and positive semidefinite kernels, and the
truncated spectral projector identity `V * Vᵀ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, Constantinos Siettos, *RANDSMAPs:
  Random-Feature/multi-Scale Neural Decoders with Mass Preservation*, arXiv:2601.14794 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix
open Real

/-! ### Row Sums and Anisotropic Kernel Normalization -/

/-- Row sums `q(i) = ∑ j, K i j` of a square real matrix `K`. -/
@[expose] def kernelRowSums {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i ↦ ∑ j : Fin N, K i j

/-- Definitional equation for `kernelRowSums`. -/
theorem kernelRowSums_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    kernelRowSums K = fun i ↦ ∑ j : Fin N, K i j :=
  rfl

/-- Entrywise evaluation of `kernelRowSums`. -/
@[simp, grind =]
theorem kernelRowSums_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    kernelRowSums K i = ∑ j : Fin N, K i j :=
  rfl

/-- The `a`-normalized anisotropic kernel
`K^(a)_{ij} = K_{ij} / ((kernelRowSums K i)^a * (kernelRowSums K j)^a)`. -/
@[expose] noncomputable def alphaNormalizedKernel {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ K i j / ((kernelRowSums K i) ^ a * (kernelRowSums K j) ^ a)

/-- Definitional equation for `alphaNormalizedKernel`. -/
theorem alphaNormalizedKernel_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    alphaNormalizedKernel K a =
      Matrix.of fun i j ↦ K i j / ((kernelRowSums K i) ^ a * (kernelRowSums K j) ^ a) :=
  rfl

/-- Entrywise formula for `alphaNormalizedKernel`. -/
@[simp, grind =]
theorem alphaNormalizedKernel_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) (i j : Fin N) :
    alphaNormalizedKernel K a i j =
      K i j / ((kernelRowSums K i) ^ a * (kernelRowSums K j) ^ a) :=
  rfl

/-- At `a = 0`, the `a`-normalized kernel coincides with `K`. -/
@[simp, grind =]
theorem alphaNormalizedKernel_zero {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    alphaNormalizedKernel K 0 = K := by
  ext i j
  simp [Real.rpow_zero]

/-- Symmetric kernels remain symmetric under `a`-normalization. -/
theorem isSymm_alphaNormalizedKernel {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) (a : ℝ) :
    (alphaNormalizedKernel K a).IsSymm := by
  ext i j
  simp only [transpose_apply, alphaNormalizedKernel_apply]
  rw [hK.apply j i, mul_comm]

private theorem alphaNormalizedKernel_eq_diagonal_mul {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    alphaNormalizedKernel K a =
      diagonal (fun i ↦ ((kernelRowSums K i) ^ a)⁻¹) * K *
        diagonal (fun i ↦ ((kernelRowSums K i) ^ a)⁻¹) := by
  ext i j
  simp only [alphaNormalizedKernel_apply, diagonal_mul, mul_diagonal, div_eq_mul_inv, mul_inv]
  ring

/-- Positive semidefiniteness is preserved under `a`-normalization. -/
theorem posSemidef_alphaNormalizedKernel {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (a : ℝ) :
    (alphaNormalizedKernel K a).PosSemidef := by
  rw [alphaNormalizedKernel_eq_diagonal_mul]
  simpa using hK.mul_mul_conjTranspose_same (diagonal fun i ↦ ((kernelRowSums K i) ^ a)⁻¹)

/-- Entrywise nonnegativity and strictly positive row sums of `K` imply strictly positive row
sums of `alphaNormalizedKernel K a`. -/
theorem kernelRowSums_alphaNormalizedKernel_pos {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hnonneg : ∀ i j, 0 ≤ K i j) (hq : ∀ i, 0 < kernelRowSums K i) (a : ℝ) (i : Fin N) :
    0 < kernelRowSums (alphaNormalizedKernel K a) i := by
  rw [kernelRowSums_apply]
  have hpos_denom : ∀ j : Fin N, 0 < (kernelRowSums K i) ^ a * (kernelRowSums K j) ^ a :=
    fun j ↦ mul_pos (Real.rpow_pos_of_pos (hq i) a) (Real.rpow_pos_of_pos (hq j) a)
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ alphaNormalizedKernel K a i j := fun j _ ↦
    div_nonneg (hnonneg i j) (hpos_denom j).le
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin N)), 0 < alphaNormalizedKernel K a i j := by
    by_contra! hall
    have hsum_le : ∑ j : Fin N, K i j ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hj := hall j (Finset.mem_univ j)
      rw [alphaNormalizedKernel_apply, div_nonpos_iff] at hj
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith [hpos_denom j]
      · exact h1
    have hqi := hq i
    rw [kernelRowSums_apply] at hqi
    linarith
  exact Finset.sum_pos' hterm_nonneg hex

/-! ### Diffusion Transition Matrix and Symmetric Conjugate -/

/-- Row-stochastic anisotropic diffusion transition matrix
`P^(a)_{ij} = K^(a)_{ij} / kernelRowSums (alphaNormalizedKernel K a) i`. -/
@[expose] noncomputable def diffusionTransitionMatrix {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    alphaNormalizedKernel K a i j / kernelRowSums (alphaNormalizedKernel K a) i

/-- Definitional equation for `diffusionTransitionMatrix`. -/
theorem diffusionTransitionMatrix_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    diffusionTransitionMatrix K a =
      Matrix.of fun i j ↦
        alphaNormalizedKernel K a i j / kernelRowSums (alphaNormalizedKernel K a) i :=
  rfl

/-- Entrywise formula for `diffusionTransitionMatrix`. -/
@[simp, grind =]
theorem diffusionTransitionMatrix_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (i j : Fin N) :
    diffusionTransitionMatrix K a i j =
      alphaNormalizedKernel K a i j / kernelRowSums (alphaNormalizedKernel K a) i :=
  rfl

/-- The all-ones vector is invariant under `diffusionTransitionMatrix K a` whenever every row
sum of `alphaNormalizedKernel K a` is nonzero. -/
theorem diffusionTransitionMatrix_mulVec_one {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (hd : ∀ i, kernelRowSums (alphaNormalizedKernel K a) i ≠ 0) :
    diffusionTransitionMatrix K a *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = fun _ : Fin N ↦ (1 : ℝ) := by
  ext i
  simp only [mulVec, dotProduct, diffusionTransitionMatrix_apply, mul_one]
  rw [← Finset.sum_div, ← kernelRowSums_apply, div_self (hd i)]

/-- Symmetric normalized diffusion operator
`A^(a)_{ij} = K^(a)_{ij} / (√d^(a)(i) * √d^(a)(j))`. -/
@[expose] noncomputable def diffusionNormalizedSymmMatrix {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    alphaNormalizedKernel K a i j /
      (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i) *
        Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j))

/-- Definitional equation for `diffusionNormalizedSymmMatrix`. -/
theorem diffusionNormalizedSymmMatrix_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    diffusionNormalizedSymmMatrix K a =
      Matrix.of fun i j ↦
        alphaNormalizedKernel K a i j /
          (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i) *
            Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j)) :=
  rfl

/-- Entrywise formula for `diffusionNormalizedSymmMatrix`. -/
@[simp, grind =]
theorem diffusionNormalizedSymmMatrix_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (i j : Fin N) :
    diffusionNormalizedSymmMatrix K a i j =
      alphaNormalizedKernel K a i j /
        (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i) *
          Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j)) :=
  rfl

/-- Symmetric kernels induce symmetric normalized diffusion matrices
`diffusionNormalizedSymmMatrix`. -/
theorem isSymm_diffusionNormalizedSymmMatrix {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) (a : ℝ) :
    (diffusionNormalizedSymmMatrix K a).IsSymm := by
  ext i j
  simp only [transpose_apply, diffusionNormalizedSymmMatrix_apply]
  rw [(isSymm_alphaNormalizedKernel hK a).apply j i, mul_comm]

private theorem diffusionNormalizedSymmMatrix_eq_diagonal_mul {N : ℕ}
    (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ) :
    diffusionNormalizedSymmMatrix K a =
      diagonal (fun i ↦ (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹) *
        alphaNormalizedKernel K a *
        diagonal (fun i ↦ (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹) := by
  ext i j
  simp only [diffusionNormalizedSymmMatrix_apply, diagonal_mul, mul_diagonal, div_eq_mul_inv,
    mul_inv]
  ring

/-- Positive semidefiniteness of `K` implies positive semidefiniteness of
`diffusionNormalizedSymmMatrix K a`. -/
theorem posSemidef_diffusionNormalizedSymmMatrix {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (a : ℝ) :
    (diffusionNormalizedSymmMatrix K a).PosSemidef := by
  rw [diffusionNormalizedSymmMatrix_eq_diagonal_mul]
  simpa using (posSemidef_alphaNormalizedKernel hK a).mul_mul_conjTranspose_same
    (diagonal fun i ↦ (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹)

/-- Similarity of `diffusionTransitionMatrix K a` to `diffusionNormalizedSymmMatrix K a` via
the diagonal scaling `D^{-1/2} * A^(a) * D^{1/2}`. -/
theorem diffusionTransitionMatrix_similar_symm {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    diffusionTransitionMatrix K a =
      diagonal (fun i ↦ (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹) *
        diffusionNormalizedSymmMatrix K a *
        diagonal (fun i ↦ Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i)) := by
  ext i j
  have hsq_j : Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j) ≠ 0 :=
    (Real.sqrt_pos.mpr (hd j)).ne'
  simp only [diagonal_mul, mul_diagonal, diffusionTransitionMatrix_apply,
    diffusionNormalizedSymmMatrix_apply]
  calc
    alphaNormalizedKernel K a i j / kernelRowSums (alphaNormalizedKernel K a) i
      = alphaNormalizedKernel K a i j /
          (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i) *
            Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i)) := by
        rw [Real.mul_self_sqrt (hd i).le]
    _ = (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹ *
          (alphaNormalizedKernel K a i j /
            (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i) *
              Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j))) *
          Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) j) := by
        field_simp [hsq_j]

/-- `diffusionTransitionMatrix K a` and `diffusionNormalizedSymmMatrix K a` have the same trace. -/
theorem trace_diffusionTransitionMatrix_eq_symm {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    (diffusionTransitionMatrix K a).trace = (diffusionNormalizedSymmMatrix K a).trace := by
  simp only [trace, diag, diffusionTransitionMatrix_apply, diffusionNormalizedSymmMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.mul_self_sqrt (hd i).le]

/-! ### Biorthonormal Spectral Decomposition of the Diffusion Transition Matrix -/

private theorem isHermitian_of_isSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  simpa [IsHermitian, IsSymm] using hA

private theorem isSymm_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : A.IsSymm := by
  simpa [IsHermitian, IsSymm] using hA

private theorem diagonal_sqrt_mul_inv {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) :
    diagonal (fun i ↦ Real.sqrt (d i)) * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one with i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'

private theorem diagonal_inv_mul_sqrt {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) :
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * diagonal (fun i ↦ Real.sqrt (d i)) = 1 := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one with i
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'

private theorem isHermitian_spectral_vecMulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    A = ∑ i : Fin N, hA.eigenvalues i •
      vecMulVec (⇑(hA.eigenvectorBasis i)) (⇑(hA.eigenvectorBasis i)) := by
  ext r c
  rw [hA.apply_eq_sum_eigenvalues r c, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
  simp [IsHermitian.eigenvectorBasis, mul_assoc]

private theorem posDef_diffusionNormalizedSymmMatrix_of_posDef {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    (diffusionNormalizedSymmMatrix K a).PosDef := by
  have hA_eq : diffusionNormalizedSymmMatrix K a =
      diagonal (fun i ↦ ((kernelRowSums K i) ^ a)⁻¹ *
        (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹) * K *
      diagonal (fun i ↦ ((kernelRowSums K i) ^ a)⁻¹ *
        (Real.sqrt (kernelRowSums (alphaNormalizedKernel K a) i))⁻¹) := by
    ext i j
    simp only [diffusionNormalizedSymmMatrix_apply, alphaNormalizedKernel_apply,
      diagonal_mul, mul_diagonal, div_eq_mul_inv, mul_inv]
    ring
  set d := kernelRowSums (alphaNormalizedKernel K a)
  set m : Fin N → ℝ := fun i ↦ ((kernelRowSums K i) ^ a)⁻¹ * (Real.sqrt (d i))⁻¹
  have hm_ne : ∀ i, m i ≠ 0 := by
    intro i hmi
    have hsq_ne : (Real.sqrt (d i))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hd i)).ne'
    have hq_inv : ((kernelRowSums K i) ^ a)⁻¹ = 0 := (mul_eq_zero.mp hmi).resolve_right hsq_ne
    have hrow_zero : d i = 0 := by
      dsimp only [d]
      rw [kernelRowSums_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [alphaNormalizedKernel_apply, div_eq_mul_inv, mul_inv, hq_inv, zero_mul, mul_zero]
    exact (hd i).ne' hrow_zero
  have hA_symm : (diffusionNormalizedSymmMatrix K a).IsSymm :=
    isSymm_diffusionNormalizedSymmMatrix (isSymm_of_isHermitian hK.isHermitian) a
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm hA_symm, fun x hx ↦ ?_⟩
  rw [star_trivial, hA_eq]
  have hmx_ne : diagonal m *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    ext i
    have hi := congr_fun hzero i
    simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (hm_ne i)
  have hquad : x ⬝ᵥ ((diagonal m * K * diagonal m) *ᵥ x) =
      (diagonal m *ᵥ x) ⬝ᵥ (K *ᵥ (diagonal m *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hsym : (diagonal m)ᵀ = diagonal m := diagonal_transpose m
    rw [← mulVec_transpose, hsym]
  rw [hquad]
  simpa using hK.dotProduct_mulVec_pos hmx_ne

private theorem biorthonormal_eigendecomp_of_symm {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    let A := diffusionNormalizedSymmMatrix K a
    let d := kernelRowSums (alphaNormalizedKernel K a)
    let Dhalf := diagonal (fun i ↦ Real.sqrt (d i))
    let Dinv := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
    let hA : A.IsHermitian :=
      isHermitian_of_isSymm (isSymm_diffusionNormalizedSymmMatrix hK a)
    let e : Fin N → Fin N → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
    (∀ i j, (Dhalf *ᵥ e i) ⬝ᵥ (Dinv *ᵥ e j) = if i = j then 1 else 0) ∧
    (∀ i, (diffusionTransitionMatrix K a)ᵀ *ᵥ (Dhalf *ᵥ e i) =
      hA.eigenvalues i • (Dhalf *ᵥ e i)) ∧
    (∀ i, diffusionTransitionMatrix K a *ᵥ (Dinv *ᵥ e i) =
      hA.eigenvalues i • (Dinv *ᵥ e i)) ∧
    diffusionTransitionMatrix K a =
      ∑ i : Fin N, hA.eigenvalues i • vecMulVec (Dinv *ᵥ e i) (Dhalf *ᵥ e i) := by
  intro A d Dhalf Dinv hA e
  have hA_symm : A.IsSymm := isSymm_diffusionNormalizedSymmMatrix hK a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have horth := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i j
    have hdot_e : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
      simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
    calc
      (Dhalf *ᵥ e i) ⬝ᵥ (Dinv *ᵥ e j)
        = (e i ᵥ* Dhalfᵀ) ⬝ᵥ (Dinv *ᵥ e j) := by rw [← vecMul_transpose]
      _ = e i ⬝ᵥ (Dhalfᵀ *ᵥ (Dinv *ᵥ e j)) := (dotProduct_mulVec (e i) Dhalfᵀ (Dinv *ᵥ e j)).symm
      _ = e i ⬝ᵥ ((Dhalf * Dinv) *ᵥ e j) := by rw [diagonal_transpose, mulVec_mulVec]
      _ = e i ⬝ᵥ e j := by rw [diagonal_sqrt_mul_inv d hd, one_mulVec]
      _ = if i = j then 1 else 0 := hdot_e
  · intro i
    have hP : diffusionTransitionMatrix K a = Dinv * A * Dhalf :=
      diffusionTransitionMatrix_similar_symm K a hd
    have hPt : (diffusionTransitionMatrix K a)ᵀ = Dhalf * A * Dinv := by
      rw [hP, transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose,
        hA_symm.eq, Matrix.mul_assoc]
    calc
      (diffusionTransitionMatrix K a)ᵀ *ᵥ (Dhalf *ᵥ e i)
        = (Dhalf * A * Dinv) *ᵥ (Dhalf *ᵥ e i) := by rw [hPt]
      _ = Dhalf *ᵥ (A *ᵥ ((Dinv * Dhalf) *ᵥ e i)) := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
      _ = Dhalf *ᵥ (A *ᵥ e i) := by rw [diagonal_inv_mul_sqrt d hd, one_mulVec]
      _ = Dhalf *ᵥ (hA.eigenvalues i • e i) := by rw [hA.mulVec_eigenvectorBasis i]
      _ = hA.eigenvalues i • (Dhalf *ᵥ e i) := mulVec_smul Dhalf (hA.eigenvalues i) (e i)
  · intro i
    have hP : diffusionTransitionMatrix K a = Dinv * A * Dhalf :=
      diffusionTransitionMatrix_similar_symm K a hd
    calc
      diffusionTransitionMatrix K a *ᵥ (Dinv *ᵥ e i)
        = (Dinv * A * Dhalf) *ᵥ (Dinv *ᵥ e i) := by rw [hP]
      _ = Dinv *ᵥ (A *ᵥ ((Dhalf * Dinv) *ᵥ e i)) := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
      _ = Dinv *ᵥ (A *ᵥ e i) := by rw [diagonal_sqrt_mul_inv d hd, one_mulVec]
      _ = Dinv *ᵥ (hA.eigenvalues i • e i) := by rw [hA.mulVec_eigenvectorBasis i]
      _ = hA.eigenvalues i • (Dinv *ᵥ e i) := mulVec_smul Dinv (hA.eigenvalues i) (e i)
  · have hP : diffusionTransitionMatrix K a = Dinv * A * Dhalf :=
      diffusionTransitionMatrix_similar_symm K a hd
    conv_lhs => rw [hP, isHermitian_spectral_vecMulVec hA]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, diagonal_transpose]

/-- Biorthonormal left-right spectral decomposition of `diffusionTransitionMatrix K a` for a
symmetric kernel `K` with strictly positive `a`-normalized row sums. -/
theorem exists_biorthonormal_eigendecomp_diffusionTransitionMatrix {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (diffusionTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, diffusionTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      diffusionTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i) := by
  let d := kernelRowSums (alphaNormalizedKernel K a)
  let Dhalf := diagonal (fun i ↦ Real.sqrt (d i))
  let Dinv := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  let hA : (diffusionNormalizedSymmMatrix K a).IsHermitian :=
    isHermitian_of_isSymm (isSymm_diffusionNormalizedSymmMatrix hK a)
  let e : Fin N → Fin N → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
  obtain ⟨h1, h2, h3, h4⟩ := biorthonormal_eigendecomp_of_symm hK a hd
  exact ⟨hA.eigenvalues, fun i ↦ Dhalf *ᵥ e i, fun i ↦ Dinv *ᵥ e i, h1, h2, h3, h4⟩

/-- For a positive semidefinite kernel `K`, all eigenvalues in the biorthonormal spectral
decomposition of `diffusionTransitionMatrix K a` are nonnegative. -/
theorem exists_biorthonormal_eigendecomp_diffusionTransitionMatrix_of_posSemidef {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (diffusionTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, diffusionTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      (diffusionTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i)) ∧
      (∀ i, 0 ≤ ξ i) := by
  let d := kernelRowSums (alphaNormalizedKernel K a)
  let Dhalf := diagonal (fun i ↦ Real.sqrt (d i))
  let Dinv := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hA_psd : (diffusionNormalizedSymmMatrix K a).PosSemidef :=
    posSemidef_diffusionNormalizedSymmMatrix hK a
  let hA : (diffusionNormalizedSymmMatrix K a).IsHermitian := hA_psd.isHermitian
  let e : Fin N → Fin N → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
  obtain ⟨h1, h2, h3, h4⟩ :=
    biorthonormal_eigendecomp_of_symm (isSymm_of_isHermitian hK.isHermitian) a hd
  exact ⟨hA.eigenvalues, fun i ↦ Dhalf *ᵥ e i, fun i ↦ Dinv *ᵥ e i,
    h1, h2, h3, h4, hA_psd.eigenvalues_nonneg⟩

/-- For a positive definite kernel `K`, all eigenvalues in the biorthonormal spectral
decomposition of `diffusionTransitionMatrix K a` are strictly positive. -/
theorem exists_biorthonormal_eigendecomp_diffusionTransitionMatrix_of_posDef {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) (a : ℝ)
    (hd : ∀ i, 0 < kernelRowSums (alphaNormalizedKernel K a) i) :
    ∃ (ξ : Fin N → ℝ) (u v : Fin N → Fin N → ℝ),
      (∀ i j, u i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      (∀ i, (diffusionTransitionMatrix K a)ᵀ *ᵥ u i = ξ i • u i) ∧
      (∀ i, diffusionTransitionMatrix K a *ᵥ v i = ξ i • v i) ∧
      (diffusionTransitionMatrix K a = ∑ i : Fin N, ξ i • vecMulVec (v i) (u i)) ∧
      (∀ i, 0 < ξ i) := by
  let d := kernelRowSums (alphaNormalizedKernel K a)
  let Dhalf := diagonal (fun i ↦ Real.sqrt (d i))
  let Dinv := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hA_pd : (diffusionNormalizedSymmMatrix K a).PosDef :=
    posDef_diffusionNormalizedSymmMatrix_of_posDef hK a hd
  let hA : (diffusionNormalizedSymmMatrix K a).IsHermitian := hA_pd.isHermitian
  let e : Fin N → Fin N → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
  obtain ⟨h1, h2, h3, h4⟩ :=
    biorthonormal_eigendecomp_of_symm (isSymm_of_isHermitian hK.isHermitian) a hd
  exact ⟨hA.eigenvalues, fun i ↦ Dhalf *ᵥ e i, fun i ↦ Dinv *ᵥ e i,
    h1, h2, h3, h4, hA_pd.eigenvalues_pos⟩

/-! ### Truncated Positive Eigendecompositions and Spectral Projectors -/

/-- Predicate asserting that `V : Matrix (Fin N) (Fin r) ℝ` and `lam : Fin r → ℝ` form an
orthonormal positive partial eigendecomposition of `K : Matrix (Fin N) (Fin N) ℝ`. -/
@[expose] def IsPosEigendecomp {N r : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) : Prop :=
  Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ K * V = V * diagonal lam

/-- Definitional equation for `IsPosEigendecomp`. -/
theorem IsPosEigendecomp_def {N r : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ) :
    IsPosEigendecomp K V lam =
      (Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ K * V = V * diagonal lam) :=
  rfl

/-- Logical characterization of `IsPosEigendecomp`. -/
@[simp, grind =]
theorem IsPosEigendecomp_iff {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ} :
    IsPosEigendecomp K V lam ↔
      Vᵀ * V = 1 ∧ (∀ i, 0 < lam i) ∧ K * V = V * diagonal lam :=
  Iff.rfl

/-- Left orthonormality `Vᵀ * V = 1` of a positive eigendecomposition. -/
theorem IsPosEigendecomp.left_orth {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : IsPosEigendecomp K V lam) : Vᵀ * V = 1 :=
  h.1

/-- Strict positivity `0 < lam i` of eigenvalues in a positive eigendecomposition. -/
theorem IsPosEigendecomp.pos_eigvals {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : IsPosEigendecomp K V lam) (i : Fin r) : 0 < lam i :=
  h.2.1 i

/-- Eigenvalue matrix relation `K * V = V * diagonal lam` of a positive eigendecomposition. -/
theorem IsPosEigendecomp.mul_eq {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : IsPosEigendecomp K V lam) : K * V = V * diagonal lam :=
  h.2.2

/-- Selecting an injective subset of columns preserves `IsPosEigendecomp`. -/
theorem IsPosEigendecomp.submatrix {N r k : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : IsPosEigendecomp K V lam) {ι : Fin k → Fin r} (hinj : Function.Injective ι) :
    IsPosEigendecomp K (V.submatrix id ι) (lam ∘ ι) := by
  refine ⟨?_, fun i ↦ h.pos_eigvals (ι i), ?_⟩
  · ext a b
    have horth := congr_fun (congr_fun h.left_orth (ι a)) (ι b)
    rw [Matrix.mul_apply] at horth ⊢
    simp only [transpose_apply, submatrix_apply, id_eq] at horth ⊢
    rw [horth, Matrix.one_apply, Matrix.one_apply]
    simp only [hinj.eq_iff]
  · ext n a
    have hmul := congr_fun (congr_fun h.mul_eq n) (ι a)
    rw [Matrix.mul_apply] at hmul ⊢
    simp only [submatrix_apply, id_eq, mul_diagonal] at hmul ⊢
    exact hmul

private theorem isHermitian_exists_eigendecomp {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) :
    ∃ V : Matrix (Fin N) (Fin N) ℝ,
      Vᵀ * V = 1 ∧ K * V = V * diagonal hK.eigenvalues := by
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun n i ↦ (hK.eigenvectorBasis i) n
  refine ⟨V, ?_, ?_⟩
  · ext i j
    have horth := (orthonormal_iff_ite.mp hK.eigenvectorBasis.orthonormal) i j
    have hdot : (⇑(hK.eigenvectorBasis i) : Fin N → ℝ) ⬝ᵥ ⇑(hK.eigenvectorBasis j) =
        if i = j then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [V, transpose_apply, dotProduct] using hdot
  · ext n i
    have heig := congr_fun (hK.mulVec_eigenvectorBasis i) n
    rw [Matrix.mul_apply]
    simpa [V, mulVec, dotProduct, mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm] using heig

/-- Every positive definite real matrix `K : Matrix (Fin N) (Fin N) ℝ` admits a full positive
eigendecomposition of size `N`. -/
theorem exists_isPosEigendecomp_of_posDef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) :
    ∃ (V : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ), IsPosEigendecomp K V lam := by
  obtain ⟨V, horth, hmul⟩ := isHermitian_exists_eigendecomp hK.isHermitian
  exact ⟨V, hK.isHermitian.eigenvalues, horth, hK.eigenvalues_pos, hmul⟩

/-- Every positive definite real matrix `K : Matrix (Fin N) (Fin N) ℝ` admits a truncated
positive eigendecomposition of any dimension `r ≤ N`. -/
theorem exists_isPosEigendecomp_of_posDef_le {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) (hr : r ≤ N) :
    ∃ (V : Matrix (Fin N) (Fin r) ℝ) (lam : Fin r → ℝ), IsPosEigendecomp K V lam := by
  obtain ⟨V₀, lam₀, h₀⟩ := exists_isPosEigendecomp_of_posDef hK
  exact ⟨V₀.submatrix id (Fin.castLE hr), lam₀ ∘ Fin.castLE hr,
    h₀.submatrix (Fin.castLE_injective hr)⟩

/-- Every positive semidefinite real matrix `K : Matrix (Fin N) (Fin N) ℝ` admits a positive
eigendecomposition of dimension `K.rank`. -/
theorem exists_isPosEigendecomp_rank_of_posSemidef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) :
    ∃ (V : Matrix (Fin N) (Fin K.rank) ℝ) (lam : Fin K.rank → ℝ), IsPosEigendecomp K V lam := by
  have hK_herm : K.IsHermitian := hK.isHermitian
  obtain ⟨V₀, horth, hmul⟩ := isHermitian_exists_eigendecomp hK_herm
  have hrank_le : K.rank ≤ Fintype.card (Fin N) := by
    simpa using Matrix.rank_le_height K
  let eCard : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let ι : Fin K.rank → Fin N := fun k ↦ eCard ⟨k.val, Nat.lt_of_lt_of_le k.isLt hrank_le⟩
  have hinj : Function.Injective ι := by
    intro a b hab
    have h1 := eCard.injective hab
    exact Fin.ext (Fin.mk.inj h1)
  have hpos : ∀ k : Fin K.rank, 0 < (hK_herm.eigenvalues ∘ ι) k := by
    intro k
    let j : Fin (Fintype.card (Fin N)) := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hrank_le⟩
    have heq : (hK_herm.eigenvalues ∘ ι) k = hK_herm.eigenvalues₀ j :=
      hK_herm.eigenvalues_apply_equivOfCardEq j
    rw [heq]
    have hnonneg : 0 ≤ hK_herm.eigenvalues₀ j := hK.eigenvalues₀_nonneg j
    have hne : hK_herm.eigenvalues₀ j ≠ 0 := by
      intro hzero
      have hall_zero : ∀ i : Fin (Fintype.card (Fin N)),
          (j : ℕ) ≤ (i : ℕ) → hK_herm.eigenvalues₀ i = 0 := by
        intro i hi
        have hant : hK_herm.eigenvalues₀ i ≤ hK_herm.eigenvalues₀ j :=
          hK_herm.eigenvalues₀_antitone hi
        linarith [hK.eigenvalues₀_nonneg i]
      have hle : K.rank ≤ (j : ℕ) :=
        (hK.rank_le_iff_eigenvalues₀_eq_zero (j : ℕ)).mpr hall_zero
      exact Nat.not_lt_of_ge hle k.isLt
    exact lt_of_le_of_ne hnonneg hne.symm
  refine ⟨V₀.submatrix id ι, hK_herm.eigenvalues ∘ ι, ?_, hpos, ?_⟩
  · ext a b
    have h0 := congr_fun (congr_fun horth (ι a)) (ι b)
    rw [Matrix.mul_apply] at h0 ⊢
    simp only [transpose_apply, submatrix_apply, id_eq] at h0 ⊢
    rw [h0, Matrix.one_apply, Matrix.one_apply]
    simp only [hinj.eq_iff]
  · ext n a
    have h0 := congr_fun (congr_fun hmul n) (ι a)
    rw [Matrix.mul_apply] at h0 ⊢
    simp only [submatrix_apply, id_eq, mul_diagonal] at h0 ⊢
    exact h0

/-- Truncated spectral projector identity: for a symmetric matrix `K` and a positive
eigendecomposition `IsPosEigendecomp K V lam`,
`V * Vᵀ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K`. -/
theorem IsPosEigendecomp.mul_transpose_eq {N r : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hK : K.IsSymm) (h : IsPosEigendecomp K V lam) :
    V * Vᵀ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K := by
  have hVtK : Vᵀ * K = diagonal lam * Vᵀ := by
    have ht := congr_arg Matrix.transpose h.mul_eq
    simpa [transpose_mul, diagonal_transpose, hK.eq] using ht
  have hdiag : diagonal (fun i ↦ (lam i)⁻¹) * diagonal lam = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one with i
    exact inv_mul_cancel₀ (h.pos_eigvals i).ne'
  calc
    V * Vᵀ = V * (1 : Matrix (Fin r) (Fin r) ℝ) * Vᵀ := by rw [Matrix.mul_one]
    _ = V * (diagonal (fun i ↦ (lam i)⁻¹) * diagonal lam) * Vᵀ := by rw [hdiag]
    _ = V * diagonal (fun i ↦ (lam i)⁻¹) * (diagonal lam * Vᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = V * diagonal (fun i ↦ (lam i)⁻¹) * (Vᵀ * K) := by rw [hVtK]
    _ = V * diagonal (fun i ↦ (lam i)⁻¹) * Vᵀ * K := by simp only [Matrix.mul_assoc]

/-! ### Non-Degenerate Two-Dimensional Witnesses -/

/-- Non-degenerate positive witness on a non-diagonal `2 × 2` symmetric positive-definite matrix
`!![5, 3; 3, 5]`. -/
theorem exists_isPosEigendecomp_fin2_witness :
    ∃ (K V : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      K.IsSymm ∧ K.PosDef ∧ K 0 1 ≠ 0 ∧ IsPosEigendecomp K V lam := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![(5 : ℝ), 3; 3, 5]
  let s : ℝ := (Real.sqrt 2)⁻¹
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
  let lam : Fin 2 → ℝ := ![8, 2]
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    simp only [s, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hK_symm : K.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK_pd : K.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm hK_symm, fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero
      apply hx
      ext i
      fin_cases i <;> simp [hzero.1, hzero.2]
    have hquad : x ⬝ᵥ (K *ᵥ x) =
        4 * (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two]
      norm_num [K]
      ring
    rw [hquad]
    rcases hne with h0 | h1
    · by_cases hsum : x 0 + x 1 = 0
      · have hdiff : x 0 - x 1 ≠ 0 := fun hsub ↦ h0 (by linarith)
        have hpos1 : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero hdiff
        have hnonneg0 : 0 ≤ 4 * (x 0 + x 1) ^ 2 := by positivity
        linarith
      · have hpos0 : 0 < 4 * (x 0 + x 1) ^ 2 := by positivity
        have hnonneg1 : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
        linarith
    · by_cases hsum : x 0 + x 1 = 0
      · have hdiff : x 0 - x 1 ≠ 0 := fun hsub ↦ h1 (by linarith)
        have hpos1 : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero hdiff
        have hnonneg0 : 0 ≤ 4 * (x 0 + x 1) ^ 2 := by positivity
        linarith
      · have hpos0 : 0 < 4 * (x 0 + x 1) ^ 2 := by positivity
        have hnonneg1 : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
        linarith
  refine ⟨K, V, lam, hK_symm, hK_pd, by simp [K], ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [V, hs_sq] <;> norm_num
  · intro i
    fin_cases i <;> simp [lam]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [K, V, lam, mul_diagonal] <;> ring

/-- Negative `2 × 2` witness: the non-trivial indefinite symmetric matrix `!![0, 1; 1, 0]` admits
no full positive eigendecomposition of rank `2`. -/
theorem not_exists_isPosEigendecomp_fin2_counterexample :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      K.IsSymm ∧ K ≠ 0 ∧ ¬ ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
        IsPosEigendecomp K V lam := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  refine ⟨K, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  · intro hzero
    have h01 := congr_fun (congr_fun hzero 0) 1
    simp [K] at h01
  · rintro ⟨V, lam, horth, hpos, hmul⟩
    have h00 : V 0 0 ^ 2 + V 1 0 ^ 2 = 1 := by
      have h := congr_fun (congr_fun horth 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp only [transpose_apply, one_apply_eq] at h
      linarith [sq (V 0 0), sq (V 1 0)]
    have h11 : V 0 1 ^ 2 + V 1 1 ^ 2 = 1 := by
      have h := congr_fun (congr_fun horth 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp only [transpose_apply, one_apply_eq] at h
      linarith [sq (V 0 1), sq (V 1 1)]
    have h01 : V 0 0 * V 0 1 + V 1 0 * V 1 1 = 0 := by
      have h := congr_fun (congr_fun horth 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simp only [transpose_apply, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne] at h
      exact h
    have he00 : V 1 0 = V 0 0 * lam 0 := by
      have h := congr_fun (congr_fun hmul 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      norm_num [K, mul_diagonal] at h
      exact h
    have he10 : V 0 0 = V 1 0 * lam 0 := by
      have h := congr_fun (congr_fun hmul 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      norm_num [K, mul_diagonal] at h
      exact h
    have he01 : V 1 1 = V 0 1 * lam 1 := by
      have h := congr_fun (congr_fun hmul 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      norm_num [K, mul_diagonal] at h
      exact h
    have he11 : V 0 1 = V 1 1 * lam 1 := by
      have h := congr_fun (congr_fun hmul 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      norm_num [K, mul_diagonal] at h
      exact h
    have hlam0 : lam 0 = 2 * (V 0 0 * V 1 0) := by
      calc
        lam 0 = (V 0 0 ^ 2 + V 1 0 ^ 2) * lam 0 := by rw [h00, one_mul]
        _ = V 0 0 * (V 0 0 * lam 0) + V 1 0 * (V 1 0 * lam 0) := by ring
        _ = V 0 0 * V 1 0 + V 1 0 * V 0 0 := by rw [← he00, ← he10]
        _ = 2 * (V 0 0 * V 1 0) := by ring
    have hlam1 : lam 1 = 2 * (V 0 1 * V 1 1) := by
      calc
        lam 1 = (V 0 1 ^ 2 + V 1 1 ^ 2) * lam 1 := by rw [h11, one_mul]
        _ = V 0 1 * (V 0 1 * lam 1) + V 1 1 * (V 1 1 * lam 1) := by ring
        _ = V 0 1 * V 1 1 + V 1 1 * V 0 1 := by rw [← he01, ← he11]
        _ = 2 * (V 0 1 * V 1 1) := by ring
    have hdet_sq : (V 0 0 * V 1 1 - V 1 0 * V 0 1) ^ 2 = 1 := by
      nlinarith [sq_nonneg (V 0 0 * V 0 1 + V 1 0 * V 1 1)]
    have hcross_prod :
        (V 0 0 * V 1 0 + V 0 1 * V 1 1) * (V 0 0 * V 1 1 - V 1 0 * V 0 1) = 0 := by
      linear_combination
        V 1 0 * V 1 1 * h00 - V 1 0 * V 1 1 * h11 + (V 1 1 ^ 2 - V 1 0 ^ 2) * h01
    have hcross_zero : V 0 0 * V 1 0 + V 0 1 * V 1 1 = 0 := by
      rcases mul_eq_zero.mp hcross_prod with h | h
      · exact h
      · rw [h] at hdet_sq
        norm_num at hdet_sq
    linarith [hpos 0, hpos 1]

end Matrix
