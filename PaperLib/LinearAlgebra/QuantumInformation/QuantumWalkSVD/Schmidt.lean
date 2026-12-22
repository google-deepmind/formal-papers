module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.UnitarySVD

/-!
# Pure-State Matrices, Frobenius Norm, Rectangular SVD, Schmidt Decomposition, and Swap Test

This module develops finite-dimensional matrix and quantum-information foundations for quantum
singular value estimation and bipartite state analysis:

1. **Pure-state rank-one operators and Frobenius norm**: `PaperLib.Matrix.pureStateMatrix`
   (`ψ ψᴴ`, factored onto `Matrix.pureVecDensity`), Hermiticity, positive semidefiniteness, trace
   norm identity, and density-matrix certification, alongside `PaperLib.Matrix.frobeniusNormSq` and
   `PaperLib.Matrix.hilbertSchmidtNorm` with trace characterization `‖A‖_F^2 = Re tr(Aᴴ * A)`.
2. **Rectangular diagonal matrices and rectangular unitary SVD**:
   `PaperLib.Matrix.singularDiagonal` via `Fintype.equivFin` and
   `PaperLib.Matrix.exists_unitary_rect_svd` over any `[RCLike 𝕜]` (`ℝ` or `ℂ`), giving
   `A = U * singularDiagonal ι κ σ * Vᴴ`, entrywise singular-vector expansion, column
   orthonormality, and `PaperLib.Matrix.frobeniusNormSq_eq_sum_singularValues_sq`.
3. **Bipartite Schmidt decomposition**:
   `PaperLib.QuantumInformation.exists_schmidt_decomposition` for any normalized state
   `ψ : ι × κ → ℂ`.
4. **Partial trace of vectorized operators**:
   `PaperLib.Matrix.partialTraceRight_pureStateMatrix_bipartite`,
   `PaperLib.Matrix.partialTraceLeft_pureStateMatrix_vec`,
   `PaperLib.Matrix.partialTraceRight_pureStateMatrix_vec`, and Hermitian specializations
   `PaperLib.Matrix.IsHermitian.partialTraceLeft_pureStateMatrix_vec` (`R ^ 2`) and
   `PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec` (`(R ^ 2)ᵀ`).
5. **Multi-qubit destructive swap test**: `PaperLib.QuantumInformation.QubitBasis`,
   `PaperLib.QuantumInformation.xorBits`, `PaperLib.QuantumInformation.bitInnerSign`,
   `PaperLib.QuantumInformation.destructiveSwapTestUnitary`,
   `PaperLib.QuantumInformation.destructiveSwapTestProb`, unitarity
   (`PaperLib.QuantumInformation.destructiveSwapTestUnitary_mem_unitaryGroup`), probability
   axioms, and the SWAP expectation theorem
   `PaperLib.QuantumInformation.destructiveSwapTest_expectation_eq_trace`
   (`𝔼[(-1)^{x · w}] = tr(σ τ)`), together with a concrete `Fin 2` partial-trace conjugation
   separation theorem.

## Main declarations

- `PaperLib.Matrix.pureStateMatrix`, `PaperLib.Matrix.pureStateMatrix_def`,
  `PaperLib.Matrix.pureStateMatrix_apply`, `PaperLib.Matrix.pureStateMatrix_isHermitian`,
  `PaperLib.Matrix.pureStateMatrix_posSemidef`, `PaperLib.Matrix.trace_pureStateMatrix`,
  `PaperLib.Matrix.isDensityMatrix_pureStateMatrix`.
- `PaperLib.Matrix.frobeniusNormSq`, `PaperLib.Matrix.hilbertSchmidtNorm`,
  `PaperLib.Matrix.frobeniusNormSq_def`, `PaperLib.Matrix.hilbertSchmidtNorm_def`,
  `PaperLib.Matrix.frobeniusNormSq_apply`, `PaperLib.Matrix.frobeniusNormSq_nonneg`,
  `PaperLib.Matrix.hilbertSchmidtNorm_nonneg`, `PaperLib.Matrix.hilbertSchmidtNorm_sq`,
  `PaperLib.Matrix.frobeniusNormSq_eq_re_trace_conjTranspose_mul_self`.
- `PaperLib.Matrix.singularDiagonal`, `PaperLib.Matrix.singularDiagonal_def`,
  `PaperLib.Matrix.singularDiagonal_apply`, `PaperLib.Matrix.exists_unitary_rect_svd`,
  `PaperLib.Matrix.frobeniusNormSq_eq_sum_singularValues_sq`.
- `PaperLib.Matrix.partialTraceRight_pureStateMatrix_bipartite`,
  `PaperLib.Matrix.partialTraceLeft_pureStateMatrix_bipartite`,
  `PaperLib.Matrix.partialTraceLeft_pureStateMatrix_vec`,
  `PaperLib.Matrix.partialTraceRight_pureStateMatrix_vec`,
  `PaperLib.Matrix.partialTraceRight_pureStateMatrix_vec_eq_transpose_mul_map_star`,
  `PaperLib.Matrix.IsHermitian.partialTraceLeft_pureStateMatrix_vec`,
  `PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec`,
  `PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec_eq_map_star`.
- `PaperLib.QuantumInformation.exists_schmidt_decomposition`,
  `PaperLib.QuantumInformation.QubitBasis`, `PaperLib.QuantumInformation.xorBits`,
  `PaperLib.QuantumInformation.bitInnerSign`,
  `PaperLib.QuantumInformation.destructiveSwapTestUnitary`,
  `PaperLib.QuantumInformation.destructiveSwapTestProb`,
  `PaperLib.QuantumInformation.destructiveSwapTestProb_apply`,
  `PaperLib.QuantumInformation.destructiveSwapTestUnitary_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.destructiveSwapTestProb_nonneg`,
  `PaperLib.QuantumInformation.sum_destructiveSwapTestProb_eq_one`,
  `PaperLib.QuantumInformation.destructiveSwapTest_expectation_eq_trace`,
  `PaperLib.QuantumInformation.partialTrace_vec_hermitian_conj_separation_fin_two`.

## References

* Fan-Xu Meng, Xu-Tao Yu, Ze-Tong Li, Zai-Chen Zhang, *Quantum Algorithm for DOA Estimation in
  Hybrid Massive MIMO*, arXiv:2102.03963 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker ComplexOrder

namespace PaperLib.Matrix

/-! ### 1. Pure-State Matrices and Frobenius Norm -/

section PureState

/-- Unnormalized rank-one pure-state operator `ψ ψᴴ` on an index set `α`, factored onto
`Matrix.pureVecDensity`, with entries `(pureStateMatrix ψ) x y = ψ x * star (ψ y)`. -/
@[expose] noncomputable def pureStateMatrix {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.pureVecDensity ψ

/-- Definitional expansion of `PaperLib.Matrix.pureStateMatrix`. -/
theorem pureStateMatrix_def {α : Type*} (ψ : α → ℂ) :
    pureStateMatrix ψ = Matrix.vecMulVec ψ (star ψ) := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.pureStateMatrix`. -/
@[simp, grind =]
theorem pureStateMatrix_apply {α : Type*} (ψ : α → ℂ) (x y : α) :
    pureStateMatrix ψ x y = ψ x * star (ψ y) := by
  rfl

/-- Every pure-state matrix `PaperLib.Matrix.pureStateMatrix ψ` is Hermitian. -/
theorem pureStateMatrix_isHermitian {α : Type*} (ψ : α → ℂ) :
    (pureStateMatrix ψ).IsHermitian :=
  Matrix.pureVecDensity_isHermitian ψ

/-- Every pure-state matrix `PaperLib.Matrix.pureStateMatrix ψ` is positive semidefinite. -/
theorem pureStateMatrix_posSemidef {α : Type*} (ψ : α → ℂ) :
    (pureStateMatrix ψ).PosSemidef :=
  Matrix.pureVecDensity_posSemidef ψ

/-- The trace of `PaperLib.Matrix.pureStateMatrix ψ` equals `∑ x, ‖ψ x‖ ^ 2`. -/
theorem trace_pureStateMatrix {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureStateMatrix ψ).trace = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simpa [pureStateMatrix, Complex.ofReal_sum] using Matrix.trace_pureVecDensity ψ

/-- When `∑ x, ‖ψ x‖ ^ 2 = 1`, `PaperLib.Matrix.pureStateMatrix ψ` is a density matrix. -/
theorem isDensityMatrix_pureStateMatrix {α : Type*} [Fintype α] {ψ : α → ℂ}
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : (pureStateMatrix ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨pureStateMatrix_posSemidef ψ, ?_⟩
  rw [trace_pureStateMatrix, hψ, Complex.ofReal_one]

end PureState

section Frobenius

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a matrix `A`. -/
@[expose] def frobeniusNormSq {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Frobenius norm `√(frobeniusNormSq A)` of a matrix `A`. -/
@[expose] noncomputable def hilbertSchmidtNorm {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- Definitional expansion of `PaperLib.Matrix.frobeniusNormSq`. -/
theorem frobeniusNormSq_def {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- Entrywise sum formula for `PaperLib.Matrix.frobeniusNormSq`. -/
@[simp, grind =]
theorem frobeniusNormSq_apply {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- Definitional expansion of `PaperLib.Matrix.hilbertSchmidtNorm`. -/
theorem hilbertSchmidtNorm_def {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    hilbertSchmidtNorm A = Real.sqrt (frobeniusNormSq A) := by
  rfl

/-- The squared Frobenius norm is always nonnegative. -/
theorem frobeniusNormSq_nonneg {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : 0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm is always nonnegative. -/
theorem hilbertSchmidtNorm_nonneg {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) : 0 ≤ hilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

/-- Squaring `PaperLib.Matrix.hilbertSchmidtNorm A` recovers `PaperLib.Matrix.frobeniusNormSq A`. -/
theorem hilbertSchmidtNorm_sq {ι κ 𝕜 : Type*} [Norm 𝕜] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ 𝕜) :
    hilbertSchmidtNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- Trace identity for the squared Frobenius norm: `‖A‖_F^2 = Re tr(Aᴴ * A)`. -/
theorem frobeniusNormSq_eq_re_trace_conjTranspose_mul_self {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] (A : Matrix ι κ 𝕜) :
    frobeniusNormSq A = RCLike.re (Aᴴ * A).trace := by
  rw [frobeniusNormSq_apply, Finset.sum_comm, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

end Frobenius

/-! ### 2. Rectangular Diagonal Matrices and Rectangular Unitary SVD -/

section RectSVD

/-- Rectangular diagonal matrix `diag_{ι, κ}(σ) : Matrix ι κ 𝕜` placing `σ k` on the `k`-th
main diagonal entry (`0 ≤ k < min |ι| |κ|`) with respect to `Fintype.equivFin`, and `0` elsewhere.
-/
@[expose] noncomputable def singularDiagonal (ι κ : Type*) {𝕜 : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Fintype ι] [Fintype κ]
    (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ) : Matrix ι κ 𝕜 :=
  Matrix.of fun i j ↦
    if h : (Fintype.equivFin ι i : ℕ) = (Fintype.equivFin κ j : ℕ) then
      algebraMap ℝ 𝕜 (σ ⟨(Fintype.equivFin ι i : ℕ),
        lt_min (Fintype.equivFin ι i).isLt (h ▸ (Fintype.equivFin κ j).isLt)⟩)
    else 0

/-- Definitional expansion of `PaperLib.Matrix.singularDiagonal`. -/
theorem singularDiagonal_def (ι κ : Type*) {𝕜 : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Fintype ι] [Fintype κ]
    (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ) :
    (singularDiagonal ι κ σ : Matrix ι κ 𝕜) =
      Matrix.of fun i j ↦
        if h : (Fintype.equivFin ι i : ℕ) = (Fintype.equivFin κ j : ℕ) then
          algebraMap ℝ 𝕜 (σ ⟨(Fintype.equivFin ι i : ℕ),
            lt_min (Fintype.equivFin ι i).isLt (h ▸ (Fintype.equivFin κ j).isLt)⟩)
        else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.singularDiagonal`. -/
@[simp, grind =]
theorem singularDiagonal_apply (ι κ : Type*) {𝕜 : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [Fintype ι] [Fintype κ]
    (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ) (i : ι) (j : κ) :
    (singularDiagonal ι κ σ : Matrix ι κ 𝕜) i j =
      if h : (Fintype.equivFin ι i : ℕ) = (Fintype.equivFin κ j : ℕ) then
        algebraMap ℝ 𝕜 (σ ⟨(Fintype.equivFin ι i : ℕ),
          lt_min (Fintype.equivFin ι i).isLt (h ▸ (Fintype.equivFin κ j).isLt)⟩)
      else 0 := by
  rfl

private lemma conjTranspose_rectDiagonal {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (σ : Fin (min (Fintype.card κ) (Fintype.card ι)) → ℝ) :
    (singularDiagonal κ ι σ : Matrix κ ι 𝕜)ᴴ =
      singularDiagonal ι κ (fun k ↦ σ (Fin.cast (min_comm _ _) k)) := by
  ext i j
  rw [Matrix.conjTranspose_apply, singularDiagonal_apply, singularDiagonal_apply]
  split_ifs with h1 h2 h2
  · rw [RCLike.star_def, RCLike.conj_ofReal]
    have hidx : (⟨(Fintype.equivFin κ j : ℕ),
        lt_min (Fintype.equivFin κ j).isLt (h1 ▸ (Fintype.equivFin ι i).isLt)⟩ :
        Fin (min (Fintype.card κ) (Fintype.card ι))) =
        Fin.cast (min_comm (Fintype.card ι) (Fintype.card κ))
          ⟨(Fintype.equivFin ι i : ℕ),
            lt_min (Fintype.equivFin ι i).isLt (h2 ▸ (Fintype.equivFin κ j).isLt)⟩ :=
      Fin.ext h1
    rw [hidx]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero _

private lemma frobeniusNormSq_rectDiagonal {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ) :
    frobeniusNormSq (singularDiagonal ι κ σ : Matrix ι κ 𝕜) = ∑ k, σ k ^ 2 := by
  classical
  rw [frobeniusNormSq_apply]
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  rw [← Equiv.sum_comp eι.symm]
  have hrow : ∀ a : Fin (Fintype.card ι),
      (∑ j : κ, ‖(singularDiagonal ι κ σ : Matrix ι κ 𝕜) (eι.symm a) j‖ ^ 2) =
        if ha : (a : ℕ) < Fintype.card κ then
          σ ⟨a, lt_min a.isLt ha⟩ ^ 2
        else 0 := by
    intro a
    rw [← Equiv.sum_comp eκ.symm]
    split_ifs with ha
    · have hsingle : ∀ b : Fin (Fintype.card κ), b ≠ ⟨a, ha⟩ →
          ‖(singularDiagonal ι κ σ : Matrix ι κ 𝕜) (eι.symm a) (eκ.symm b)‖ ^ 2 = 0 := by
        intro b hb
        rw [singularDiagonal_apply]
        split_ifs with h
        · exfalso
          apply hb
          ext
          simpa only [eι, eκ, Equiv.apply_symm_apply] using h.symm
        · simp
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb ↦ hsingle b hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [singularDiagonal_apply]
      split_ifs with h
      · rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, sq_abs]
        congr 2
        ext
        simp [eι]
      · exfalso
        apply h
        simp [eι, eκ]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [singularDiagonal_apply]
      split_ifs with h
      · exfalso
        have hlt : (eκ (eκ.symm b) : ℕ) < Fintype.card κ := (eκ (eκ.symm b)).isLt
        rw [Equiv.apply_symm_apply] at hlt
        have heq : (a : ℕ) = (b : ℕ) := by
          simpa only [eι, eκ, Equiv.apply_symm_apply] using h
        omega
      · simp
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a]
  have hdite : (∑ a : Fin (Fintype.card ι),
      if ha : (a : ℕ) < Fintype.card κ then σ ⟨a, lt_min a.isLt ha⟩ ^ 2 else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card ι) ↦ (a : ℕ) < Fintype.card κ),
        if ha : (a : ℕ) < Fintype.card κ then σ ⟨a, lt_min a.isLt ha⟩ ^ 2 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> rfl
  rw [hdite]
  refine Finset.sum_bij (fun a ha ↦ ⟨a, lt_min a.isLt (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by ext; exact Fin.mk.inj h)
    (fun k _ ↦ ⟨Fin.castLE (min_le_left _ _) k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩,
      Fin.ext rfl⟩)
    (fun a ha ↦ ?_)
  split_ifs with hok
  · rfl
  · exact absurd (Finset.mem_filter.mp ha).2 hok

/-- For any unitary factorization `A = U * singularDiagonal ι κ σ * Vᴴ`, the squared Frobenius norm
equals `∑ k, σ k ^ 2`. -/
theorem frobeniusNormSq_eq_sum_singularValues_sq {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ 𝕜} {U : Matrix.unitaryGroup ι 𝕜} {V : Matrix.unitaryGroup κ 𝕜}
    {σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ}
    (hA : A = (U : Matrix ι ι 𝕜) * singularDiagonal ι κ σ * (V : Matrix κ κ 𝕜)ᴴ) :
    frobeniusNormSq A = ∑ k, σ k ^ 2 := by
  rw [hA, frobeniusNormSq_eq_re_trace_conjTranspose_mul_self]
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV : (V : Matrix κ κ 𝕜)ᴴ * (V : Matrix κ κ 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.property
  set D : Matrix ι κ 𝕜 := singularDiagonal ι κ σ
  have hmul : ((U : Matrix ι ι 𝕜) * D * (V : Matrix κ κ 𝕜)ᴴ)ᴴ *
      ((U : Matrix ι ι 𝕜) * D * (V : Matrix κ κ 𝕜)ᴴ) =
      (V : Matrix κ κ 𝕜) * (Dᴴ * D) * (V : Matrix κ κ 𝕜)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix ι ι 𝕜)ᴴ, hU, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul,
    ← frobeniusNormSq_eq_re_trace_conjTranspose_mul_self]
  exact frobeniusNormSq_rectDiagonal σ

private lemma mul_rectDiagonal_mul_conjTranspose_apply {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] (U : Matrix ι ι 𝕜) (V : Matrix κ κ 𝕜)
    (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ) (i : ι) (j : κ) :
    (U * (singularDiagonal ι κ σ : Matrix ι κ 𝕜) * Vᴴ) i j =
      ∑ k : Fin (min (Fintype.card ι) (Fintype.card κ)), (σ k : 𝕜) *
        U i ((Fintype.equivFin ι).symm (Fin.castLE (min_le_left _ _) k)) *
        star (V j ((Fintype.equivFin κ).symm (Fin.castLE (min_le_right _ _) k))) := by
  classical
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Equiv.sum_comp eι.symm]
  have hrow : ∀ a : Fin (Fintype.card ι),
      (∑ b : κ, U i (eι.symm a) *
        (singularDiagonal ι κ σ : Matrix ι κ 𝕜) (eι.symm a) b * star (V j b)) =
        if ha : (a : ℕ) < Fintype.card κ then
          (σ ⟨a, lt_min a.isLt ha⟩ : 𝕜) * U i (eι.symm a) * star (V j (eκ.symm ⟨a, ha⟩))
        else 0 := by
    intro a
    rw [← Equiv.sum_comp eκ.symm]
    split_ifs with ha
    · have hsingle : ∀ b : Fin (Fintype.card κ), b ≠ ⟨a, ha⟩ →
          U i (eι.symm a) * (singularDiagonal ι κ σ : Matrix ι κ 𝕜) (eι.symm a) (eκ.symm b) *
            star (V j (eκ.symm b)) = 0 := by
        intro b hb
        rw [singularDiagonal_apply]
        split_ifs with h
        · exfalso
          apply hb
          ext
          simpa only [eι, eκ, Equiv.apply_symm_apply] using h.symm
        · simp
      rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb ↦ hsingle b hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [singularDiagonal_apply]
      split_ifs with h
      · rw [RCLike.algebraMap_eq_ofReal]
        have hidx : (⟨(Fintype.equivFin ι (eι.symm a) : ℕ),
            lt_min (Fintype.equivFin ι (eι.symm a)).isLt
              (h ▸ (Fintype.equivFin κ (eκ.symm ⟨a, ha⟩)).isLt)⟩ :
            Fin (min (Fintype.card ι) (Fintype.card κ))) = ⟨a, lt_min a.isLt ha⟩ := by
          ext
          simp [eι]
        rw [hidx]
        ring
      · exfalso
        apply h
        simp [eι, eκ]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [singularDiagonal_apply]
      split_ifs with h
      · exfalso
        have hlt : (eκ (eκ.symm b) : ℕ) < Fintype.card κ := (eκ (eκ.symm b)).isLt
        rw [Equiv.apply_symm_apply] at hlt
        have heq : (a : ℕ) = (b : ℕ) := by
          simpa only [eι, eκ, Equiv.apply_symm_apply] using h
        omega
      · simp
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a]
  have hdite : (∑ a : Fin (Fintype.card ι),
      if ha : (a : ℕ) < Fintype.card κ then
        (σ ⟨a, lt_min a.isLt ha⟩ : 𝕜) * U i (eι.symm a) * star (V j (eκ.symm ⟨a, ha⟩))
      else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card ι) ↦ (a : ℕ) < Fintype.card κ),
        if ha : (a : ℕ) < Fintype.card κ then
          (σ ⟨a, lt_min a.isLt ha⟩ : 𝕜) * U i (eι.symm a) * star (V j (eκ.symm ⟨a, ha⟩))
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> rfl
  rw [hdite]
  refine Finset.sum_bij (fun a ha ↦ ⟨a, lt_min a.isLt (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by ext; exact Fin.mk.inj h)
    (fun k _ ↦ ⟨Fin.castLE (min_le_left _ _) k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩,
      Fin.ext rfl⟩)
    (fun a ha ↦ ?_)
  split_ifs with hok
  · have hcastL : Fin.castLE (min_le_left (Fintype.card ι) (Fintype.card κ))
        ⟨a, lt_min a.isLt hok⟩ = a := Fin.ext rfl
    have hcastR : Fin.castLE (min_le_right (Fintype.card ι) (Fintype.card κ))
        ⟨a, lt_min a.isLt hok⟩ = ⟨a, hok⟩ := Fin.ext rfl
    rw [hcastL, hcastR]
  · exact absurd (Finset.mem_filter.mp ha).2 hok

private lemma sum_star_unitary_col_mul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι 𝕜) (a b : ι) :
    (∑ i : ι, star ((U : Matrix ι ι 𝕜) i a) * (U : Matrix ι ι 𝕜) i b) =
      if a = b then 1 else 0 := by
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hij := congrArg (fun M : Matrix ι ι 𝕜 ↦ M a b) hU
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij

private lemma submatrix_equiv_mem_unitaryGroup {𝕜 α β : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix.unitaryGroup α 𝕜) (e : β ≃ α) :
    (U : Matrix α α 𝕜).submatrix e e ∈ Matrix.unitaryGroup β 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp U.property, Matrix.submatrix_one_equiv]

private lemma exists_unitary_rect_svd_of_card_le {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hle : Fintype.card κ ≤ Fintype.card ι) (A : Matrix ι κ 𝕜) :
    ∃ (U : Matrix.unitaryGroup ι 𝕜) (V : Matrix.unitaryGroup κ 𝕜)
      (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      A = (U : Matrix ι ι 𝕜) * singularDiagonal ι κ σ * (V : Matrix κ κ 𝕜)ᴴ := by
  let p := Fintype.card ι
  let q := Fintype.card κ
  let d := p - q
  have hqd : q + d = p := Nat.add_sub_of_le hle
  let eι : ι ≃ Fin p := Fintype.equivFin ι
  let eκ : κ ≃ Fin q := Fintype.equivFin κ
  let eSum : Fin q ⊕ Fin d ≃ Fin p :=
    finSumFinEquiv.trans (Fin.castOrderIso hqd).toEquiv
  let eιSum : Fin q ⊕ Fin d ≃ ι := eSum.trans eι.symm
  let B : Matrix (Fin q ⊕ Fin d) (Fin q) 𝕜 := A.submatrix eιSum eκ.symm
  obtain ⟨W₀, V₀, σ₀, hσ₀, hB⟩ := Matrix.exists_unitary_tall_svd B
  let U : Matrix.unitaryGroup ι 𝕜 :=
    ⟨(W₀ : Matrix (Fin q ⊕ Fin d) (Fin q ⊕ Fin d) 𝕜).submatrix eιSum.symm eιSum.symm,
      submatrix_equiv_mem_unitaryGroup W₀ eιSum.symm⟩
  let V : Matrix.unitaryGroup κ 𝕜 :=
    ⟨(V₀ : Matrix (Fin q) (Fin q) 𝕜).submatrix eκ eκ,
      submatrix_equiv_mem_unitaryGroup V₀ eκ⟩
  let σ : Fin (min p q) → ℝ := fun k ↦ σ₀ (Fin.cast (min_eq_right hle) k)
  refine ⟨U, V, σ, fun k ↦ hσ₀ _, ?_⟩
  have hD : singularDiagonal ι κ σ =
      (Matrix.fromRows (Matrix.diagonal fun k ↦ (σ₀ k : 𝕜))
        (0 : Matrix (Fin d) (Fin q) 𝕜)).submatrix eιSum.symm eκ := by
    ext i j
    rw [singularDiagonal_apply, Matrix.submatrix_apply]
    have hi_eq : eι i = eSum (eιSum.symm i) := by
      simp [eιSum]
    cases hs : eιSum.symm i with
    | inl k₁ =>
      have hval₁ : (Fintype.equivFin ι i : ℕ) = (k₁ : ℕ) := by
        change (eι i : ℕ) = (k₁ : ℕ)
        rw [hi_eq, hs]
        simp [eSum]
      simp only [Matrix.fromRows_apply_inl, Matrix.diagonal_apply]
      by_cases hk : k₁ = eκ j
      · have hval : (Fintype.equivFin ι i : ℕ) = (Fintype.equivFin κ j : ℕ) :=
          hval₁.trans (congrArg Fin.val hk)
        simp only [hk, ↓reduceIte, hval, ↓reduceDIte, RCLike.algebraMap_eq_ofReal]
        congr 2
      · have hval : (Fintype.equivFin ι i : ℕ) ≠ (Fintype.equivFin κ j : ℕ) :=
          fun e ↦ hk (Fin.ext (hval₁.symm.trans e))
        simp [hk, hval]
    | inr k₂ =>
      have hval₂ : (Fintype.equivFin ι i : ℕ) = q + (k₂ : ℕ) := by
        change (eι i : ℕ) = q + (k₂ : ℕ)
        rw [hi_eq, hs]
        simp [eSum]
      have hne : (Fintype.equivFin ι i : ℕ) ≠ (Fintype.equivFin κ j : ℕ) := by
        have _hlt : (eκ j : ℕ) < q := (eκ j).isLt
        omega
      simp [hne]
  have hA_sub : A = B.submatrix eιSum.symm eκ := by
    ext i j
    simp [B]
  rw [hA_sub, hB, hD]
  have hmul_sub : Matrix.submatrix
      ((W₀ : Matrix (Fin q ⊕ Fin d) (Fin q ⊕ Fin d) 𝕜) *
        Matrix.fromRows (Matrix.diagonal fun k ↦ (σ₀ k : 𝕜)) (0 : Matrix (Fin d) (Fin q) 𝕜) *
        (V₀ : Matrix (Fin q) (Fin q) 𝕜)ᴴ) eιSum.symm eκ =
      (W₀ : Matrix (Fin q ⊕ Fin d) (Fin q ⊕ Fin d) 𝕜).submatrix eιSum.symm eιSum.symm *
        (Matrix.fromRows (Matrix.diagonal fun k ↦ (σ₀ k : 𝕜))
          (0 : Matrix (Fin d) (Fin q) 𝕜)).submatrix eιSum.symm eκ *
        ((V₀ : Matrix (Fin q) (Fin q) 𝕜).submatrix eκ eκ)ᴴ := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  exact hmul_sub

/-- **General rectangular unitary singular value decomposition**: every matrix `A : Matrix ι κ 𝕜`
over `[RCLike 𝕜]` (`ℝ` or `ℂ`) factors as `A = U * singularDiagonal ι κ σ * Vᴴ` with `U` and `V`
unitary, `∀ k, 0 ≤ σ k`, entrywise singular-vector sum
`A i j = ∑ k, (σ k : 𝕜) * u k i * star (v k j)` with orthonormal columns `u`, `v`, and
`frobeniusNormSq A = ∑ k, σ k ^ 2`. -/
theorem exists_unitary_rect_svd {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    ∃ (U : Matrix.unitaryGroup ι 𝕜) (V : Matrix.unitaryGroup κ 𝕜)
      (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ),
      let u : Fin (min (Fintype.card ι) (Fintype.card κ)) → ι → 𝕜 :=
        fun k i ↦ (U : Matrix ι ι 𝕜) i
          ((Fintype.equivFin ι).symm (Fin.castLE (min_le_left _ _) k))
      let v : Fin (min (Fintype.card ι) (Fintype.card κ)) → κ → 𝕜 :=
        fun k j ↦ (V : Matrix κ κ 𝕜) j
          ((Fintype.equivFin κ).symm (Fin.castLE (min_le_right _ _) k))
      (∀ k, 0 ≤ σ k) ∧
      A = (U : Matrix ι ι 𝕜) * singularDiagonal ι κ σ * (V : Matrix κ κ 𝕜)ᴴ ∧
      (∀ i j, A i j = ∑ k, (σ k : 𝕜) * u k i * star (v k j)) ∧
      (∀ a b, (∑ i, star (u a i) * u b i) = if a = b then 1 else 0) ∧
      (∀ a b, (∑ j, star (v a j) * v b j) = if a = b then 1 else 0) ∧
      frobeniusNormSq A = ∑ k, σ k ^ 2 := by
  have hfactor : ∃ (U : Matrix.unitaryGroup ι 𝕜) (V : Matrix.unitaryGroup κ 𝕜)
      (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ),
      (∀ k, 0 ≤ σ k) ∧
      A = (U : Matrix ι ι 𝕜) * singularDiagonal ι κ σ * (V : Matrix κ κ 𝕜)ᴴ := by
    rcases le_total (Fintype.card κ) (Fintype.card ι) with hle | hle
    · exact exists_unitary_rect_svd_of_card_le hle A
    · obtain ⟨U', V', σ', hσ', hAh⟩ := exists_unitary_rect_svd_of_card_le hle Aᴴ
      let σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ :=
        fun k ↦ σ' (Fin.cast (min_comm _ _) k)
      refine ⟨V', U', σ, fun k ↦ hσ' _, ?_⟩
      have hA : A = ((U' : Matrix κ κ 𝕜) * singularDiagonal κ ι σ' * (V' : Matrix ι ι 𝕜)ᴴ)ᴴ := by
        rw [← hAh, Matrix.conjTranspose_conjTranspose]
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,
        conjTranspose_rectDiagonal, Matrix.mul_assoc]
  obtain ⟨U, V, σ, hσ, hsvd⟩ := hfactor
  refine ⟨U, V, σ, hσ, hsvd, fun i j ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_,
    frobeniusNormSq_eq_sum_singularValues_sq hsvd⟩
  · rw [hsvd]
    exact mul_rectDiagonal_mul_conjTranspose_apply (U : Matrix ι ι 𝕜) (V : Matrix κ κ 𝕜) σ i j
  · rw [sum_star_unitary_col_mul U]
    simp [Fin.ext_iff]
  · rw [sum_star_unitary_col_mul V]
    simp [Fin.ext_iff]

end RectSVD

/-! ### 3. Partial Trace Reduction of Vectorized Operators -/

section PartialTraceVec

/-- Row-major bipartite pure-state partial trace over the right subsystem:
for `ψ (i, j) = R i j`, `partialTraceRight (pureStateMatrix ψ) = R * Rᴴ`. -/
theorem partialTraceRight_pureStateMatrix_bipartite {ι κ : Type*} [Fintype κ]
    (R : Matrix ι κ ℂ) :
    Matrix.partialTraceRight (pureStateMatrix fun p : ι × κ ↦ R p.1 p.2) = R * Rᴴ := by
  ext i₁ i₂
  simp [Matrix.mul_apply]

/-- Row-major bipartite pure-state partial trace over the left subsystem:
for `ψ (i, j) = R i j`, `partialTraceLeft (pureStateMatrix ψ) = (Rᴴ * R)ᵀ`. -/
theorem partialTraceLeft_pureStateMatrix_bipartite {ι κ : Type*} [Fintype ι]
    (R : Matrix ι κ ℂ) :
    Matrix.partialTraceLeft (pureStateMatrix fun p : ι × κ ↦ R p.1 p.2) = (Rᴴ * R)ᵀ := by
  ext j₁ j₂
  simp [Matrix.mul_apply, mul_comm]

/-- Column-major vectorization partial trace over the left subsystem:
`partialTraceLeft (pureStateMatrix R.vec) = R * Rᴴ`. -/
theorem partialTraceLeft_pureStateMatrix_vec {ι κ : Type*} [Fintype κ]
    (R : Matrix ι κ ℂ) :
    Matrix.partialTraceLeft (pureStateMatrix R.vec) = R * Rᴴ := by
  ext i₁ i₂
  simp [Matrix.mul_apply]

/-- Column-major vectorization partial trace over the right subsystem:
`partialTraceRight (pureStateMatrix R.vec) = (Rᴴ * R)ᵀ`. -/
theorem partialTraceRight_pureStateMatrix_vec {ι κ : Type*} [Fintype ι]
    (R : Matrix ι κ ℂ) :
    Matrix.partialTraceRight (pureStateMatrix R.vec) = (Rᴴ * R)ᵀ := by
  ext j₁ j₂
  simp [Matrix.mul_apply, mul_comm]

/-- Alternate entrywise-conjugate form for column-major right partial trace:
`partialTraceRight (pureStateMatrix R.vec) = Rᵀ * R.map star`. -/
theorem partialTraceRight_pureStateMatrix_vec_eq_transpose_mul_map_star {ι κ : Type*} [Fintype ι]
    (R : Matrix ι κ ℂ) :
    Matrix.partialTraceRight (pureStateMatrix R.vec) = Rᵀ * R.map star := by
  ext j₁ j₂
  simp [Matrix.mul_apply]

/-- For a square Hermitian matrix `R`, `partialTraceLeft (pureStateMatrix R.vec) = R ^ 2`. -/
theorem IsHermitian.partialTraceLeft_pureStateMatrix_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.IsHermitian) :
    Matrix.partialTraceLeft (pureStateMatrix R.vec) = R ^ 2 := by
  rw [PaperLib.Matrix.partialTraceLeft_pureStateMatrix_vec, hR.eq, sq]

/-- For a square Hermitian matrix `R`, `partialTraceRight (pureStateMatrix R.vec) = (R ^ 2)ᵀ`. -/
theorem IsHermitian.partialTraceRight_pureStateMatrix_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.IsHermitian) :
    Matrix.partialTraceRight (pureStateMatrix R.vec) = (R ^ 2)ᵀ := by
  rw [PaperLib.Matrix.partialTraceRight_pureStateMatrix_vec, hR.eq, sq]

/-- For a square Hermitian matrix `R`,
`partialTraceRight (pureStateMatrix R.vec) = (R ^ 2).map star`. -/
theorem IsHermitian.partialTraceRight_pureStateMatrix_vec_eq_map_star {ι : Type*}
    [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℂ} (hR : R.IsHermitian) :
    Matrix.partialTraceRight (pureStateMatrix R.vec) = (R ^ 2).map star := by
  rw [PaperLib.Matrix.partialTraceRight_pureStateMatrix_vec_eq_transpose_mul_map_star]
  have hRT : Rᵀ = R.map star := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix ι ι ℂ ↦ M j i) hR.eq.symm
  rw [hRT, sq]
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

end PartialTraceVec

end PaperLib.Matrix

/-! ### 4. Bipartite Schmidt Decomposition and Multi-Qubit Destructive Swap Test -/

namespace PaperLib.QuantumInformation

section SchmidtDecomposition

/-- **Bipartite Schmidt decomposition**: every normalized bipartite state `ψ : ι × κ → ℂ`
(`∑ p, ‖ψ p‖ ^ 2 = 1`) decomposes as `ψ (i, j) = ∑ k, (σ k : ℂ) * φA k i * φB k j` with
`σ k ≥ 0`, `∑ k, σ k ^ 2 = 1`, and orthonormal families `φA` and `φB`. -/
theorem exists_schmidt_decomposition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : ι × κ → ℂ) (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) :
    ∃ (σ : Fin (min (Fintype.card ι) (Fintype.card κ)) → ℝ)
      (φA : Fin (min (Fintype.card ι) (Fintype.card κ)) → (ι → ℂ))
      (φB : Fin (min (Fintype.card ι) (Fintype.card κ)) → (κ → ℂ)),
      (∀ k, 0 ≤ σ k) ∧
      (∑ k, σ k ^ 2 = 1) ∧
      (∀ a b, (∑ i, star (φA a i) * φA b i) = if a = b then 1 else 0) ∧
      (∀ a b, (∑ j, star (φB a j) * φB b j) = if a = b then 1 else 0) ∧
      (∀ i j, ψ (i, j) = ∑ k, (σ k : ℂ) * φA k i * φB k j) := by
  classical
  let M : Matrix ι κ ℂ := Matrix.of fun i j ↦ ψ (i, j)
  obtain ⟨U, V, σ, hσ, _, hentry, hu, hv, hfrob⟩ := PaperLib.Matrix.exists_unitary_rect_svd M
  let φA : Fin (min (Fintype.card ι) (Fintype.card κ)) → (ι → ℂ) :=
    fun k i ↦ (U : Matrix ι ι ℂ) i
      ((Fintype.equivFin ι).symm (Fin.castLE (min_le_left _ _) k))
  let φB : Fin (min (Fintype.card ι) (Fintype.card κ)) → (κ → ℂ) :=
    fun k j ↦ star ((V : Matrix κ κ ℂ) j
      ((Fintype.equivFin κ).symm (Fin.castLE (min_le_right _ _) k)))
  refine ⟨σ, φA, φB, hσ, ?_, hu, fun a b ↦ ?_, fun i j ↦ ?_⟩
  · have hψ' : (∑ i : ι, ∑ j : κ, ‖ψ (i, j)‖ ^ 2) = 1 :=
      (Fintype.sum_prod_type (f := fun p : ι × κ ↦ ‖ψ p‖ ^ 2)).symm.trans hψ
    simpa only [PaperLib.Matrix.frobeniusNormSq_apply, M, Matrix.of_apply] using
      hfrob.symm.trans hψ'
  · have hvb : (∑ j, star (φB a j) * φB b j) =
        ∑ j, star ((V : Matrix κ κ ℂ) j
          ((Fintype.equivFin κ).symm (Fin.castLE (min_le_right _ _) b))) *
          (V : Matrix κ κ ℂ) j
            ((Fintype.equivFin κ).symm (Fin.castLE (min_le_right _ _) a)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [φB, mul_comm]
    rw [hvb, hv b a]
    simp [eq_comm]
  · simpa [M, φA, φB] using hentry i j

end SchmidtDecomposition

section DestructiveSwapTest

/-- Computational basis bitstrings `QubitBasis n := Fin n → Bool` of an `n`-qubit register. -/
abbrev QubitBasis (n : ℕ) : Type :=
  Fin n → Bool

/-- Bitwise exclusive-OR on `n`-qubit computational basis bitstrings. -/
@[expose] def xorBits {n : ℕ} (x y : QubitBasis n) : QubitBasis n :=
  fun i ↦ xor (x i) (y i)

/-- Definitional expansion of `PaperLib.QuantumInformation.xorBits`. -/
theorem xorBits_def {n : ℕ} (x y : QubitBasis n) :
    xorBits x y = fun i ↦ xor (x i) (y i) := by
  rfl

/-- Coordinate evaluation of `PaperLib.QuantumInformation.xorBits`. -/
@[simp, grind =]
theorem xorBits_apply {n : ℕ} (x y : QubitBasis n) (i : Fin n) :
    xorBits x y i = xor (x i) (y i) := by
  rfl

private lemma xorBits_comm {n : ℕ} (x y : QubitBasis n) : xorBits x y = xorBits y x := by
  ext i
  exact Bool.xor_comm (x i) (y i)

private lemma xorBits_cancel_right {n : ℕ} (x y : QubitBasis n) :
    xorBits (xorBits x y) y = x := by
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [xorBits_apply, hx, hy]

private lemma eq_xorBits_iff_eq_xorBits {n : ℕ} (x a b : QubitBasis n) :
    x = xorBits a b ↔ a = xorBits x b := by
  constructor
  · rintro rfl
    exact (xorBits_cancel_right a b).symm
  · rintro rfl
    exact (xorBits_cancel_right x b).symm

/-- Parity sign `(-1)^{x · w}` for bitstrings `x, w : QubitBasis n`. -/
@[expose] def bitInnerSign {n : ℕ} (x w : QubitBasis n) : ℝ :=
  ∏ k : Fin n, if x k && w k then (-1 : ℝ) else 1

/-- Definitional expansion of `PaperLib.QuantumInformation.bitInnerSign`. -/
theorem bitInnerSign_def {n : ℕ} (x w : QubitBasis n) :
    bitInnerSign x w = ∏ k : Fin n, if x k && w k then (-1 : ℝ) else 1 := by
  rfl

/-- Product formula for `PaperLib.QuantumInformation.bitInnerSign`. -/
@[simp, grind =]
theorem bitInnerSign_apply {n : ℕ} (x w : QubitBasis n) :
    bitInnerSign x w = ∏ k : Fin n, if x k && w k then (-1 : ℝ) else 1 := by
  rfl

private lemma bitInnerSign_comm {n : ℕ} (x w : QubitBasis n) :
    bitInnerSign x w = bitInnerSign w x := by
  simp only [bitInnerSign_apply, Bool.and_comm]

private lemma bitInnerSign_xorBits_right {n : ℕ} (w a b : QubitBasis n) :
    bitInnerSign w a * bitInnerSign w b = bitInnerSign w (xorBits a b) := by
  simp only [bitInnerSign_apply, xorBits_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases w k <;> cases a k <;> cases b k <;> norm_num

private lemma sum_prod_qubitBasis (n : ℕ) (g : Fin n → Bool → ℝ) :
    (∑ w : QubitBasis n, ∏ k : Fin n, g k (w k)) =
      ∏ k : Fin n, ∑ b : Bool, g k b := by
  induction n with
  | zero =>
    have huniq : Unique (QubitBasis 0) :=
      ⟨⟨fun i ↦ Fin.elim0 i⟩, fun w ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let e : Bool × QubitBasis n ≃ QubitBasis (n + 1) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun w ↦ (w 0, fun k ↦ w k.succ),
        fun ⟨b, w⟩ ↦ by ext k <;> simp,
        fun w ↦ by
          ext k
          induction k using Fin.cases <;> simp⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool, (∑ w : QubitBasis n, ∏ k : Fin (n + 1), g k (e (b, w) k)) =
        g 0 b * ∑ w : QubitBasis n, ∏ k : Fin n, g k.succ (w k) := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hstep, ← Finset.sum_mul, ih (fun k b ↦ g k.succ b), Fin.prod_univ_succ]

private lemma sum_bitInnerSign_eq_ite {n : ℕ} (z : QubitBasis n) :
    (∑ w : QubitBasis n, bitInnerSign w z) = if z = (fun _ ↦ false) then (2 : ℝ) ^ n else 0 := by
  simp only [bitInnerSign_apply]
  rw [sum_prod_qubitBasis n (fun k b ↦ if b && z k then (-1 : ℝ) else 1)]
  split_ifs with hz
  · subst hz
    simp
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, z k₀ = true := by
      by_contra h
      push Not at h
      exact hz (funext fun k ↦ Bool.eq_false_iff.mpr (h k))
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [hk₀]

/-- Multi-qubit destructive swap test unitary `U_DST` on `QubitBasis n × QubitBasis n`, acting by
bitwise CNOT from the second register to the first followed by `H^{\otimes n}` on the second
register: `(U_DST)_{(x, w), (a, b)} = δ_{x, a ⊕ b} (-1)^{w · b} / 2^{n/2}`. -/
@[expose] noncomputable def destructiveSwapTestUnitary (n : ℕ) :
    Matrix (QubitBasis n × QubitBasis n) (QubitBasis n × QubitBasis n) ℂ :=
  Matrix.of fun xw ab : QubitBasis n × QubitBasis n ↦
    if xw.1 = xorBits ab.1 ab.2 then
      ((bitInnerSign xw.2 ab.2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
    else 0

/-- Definitional expansion of `PaperLib.QuantumInformation.destructiveSwapTestUnitary`. -/
theorem destructiveSwapTestUnitary_def (n : ℕ) :
    destructiveSwapTestUnitary n =
      Matrix.of fun xw ab : QubitBasis n × QubitBasis n ↦
        if xw.1 = xorBits ab.1 ab.2 then
          ((bitInnerSign xw.2 ab.2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
        else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.QuantumInformation.destructiveSwapTestUnitary`. -/
@[simp, grind =]
theorem destructiveSwapTestUnitary_apply (n : ℕ) (xw ab : QubitBasis n × QubitBasis n) :
    destructiveSwapTestUnitary n xw ab =
      if xw.1 = xorBits ab.1 ab.2 then
        ((bitInnerSign xw.2 ab.2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
      else 0 := by
  rfl

/-- The destructive swap test matrix `PaperLib.QuantumInformation.destructiveSwapTestUnitary n`
is unitary. -/
theorem destructiveSwapTestUnitary_mem_unitaryGroup (n : ℕ) :
    destructiveSwapTestUnitary n ∈
      Matrix.unitaryGroup (QubitBasis n × QubitBasis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, destructiveSwapTestUnitary_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have hcol : ∀ x : QubitBasis n,
      (∑ w : QubitBasis n,
        star (if x = xorBits a b then
          ((bitInnerSign w b * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) *
        (if x = xorBits a' b' then
          ((bitInnerSign w b' * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0)) =
      if x = xorBits a b ∧ x = xorBits a' b' then
        if b = b' then 1 else 0
      else 0 := by
    intro x
    by_cases h1 : x = xorBits a b <;> by_cases h2 : x = xorBits a' b'
    · have hab : xorBits a b = xorBits a' b' := h1.symm.trans h2
      simp only [h1, hab, ↓reduceIte]
      have hterm : ∀ w : QubitBasis n,
          star ((bitInnerSign w b * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            ((bitInnerSign w b' * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
          ((((2 : ℝ) ^ n)⁻¹ * bitInnerSign w (xorBits b b') : ℝ) : ℂ) := by
        intro w
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [← bitInnerSign_xorBits_right w b b']
        have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
            ((2 : ℝ) ^ n)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        linear_combination (bitInnerSign w b * bitInnerSign w b') * hsq
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Complex.ofReal_sum, ← Finset.mul_sum,
        sum_bitInnerSign_eq_ite]
      by_cases hb : b = b'
      · subst hb
        have hself : xorBits b b = fun _ ↦ false := by
          ext i
          cases hb0 : b i <;> simp [xorBits_apply, hb0]
        simp [hself]
      · have hne : xorBits b b' ≠ fun _ ↦ false := by
          intro h
          apply hb
          ext i
          have hi := congrFun h i
          cases hb1 : b i <;> cases hb2 : b' i <;> simp_all [xorBits_apply]
        simp [hb, hne]
    · have hne : xorBits a b ≠ xorBits a' b' := fun e ↦ h2 (h1.trans e)
      simp [h1, hne]
    · have hne : xorBits a b ≠ xorBits a' b' := fun e ↦ h1 (h2.trans e.symm)
      simp [h2, hne.symm]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl fun x _ ↦ hcol x]
  by_cases hbb' : b = b'
  · subst hbb'
    by_cases haa' : a = a'
    · subst haa'
      simp
    · have hne : xorBits a b ≠ xorBits a' b := fun h ↦
        haa' (by simpa [xorBits_cancel_right] using congrArg (fun z ↦ xorBits z b) h)
      simp [haa', hne]
  · simp [hbb']

/-- Joint computational-basis measurement distribution `p(x, w)` of the multi-qubit destructive
swap test on two `n`-qubit states `σ, τ`. -/
@[expose] noncomputable def destructiveSwapTestProb {n : ℕ}
    (σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (x w : QubitBasis n) : ℝ :=
  Complex.re
    ((destructiveSwapTestUnitary n * (σ ⊗ₖ τ) * (destructiveSwapTestUnitary n)ᴴ) (x, w) (x, w))

/-- Definitional expansion of `PaperLib.QuantumInformation.destructiveSwapTestProb`. -/
theorem destructiveSwapTestProb_def {n : ℕ}
    (σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (x w : QubitBasis n) :
    destructiveSwapTestProb σ τ x w =
      Complex.re
        ((destructiveSwapTestUnitary n * (σ ⊗ₖ τ) * (destructiveSwapTestUnitary n)ᴴ)
          (x, w) (x, w)) := by
  rfl

/-- Evaluation formula for `PaperLib.QuantumInformation.destructiveSwapTestProb`. -/
@[simp, grind =]
theorem destructiveSwapTestProb_apply {n : ℕ}
    (σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (x w : QubitBasis n) :
    destructiveSwapTestProb σ τ x w =
      Complex.re
        ((destructiveSwapTestUnitary n * (σ ⊗ₖ τ) * (destructiveSwapTestUnitary n)ᴴ)
          (x, w) (x, w)) := by
  rfl

/-- Every measurement outcome probability `destructiveSwapTestProb σ τ x w` of two density matrices
is nonnegative. -/
theorem destructiveSwapTestProb_nonneg {n : ℕ}
    {σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) (x w : QubitBasis n) :
    0 ≤ destructiveSwapTestProb σ τ x w := by
  rw [destructiveSwapTestProb_apply]
  have hpsd : (destructiveSwapTestUnitary n * (σ ⊗ₖ τ) *
      (destructiveSwapTestUnitary n)ᴴ).PosSemidef :=
    (hσ.posSemidef.kronecker hτ.posSemidef).mul_mul_conjTranspose_same _
  exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := (x, w)))).1

/-- The destructive swap test outcome probabilities sum to `1` for any two density matrices. -/
theorem sum_destructiveSwapTestProb_eq_one {n : ℕ}
    {σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    ∑ x, ∑ w, destructiveSwapTestProb σ τ x w = 1 := by
  have hunit : (destructiveSwapTestUnitary n)ᴴ * destructiveSwapTestUnitary n = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (destructiveSwapTestUnitary_mem_unitaryGroup n)
  have hsum : (∑ x : QubitBasis n, ∑ w : QubitBasis n, destructiveSwapTestProb σ τ x w) =
      ∑ p : QubitBasis n × QubitBasis n, destructiveSwapTestProb σ τ p.1 p.2 :=
    (Fintype.sum_prod_type
      (f := fun p : QubitBasis n × QubitBasis n ↦ destructiveSwapTestProb σ τ p.1 p.2)).symm
  rw [hsum]
  simp only [destructiveSwapTestProb_apply]
  rw [← Complex.re_sum]
  have htr : (∑ p : QubitBasis n × QubitBasis n,
      (destructiveSwapTestUnitary n * (σ ⊗ₖ τ) * (destructiveSwapTestUnitary n)ᴴ) p p) = 1 := by
    change (destructiveSwapTestUnitary n * (σ ⊗ₖ τ) * (destructiveSwapTestUnitary n)ᴴ).trace = 1
    rw [Matrix.trace_mul_cycle, hunit, Matrix.one_mul, Matrix.trace_kronecker, hσ.trace, hτ.trace,
      one_mul]
  rw [htr, Complex.one_re]

/-- **Multi-qubit destructive swap test expectation theorem**: for any two `n`-qubit density
matrices `σ` and `τ`, `∑ x, ∑ w, (-1)^{x · w} p(x, w) = tr(σ τ)`. -/
theorem destructiveSwapTest_expectation_eq_trace {n : ℕ}
    {σ τ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hσ : σ.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    ((∑ x, ∑ w, bitInnerSign x w * destructiveSwapTestProb σ τ x w : ℝ) : ℂ) =
      (σ * τ).trace := by
  let U := destructiveSwapTestUnitary n
  have hM_herm : (U * (σ ⊗ₖ τ) * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      hσ.isHermitian.eq, hτ.isHermitian.eq, Matrix.mul_assoc]
  have hdiag_real : ∀ x w : QubitBasis n,
      ((destructiveSwapTestProb σ τ x w : ℝ) : ℂ) = (U * (σ ⊗ₖ τ) * Uᴴ) (x, w) (x, w) := by
    intro x w
    rw [destructiveSwapTestProb_apply]
    exact Complex.conj_eq_iff_re.mp (by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (QubitBasis n × QubitBasis n) (QubitBasis n × QubitBasis n) ℂ ↦
          M (x, w) (x, w)) hM_herm.eq)
  have hexpand : ∀ x w : QubitBasis n,
      (U * (σ ⊗ₖ τ) * Uᴴ) (x, w) (x, w) =
        ((2 : ℂ) ^ n)⁻¹ * ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
          (bitInnerSign w (xorBits b b') : ℂ) *
            (σ (xorBits x b') (xorBits x b) * τ b' b) := by
    intro x w
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hp_sum : ∀ a b : QubitBasis n,
        ((U * (σ ⊗ₖ τ)) (x, w) (a, b) * Uᴴ (a, b) (x, w)) =
          ∑ a' : QubitBasis n, ∑ b' : QubitBasis n,
            U (x, w) (a', b') * (σ a' a * τ b' b) * star (U (x, w) (a, b)) := by
      intro a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      simp only [Matrix.kronecker_apply, Matrix.conjTranspose_apply]
    simp_rw [hp_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (xorBits x b)]
    · have hxb : x = xorBits (xorBits x b) b := (xorBits_cancel_right x b).symm
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Finset.sum_eq_single (xorBits x b')]
      · have hxb' : x = xorBits (xorBits x b') b' := (xorBits_cancel_right x b').symm
        simp only [U, destructiveSwapTestUnitary_apply, ← hxb, ← hxb', ↓reduceIte]
        rw [RCLike.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ = ((2 : ℂ) ^ n)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
            Complex.ofReal_pow, Complex.ofReal_ofNat]
        have hsign : (bitInnerSign w b' : ℂ) * (bitInnerSign w b : ℂ) =
            (bitInnerSign w (xorBits b b') : ℂ) := by
          rw [← Complex.ofReal_mul, bitInnerSign_xorBits_right, xorBits_comm b' b]
        calc ((bitInnerSign w b' * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
              (σ (xorBits x b') (xorBits x b) * τ b' b) *
              ((bitInnerSign w b * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)
            = (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                (((bitInnerSign w b' : ℂ) * (bitInnerSign w b : ℂ)) *
                  (σ (xorBits x b') (xorBits x b) * τ b' b)) := by
              rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
              ring
          _ = ((2 : ℂ) ^ n)⁻¹ * ((bitInnerSign w (xorBits b b') : ℂ) *
                (σ (xorBits x b') (xorBits x b) * τ b' b)) := by
              rw [hsq, hsign]
      · intro a' _ ha'
        have hne : x ≠ xorBits a' b' := fun h ↦
          ha' ((eq_xorBits_iff_eq_xorBits x a' b').mp h)
        simp [U, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
      have hne : x ≠ xorBits a b := fun h ↦
        ha ((eq_xorBits_iff_eq_xorBits x a b).mp h)
      simp [U, hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hdiag_exp : ∀ x w : QubitBasis n,
      ((bitInnerSign x w * destructiveSwapTestProb σ τ x w : ℝ) : ℂ) =
        ((2 : ℂ) ^ n)⁻¹ * ((bitInnerSign x w : ℂ) *
          ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
            (bitInnerSign w (xorBits b b') : ℂ) *
              (σ (xorBits x b') (xorBits x b) * τ b' b)) := by
    intro x w
    rw [Complex.ofReal_mul, hdiag_real x w, hexpand x w]
    ring
  rw [Complex.ofReal_sum]
  have houter : (∑ x : QubitBasis n, ((∑ w : QubitBasis n,
      bitInnerSign x w * destructiveSwapTestProb σ τ x w : ℝ) : ℂ)) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ x : QubitBasis n, ∑ w : QubitBasis n,
        (bitInnerSign x w : ℂ) * ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
          (bitInnerSign w (xorBits b b') : ℂ) *
            (σ (xorBits x b') (xorBits x b) * τ b' b) := by
    simp_rw [Complex.ofReal_sum, hdiag_exp, ← Finset.mul_sum]
  rw [houter]
  have hsum_xw : (∑ x : QubitBasis n, ∑ w : QubitBasis n,
      (bitInnerSign x w : ℂ) * ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
        (bitInnerSign w (xorBits b b') : ℂ) *
          (σ (xorBits x b') (xorBits x b) * τ b' b)) =
      (2 : ℂ) ^ n * (σ * τ).trace := by
    have hinner : ∀ x : QubitBasis n,
        (∑ w : QubitBasis n, (bitInnerSign x w : ℂ) * ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
          (bitInnerSign w (xorBits b b') : ℂ) *
            (σ (xorBits x b') (xorBits x b) * τ b' b)) =
        ∑ b : QubitBasis n, ∑ b' : QubitBasis n,
          (if x = xorBits b b' then (2 : ℂ) ^ n else 0) *
            (σ (xorBits x b') (xorBits x b) * τ b' b) := by
      intro x
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      have hw : (∑ w : QubitBasis n, (bitInnerSign x w : ℂ) *
          ((bitInnerSign w (xorBits b b') : ℂ) *
            (σ (xorBits x b') (xorBits x b) * τ b' b))) =
          ((∑ w : QubitBasis n, bitInnerSign w (xorBits x (xorBits b b')) : ℝ) : ℂ) *
            (σ (xorBits x b') (xorBits x b) * τ b' b) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [bitInnerSign_comm x w, ← bitInnerSign_xorBits_right w x (xorBits b b'),
          Complex.ofReal_mul]
        ring
      rw [hw, sum_bitInnerSign_eq_ite]
      have hiff : xorBits x (xorBits b b') = (fun _ ↦ false) ↔ x = xorBits b b' := by
        simp only [funext_iff, xorBits_apply]
        refine forall_congr' fun i ↦ ?_
        cases x i <;> cases b i <;> cases b' i <;> decide
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_comm]
    have hb_sum : (∑ b : QubitBasis n, ∑ x : QubitBasis n, ∑ b' : QubitBasis n,
        (if x = xorBits b b' then (2 : ℂ) ^ n else 0) *
          (σ (xorBits x b') (xorBits x b) * τ b' b)) =
        (2 : ℂ) ^ n * (σ * τ).trace := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      have hb' : (∑ b' : QubitBasis n, ∑ x : QubitBasis n,
          (if x = xorBits b b' then (2 : ℂ) ^ n else 0) *
            (σ (xorBits x b') (xorBits x b) * τ b' b)) =
          ∑ b' : QubitBasis n, (2 : ℂ) ^ n * (σ b b' * τ b' b) := by
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Finset.sum_eq_single (xorBits b b')]
        · have hx1 : xorBits (xorBits b b') b' = b := xorBits_cancel_right b b'
          have hx2 : xorBits (xorBits b b') b = b' := by
            rw [xorBits_comm b b', xorBits_cancel_right b' b]
          simp [hx1, hx2]
        · intro x _ hx
          simp [hx]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hb', ← Finset.mul_sum, Matrix.diag_apply, Matrix.mul_apply]
    exact hb_sum
  rw [hsum_xw, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℂ) ^ n ≠ 0), one_mul]

end DestructiveSwapTest

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/- Concrete `Fin 2` Schmidt decomposition witness for the maximally entangled Bell state
`(|00⟩ + |11⟩) / √2`: exhibits both the existential decomposition from
`PaperLib.QuantumInformation.exists_schmidt_decomposition` and the reduced maximally mixed state.
-/
example :
    let ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    (∑ p, ‖ψ p‖ ^ 2 = 1) ∧
    (∃ (σ : Fin 2 → ℝ) (φA φB : Fin 2 → (Fin 2 → ℂ)),
      (∀ k, 0 ≤ σ k) ∧
      (∑ k, σ k ^ 2 = 1) ∧
      (∀ a b, (∑ i, star (φA a i) * φA b i) = if a = b then 1 else 0) ∧
      (∀ a b, (∑ j, star (φB a j) * φB b j) = if a = b then 1 else 0) ∧
      (∀ i j, ψ (i, j) = ∑ k, (σ k : ℂ) * φA k i * φB k j)) ∧
    Matrix.partialTraceRight (PaperLib.Matrix.pureStateMatrix ψ) =
      ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  dsimp only
  set ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hnorm : ∑ p, ‖ψ p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [ψ, Fin.sum_univ_two, ↓reduceIte, Fin.zero_eq_one_iff,
      Fin.one_eq_zero_iff, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hnorm, exists_schmidt_decomposition ψ hnorm, ?_⟩
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ ψ (i, j)
  have hψR : ψ = fun p : Fin 2 × Fin 2 ↦ R p.1 p.2 := rfl
  rw [hψR, PaperLib.Matrix.partialTraceRight_pureStateMatrix_bipartite]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, ψ, Matrix.mul_apply, hsq]

/-- Complex Hermitian `Fin 2` partial-trace conjugation separation witness:
for `R = [[1, i], [-i, 2]]`, `R` is Hermitian with `R ^ 2 = [[2, 3i], [-3i, 5]]`,
`partialTraceLeft (pureStateMatrix R.vec) = R ^ 2`, and
`partialTraceRight (pureStateMatrix R.vec) = (R ^ 2)ᵀ = (R ^ 2).map star ≠ R ^ 2`. -/
theorem partialTrace_vec_hermitian_conj_separation_fin_two :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 2]
    R.IsHermitian ∧
      Matrix.partialTraceLeft (PaperLib.Matrix.pureStateMatrix R.vec) = R ^ 2 ∧
      Matrix.partialTraceRight (PaperLib.Matrix.pureStateMatrix R.vec) = (R ^ 2)ᵀ ∧
      Matrix.partialTraceRight (PaperLib.Matrix.pureStateMatrix R.vec) = (R ^ 2).map star ∧
      Matrix.partialTraceLeft (PaperLib.Matrix.pureStateMatrix R.vec) ≠
        Matrix.partialTraceRight (PaperLib.Matrix.pureStateMatrix R.vec) := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 2]
  have hR : R.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  refine ⟨hR, PaperLib.Matrix.IsHermitian.partialTraceLeft_pureStateMatrix_vec hR,
    PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec hR,
    PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec_eq_map_star hR, fun h ↦ ?_⟩
  rw [PaperLib.Matrix.IsHermitian.partialTraceLeft_pureStateMatrix_vec hR,
    PaperLib.Matrix.IsHermitian.partialTraceRight_pureStateMatrix_vec hR] at h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_two] at h01
  simp only [R, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/- Concrete 1-qubit destructive swap test witness: on `QubitBasis 1`,
`destructiveSwapTestUnitary 1` is unitary and recovers `tr(σ τ)` for orthogonal computational-basis
pure states. -/
example :
    let ket0 : QubitBasis 1 → ℂ := fun x ↦ if x 0 = false then 1 else 0
    let ket1 : QubitBasis 1 → ℂ := fun x ↦ if x 0 = true then 1 else 0
    let σ := PaperLib.Matrix.pureStateMatrix ket0
    let τ := PaperLib.Matrix.pureStateMatrix ket1
    destructiveSwapTestUnitary 1 ∈ Matrix.unitaryGroup (QubitBasis 1 × QubitBasis 1) ℂ ∧
      σ.IsDensityMatrix ∧ τ.IsDensityMatrix ∧
      (∑ x, ∑ w, bitInnerSign x w * destructiveSwapTestProb σ τ x w) = 0 := by
  dsimp only
  let ket0 : QubitBasis 1 → ℂ := fun x ↦ if x 0 = false then 1 else 0
  let ket1 : QubitBasis 1 → ℂ := fun x ↦ if x 0 = true then 1 else 0
  let σ := PaperLib.Matrix.pureStateMatrix ket0
  let τ := PaperLib.Matrix.pureStateMatrix ket1
  let e : Bool ≃ QubitBasis 1 :=
    ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun i ↦ by fin_cases i; rfl⟩
  have h0 : ∑ x : QubitBasis 1, ‖ket0 x‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp e]
    simp [e, ket0]
  have h1 : ∑ x : QubitBasis 1, ‖ket1 x‖ ^ 2 = 1 := by
    rw [← Equiv.sum_comp e]
    simp [e, ket1]
  have hσ := PaperLib.Matrix.isDensityMatrix_pureStateMatrix h0
  have hτ := PaperLib.Matrix.isDensityMatrix_pureStateMatrix h1
  refine ⟨destructiveSwapTestUnitary_mem_unitaryGroup 1, hσ, hτ, ?_⟩
  apply Complex.ofReal_injective
  rw [destructiveSwapTest_expectation_eq_trace hσ hτ, Complex.ofReal_zero]
  have hprod : σ * τ = 0 := by
    ext x y
    simp only [σ, τ, Matrix.mul_apply, PaperLib.Matrix.pureStateMatrix_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    cases hz : z 0 <;> simp [ket0, ket1, hz]
  rw [hprod, Matrix.trace_zero]

end Witnesses

end PaperLib.QuantumInformation
