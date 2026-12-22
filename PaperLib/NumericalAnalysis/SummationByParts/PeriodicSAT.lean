module

public import PaperLib.NumericalAnalysis.SummationByParts.DualPairing

/-!
# Multi-Block Periodic SAT Penalty Operators for Dual-Pairing SBP

Reusable simultaneous-approximation-term (SAT) interface and periodic penalty operators converting
interval dual-pairing summation-by-parts (DP-SBP) operators into boundary-free periodic DP-SBP
operators on two-block (`Fin N ⊕ Fin N`) and general $K$-block (`Fin K × Fin N`) grids, proved
under standard Lean axioms:

1. **Endpoint outer-product decomposition and two-block periodic SAT**
:
   left/right endpoint indicator vectors `eFirst` and `eLast`, rank-two boundary identity
   `sbpBoundaryOp_eq_vecMulVec_sub`, two-block coupling and jump-dissipation matrices
   `twoBlockInterfaceMat`, `twoBlockInterfaceDissMat`, `twoBlockPeriodicMat`,
   `twoBlockPeriodicDissMat`, penalized operator `twoBlockPenalizedOp`, exact jump quadratic forms,
   and periodic DP-SBP preservation `isPeriodicDPSBPOperator_twoBlockPenalized`.
2. **General $K$-block periodic SAT penalization** (
 ):
   cyclic block shifts `nextBlock` and `prevBlock`, replicated weights `kBlockWeights`,
   block-diagonal lifting `kBlockDiagOp`, periodic SAT coupling `kBlockPeriodicCouplingMat`,
   interface jump-dissipation matrix `kBlockInterfaceDissMat` with exact sum-of-squares quadratic
   form `dotProduct_kBlockInterfaceDissMat_mulVec`, penalized operator `kBlockPenalizedOp`, and
   periodic DP-SBP preservation `isPeriodicDPSBPOperator_kBlockPenalized`.
3. **Periodic multi-block non-vacuity and strict dissipation witnesses**
:
   `isPeriodicDPSBPOperator_twoBlock_upwind3`, `dotProduct_twoBlockInterfaceDissMat_neg_witness`,
   `isPeriodicDPSBPOperator_kBlock_upwind3`, and `dotProduct_kBlockInterfaceDissMat_neg_witness`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `eFirst`, `eLast`, `sbpBoundaryOp_eq_vecMulVec_sub`,
  `twoBlockInterfaceMat`, `twoBlockInterfaceDissMat`, `twoBlockPeriodicMat`,
  `twoBlockPeriodicDissMat`, `twoBlockInterfaceDissMat_transpose`,
  `twoBlockPeriodicDissMat_transpose`, `dotProduct_twoBlockInterfaceDissMat_mulVec`,
  `dotProduct_twoBlockInterfaceDissMat_mulVec_nonpos`,
  `dotProduct_twoBlockPeriodicDissMat_mulVec`,
  `dotProduct_twoBlockPeriodicDissMat_mulVec_nonpos`, `twoBlockWeights`, `twoBlockDiagOp`,
  `twoBlockPenalizedOp`, `twoBlockPenalized_sub_eq`, `twoBlockPenalized_dissipation_eq`,
  `isPeriodicDPSBPOperator_twoBlockPenalized`, `twoBlockPenalized_periodic_ibp`,
  `twoBlockPenalized_dissipation_nonpos`, `nextBlock`, `prevBlock`, `nextBlock_eq_iff`,
  `kBlockWeights`, `kBlockDiagOp`, `kBlockPeriodicCouplingMat`, `kBlockInterfaceDissMat`,
  `kBlockInterfaceDissMat_transpose`, `dotProduct_kBlockInterfaceDissMat_mulVec`,
  `dotProduct_kBlockInterfaceDissMat_mulVec_nonpos`, `kBlockPenalizedOp`,
  `kBlockPenalized_sub_eq`, `isPeriodicDPSBPOperator_kBlockPenalized`,
  `isPeriodicDPSBPOperator_twoBlock_upwind3`,
  `dotProduct_twoBlockInterfaceDissMat_neg_witness`,
  `isPeriodicDPSBPOperator_kBlock_upwind3`, `dotProduct_kBlockInterfaceDissMat_neg_witness`.

## References

* Dougal Stewart, Kenneth Duru, *Local linear stability of dual-pairing summation-by-parts
  methods for nonlinear conservation laws*, arXiv:2603.21457 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### Two-Block Periodic SAT Penalty Operators -/

section TwoBlockSAT

/-- Left-endpoint indicator vector $e_1 \in \mathbb{R}^N$. -/
def eFirst (N : ℕ) (hN : 0 < N) : Fin N → ℝ :=
  fun i ↦ if i = ⟨0, hN⟩ then 1 else 0

/-- Right-endpoint indicator vector $e_N \in \mathbb{R}^N$. -/
def eLast (N : ℕ) (hN : 0 < N) : Fin N → ℝ :=
  fun i ↦ if i = ⟨N - 1, by omega⟩ then 1 else 0

theorem eFirst_def (N : ℕ) (hN : 0 < N) :
    eFirst N hN = fun i ↦ if i = ⟨0, hN⟩ then 1 else 0 := by rfl

theorem eLast_def (N : ℕ) (hN : 0 < N) :
    eLast N hN = fun i ↦ if i = ⟨N - 1, by omega⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem eFirst_apply (N : ℕ) (hN : 0 < N) (i : Fin N) :
    eFirst N hN i = if i = ⟨0, hN⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem eLast_apply (N : ℕ) (hN : 0 < N) (i : Fin N) :
    eLast N hN i = if i = ⟨N - 1, by omega⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem eFirst_dotProduct {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    eFirst N hN ⬝ᵥ u = u ⟨0, hN⟩ := by simp [dotProduct]

@[simp, grind =]
theorem eLast_dotProduct {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    eLast N hN ⬝ᵥ u = u ⟨N - 1, by omega⟩ := by simp [dotProduct]

@[simp, grind =]
theorem dotProduct_eFirst {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    u ⬝ᵥ eFirst N hN = u ⟨0, hN⟩ := by rw [dotProduct_comm, eFirst_dotProduct]

@[simp, grind =]
theorem dotProduct_eLast {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    u ⬝ᵥ eLast N hN = u ⟨N - 1, by omega⟩ := by rw [dotProduct_comm, eLast_dotProduct]

/-- Rank-two outer-product identity $R_N^T B R_N = e_N e_N^T - e_1 e_1^T$ for all $N > 0$. -/
theorem sbpBoundaryOp_eq_vecMulVec_sub {N : ℕ} (hN : 0 < N) :
    sbpBoundaryOp N =
      Matrix.vecMulVec (eLast N hN) (eLast N hN) -
        Matrix.vecMulVec (eFirst N hN) (eFirst N hN) := by
  ext i j
  rw [sbpBoundaryOp_def, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue, eFirst_apply, eLast_apply,
    ↓reduceIte, one_ne_zero]
  have hi0 : i = ⟨0, hN⟩ ↔ i.val = 0 := ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
  have hj0 : j = ⟨0, hN⟩ ↔ j.val = 0 := ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
  have hiN : i = ⟨N - 1, by omega⟩ ↔ i.val = N - 1 := ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
  have hjN : j = ⟨N - 1, by omega⟩ ↔ j.val = N - 1 := ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
  simp only [hi0, hj0, hiN, hjN]
  by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 0 <;>
    by_cases h3 : i.val = N - 1 <;> by_cases h4 : j.val = N - 1 <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> ring

private theorem vecMulVec_mulVec_eq {ι : Type*} [Fintype ι] (a b u : ι → ℝ) :
    Matrix.vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two-block interface SAT coupling matrix $\mathbf{B}_I$ on `Fin N ⊕ Fin N`. -/
def twoBlockInterfaceMat (N : ℕ) (hN : 0 < N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))
    (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
    (-(Matrix.vecMulVec (eFirst N hN) (eLast N hN)))
    (Matrix.vecMulVec (eFirst N hN) (eFirst N hN))

/-- Two-block symmetric interface dissipation matrix $\widetilde{\mathbf{B}}_I$. -/
def twoBlockInterfaceDissMat (N : ℕ) (hN : 0 < N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))
    (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
    (Matrix.vecMulVec (eFirst N hN) (eLast N hN))
    (-(Matrix.vecMulVec (eFirst N hN) (eFirst N hN)))

/-- Two-block periodic boundary SAT coupling matrix $\mathbf{B}_N$ on `Fin N ⊕ Fin N`. -/
def twoBlockPeriodicMat (N : ℕ) (hN : 0 < N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (Matrix.vecMulVec (eFirst N hN) (eFirst N hN))
    (-(Matrix.vecMulVec (eFirst N hN) (eLast N hN)))
    (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
    (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))

/-- Two-block symmetric periodic boundary dissipation matrix $\widetilde{\mathbf{B}}_N$. -/
def twoBlockPeriodicDissMat (N : ℕ) (hN : 0 < N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (-(Matrix.vecMulVec (eFirst N hN) (eFirst N hN)))
    (Matrix.vecMulVec (eFirst N hN) (eLast N hN))
    (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
    (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))

theorem twoBlockInterfaceMat_def (N : ℕ) (hN : 0 < N) :
    twoBlockInterfaceMat N hN = Matrix.fromBlocks (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))
      (Matrix.vecMulVec (eLast N hN) (eFirst N hN)) (-(Matrix.vecMulVec (eFirst N hN) (eLast N hN)))
      (Matrix.vecMulVec (eFirst N hN) (eFirst N hN)) := by rfl

theorem twoBlockInterfaceDissMat_def (N : ℕ) (hN : 0 < N) :
    twoBlockInterfaceDissMat N hN =
      Matrix.fromBlocks (-(Matrix.vecMulVec (eLast N hN) (eLast N hN)))
        (Matrix.vecMulVec (eLast N hN) (eFirst N hN)) (Matrix.vecMulVec (eFirst N hN) (eLast N hN))
        (-(Matrix.vecMulVec (eFirst N hN) (eFirst N hN))) := by rfl

theorem twoBlockPeriodicMat_def (N : ℕ) (hN : 0 < N) :
    twoBlockPeriodicMat N hN = Matrix.fromBlocks (Matrix.vecMulVec (eFirst N hN) (eFirst N hN))
      (-(Matrix.vecMulVec (eFirst N hN) (eLast N hN))) (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
      (-(Matrix.vecMulVec (eLast N hN) (eLast N hN))) := by rfl

theorem twoBlockPeriodicDissMat_def (N : ℕ) (hN : 0 < N) :
    twoBlockPeriodicDissMat N hN =
      Matrix.fromBlocks (-(Matrix.vecMulVec (eFirst N hN) (eFirst N hN)))
        (Matrix.vecMulVec (eFirst N hN) (eLast N hN)) (Matrix.vecMulVec (eLast N hN) (eFirst N hN))
        (-(Matrix.vecMulVec (eLast N hN) (eLast N hN))) := by rfl

/-- Jump action of $\mathbf{B}_I$ on the left block. -/
theorem twoBlockInterfaceMat_mulVec_inl {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    (twoBlockInterfaceMat N hN *ᵥ u) (Sum.inl i) =
      (u (Sum.inr ⟨0, hN⟩) - u (Sum.inl ⟨N - 1, by omega⟩)) * eLast N hN i := by
  rw [twoBlockInterfaceMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\mathbf{B}_I$ on the right block. -/
theorem twoBlockInterfaceMat_mulVec_inr {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    (twoBlockInterfaceMat N hN *ᵥ u) (Sum.inr i) =
      (u (Sum.inr ⟨0, hN⟩) - u (Sum.inl ⟨N - 1, by omega⟩)) * eFirst N hN i := by
  rw [twoBlockInterfaceMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\widetilde{\mathbf{B}}_I$ on the left block. -/
theorem twoBlockInterfaceDissMat_mulVec_inl {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ)
    (i : Fin N) : (twoBlockInterfaceDissMat N hN *ᵥ u) (Sum.inl i) =
      (u (Sum.inr ⟨0, hN⟩) - u (Sum.inl ⟨N - 1, by omega⟩)) * eLast N hN i := by
  rw [twoBlockInterfaceDissMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\widetilde{\mathbf{B}}_I$ on the right block. -/
theorem twoBlockInterfaceDissMat_mulVec_inr {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ)
    (i : Fin N) : (twoBlockInterfaceDissMat N hN *ᵥ u) (Sum.inr i) =
      -(u (Sum.inr ⟨0, hN⟩) - u (Sum.inl ⟨N - 1, by omega⟩)) * eFirst N hN i := by
  rw [twoBlockInterfaceDissMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\mathbf{B}_N$ on the left block. -/
theorem twoBlockPeriodicMat_mulVec_inl {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    (twoBlockPeriodicMat N hN *ᵥ u) (Sum.inl i) =
      (u (Sum.inl ⟨0, hN⟩) - u (Sum.inr ⟨N - 1, by omega⟩)) * eFirst N hN i := by
  rw [twoBlockPeriodicMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\mathbf{B}_N$ on the right block. -/
theorem twoBlockPeriodicMat_mulVec_inr {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    (twoBlockPeriodicMat N hN *ᵥ u) (Sum.inr i) =
      (u (Sum.inl ⟨0, hN⟩) - u (Sum.inr ⟨N - 1, by omega⟩)) * eLast N hN i := by
  rw [twoBlockPeriodicMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\widetilde{\mathbf{B}}_N$ on the left block. -/
theorem twoBlockPeriodicDissMat_mulVec_inl {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ)
    (i : Fin N) : (twoBlockPeriodicDissMat N hN *ᵥ u) (Sum.inl i) =
      -(u (Sum.inl ⟨0, hN⟩) - u (Sum.inr ⟨N - 1, by omega⟩)) * eFirst N hN i := by
  rw [twoBlockPeriodicDissMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Jump action of $\widetilde{\mathbf{B}}_N$ on the right block. -/
theorem twoBlockPeriodicDissMat_mulVec_inr {N : ℕ} (hN : 0 < N) (u : Fin N ⊕ Fin N → ℝ)
    (i : Fin N) : (twoBlockPeriodicDissMat N hN *ᵥ u) (Sum.inr i) =
      (u (Sum.inl ⟨0, hN⟩) - u (Sum.inr ⟨N - 1, by omega⟩)) * eLast N hN i := by
  rw [twoBlockPeriodicDissMat_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, vecMulVec_mulVec_eq,
    Pi.smul_apply, smul_eq_mul, eFirst_dotProduct, eLast_dotProduct, Function.comp_apply]; ring

/-- Symmetry of the two-block interface dissipation matrix $\widetilde{\mathbf{B}}_I$. -/
theorem twoBlockInterfaceDissMat_transpose (N : ℕ) (hN : 0 < N) :
    (twoBlockInterfaceDissMat N hN)ᵀ = twoBlockInterfaceDissMat N hN := by
  rw [twoBlockInterfaceDissMat_def, Matrix.fromBlocks_transpose]; simp [Matrix.transpose_neg]

/-- Symmetry of the two-block periodic boundary dissipation matrix $\widetilde{\mathbf{B}}_N$. -/
theorem twoBlockPeriodicDissMat_transpose (N : ℕ) (hN : 0 < N) :
    (twoBlockPeriodicDissMat N hN)ᵀ = twoBlockPeriodicDissMat N hN := by
  rw [twoBlockPeriodicDissMat_def, Matrix.fromBlocks_transpose]; simp [Matrix.transpose_neg]

private theorem sum_mul_eFirst {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (c : ℝ) :
    ∑ i : Fin N, f i * (c * eFirst N hN i) = f ⟨0, hN⟩ * c := by
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp [eFirst_apply]
  · intro i _ hi; simp [eFirst_apply, hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sum_mul_eLast {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (c : ℝ) :
    ∑ i : Fin N, f i * (c * eLast N hN i) = f ⟨N - 1, by omega⟩ * c := by
  rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
  · simp [eLast_apply]
  · intro i _ hi; simp [eLast_apply, hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact quadratic form $u^T \widetilde{\mathbf{B}}_I u = -(u_{\mathrm{inr}, 0} -
u_{\mathrm{inl}, N-1})^2$. -/
theorem dotProduct_twoBlockInterfaceDissMat_mulVec {N : ℕ} (hN : 0 < N)
    (u : Fin N ⊕ Fin N → ℝ) :
    u ⬝ᵥ (twoBlockInterfaceDissMat N hN *ᵥ u) =
      -(u (Sum.inr ⟨0, hN⟩) - u (Sum.inl ⟨N - 1, by omega⟩)) ^ 2 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp_rw [twoBlockInterfaceDissMat_mulVec_inl, twoBlockInterfaceDissMat_mulVec_inr]
  rw [sum_mul_eLast hN (fun i ↦ u (Sum.inl i)), sum_mul_eFirst hN (fun i ↦ u (Sum.inr i))]
  ring

/-- Negative semidefiniteness $u^T \widetilde{\mathbf{B}}_I u \le 0$. -/
theorem dotProduct_twoBlockInterfaceDissMat_mulVec_nonpos {N : ℕ} (hN : 0 < N)
    (u : Fin N ⊕ Fin N → ℝ) : u ⬝ᵥ (twoBlockInterfaceDissMat N hN *ᵥ u) ≤ 0 := by
  rw [dotProduct_twoBlockInterfaceDissMat_mulVec]; exact neg_nonpos.mpr (sq_nonneg _)

/-- Exact quadratic form $u^T \widetilde{\mathbf{B}}_N u = -(u_{\mathrm{inl}, 0} -
u_{\mathrm{inr}, N-1})^2$. -/
theorem dotProduct_twoBlockPeriodicDissMat_mulVec {N : ℕ} (hN : 0 < N)
    (u : Fin N ⊕ Fin N → ℝ) :
    u ⬝ᵥ (twoBlockPeriodicDissMat N hN *ᵥ u) =
      -(u (Sum.inl ⟨0, hN⟩) - u (Sum.inr ⟨N - 1, by omega⟩)) ^ 2 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp_rw [twoBlockPeriodicDissMat_mulVec_inl, twoBlockPeriodicDissMat_mulVec_inr]
  rw [sum_mul_eFirst hN (fun i ↦ u (Sum.inl i)), sum_mul_eLast hN (fun i ↦ u (Sum.inr i))]
  ring

/-- Negative semidefiniteness $u^T \widetilde{\mathbf{B}}_N u \le 0$. -/
theorem dotProduct_twoBlockPeriodicDissMat_mulVec_nonpos {N : ℕ} (hN : 0 < N)
    (u : Fin N ⊕ Fin N → ℝ) : u ⬝ᵥ (twoBlockPeriodicDissMat N hN *ᵥ u) ≤ 0 := by
  rw [dotProduct_twoBlockPeriodicDissMat_mulVec]; exact neg_nonpos.mpr (sq_nonneg _)

/-- Two-block diagonal quadrature weights $\vec{p} = (p, p)$ on `Fin N ⊕ Fin N`. -/
def twoBlockWeights {N : ℕ} (p : Fin N → ℝ) : Fin N ⊕ Fin N → ℝ := Sum.elim p p

theorem twoBlockWeights_def {N : ℕ} (p : Fin N → ℝ) : twoBlockWeights p = Sum.elim p p := by rfl

@[simp, grind =]
theorem twoBlockWeights_inl {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    twoBlockWeights p (Sum.inl i) = p i := by rfl

@[simp, grind =]
theorem twoBlockWeights_inr {N : ℕ} (p : Fin N → ℝ) (i : Fin N) :
    twoBlockWeights p (Sum.inr i) = p i := by rfl

/-- Two-block block-diagonal operator $\mathrm{diag}(A, A)$ on `Fin N ⊕ Fin N`. -/
def twoBlockDiagOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks A 0 0 A

theorem twoBlockDiagOp_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    twoBlockDiagOp A = Matrix.fromBlocks A 0 0 A := by rfl

/-- Penalized two-block periodic SAT operator
$\widetilde{\vec{A}} = \mathrm{diag}(A, A) + \frac{1}{2}\vec{H}^{-1}(\mathbf{B}_N + \mathbf{B}_I)$.
-/
noncomputable def twoBlockPenalizedOp {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  twoBlockDiagOp A +
    (1 / 2 : ℝ) •
      (Matrix.diagonal (fun i ↦ (twoBlockWeights p i)⁻¹) *
        (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN))

theorem twoBlockPenalizedOp_def {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    twoBlockPenalizedOp hN p A =
      twoBlockDiagOp A +
        (1 / 2 : ℝ) •
          (Matrix.diagonal (fun i ↦ (twoBlockWeights p i)⁻¹) *
            (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN)) := by rfl

/-- The penalty terms cancel in $\widetilde{\vec{D}}_+ - \widetilde{\vec{D}}_-$. -/
theorem twoBlockPenalized_sub_eq {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) :
    twoBlockPenalizedOp hN p Dplus - twoBlockPenalizedOp hN p Dminus =
      twoBlockDiagOp (Dplus - Dminus) := by
  rw [twoBlockPenalizedOp_def, twoBlockPenalizedOp_def, add_sub_add_right_eq_sub]
  ext a b; cases a <;> cases b <;> simp [twoBlockDiagOp_def]

private theorem twoBlockPeriodic_add_interface_symm {N : ℕ} (hN : 0 < N) :
    (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN) +
      (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN)ᵀ =
      twoBlockDiagOp (-(2 : ℝ) • sbpBoundaryOp N) := by
  rw [twoBlockPeriodicMat_def, twoBlockInterfaceMat_def, Matrix.fromBlocks_add,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_add, twoBlockDiagOp_def]
  congr 1 <;> [rw [sbpBoundaryOp_eq_vecMulVec_sub hN]; skip; skip;
    rw [sbpBoundaryOp_eq_vecMulVec_sub hN]] <;>
    (ext i j; simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]; ring)

/-- The two-block penalized dissipation quadratic form equals the unpenalized block-diagonal
dissipation quadratic form. -/
theorem twoBlockPenalized_dissipation_eq {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) (f : Fin N ⊕ Fin N → ℝ) :
    genWeightedInner (twoBlockWeights p) f
        ((twoBlockPenalizedOp hN p Dplus - twoBlockPenalizedOp hN p Dminus) *ᵥ f) =
      genWeightedInner (twoBlockWeights p) f (twoBlockDiagOp (Dplus - Dminus) *ᵥ f) := by
  rw [twoBlockPenalized_sub_eq]

private theorem genWeightedInner_twoBlockDiagOp {N : ℕ} (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin N ⊕ Fin N → ℝ) :
    genWeightedInner (twoBlockWeights p) f (twoBlockDiagOp A *ᵥ f) =
      weightedInner p (f ∘ Sum.inl) (A *ᵥ (f ∘ Sum.inl)) +
        weightedInner p (f ∘ Sum.inr) (A *ᵥ (f ∘ Sum.inr)) := by
  rw [genWeightedInner_def, Fintype.sum_sum_type, twoBlockDiagOp_def, Matrix.fromBlocks_mulVec]
  simp [weightedInner_def]

private theorem diagonal_mul_inv_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (M : Matrix ι ι ℝ) :
    Matrix.diagonal w * (Matrix.diagonal (fun i ↦ (w i)⁻¹) * M) = M := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ w i * (w i)⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext i; exact mul_inv_cancel₀ (hw i)
  rw [h1, Matrix.diagonal_one, Matrix.one_mul]

/-- Two-block periodic SAT penalization converts any interval DP-SBP operator $(p, D_+, D_-)$
(with $N > 0$) into a boundary-free periodic DP-SBP operator on `Fin N ⊕ Fin N`. -/
theorem isPeriodicDPSBPOperator_twoBlockPenalized {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {Dplus Dminus : Matrix (Fin N) (Fin N) ℝ} (hN : 0 < N)
    (hDP : IsDPSBPOperator F x p Dplus Dminus) :
    IsPeriodicDPSBPOperator (twoBlockWeights p)
      (twoBlockPenalizedOp hN p Dplus) (twoBlockPenalizedOp hN p Dminus) := by
  have hwpos : ∀ a : Fin N ⊕ Fin N, 0 < twoBlockWeights p a := fun a ↦
    Sum.casesOn a hDP.weight_pos hDP.weight_pos
  rw [isPeriodicDPSBPOperator_iff]; refine ⟨hwpos, ?_, ?_⟩
  · have hcancel := diagonal_mul_inv_diagonal (fun i ↦ (hwpos i).ne')
    have hdiag : ∀ A : Matrix (Fin N) (Fin N) ℝ,
        Matrix.diagonal (twoBlockWeights p) * twoBlockDiagOp A =
          twoBlockDiagOp (stiffnessMatrix p A) := by
      intro A; ext a b
      cases a <;> cases b <;>
        simp [twoBlockDiagOp_def, stiffnessMatrix_apply, Matrix.diagonal_mul]
    have hmul : ∀ A : Matrix (Fin N) (Fin N) ℝ,
        Matrix.diagonal (twoBlockWeights p) * twoBlockPenalizedOp hN p A =
          twoBlockDiagOp (stiffnessMatrix p A) +
            (1 / 2 : ℝ) • (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN) := by
      intro A
      rw [twoBlockPenalizedOp_def, Matrix.mul_add, Matrix.mul_smul, hcancel, hdiag]
    rw [hmul Dplus, hmul Dminus, Matrix.transpose_add, Matrix.transpose_smul]
    have hrearr :
        twoBlockDiagOp (stiffnessMatrix p Dplus) +
            (1 / 2 : ℝ) • (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN) +
          ((twoBlockDiagOp (stiffnessMatrix p Dminus))ᵀ +
            (1 / 2 : ℝ) • (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN)ᵀ) =
          (twoBlockDiagOp (stiffnessMatrix p Dplus) +
              (twoBlockDiagOp (stiffnessMatrix p Dminus))ᵀ) +
            (1 / 2 : ℝ) • ((twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN) +
              (twoBlockPeriodicMat N hN + twoBlockInterfaceMat N hN)ᵀ) := by
      simp only [smul_add]; abel
    rw [hrearr, twoBlockPeriodic_add_interface_symm hN]
    have hsbp :
        twoBlockDiagOp (stiffnessMatrix p Dplus) + (twoBlockDiagOp (stiffnessMatrix p Dminus))ᵀ =
          twoBlockDiagOp (sbpBoundaryOp N) := by
      rw [twoBlockDiagOp_def, twoBlockDiagOp_def, twoBlockDiagOp_def,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_add, Matrix.transpose_zero, add_zero,
        hDP.sbp_eq]
    rw [hsbp]
    ext a b; cases a <;> cases b <;> simp [twoBlockDiagOp_def]
  · intro f
    rw [twoBlockPenalized_dissipation_eq, genWeightedInner_twoBlockDiagOp]
    exact add_nonpos (hDP.dissipative (f ∘ Sum.inl)) (hDP.dissipative (f ∘ Sum.inr))

/-- Periodic discrete integration by parts for penalized two-block DP-SBP operators. -/
theorem twoBlockPenalized_periodic_ibp {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {Dplus Dminus : Matrix (Fin N) (Fin N) ℝ} (hN : 0 < N)
    (hDP : IsDPSBPOperator F x p Dplus Dminus) (f g : Fin N ⊕ Fin N → ℝ) :
    genWeightedInner (twoBlockWeights p) (twoBlockPenalizedOp hN p Dplus *ᵥ f) g +
      genWeightedInner (twoBlockWeights p) f (twoBlockPenalizedOp hN p Dminus *ᵥ g) = 0 :=
  (isPeriodicDPSBPOperator_twoBlockPenalized hN hDP).discrete_ibp f g

/-- Non-positivity of the penalized two-block dissipation quadratic form. -/
theorem twoBlockPenalized_dissipation_nonpos {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {Dplus Dminus : Matrix (Fin N) (Fin N) ℝ} (hN : 0 < N)
    (hDP : IsDPSBPOperator F x p Dplus Dminus) (f : Fin N ⊕ Fin N → ℝ) :
    genWeightedInner (twoBlockWeights p) f
      ((twoBlockPenalizedOp hN p Dplus - twoBlockPenalizedOp hN p Dminus) *ᵥ f) ≤ 0 :=
  (isPeriodicDPSBPOperator_twoBlockPenalized hN hDP).dissipative f

end TwoBlockSAT

/-! ### General $K$-Block Periodic SAT Penalty Operators -/

section KBlockSAT

/-- Cyclic successor block index $(k + 1) \bmod K$ on `Fin K` for $K > 0$. -/
def nextBlock {K : ℕ} (hK : 0 < K) (k : Fin K) : Fin K := ⟨(k.val + 1) % K, Nat.mod_lt _ hK⟩

/-- Cyclic predecessor block index $(k + K - 1) \bmod K$ on `Fin K` for $K > 0$. -/
def prevBlock {K : ℕ} (hK : 0 < K) (k : Fin K) : Fin K := ⟨(k.val + (K - 1)) % K, Nat.mod_lt _ hK⟩

theorem nextBlock_def {K : ℕ} (hK : 0 < K) (k : Fin K) :
    nextBlock hK k = ⟨(k.val + 1) % K, Nat.mod_lt _ hK⟩ := by rfl

theorem prevBlock_def {K : ℕ} (hK : 0 < K) (k : Fin K) :
    prevBlock hK k = ⟨(k.val + (K - 1)) % K, Nat.mod_lt _ hK⟩ := by rfl

@[simp, grind =]
theorem prevBlock_nextBlock {K : ℕ} (hK : 0 < K) (k : Fin K) :
    prevBlock hK (nextBlock hK k) = k := by
  apply Fin.ext; change ((k.val + 1) % K + (K - 1)) % K = k.val
  rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hK, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

@[simp, grind =]
theorem nextBlock_prevBlock {K : ℕ} (hK : 0 < K) (k : Fin K) :
    nextBlock hK (prevBlock hK k) = k := by
  apply Fin.ext; change ((k.val + (K - 1)) % K + 1) % K = k.val
  rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hK, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- Equivalence between `nextBlock hK k = l` and `k = prevBlock hK l`. -/
theorem nextBlock_eq_iff {K : ℕ} (hK : 0 < K) (k l : Fin K) :
    nextBlock hK k = l ↔ k = prevBlock hK l :=
  ⟨fun h ↦ h ▸ (prevBlock_nextBlock hK k).symm, fun h ↦ h ▸ nextBlock_prevBlock hK l⟩

/-- Replicated quadrature weights on $K$ blocks of size $N$: $w_{k, i} = p_i$. -/
def kBlockWeights {K N : ℕ} (p : Fin N → ℝ) : Fin K × Fin N → ℝ := fun kn ↦ p kn.2

theorem kBlockWeights_def {K N : ℕ} (p : Fin N → ℝ) :
    kBlockWeights (K := K) p = fun kn ↦ p kn.2 := by rfl

@[simp, grind =]
theorem kBlockWeights_apply {K N : ℕ} (p : Fin N → ℝ) (k : Fin K) (i : Fin N) :
    kBlockWeights p (k, i) = p i := by rfl

/-- Block-diagonal lifting of $A \in \mathbb{R}^{N \times N}$ to $K$ blocks on `Fin K × Fin N`. -/
def kBlockDiagOp {K N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then A a.2 b.2 else 0

theorem kBlockDiagOp_def {K N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    kBlockDiagOp (K := K) A = Matrix.of fun a b ↦ if a.1 = b.1 then A a.2 b.2 else 0 := by rfl

@[simp, grind =]
theorem kBlockDiagOp_apply {K N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a b : Fin K × Fin N) :
    kBlockDiagOp A a b = if a.1 = b.1 then A a.2 b.2 else 0 := by rfl

/-- Periodic $K$-block SAT interface coupling matrix $\mathbf{B}^{(K)}$ on `Fin K × Fin N`. -/
def kBlockPeriodicCouplingMat (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ :=
  Matrix.of fun a b ↦
    (if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 - eLast N hN a.2 * eLast N hN b.2
      else 0) +
    (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) -
    (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0)

theorem kBlockPeriodicCouplingMat_def (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    kBlockPeriodicCouplingMat K N hK hN =
      Matrix.of fun a b ↦
        (if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 - eLast N hN a.2 * eLast N hN b.2
          else 0) +
        (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) -
        (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0) := by rfl

@[simp, grind =]
theorem kBlockPeriodicCouplingMat_apply (K N : ℕ) (hK : 0 < K) (hN : 0 < N)
    (a b : Fin K × Fin N) :
    kBlockPeriodicCouplingMat K N hK hN a b =
      (if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 - eLast N hN a.2 * eLast N hN b.2
        else 0) +
      (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) -
      (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0) := by rfl

/-- Symmetric negative-semidefinite $K$-block periodic interface jump dissipation matrix
$\widetilde{\mathbf{B}}^{(K)}$ on `Fin K × Fin N`. -/
def kBlockInterfaceDissMat (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ :=
  Matrix.of fun a b ↦
    -(if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 + eLast N hN a.2 * eLast N hN b.2
      else 0) +
    (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) +
    (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0)

theorem kBlockInterfaceDissMat_def (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    kBlockInterfaceDissMat K N hK hN =
      Matrix.of fun a b ↦
        -(if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 + eLast N hN a.2 * eLast N hN b.2
          else 0) +
        (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) +
        (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0) := by rfl

@[simp, grind =]
theorem kBlockInterfaceDissMat_apply (K N : ℕ) (hK : 0 < K) (hN : 0 < N)
    (a b : Fin K × Fin N) :
    kBlockInterfaceDissMat K N hK hN a b =
      -(if a.1 = b.1 then eFirst N hN a.2 * eFirst N hN b.2 + eLast N hN a.2 * eLast N hN b.2
        else 0) +
      (if nextBlock hK a.1 = b.1 then eLast N hN a.2 * eFirst N hN b.2 else 0) +
      (if a.1 = nextBlock hK b.1 then eFirst N hN a.2 * eLast N hN b.2 else 0) := by rfl

/-- Symmetry of the $K$-block interface jump dissipation matrix. -/
theorem kBlockInterfaceDissMat_transpose (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    (kBlockInterfaceDissMat K N hK hN)ᵀ = kBlockInterfaceDissMat K N hK hN := by
  ext a b
  simp only [Matrix.transpose_apply, kBlockInterfaceDissMat_apply]
  have h1 : (b.1 = a.1) ↔ (a.1 = b.1) := eq_comm
  have h2 : (nextBlock hK b.1 = a.1) ↔ (a.1 = nextBlock hK b.1) := eq_comm
  have h3 : (b.1 = nextBlock hK a.1) ↔ (nextBlock hK a.1 = b.1) := eq_comm
  simp only [h1, h2, h3]
  split_ifs <;> ring

private theorem kBlockInterfaceDissMat_mulVec_apply {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (u : Fin K × Fin N → ℝ) (k : Fin K) (i : Fin N) :
    (kBlockInterfaceDissMat K N hK hN *ᵥ u) (k, i) =
      eFirst N hN i * (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩)) +
        eLast N hN i * (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩)) := by
  simp only [Matrix.mulVec, dotProduct, kBlockInterfaceDissMat_apply, Fintype.sum_prod_type]
  have hsplit : ∀ l : Fin K,
      ∑ j : Fin N,
          (-(if k = l then eFirst N hN i * eFirst N hN j + eLast N hN i * eLast N hN j else 0) +
            (if nextBlock hK k = l then eLast N hN i * eFirst N hN j else 0) +
            (if k = nextBlock hK l then eFirst N hN i * eLast N hN j else 0)) * u (l, j) =
        -(if k = l then
            eFirst N hN i * u (l, ⟨0, hN⟩) + eLast N hN i * u (l, ⟨N - 1, by omega⟩) else 0) +
        (if nextBlock hK k = l then eLast N hN i * u (l, ⟨0, hN⟩) else 0) +
        (if k = nextBlock hK l then eFirst N hN i * u (l, ⟨N - 1, by omega⟩) else 0) := by
    intro l
    have hF : ∑ j : Fin N, eFirst N hN j * u (l, j) = u (l, ⟨0, hN⟩) :=
      eFirst_dotProduct hN (fun j ↦ u (l, j))
    have hL : ∑ j : Fin N, eLast N hN j * u (l, j) = u (l, ⟨N - 1, by omega⟩) :=
      eLast_dotProduct hN (fun j ↦ u (l, j))
    simp only [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have t1 : ∑ j : Fin N, (if k = l then
          eFirst N hN i * eFirst N hN j + eLast N hN i * eLast N hN j else 0) * u (l, j) =
        if k = l then eFirst N hN i * u (l, ⟨0, hN⟩) + eLast N hN i * u (l, ⟨N - 1, by omega⟩)
        else 0 := by
      split_ifs
      · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hF, hL]
      · simp
    have t2 : ∑ j : Fin N,
          (if nextBlock hK k = l then eLast N hN i * eFirst N hN j else 0) * u (l, j) =
        if nextBlock hK k = l then eLast N hN i * u (l, ⟨0, hN⟩) else 0 := by
      split_ifs
      · simp only [mul_assoc, ← Finset.mul_sum, hF]
      · simp
    have t3 : ∑ j : Fin N,
          (if k = nextBlock hK l then eFirst N hN i * eLast N hN j else 0) * u (l, j) =
        if k = nextBlock hK l then eFirst N hN i * u (l, ⟨N - 1, by omega⟩) else 0 := by
      split_ifs
      · simp only [mul_assoc, ← Finset.mul_sum, hL]
      · simp
    rw [t1, t2, t3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have s1 : ∑ l : Fin K, (if k = l then
      eFirst N hN i * u (l, ⟨0, hN⟩) + eLast N hN i * u (l, ⟨N - 1, by omega⟩) else 0) =
      eFirst N hN i * u (k, ⟨0, hN⟩) + eLast N hN i * u (k, ⟨N - 1, by omega⟩) := by simp
  have s2 : ∑ l : Fin K, (if nextBlock hK k = l then eLast N hN i * u (l, ⟨0, hN⟩) else 0) =
      eLast N hN i * u (nextBlock hK k, ⟨0, hN⟩) := by simp
  have s3 : ∑ l : Fin K, (if k = nextBlock hK l then
      eFirst N hN i * u (l, ⟨N - 1, by omega⟩) else 0) =
      eFirst N hN i * u (prevBlock hK k, ⟨N - 1, by omega⟩) := by
    rw [Finset.sum_eq_single (prevBlock hK k)]
    · simp
    · intro l _ hl
      have hne : k ≠ nextBlock hK l := fun heq ↦ hl ((nextBlock_eq_iff hK l k).mp heq.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [s1, s2, s3]; ring

/-- Exact quadratic form of the $K$-block periodic interface dissipation matrix:
$u^T \widetilde{\mathbf{B}}^{(K)} u = -\sum_{k=0}^{K-1} (u_{k+1, 0} - u_{k, N-1})^2$. -/
theorem dotProduct_kBlockInterfaceDissMat_mulVec {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (u : Fin K × Fin N → ℝ) :
    u ⬝ᵥ (kBlockInterfaceDissMat K N hK hN *ᵥ u) =
      -∑ k : Fin K, (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩)) ^ 2 := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin K,
      ∑ i : Fin N, u (k, i) * (kBlockInterfaceDissMat K N hK hN *ᵥ u) (k, i) =
        u (k, ⟨0, hN⟩) * (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩)) +
          u (k, ⟨N - 1, by omega⟩) *
            (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩)) := fun k ↦ by
    simp_rw [kBlockInterfaceDissMat_mulVec_apply, mul_add, Finset.sum_add_distrib]
    have hF' : ∑ i : Fin N, u (k, i) *
          (eFirst N hN i * (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩))) =
        u (k, ⟨0, hN⟩) * (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩)) := by
      simpa only [mul_comm (eFirst N hN _)] using
        sum_mul_eFirst hN (fun i ↦ u (k, i))
          (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩))
    have hL' : ∑ i : Fin N, u (k, i) *
          (eLast N hN i * (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩))) =
        u (k, ⟨N - 1, by omega⟩) * (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩)) := by
      simpa only [mul_comm (eLast N hN _)] using
        sum_mul_eLast hN (fun i ↦ u (k, i))
          (u (nextBlock hK k, ⟨0, hN⟩) - u (k, ⟨N - 1, by omega⟩))
    rw [hF', hL']
  simp_rw [hinner, Finset.sum_add_distrib]
  have hshift :
      ∑ k : Fin K, u (k, ⟨0, hN⟩) * (u (prevBlock hK k, ⟨N - 1, by omega⟩) - u (k, ⟨0, hN⟩)) =
        ∑ k : Fin K, u (nextBlock hK k, ⟨0, hN⟩) *
          (u (k, ⟨N - 1, by omega⟩) - u (nextBlock hK k, ⟨0, hN⟩)) := by
    let e : Fin K ≃ Fin K :=
      ⟨nextBlock hK, prevBlock hK, prevBlock_nextBlock hK, nextBlock_prevBlock hK⟩
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [e]
  rw [hshift, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negative semidefiniteness $u^T \widetilde{\mathbf{B}}^{(K)} u \le 0$. -/
theorem dotProduct_kBlockInterfaceDissMat_mulVec_nonpos {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    (u : Fin K × Fin N → ℝ) : u ⬝ᵥ (kBlockInterfaceDissMat K N hK hN *ᵥ u) ≤ 0 := by
  rw [dotProduct_kBlockInterfaceDissMat_mulVec]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Penalized $K$-block periodic SAT operator on `Fin K × Fin N`. -/
noncomputable def kBlockPenalizedOp {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ :=
  kBlockDiagOp A + (1 / 2 : ℝ) •
    (Matrix.diagonal (fun i ↦ (kBlockWeights (K := K) p i)⁻¹) * kBlockPeriodicCouplingMat K N hK hN)

theorem kBlockPenalizedOp_def {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (p : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    kBlockPenalizedOp hK hN p A = kBlockDiagOp A + (1 / 2 : ℝ) •
      (Matrix.diagonal (fun i ↦ (kBlockWeights (K := K) p i)⁻¹) *
        kBlockPeriodicCouplingMat K N hK hN) := by rfl

/-- The penalty terms cancel in $\widetilde{\vec{D}}_+^{(K)} - \widetilde{\vec{D}}_-^{(K)}$. -/
theorem kBlockPenalized_sub_eq {K N : ℕ} (hK : 0 < K) (hN : 0 < N) (p : Fin N → ℝ)
    (Dplus Dminus : Matrix (Fin N) (Fin N) ℝ) :
    kBlockPenalizedOp hK hN p Dplus - kBlockPenalizedOp hK hN p Dminus =
      kBlockDiagOp (Dplus - Dminus) := by
  rw [kBlockPenalizedOp_def, kBlockPenalizedOp_def, add_sub_add_right_eq_sub]
  ext a b; simp only [Matrix.sub_apply, kBlockDiagOp_apply]; split_ifs <;> ring

private theorem kBlockPeriodicCouplingMat_add_transpose {K N : ℕ} (hK : 0 < K) (hN : 0 < N) :
    kBlockPeriodicCouplingMat K N hK hN + (kBlockPeriodicCouplingMat K N hK hN)ᵀ =
      kBlockDiagOp (-(2 : ℝ) • sbpBoundaryOp N) := by
  ext a b
  rw [Matrix.add_apply, Matrix.transpose_apply, kBlockPeriodicCouplingMat_apply,
    kBlockPeriodicCouplingMat_apply, kBlockDiagOp_apply, Matrix.smul_apply,
    sbpBoundaryOp_eq_vecMulVec_sub hN, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have h1 : (b.1 = a.1) ↔ (a.1 = b.1) := eq_comm
  have h2 : (nextBlock hK b.1 = a.1) ↔ (a.1 = nextBlock hK b.1) := eq_comm
  have h3 : (b.1 = nextBlock hK a.1) ↔ (nextBlock hK a.1 = b.1) := eq_comm
  simp only [h1, h2, h3]; split_ifs <;> ring

/-- General $K$-block periodic SAT penalization converts any interval DP-SBP operator
$(p, D_+, D_-)$ (with $K > 0$, $N > 0$) into a periodic DP-SBP operator on `Fin K × Fin N`. -/
theorem isPeriodicDPSBPOperator_kBlockPenalized {K N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {Dplus Dminus : Matrix (Fin N) (Fin N) ℝ} (hK : 0 < K) (hN : 0 < N)
    (hDP : IsDPSBPOperator F x p Dplus Dminus) :
    IsPeriodicDPSBPOperator (kBlockWeights (K := K) p)
      (kBlockPenalizedOp hK hN p Dplus) (kBlockPenalizedOp hK hN p Dminus) := by
  have hwpos : ∀ a : Fin K × Fin N, 0 < kBlockWeights p a := fun a ↦ hDP.weight_pos a.2
  rw [isPeriodicDPSBPOperator_iff]; refine ⟨hwpos, ?_, ?_⟩
  · have hcancel := diagonal_mul_inv_diagonal (fun i ↦ (hwpos i).ne')
    have hdiag : ∀ A : Matrix (Fin N) (Fin N) ℝ,
        Matrix.diagonal (kBlockWeights (K := K) p) * kBlockDiagOp A =
          kBlockDiagOp (stiffnessMatrix p A) := fun A ↦ by
      ext ⟨k, i⟩ ⟨l, j⟩
      simp only [Matrix.diagonal_mul, kBlockWeights_apply, kBlockDiagOp_apply,
        stiffnessMatrix_apply]; split_ifs <;> ring
    have hmul : ∀ A : Matrix (Fin N) (Fin N) ℝ,
        Matrix.diagonal (kBlockWeights (K := K) p) * kBlockPenalizedOp hK hN p A =
          kBlockDiagOp (stiffnessMatrix p A) +
            (1 / 2 : ℝ) • kBlockPeriodicCouplingMat K N hK hN := fun A ↦ by
      rw [kBlockPenalizedOp_def, Matrix.mul_add, Matrix.mul_smul, hcancel, hdiag]
    rw [hmul Dplus, hmul Dminus, Matrix.transpose_add, Matrix.transpose_smul]
    have hrearr :
        kBlockDiagOp (stiffnessMatrix p Dplus) +
            (1 / 2 : ℝ) • kBlockPeriodicCouplingMat K N hK hN +
          ((kBlockDiagOp (stiffnessMatrix p Dminus))ᵀ +
            (1 / 2 : ℝ) • (kBlockPeriodicCouplingMat K N hK hN)ᵀ) =
          (kBlockDiagOp (stiffnessMatrix p Dplus) + (kBlockDiagOp (stiffnessMatrix p Dminus))ᵀ) +
            (1 / 2 : ℝ) • (kBlockPeriodicCouplingMat K N hK hN +
              (kBlockPeriodicCouplingMat K N hK hN)ᵀ) := by rw [smul_add]; abel
    rw [hrearr, kBlockPeriodicCouplingMat_add_transpose hK hN]; ext a b
    have hs := congr_fun (congr_fun hDP.sbp_eq a.2) b.2
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.zero_apply,
      kBlockDiagOp_apply, smul_eq_mul] at hs ⊢
    by_cases h1 : a.1 = b.1
    · simp only [h1, ↓reduceIte]; linarith
    · simp [h1, Ne.symm h1]
  · intro f; rw [kBlockPenalized_sub_eq, genWeightedInner_def, Fintype.sum_prod_type]
    have hterm : ∀ k : Fin K,
        ∑ i : Fin N, kBlockWeights p (k, i) *
            (f (k, i) * (kBlockDiagOp (Dplus - Dminus) *ᵥ f) (k, i)) =
          weightedInner p (fun i ↦ f (k, i)) ((Dplus - Dminus) *ᵥ (fun i ↦ f (k, i))) := fun k ↦ by
      simp only [weightedInner_def, kBlockWeights_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; simp only [Matrix.mulVec, dotProduct, kBlockDiagOp_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]; · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm]; exact Finset.sum_nonpos fun k _ ↦ hDP.dissipative (fun i ↦ f (k, i))

end KBlockSAT

/-! ### Periodic Multi-Block Non-Vacuity and Strict Jump-Dissipation Witnesses -/

section PeriodicSATWitnesses

/-- Concrete two-block periodic DP-SBP witness built from the strictly upwind 3-node DP-SBP
operator `(upwind3Weights, upwind3Dplus, upwind3Dminus)`. -/
theorem isPeriodicDPSBPOperator_twoBlock_upwind3 :
    IsPeriodicDPSBPOperator (twoBlockWeights upwind3Weights)
      (twoBlockPenalizedOp (by decide : 0 < 3) upwind3Weights upwind3Dplus)
      (twoBlockPenalizedOp (by decide : 0 < 3) upwind3Weights upwind3Dminus) :=
  isPeriodicDPSBPOperator_twoBlockPenalized (by decide : 0 < 3) isDPSBPOperator_upwind3

/-- Strict interface jump dissipation on `Fin 3 ⊕ Fin 3` for a piecewise-constant jump state:
$u^T \widetilde{\mathbf{B}}_I u = -1 < 0$. -/
theorem dotProduct_twoBlockInterfaceDissMat_neg_witness :
    let u : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    u ⬝ᵥ (twoBlockInterfaceDissMat 3 (by decide) *ᵥ u) < 0 := by
  dsimp only; rw [dotProduct_twoBlockInterfaceDissMat_mulVec]; norm_num

/-- Concrete $K$-block periodic DP-SBP witness for every $K > 0$ built from `upwind3`. -/
theorem isPeriodicDPSBPOperator_kBlock_upwind3 {K : ℕ} (hK : 0 < K) :
    IsPeriodicDPSBPOperator (kBlockWeights (K := K) upwind3Weights)
      (kBlockPenalizedOp hK (by decide : 0 < 3) upwind3Weights upwind3Dplus)
      (kBlockPenalizedOp hK (by decide : 0 < 3) upwind3Weights upwind3Dminus) :=
  isPeriodicDPSBPOperator_kBlockPenalized hK (by decide : 0 < 3) isDPSBPOperator_upwind3

/-- Strict $K$-block interface jump dissipation on `Fin 2 × Fin 3` for a block-indicator state:
$u^T \widetilde{\mathbf{B}}^{(2)} u = -2 < 0$. -/
theorem dotProduct_kBlockInterfaceDissMat_neg_witness :
    let u : Fin 2 × Fin 3 → ℝ := fun kn ↦ if kn.1 = 0 then 0 else 1
    u ⬝ᵥ (kBlockInterfaceDissMat 2 3 (by decide) (by decide) *ᵥ u) < 0 := by
  dsimp only; rw [dotProduct_kBlockInterfaceDissMat_mulVec]; simp [Fin.sum_univ_two, nextBlock_def]

end PeriodicSATWitnesses

end NumericalAnalysis.SummationByParts

end
