module

public import PaperLib.LinearAlgebra.Matrix.MMatrix

/-!
# Production–Destruction Systems and Modified Patankar–Euler Integrators

This module develops the reusable finite-dimensional matrix and positivity theory for
production–destruction differential systems (PDS), Hadamard-modulated controlled PDS (CPDS), and
the linearly implicit Modified Patankar–Euler (MPE) time-marching scheme on `ι → ℝ` for any finite
index type `[Fintype ι] [DecidableEq ι]`:

1. **Production–destruction and Hadamard-modulated fluxes**: `NumericalAnalysis.pdsFlux`,
   `NumericalAnalysis.cpdsFlux`, exact trace identity
   `NumericalAnalysis.sum_hadamard_mulVec_one`, and mass conservation under transposition symmetry
   (`NumericalAnalysis.sum_pdsFlux_eq_zero_of_transpose`,
   `NumericalAnalysis.sum_cpdsFlux_eq_trace_of_transpose`,
   `NumericalAnalysis.sum_cpdsFlux_eq_zero_of_transpose`,
   `NumericalAnalysis.colBalance_of_transpose`,
   `NumericalAnalysis.colBalance_hadamard_of_transpose`).
2. **Patankar matrix and boundary-safe consistency**: `NumericalAnalysis.invDiag`,
   `NumericalAnalysis.patankarMatrix`, column-sum vanishing
   (`NumericalAnalysis.colSum_patankarMatrix`), unconditional flux identities valid up to boundary
   zeros `x i = 0` (`NumericalAnalysis.patankarMatrix_mulVec_self`,
   `NumericalAnalysis.patankarMatrix_hadamard_mulVec_self`), and uniform entrywise bounds
   (`NumericalAnalysis.abs_patankarMatrix_apply_le`,
   `NumericalAnalysis.sum_abs_patankarMatrix_col_le`).
3. **Modified Patankar–Euler step matrix**: `NumericalAnalysis.mpeStepMatrix`, Z-matrix structure
   (`NumericalAnalysis.isZMatrix_mpeStepMatrix`), unit column sums
   (`NumericalAnalysis.colSum_mpeStepMatrix`, `NumericalAnalysis.vecMul_one_mpeStepMatrix`),
   exact $\ell^1$-coercivity (`NumericalAnalysis.sum_abs_le_sum_abs_mpeStepMatrix_mulVec`),
   injectivity and unit invertibility (`NumericalAnalysis.mulVec_injective_mpeStepMatrix`,
   `NumericalAnalysis.isUnit_mpeStepMatrix`), homotopy positivity of the determinant
   (`NumericalAnalysis.det_mpeStepMatrix_pos`), strict column diagonal dominance and nonsingular
   M-matrix structure (`NumericalAnalysis.isStrictlyColDiagDominant_mpeStepMatrix`,
   `NumericalAnalysis.isPMatrix_mpeStepMatrix`,
   `NumericalAnalysis.isNonsingularMMatrix_mpeStepMatrix`), and entrywise nonnegativity of the
   inverse (`NumericalAnalysis.isEntrywiseNonneg_inv_mpeStepMatrix`).
4. **MPE step operator, invariants, continuity, and $O(\Delta t^2)$ residual**:
   `NumericalAnalysis.mpeStep`, linear-system characterization
   (`NumericalAnalysis.mpeStepMatrix_mulVec_mpeStep`,
   `NumericalAnalysis.eq_mpeStep_of_mpeStepMatrix_mulVec_eq`), $\ell^1$-contraction
   (`NumericalAnalysis.sum_abs_inv_mpeStepMatrix_mulVec_le`), unconditional nonnegativity and
   positivity preservation (`NumericalAnalysis.mpeStep_nonneg`, `NumericalAnalysis.mpeStep_pos`),
   exact mass conservation (`NumericalAnalysis.sum_mpeStep`), invariant box inclusion
   (`NumericalAnalysis.mpeStep_mem_Icc_sum`), parameter continuity right up to boundary states
   (`NumericalAnalysis.continuousOn_mpeStep_param`), and exact first-order local residual estimates
   (`NumericalAnalysis.mpeStep_sub_self`, `NumericalAnalysis.mpeStepMatrix_mulVec_mpeStep_sub_self`,
   `NumericalAnalysis.mpeStep_sub_euler`, `NumericalAnalysis.sum_abs_mpeStep_sub_euler_le`).
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 3` interior and boundary PDS witnesses,
   boundary-guard sharpness on `Fin 2`, positivity/conservation contrast against explicit Euler at
   large step size `Δt = 10`, and negative step-size sharpness.

## Main declarations

- `NumericalAnalysis.pdsFlux`, `NumericalAnalysis.pdsFlux_def`, `NumericalAnalysis.pdsFlux_apply`,
  `NumericalAnalysis.cpdsFlux`, `NumericalAnalysis.cpdsFlux_def`,
  `NumericalAnalysis.cpdsFlux_apply`, `NumericalAnalysis.cpdsFlux_eq_pdsFlux_hadamard`,
  `NumericalAnalysis.cpdsFlux_one_one`, `NumericalAnalysis.sum_hadamard_mulVec_one`,
  `NumericalAnalysis.sum_pdsFlux_eq_zero_of_transpose`,
  `NumericalAnalysis.sum_cpdsFlux_eq_trace_of_transpose`,
  `NumericalAnalysis.sum_cpdsFlux_eq_zero_of_transpose`,
  `NumericalAnalysis.colBalance_of_transpose`, `NumericalAnalysis.colBalance_hadamard_of_transpose`.
- `NumericalAnalysis.invDiag`, `NumericalAnalysis.invDiag_def`, `NumericalAnalysis.invDiag_apply`,
  `NumericalAnalysis.invDiag_apply_self`, `NumericalAnalysis.invDiag_apply_of_ne`,
  `NumericalAnalysis.patankarMatrix`, `NumericalAnalysis.patankarMatrix_def`,
  `NumericalAnalysis.patankarMatrix_apply`, `NumericalAnalysis.patankarMatrix_apply_self`,
  `NumericalAnalysis.patankarMatrix_apply_of_ne`,
  `NumericalAnalysis.patankarMatrix_apply_self_of_diag_zero`,
  `NumericalAnalysis.colSum_patankarMatrix`, `NumericalAnalysis.patankarMatrix_mulVec_self`,
  `NumericalAnalysis.patankarMatrix_hadamard_mulVec_self`,
  `NumericalAnalysis.abs_patankarMatrix_apply_le`,
  `NumericalAnalysis.sum_abs_patankarMatrix_col_le`.
- `NumericalAnalysis.mpeStepMatrix`, `NumericalAnalysis.mpeStepMatrix_def`,
  `NumericalAnalysis.mpeStepMatrix_zero`, `NumericalAnalysis.mpeStepMatrix_apply_self`,
  `NumericalAnalysis.mpeStepMatrix_apply_of_ne`,
  `NumericalAnalysis.mpeStepMatrix_apply_self_of_diag_zero`,
  `NumericalAnalysis.isZMatrix_mpeStepMatrix`, `NumericalAnalysis.colSum_mpeStepMatrix`,
  `NumericalAnalysis.vecMul_one_mpeStepMatrix`, `NumericalAnalysis.one_le_mpeStepMatrix_diag`,
  `NumericalAnalysis.sum_abs_le_sum_abs_mpeStepMatrix_mulVec`,
  `NumericalAnalysis.mulVec_injective_mpeStepMatrix`, `NumericalAnalysis.isUnit_mpeStepMatrix`,
  `NumericalAnalysis.det_mpeStepMatrix_pos`,
  `NumericalAnalysis.isStrictlyColDiagDominant_mpeStepMatrix`,
  `NumericalAnalysis.isPMatrix_mpeStepMatrix`,
  `NumericalAnalysis.isNonsingularMMatrix_mpeStepMatrix`,
  `NumericalAnalysis.isEntrywiseNonneg_inv_mpeStepMatrix`.
- `NumericalAnalysis.mpeStep`, `NumericalAnalysis.mpeStep_def`, `NumericalAnalysis.mpeStep_apply`,
  `NumericalAnalysis.mpeStep_zero`, `NumericalAnalysis.mpeStepMatrix_mulVec_mpeStep`,
  `NumericalAnalysis.eq_mpeStep_of_mpeStepMatrix_mulVec_eq`,
  `NumericalAnalysis.sum_abs_inv_mpeStepMatrix_mulVec_le`, `NumericalAnalysis.mpeStep_nonneg`,
  `NumericalAnalysis.mpeStep_pos`, `NumericalAnalysis.sum_mpeStep`,
  `NumericalAnalysis.mpeStep_mem_Icc_sum`, `NumericalAnalysis.continuousOn_mpeStep_param`,
  `NumericalAnalysis.mpeStep_sub_self`, `NumericalAnalysis.mpeStepMatrix_mulVec_mpeStep_sub_self`,
  `NumericalAnalysis.mpeStep_sub_euler`, `NumericalAnalysis.sum_abs_mpeStep_sub_euler_le`.
- `NumericalAnalysis.mpe_finThree_interior_witness`,
  `NumericalAnalysis.mpe_finThree_boundary_witness`,
  `NumericalAnalysis.patankarMatrix_boundary_guard_sharpness`,
  `NumericalAnalysis.mpe_sharpness_vs_explicit_euler_finTwo`,
  `NumericalAnalysis.mpeStepMatrix_neg_step_sharpness`.

## References

* Simone Cacace, Alessio Oliviero, Mario Pezzella, *Modified Patankar Semi-Lagrangian Scheme for
  the Optimal Control of Production-Destruction Systems*, arXiv:2501.13085 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### 1. Production–destruction and Hadamard-modulated fluxes -/

section Fluxes

variable {ι : Type*} [Fintype ι]

/-- Production–destruction net flux vector `(P - D) *ᵥ 1`. -/
def pdsFlux (P D : Matrix ι ι ℝ) : ι → ℝ := (P - D) *ᵥ 1

/-- Definitional expansion of `NumericalAnalysis.pdsFlux`. -/
theorem pdsFlux_def (P D : Matrix ι ι ℝ) : pdsFlux P D = (P - D) *ᵥ 1 := rfl

/-- Entrywise expansion of `NumericalAnalysis.pdsFlux`. -/
@[simp, grind =]
theorem pdsFlux_apply (P D : Matrix ι ι ℝ) (i : ι) :
    pdsFlux P D i = ∑ j, (P i j - D i j) := by
  simp [pdsFlux, Matrix.mulVec, dotProduct]

/-- Hadamard-modulated controlled production–destruction flux `(P ⊙ Pc - D ⊙ Dc) *ᵥ 1`. -/
def cpdsFlux (P D Pc Dc : Matrix ι ι ℝ) : ι → ℝ := (P ⊙ Pc - D ⊙ Dc) *ᵥ 1

/-- Definitional expansion of `NumericalAnalysis.cpdsFlux`. -/
theorem cpdsFlux_def (P D Pc Dc : Matrix ι ι ℝ) :
    cpdsFlux P D Pc Dc = (P ⊙ Pc - D ⊙ Dc) *ᵥ 1 := rfl

/-- Entrywise expansion of `NumericalAnalysis.cpdsFlux`. -/
@[simp, grind =]
theorem cpdsFlux_apply (P D Pc Dc : Matrix ι ι ℝ) (i : ι) :
    cpdsFlux P D Pc Dc i = ∑ j, (P i j * Pc i j - D i j * Dc i j) := by
  simp [cpdsFlux, Matrix.mulVec, dotProduct]

/-- Every Hadamard-modulated flux equals the uncontrolled flux of `P ⊙ Pc` and `D ⊙ Dc`. -/
theorem cpdsFlux_eq_pdsFlux_hadamard (P D Pc Dc : Matrix ι ι ℝ) :
    cpdsFlux P D Pc Dc = pdsFlux (P ⊙ Pc) (D ⊙ Dc) := rfl

/-- When both modulation matrices are all-ones, `cpdsFlux` reduces to `pdsFlux`. -/
theorem cpdsFlux_one_one (P D : Matrix ι ι ℝ) :
    cpdsFlux P D (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) = pdsFlux P D := by ext i; simp

/-- Grand sum of the Hadamard product row sums equals `(A * Bᵀ).trace`. -/
theorem sum_hadamard_mulVec_one (A B : Matrix ι ι ℝ) :
    (∑ i, ((A ⊙ B) *ᵥ (1 : ι → ℝ)) i) = (A * Bᵀ).trace := by
  simpa [Matrix.mulVec, dotProduct] using Matrix.sum_hadamard_eq A B

/-- Under transposition balance `P = Dᵀ`, the total production–destruction flux vanishes. -/
theorem sum_pdsFlux_eq_zero_of_transpose {P D : Matrix ι ι ℝ} (hPD : P = Dᵀ) :
    ∑ i, pdsFlux P D i = 0 := by
  subst hPD
  simp only [pdsFlux_apply, Finset.sum_sub_distrib, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact sub_self _

/-- Under `P = Dᵀ`, the total modulated flux equals `(P * (Pcᵀ - Dc)).trace`. -/
theorem sum_cpdsFlux_eq_trace_of_transpose {P D : Matrix ι ι ℝ} (Pc Dc : Matrix ι ι ℝ)
    (hPD : P = Dᵀ) :
    ∑ i, cpdsFlux P D Pc Dc i = (P * (Pcᵀ - Dc)).trace := by
  have hsub : ∑ i, cpdsFlux P D Pc Dc i =
      (∑ i, ((P ⊙ Pc) *ᵥ (1 : ι → ℝ)) i) - ∑ i, ((D ⊙ Dc) *ᵥ (1 : ι → ℝ)) i := by
    simp only [cpdsFlux_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
      Matrix.hadamard_apply, Finset.sum_sub_distrib]
  have htr : (D * Dcᵀ).trace = (P * Dc).trace := by
    have hD : D = Pᵀ := by rw [hPD, Matrix.transpose_transpose]
    rw [hD, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [hsub, sum_hadamard_mulVec_one, sum_hadamard_mulVec_one, htr, Matrix.mul_sub,
    Matrix.trace_sub]

/-- Under `P = Dᵀ` and `Pc = Dcᵀ`, the total modulated flux vanishes. -/
theorem sum_cpdsFlux_eq_zero_of_transpose {P D Pc Dc : Matrix ι ι ℝ}
    (hPD : P = Dᵀ) (hPcDc : Pc = Dcᵀ) :
    ∑ i, cpdsFlux P D Pc Dc i = 0 := by
  rw [sum_cpdsFlux_eq_trace_of_transpose Pc Dc hPD, hPcDc, Matrix.transpose_transpose, sub_self,
    Matrix.mul_zero, Matrix.trace_zero]

/-- Transposition balance `P = Dᵀ` implies column balance `∑ i, P i j = (D *ᵥ 1) j`. -/
theorem colBalance_of_transpose {P D : Matrix ι ι ℝ} (hPD : P = Dᵀ) (j : ι) :
    (∑ i, P i j) = (D *ᵥ 1) j := by
  subst hPD; simp [Matrix.mulVec, dotProduct]

/-- Transposition balances `P = Dᵀ` and `Pc = Dcᵀ` imply column balance for `P ⊙ Pc` and
`D ⊙ Dc`. -/
theorem colBalance_hadamard_of_transpose {P D Pc Dc : Matrix ι ι ℝ}
    (hPD : P = Dᵀ) (hPcDc : Pc = Dcᵀ) (j : ι) :
    (∑ i, (P ⊙ Pc) i j) = ((D ⊙ Dc) *ᵥ 1) j := by
  refine colBalance_of_transpose ?_ j
  rw [hPD, hPcDc, Matrix.transpose_hadamard]

end Fluxes

/-! ### 2. Inverse-state diagonal, Patankar matrix, and boundary-safe consistency -/

section PatankarMatrix

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal matrix of entrywise reciprocals `invDiag x := diagonal (fun i ↦ (x i)⁻¹)`
(using Lean's totalized `0⁻¹ = 0`). -/
noncomputable def invDiag (x : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (x i)⁻¹)

/-- Definitional expansion of `NumericalAnalysis.invDiag`. -/
theorem invDiag_def (x : ι → ℝ) : invDiag x = Matrix.diagonal (fun i ↦ (x i)⁻¹) := rfl

/-- Entrywise expansion of `NumericalAnalysis.invDiag`. -/
theorem invDiag_apply (x : ι → ℝ) (i j : ι) :
    invDiag x i j = if i = j then (x i)⁻¹ else 0 := by simp [invDiag, Matrix.diagonal_apply]

/-- Diagonal entry of `NumericalAnalysis.invDiag`. -/
@[simp, grind =]
theorem invDiag_apply_self (x : ι → ℝ) (i : ι) : invDiag x i i = (x i)⁻¹ := by simp [invDiag]

/-- Off-diagonal entry of `NumericalAnalysis.invDiag`. -/
@[simp, grind =]
theorem invDiag_apply_of_ne (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    invDiag x i j = 0 := by simp [invDiag, hij]

variable [Fintype ι]

/-- Patankar production–destruction matrix `(P - diagonal (D *ᵥ 1)) * invDiag x`. -/
noncomputable def patankarMatrix (P D : Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  (P - Matrix.diagonal (D *ᵥ 1)) * invDiag x

/-- Definitional expansion of `NumericalAnalysis.patankarMatrix`. -/
theorem patankarMatrix_def (P D : Matrix ι ι ℝ) (x : ι → ℝ) :
    patankarMatrix P D x = (P - Matrix.diagonal (D *ᵥ 1)) * invDiag x := rfl

/-- General entry formula for `NumericalAnalysis.patankarMatrix`. -/
theorem patankarMatrix_apply (P D : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) :
    patankarMatrix P D x i j = (P i j - if i = j then (D *ᵥ 1) i else 0) * (x j)⁻¹ := by
  simp [patankarMatrix, invDiag, Matrix.mul_diagonal, Matrix.diagonal_apply]

/-- Diagonal entry of `NumericalAnalysis.patankarMatrix`. -/
@[simp, grind =]
theorem patankarMatrix_apply_self (P D : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    patankarMatrix P D x i i = (P i i - (D *ᵥ 1) i) * (x i)⁻¹ := by simp [patankarMatrix_apply]

/-- Off-diagonal entry of `NumericalAnalysis.patankarMatrix`. -/
@[simp, grind =]
theorem patankarMatrix_apply_of_ne (P D : Matrix ι ι ℝ) (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    patankarMatrix P D x i j = P i j * (x j)⁻¹ := by simp [patankarMatrix_apply, hij]

/-- Simplified diagonal entry of `NumericalAnalysis.patankarMatrix` when `P i i = 0`. -/
theorem patankarMatrix_apply_self_of_diag_zero {P : Matrix ι ι ℝ} (D : Matrix ι ι ℝ) (x : ι → ℝ)
    (hPdiag : ∀ i, P i i = 0) (i : ι) :
    patankarMatrix P D x i i = -((D *ᵥ 1) i) * (x i)⁻¹ := by simp [hPdiag i]

/-- Under column balance `∑ i, P i j = (D *ᵥ 1) j`, every column sum of `patankarMatrix P D x`
vanishes unconditionally (even at boundary coordinates `x j = 0`). -/
theorem colSum_patankarMatrix {P D : Matrix ι ι ℝ} (x : ι → ℝ)
    (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j) (j : ι) :
    ∑ i, patankarMatrix P D x i j = 0 := by
  simp_rw [patankarMatrix_apply, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hbal j, sub_self, zero_mul]

/-- **Boundary-safe exact flux identity**: when zero coordinates `x i = 0` annihilate column `i` of
`P` and row `i` of `D`, `patankarMatrix P D x *ᵥ x = pdsFlux P D` unconditionally (without requiring
`x i ≠ 0`). -/
theorem patankarMatrix_mulVec_self {P D : Matrix ι ι ℝ} {x : ι → ℝ}
    (hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0)) :
    patankarMatrix P D x *ᵥ x = pdsFlux P D := by
  ext i
  rw [Matrix.mulVec, dotProduct, pdsFlux_apply]
  have hterm : ∀ j, patankarMatrix P D x i j * x j =
      P i j - if i = j then (D *ᵥ 1) i else 0 := fun j ↦ by
    rw [patankarMatrix_apply, mul_assoc]
    by_cases hxj : x j = 0
    · simp only [hxj, mul_zero]
      by_cases hij : i = j
      · subst hij
        have hD0 : (D *ᵥ 1) i = 0 := by
          simp [Matrix.mulVec, dotProduct, (hzero i hxj).2]
        simp [(hzero i hxj).1 i, hD0]
      · simp [(hzero j hxj).1 i, hij]
    · rw [inv_mul_cancel₀ hxj, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Matrix.mulVec, dotProduct]

/-- Hadamard-modulated boundary-safe exact flux identity for controlled production–destruction
systems. -/
theorem patankarMatrix_hadamard_mulVec_self {P D : Matrix ι ι ℝ} (Pc Dc : Matrix ι ι ℝ)
    {x : ι → ℝ} (hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0)) :
    patankarMatrix (P ⊙ Pc) (D ⊙ Dc) x *ᵥ x = cpdsFlux P D Pc Dc := by
  refine patankarMatrix_mulVec_self fun i hxi ↦ ?_
  have h := hzero i hxi
  exact ⟨fun j ↦ by simp [h.1 j], fun j ↦ by simp [h.2 j]⟩

private lemma mul_abs_inv_le_one (a : ℝ) : |a| * |a⁻¹| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr ha)]

/-- Uniform entrywise bounds on `patankarMatrix P D x` under linear state domination
`|P i j| ≤ K * |x j|` and `|D i j| ≤ K * |x i|` (valid up to boundary points `x i = 0`). -/
theorem abs_patankarMatrix_apply_le {P D : Matrix ι ι ℝ} {x : ι → ℝ} {K : ℝ}
    (hPdiag : ∀ i, P i i = 0) (hK : 0 ≤ K)
    (hPbnd : ∀ i j, |P i j| ≤ K * |x j|) (hDbnd : ∀ i j, |D i j| ≤ K * |x i|) :
    (∀ i j, i ≠ j → |patankarMatrix P D x i j| ≤ K) ∧
      (∀ i, |patankarMatrix P D x i i| ≤ (Fintype.card ι : ℝ) * K) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [patankarMatrix_apply_of_ne P D x hij, abs_mul]
    calc |P i j| * |(x j)⁻¹|
        ≤ (K * |x j|) * |(x j)⁻¹| := mul_le_mul_of_nonneg_right (hPbnd i j) (abs_nonneg _)
      _ = K * (|x j| * |(x j)⁻¹|) := mul_assoc _ _ _
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (mul_abs_inv_le_one (x j)) hK
      _ = K := mul_one K
  · rw [patankarMatrix_apply_self_of_diag_zero D x hPdiag i, abs_mul, abs_neg]
    have hDsum : |(D *ᵥ 1) i| ≤ (Fintype.card ι : ℝ) * (K * |x i|) := by
      calc |(D *ᵥ 1) i| = |∑ j, D i j| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j, |D i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, K * |x i| := Finset.sum_le_sum fun j _ ↦ hDbnd i j
        _ = (Fintype.card ι : ℝ) * (K * |x i|) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc |(D *ᵥ 1) i| * |(x i)⁻¹|
        ≤ ((Fintype.card ι : ℝ) * (K * |x i|)) * |(x i)⁻¹| :=
          mul_le_mul_of_nonneg_right hDsum (abs_nonneg _)
      _ = ((Fintype.card ι : ℝ) * K) * (|x i| * |(x i)⁻¹|) := by ring
      _ ≤ ((Fintype.card ι : ℝ) * K) * 1 :=
          mul_le_mul_of_nonneg_left (mul_abs_inv_le_one (x i)) (by positivity)
      _ = (Fintype.card ι : ℝ) * K := mul_one _

/-- Uniform $\ell^1$ column bound `∑ i, |patankarMatrix P D x i j| ≤ 2 * card ι * K`. -/
theorem sum_abs_patankarMatrix_col_le {P D : Matrix ι ι ℝ} {x : ι → ℝ} {K : ℝ}
    (hPdiag : ∀ i, P i i = 0) (hK : 0 ≤ K)
    (hPbnd : ∀ i j, |P i j| ≤ K * |x j|) (hDbnd : ∀ i j, |D i j| ≤ K * |x i|) (j : ι) :
    ∑ i, |patankarMatrix P D x i j| ≤ 2 * (Fintype.card ι : ℝ) * K := by
  have ⟨hne, hself⟩ := abs_patankarMatrix_apply_le hPdiag hK hPbnd hDbnd
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hoff : ∑ i ∈ Finset.univ.erase j, |patankarMatrix P D x i j| ≤
      (Fintype.card ι : ℝ) * K := by
    calc ∑ i ∈ Finset.univ.erase j, |patankarMatrix P D x i j|
        ≤ ∑ _i ∈ Finset.univ.erase j, K :=
          Finset.sum_le_sum fun i hi ↦ hne i j (Finset.mem_erase.mp hi).1
      _ = ((Finset.univ.erase j).card : ℝ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * K := by
          gcongr
          exact Nat.cast_le.mpr (Finset.card_le_univ _)
  linarith [hself j]

end PatankarMatrix

/-! ### 3. Modified Patankar–Euler step matrix, $\ell^1$-coercivity, and M-matrix theory -/

section MPEStepMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Modified Patankar–Euler linear system matrix `1 - Δt • patankarMatrix P D x`. -/
noncomputable def mpeStepMatrix (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  1 - Δt • patankarMatrix P D x

/-- Definitional expansion of `NumericalAnalysis.mpeStepMatrix`. -/
theorem mpeStepMatrix_def (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) :
    mpeStepMatrix Δt P D x = 1 - Δt • patankarMatrix P D x := rfl

/-- At `Δt = 0`, `mpeStepMatrix` reduces to the identity matrix. -/
@[simp, grind =]
theorem mpeStepMatrix_zero (P D : Matrix ι ι ℝ) (x : ι → ℝ) :
    mpeStepMatrix 0 P D x = 1 := by simp [mpeStepMatrix]

/-- Diagonal entry of `NumericalAnalysis.mpeStepMatrix`. -/
@[simp, grind =]
theorem mpeStepMatrix_apply_self (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    mpeStepMatrix Δt P D x i i = 1 - Δt * ((P i i - (D *ᵥ 1) i) * (x i)⁻¹) := by
  simp [mpeStepMatrix]

/-- Off-diagonal entry of `NumericalAnalysis.mpeStepMatrix`. -/
@[simp, grind =]
theorem mpeStepMatrix_apply_of_ne (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) {i j : ι}
    (hij : i ≠ j) :
    mpeStepMatrix Δt P D x i j = -(Δt * (P i j * (x j)⁻¹)) := by simp [mpeStepMatrix, hij]

/-- Diagonal entry of `NumericalAnalysis.mpeStepMatrix` when `P i i = 0`. -/
theorem mpeStepMatrix_apply_self_of_diag_zero (Δt : ℝ) {P : Matrix ι ι ℝ} (D : Matrix ι ι ℝ)
    (x : ι → ℝ) (hPdiag : ∀ i, P i i = 0) (i : ι) :
    mpeStepMatrix Δt P D x i i = 1 + Δt * ((D *ᵥ 1) i * (x i)⁻¹) := by
  simp [hPdiag i, sub_neg_eq_add]

/-- For `Δt ≥ 0`, entrywise nonnegative `P`, and `x ≥ 0`, `mpeStepMatrix Δt P D x` is a Z-matrix. -/
theorem isZMatrix_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (D : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (mpeStepMatrix Δt P D x).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [mpeStepMatrix_apply_of_ne Δt P D x hij]
  exact neg_nonpos.mpr (mul_nonneg hΔt (mul_nonneg (hP.apply i j) (inv_nonneg.mpr (hx j))))

/-- Under column balance `∑ i, P i j = (D *ᵥ 1) j`, every column sum of `mpeStepMatrix Δt P D x`
equals `1`. -/
theorem colSum_mpeStepMatrix (Δt : ℝ) {P D : Matrix ι ι ℝ} (x : ι → ℝ)
    (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j) (j : ι) :
    ∑ i, mpeStepMatrix Δt P D x i j = 1 := by
  simp only [mpeStepMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, colSum_patankarMatrix x hbal j, mul_zero, sub_zero]
  simp [Matrix.one_apply]

/-- Vector form of column-sum conservation: `1 ᵥ* mpeStepMatrix Δt P D x = 1`. -/
theorem vecMul_one_mpeStepMatrix (Δt : ℝ) {P D : Matrix ι ι ℝ} (x : ι → ℝ)
    (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j) :
    (1 : ι → ℝ) ᵥ* mpeStepMatrix Δt P D x = 1 := by
  ext j
  simpa [Matrix.vecMul, dotProduct] using colSum_mpeStepMatrix Δt x hbal j

/-- Every diagonal entry of `mpeStepMatrix Δt P D x` is at least `1`. -/
theorem one_le_mpeStepMatrix_diag {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : ι) :
    1 ≤ mpeStepMatrix Δt P D x j j := by
  have hZ := isZMatrix_mpeStepMatrix hΔt hP D hx
  have hcol := colSum_mpeStepMatrix Δt x hbal j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hcol
  have hoff : ∑ i ∈ Finset.univ.erase j, mpeStepMatrix Δt P D x i j ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hZ.offDiag_nonpos (Finset.mem_erase.mp hi).1
  linarith

/-- **Exact $\ell^1$-coercivity**: for every vector `v : ι → ℝ`,
`∑ i, |v i| ≤ ∑ i, |(mpeStepMatrix Δt P D x *ᵥ v) i|`. -/
theorem sum_abs_le_sum_abs_mpeStepMatrix_mulVec {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (v : ι → ℝ) :
    ∑ i, |v i| ≤ ∑ i, |(mpeStepMatrix Δt P D x *ᵥ v) i| := by
  let A := mpeStepMatrix Δt P D x
  have hZ := isZMatrix_mpeStepMatrix hΔt hP D hx
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦
    le_trans zero_le_one (one_le_mpeStepMatrix_diag hΔt hP hbal hx i)
  have hrow : ∀ i, A i i * |v i| ≤
      |(A *ᵥ v) i| + ∑ j ∈ Finset.univ.erase i, (-A i j) * |v j| := fun i ↦ by
    have hsplit : A i i * v i = (A *ᵥ v) i - ∑ j ∈ Finset.univ.erase i, A i j * v j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hsum_abs : |∑ j ∈ Finset.univ.erase i, A i j * v j| ≤
        ∑ j ∈ Finset.univ.erase i, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    have htri : |A i i * v i| ≤ |(A *ᵥ v) i| + ∑ j ∈ Finset.univ.erase i, |A i j * v j| := by
      rw [hsplit]
      exact (abs_sub _ _).trans (add_le_add le_rfl hsum_abs)
    have hL : |A i i * v i| = A i i * |v i| := by rw [abs_mul, abs_of_nonneg (hdiag i)]
    have hR : ∑ j ∈ Finset.univ.erase i, |A i j * v j| =
        ∑ j ∈ Finset.univ.erase i, (-A i j) * |v j| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [abs_mul, abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm)]
    linarith [htri]
  have hsum : ∑ i, A i i * |v i| ≤
      (∑ i, |(A *ᵥ v) i|) + ∑ i, ∑ j ∈ Finset.univ.erase i, (-A i j) * |v j| :=
    (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq Finset.sum_add_distrib
  have hswap : (∑ i, ∑ j ∈ Finset.univ.erase i, (-A i j) * |v j|) =
      ∑ j, (A j j - 1) * |v j| := by
    have herase : ∀ i, ∑ j ∈ Finset.univ.erase i, (-A i j) * |v j| =
        (∑ j, (-A i j) * |v j|) - (-A i i) * |v i| := fun i ↦ by
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ (-A i j) * |v j|) (Finset.mem_univ i)
      linarith
    simp_rw [herase, Finset.sum_sub_distrib]
    have hcomm : (∑ i, ∑ j, (-A i j) * |v j|) = ∑ j, (-1) * |v j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, colSum_mpeStepMatrix Δt x hbal j]
    rw [hcomm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap] at hsum
  have hdiff : ∑ i, |v i| = (∑ i, A i i * |v i|) - ∑ j, (A j j - 1) * |v j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Injectivity of `Matrix.mulVec` for `mpeStepMatrix Δt P D x`. -/
theorem mulVec_injective_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Function.Injective (mpeStepMatrix Δt P D x).mulVec := by
  intro v₁ v₂ hEq
  have hsub : mpeStepMatrix Δt P D x *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
  have hle := sum_abs_le_sum_abs_mpeStepMatrix_mulVec hΔt hP hbal hx (v₁ - v₂)
  rw [hsub] at hle
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hle
  have hzero : ∀ i ∈ Finset.univ, |(v₁ - v₂) i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (hzero i (Finset.mem_univ i)))

/-- Unit invertibility of `mpeStepMatrix Δt P D x`. -/
theorem isUnit_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsUnit (mpeStepMatrix Δt P D x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hvne (mulVec_injective_mpeStepMatrix hΔt hP hbal hx (by simpa using hv0))

/-- Strict determinant positivity `0 < (mpeStepMatrix Δt P D x).det` via continuous homotopy on
`s ∈ [0, Δt]`. -/
theorem det_mpeStepMatrix_pos {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 < (mpeStepMatrix Δt P D x).det := by
  by_contra hle
  push Not at hle
  let f : ℝ → ℝ := fun s ↦ (mpeStepMatrix s P D x).det
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have hf0 : f 0 = 1 := by simp [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f Δt) (f 0) := ⟨hle, by linarith⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hΔt hf_cont.continuousOn hmem
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mpeStepMatrix hs.1 hP hbal hx)).ne_zero hs0

/-- `mpeStepMatrix Δt P D x` is strictly column diagonally dominant. -/
theorem isStrictlyColDiagDominant_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (mpeStepMatrix Δt P D x).IsStrictlyColDiagDominant := by
  let A := mpeStepMatrix Δt P D x
  have hZ := isZMatrix_mpeStepMatrix hΔt hP D hx
  have hdiag := one_le_mpeStepMatrix_diag hΔt hP hbal hx
  intro j
  have hcol := colSum_mpeStepMatrix Δt x hbal j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hcol
  rw [Matrix.offDiagColSum_def]
  have hoff : ∑ i ∈ Finset.univ.erase j, ‖A i j‖ = A j j - 1 := by
    have hcongr : ∑ i ∈ Finset.univ.erase j, ‖A i j‖ =
        ∑ i ∈ Finset.univ.erase j, (-A i j) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (hZ.offDiag_nonpos (Finset.mem_erase.mp hi).1)]
    rw [hcongr, Finset.sum_neg_distrib]
    linarith
  rw [hoff, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (hdiag j))]
  linarith

/-- `mpeStepMatrix Δt P D x` is a P-matrix. -/
theorem isPMatrix_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (mpeStepMatrix Δt P D x).IsPMatrix :=
  Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos
    (isStrictlyColDiagDominant_mpeStepMatrix hΔt hP hbal hx)
    fun i ↦ lt_of_lt_of_le zero_lt_one (one_le_mpeStepMatrix_diag hΔt hP hbal hx i)

/-- `mpeStepMatrix Δt P D x` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (mpeStepMatrix Δt P D x).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_mpeStepMatrix hΔt hP D hx, isPMatrix_mpeStepMatrix hΔt hP hbal hx⟩

/-- The inverse `(mpeStepMatrix Δt P D x)⁻¹` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_inv_mpeStepMatrix {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (mpeStepMatrix Δt P D x)⁻¹.IsEntrywiseNonneg := by
  let A := mpeStepMatrix Δt P D x
  have hZ := isZMatrix_mpeStepMatrix hΔt hP D hx
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_mpeStepMatrix hΔt hP hbal hx)
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i₀ j₀
  by_contra hneg
  push Not at hneg
  let v : ι → ℝ := A⁻¹ *ᵥ Pi.single j₀ (1 : ℝ)
  have hv_eq : ∀ i, v i = A⁻¹ i j₀ := fun i ↦ by simp [v]
  have hAv : A *ᵥ v = Pi.single j₀ (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let S : Finset ι := Finset.univ.filter fun i ↦ v i < 0
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by rwa [hv_eq]⟩⟩
  have hLHS : 0 ≤ ∑ i ∈ S, (A *ᵥ v) i := Finset.sum_nonneg fun i _ ↦ by
    rw [hAv]; by_cases hij : i = j₀ <;> simp [hij]
  have hRHS : ∑ i ∈ S, (A *ᵥ v) i = ∑ k, (∑ i ∈ S, A i k) * v k := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have hnonpos : ∀ k ∈ Sᶜ, (∑ i ∈ S, A i k) * v k ≤ 0 := fun k hk ↦ by
    have hkS : k ∉ S := Finset.mem_compl.mp hk
    have hvk : 0 ≤ v k := not_lt.mp fun hlt ↦ hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
    exact mul_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos fun i hi ↦ hZ.offDiag_nonpos fun heq ↦ hkS (heq ▸ hi)) hvk
  have hnegS : ∀ k ∈ S, (∑ i ∈ S, A i k) * v k < 0 := fun k hk ↦ by
    have hvk : v k < 0 := (Finset.mem_filter.mp hk).2
    have hoff : ∑ i ∈ Sᶜ, A i k ≤ 0 := Finset.sum_nonpos fun i hi ↦
      hZ.offDiag_nonpos fun heq ↦ (Finset.mem_compl.mp hi) (heq.symm ▸ hk)
    have hsplit : (∑ i ∈ S, A i k) + ∑ i ∈ Sᶜ, A i k = 1 := by
      rw [Finset.sum_add_sum_compl, colSum_mpeStepMatrix Δt x hbal k]
    exact mul_neg_of_pos_of_neg (by linarith) hvk
  have hsum_neg : ∑ k, (∑ i ∈ S, A i k) * v k < 0 := by
    rw [← Finset.sum_add_sum_compl S (fun k ↦ (∑ i ∈ S, A i k) * v k)]
    have h1 : ∑ k ∈ S, (∑ i ∈ S, A i k) * v k < 0 := Finset.sum_neg hnegS hS_ne
    have h2 : ∑ k ∈ Sᶜ, (∑ i ∈ S, A i k) * v k ≤ 0 := Finset.sum_nonpos hnonpos
    linarith
  linarith

end MPEStepMatrix

/-! ### 4. Modified Patankar–Euler step operator, invariants, continuity, and residual -/

section MPEStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step Modified Patankar–Euler update `(mpeStepMatrix Δt P D x)⁻¹ *ᵥ x`. -/
noncomputable def mpeStep (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (mpeStepMatrix Δt P D x)⁻¹ *ᵥ x

/-- Definitional expansion of `NumericalAnalysis.mpeStep`. -/
theorem mpeStep_def (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) :
    mpeStep Δt P D x = (mpeStepMatrix Δt P D x)⁻¹ *ᵥ x := rfl

/-- Entrywise expansion of `NumericalAnalysis.mpeStep`. -/
theorem mpeStep_apply (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    mpeStep Δt P D x i = ((mpeStepMatrix Δt P D x)⁻¹ *ᵥ x) i := rfl

/-- At `Δt = 0`, the MPE update returns the current state `x`. -/
@[simp, grind =]
theorem mpeStep_zero (P D : Matrix ι ι ℝ) (x : ι → ℝ) : mpeStep 0 P D x = x := by simp [mpeStep]

/-- Exact linear-system equation solved by `mpeStep Δt P D x`. -/
theorem mpeStepMatrix_mulVec_mpeStep {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    mpeStepMatrix Δt P D x *ᵥ mpeStep Δt P D x = x := by
  have hdet : IsUnit (mpeStepMatrix Δt P D x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mpeStepMatrix hΔt hP hbal hx)
  rw [mpeStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Uniqueness of the solution to `mpeStepMatrix Δt P D x *ᵥ y = x`. -/
theorem eq_mpeStep_of_mpeStepMatrix_mulVec_eq {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : mpeStepMatrix Δt P D x *ᵥ y = x) :
    y = mpeStep Δt P D x :=
  mulVec_injective_mpeStepMatrix hΔt hP hbal hx
    (hy.trans (mpeStepMatrix_mulVec_mpeStep hΔt hP hbal hx).symm)

/-- $\ell^1$ contraction bound for the inverse MPE step matrix. -/
theorem sum_abs_inv_mpeStepMatrix_mulVec_le {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (w : ι → ℝ) :
    ∑ i, |((mpeStepMatrix Δt P D x)⁻¹ *ᵥ w) i| ≤ ∑ i, |w i| := by
  have hdet : IsUnit (mpeStepMatrix Δt P D x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mpeStepMatrix hΔt hP hbal hx)
  have hle := sum_abs_le_sum_abs_mpeStepMatrix_mulVec hΔt hP hbal hx
    ((mpeStepMatrix Δt P D x)⁻¹ *ᵥ w)
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hle

/-- Unconditional nonnegativity of the Modified Patankar–Euler update. -/
theorem mpeStep_nonneg {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ mpeStep Δt P D x i :=
  (isEntrywiseNonneg_inv_mpeStepMatrix hΔt hP hbal hx).mulVec_nonneg hx i

/-- Unconditional strict positivity preservation for the Modified Patankar–Euler update. -/
theorem mpeStep_pos {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < mpeStep Δt P D x i := by
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ (hx j).le
  let A := mpeStepMatrix Δt P D x
  let y := mpeStep Δt P D x
  have hZ := isZMatrix_mpeStepMatrix hΔt hP D hx0
  have hy0 : ∀ j, 0 ≤ y j := mpeStep_nonneg hΔt hP hbal hx0
  have hAy : (A *ᵥ y) i = x i := congrFun (mpeStepMatrix_mulVec_mpeStep hΔt hP hbal hx0) i
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hAy
  have hoff : ∑ j ∈ Finset.univ.erase i, A i j * y j ≤ 0 := Finset.sum_nonpos fun j hj ↦
    mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos (Finset.mem_erase.mp hj).1.symm) (hy0 j)
  have hAii : 0 < A i i := lt_of_lt_of_le zero_lt_one (one_le_mpeStepMatrix_diag hΔt hP hbal hx0 i)
  have hmul : 0 < A i i * y i := by linarith [hx i]
  exact pos_of_mul_pos_right hmul hAii.le

/-- Exact discrete mass conservation: `∑ i, mpeStep Δt P D x i = ∑ i, x i`. -/
theorem sum_mpeStep {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, mpeStep Δt P D x i = ∑ i, x i := by
  calc ∑ i, mpeStep Δt P D x i
      = (1 : ι → ℝ) ⬝ᵥ mpeStep Δt P D x := by simp [dotProduct]
    _ = ((1 : ι → ℝ) ᵥ* mpeStepMatrix Δt P D x) ⬝ᵥ mpeStep Δt P D x := by
        rw [vecMul_one_mpeStepMatrix Δt x hbal]
    _ = (1 : ι → ℝ) ⬝ᵥ (mpeStepMatrix Δt P D x *ᵥ mpeStep Δt P D x) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = (1 : ι → ℝ) ⬝ᵥ x := by rw [mpeStepMatrix_mulVec_mpeStep hΔt hP hbal hx]
    _ = ∑ i, x i := by simp [dotProduct]

/-- Positively invariant simplex box inclusion: every coordinate of `mpeStep Δt P D x` lies in
`[0, ∑ j, x j]`. -/
theorem mpeStep_mem_Icc_sum {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    mpeStep Δt P D x i ∈ Set.Icc 0 (∑ j, x j) := by
  refine ⟨mpeStep_nonneg hΔt hP hbal hx i, ?_⟩
  calc mpeStep Δt P D x i
      ≤ ∑ j, mpeStep Δt P D x j :=
        Finset.single_le_sum (fun j _ ↦ mpeStep_nonneg hΔt hP hbal hx j) (Finset.mem_univ i)
    _ = ∑ j, x j := sum_mpeStep hΔt hP hbal hx

/-- Parameter continuity of `a ↦ mpeStep Δt (P a) (D a) x` on `S`, valid even at boundary states
`x` with zero coordinates. -/
theorem continuousOn_mpeStep_param {α : Type*} [TopologicalSpace α] {S : Set α}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : α → Matrix ι ι ℝ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hP_cont : ContinuousOn P S) (hD_cont : ContinuousOn D S)
    (hP : ∀ a ∈ S, (P a).IsEntrywiseNonneg)
    (hbal : ∀ a ∈ S, ∀ j, (∑ i, P a i j) = (D a *ᵥ 1) j) :
    ContinuousOn (fun a ↦ mpeStep Δt (P a) (D a) x) S := by
  have hP_entry : ∀ i j, ContinuousOn (fun a ↦ P a i j) S := fun i j ↦
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hP_cont)
  have hD1_on : ContinuousOn (fun a ↦ D a *ᵥ (1 : ι → ℝ)) S :=
    (continuous_id.matrix_mulVec continuous_const).comp_continuousOn hD_cont
  have hA_cont : ContinuousOn (fun a ↦ mpeStepMatrix Δt (P a) (D a) x) S := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hpat : ContinuousOn (fun a ↦ patankarMatrix (P a) (D a) x i j) S := by
      by_cases hij : i = j
      · subst hij
        simp_rw [patankarMatrix_apply_self]
        have hDi : ContinuousOn (fun a ↦ (D a *ᵥ (1 : ι → ℝ)) i) S :=
          (continuous_apply i).comp_continuousOn hD1_on
        exact ((hP_entry i i).sub hDi).mul continuousOn_const
      · simp_rw [patankarMatrix_apply_of_ne _ _ _ hij]
        exact (hP_entry i j).mul continuousOn_const
    simp_rw [mpeStepMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuousOn_const.sub (continuousOn_const.mul hpat)
  have hinv_cont : ContinuousOn (fun a ↦ (mpeStepMatrix Δt (P a) (D a) x)⁻¹) S := by
    intro a ha
    have hdet_pos : 0 < (mpeStepMatrix Δt (P a) (D a) x).det :=
      det_mpeStepMatrix_pos hΔt (hP a ha) (hbal a ha) hx
    have hring_at : ContinuousAt Ring.inverse (mpeStepMatrix Δt (P a) (D a) x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet_pos.ne'
    exact (continuousAt_matrix_inv _ hring_at).tendsto.comp (hA_cont a ha)
  exact (continuous_id.matrix_mulVec continuous_const).comp_continuousOn hinv_cont

/-- Exact step increment identity
`mpeStep Δt P D x - x = Δt • (patankarMatrix P D x *ᵥ mpeStep Δt P D x)`. -/
theorem mpeStep_sub_self {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    mpeStep Δt P D x - x = Δt • (patankarMatrix P D x *ᵥ mpeStep Δt P D x) := by
  have hEq := mpeStepMatrix_mulVec_mpeStep hΔt hP hbal hx
  rw [mpeStepMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hEq
  ext i
  have hi := congrFun hEq i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Exact equation satisfied by the step increment `mpeStep Δt P D x - x`. -/
theorem mpeStepMatrix_mulVec_mpeStep_sub_self {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0)) :
    mpeStepMatrix Δt P D x *ᵥ (mpeStep Δt P D x - x) = Δt • pdsFlux P D := by
  rw [Matrix.mulVec_sub, mpeStepMatrix_mulVec_mpeStep hΔt hP hbal hx,
    mpeStepMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    patankarMatrix_mulVec_self hzero]
  abel

/-- **Exact local residual relative to explicit Euler**:
`mpeStep Δt P D x - (x + Δt • pdsFlux P D) =
  Δt • (patankarMatrix P D x *ᵥ (mpeStep Δt P D x - x))`. -/
theorem mpeStep_sub_euler {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0)) :
    mpeStep Δt P D x - (x + Δt • pdsFlux P D) =
      Δt • (patankarMatrix P D x *ᵥ (mpeStep Δt P D x - x)) := by
  calc mpeStep Δt P D x - (x + Δt • pdsFlux P D)
      = (mpeStep Δt P D x - x) - Δt • pdsFlux P D := by abel
    _ = Δt • (patankarMatrix P D x *ᵥ mpeStep Δt P D x) -
          Δt • (patankarMatrix P D x *ᵥ x) := by
        rw [mpeStep_sub_self hΔt hP hbal hx, patankarMatrix_mulVec_self hzero]
    _ = Δt • (patankarMatrix P D x *ᵥ (mpeStep Δt P D x - x)) := by
        rw [Matrix.mulVec_sub, smul_sub]

/-- **Explicit $O(\Delta t^2)$ local residual bound**:
`∑ i, |(mpeStep Δt P D x - (x + Δt • pdsFlux P D)) i|` is bounded by
`2 * (Fintype.card ι : ℝ) * K * Δt * ∑ i, |Δt * pdsFlux P D i|`. -/
theorem sum_abs_mpeStep_sub_euler_le {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hPdiag : ∀ i, P i i = 0) {K : ℝ} (hK : 0 ≤ K)
    (hPbnd : ∀ i j, |P i j| ≤ K * |x j|) (hDbnd : ∀ i j, |D i j| ≤ K * |x i|) :
    ∑ i, |(mpeStep Δt P D x - (x + Δt • pdsFlux P D)) i| ≤
      2 * (Fintype.card ι : ℝ) * K * Δt * ∑ i, |Δt * pdsFlux P D i| := by
  have hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0) := fun i hxi ↦
    ⟨fun j ↦ abs_eq_zero.mp (le_antisymm (by simpa [hxi] using hPbnd j i) (abs_nonneg _)),
     fun j ↦ abs_eq_zero.mp (le_antisymm (by simpa [hxi] using hDbnd i j) (abs_nonneg _))⟩
  let v := mpeStep Δt P D x - x
  let M := patankarMatrix P D x
  have hv_le : ∑ j, |v j| ≤ ∑ i, |Δt * pdsFlux P D i| := by
    have hle := sum_abs_le_sum_abs_mpeStepMatrix_mulVec hΔt hP hbal hx v
    rwa [mpeStepMatrix_mulVec_mpeStep_sub_self hΔt hP hbal hx hzero] at hle
  have hcol : ∀ j, ∑ i, |M i j| ≤ 2 * (Fintype.card ι : ℝ) * K :=
    sum_abs_patankarMatrix_col_le hPdiag hK hPbnd hDbnd
  rw [mpeStep_sub_euler hΔt hP hbal hx hzero]
  calc ∑ i, |(Δt • (M *ᵥ v)) i|
      = ∑ i, Δt * |(M *ᵥ v) i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hΔt]
    _ = Δt * ∑ i, |(M *ᵥ v) i| := (Finset.mul_sum _ _ _).symm
    _ ≤ Δt * ∑ i, ∑ j, |M i j| * |v j| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hΔt
        simpa [Matrix.mulVec, dotProduct, abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j ↦ M i j * v j) Finset.univ
    _ = Δt * ∑ j, (∑ i, |M i j|) * |v j| := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ Δt * ∑ j, (2 * (Fintype.card ι : ℝ) * K) * |v j| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)) hΔt
    _ = 2 * (Fintype.card ι : ℝ) * K * Δt * ∑ j, |v j| := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (Fintype.card ι : ℝ) * K * Δt * ∑ i, |Δt * pdsFlux P D i| :=
        mul_le_mul_of_nonneg_left hv_le (by positivity)

end MPEStep

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on a 3-compartment non-symmetric PDS (`Fin 3`) at an interior state
`x = ![7 / 10, 1 / 5, 1 / 10]` with all off-diagonal transitions strictly positive. -/
theorem mpe_finThree_interior_witness :
    ∃ (P D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (Δt : ℝ),
      0 ≤ Δt ∧ (∀ i, 0 < x i) ∧ P.IsEntrywiseNonneg ∧ D.IsEntrywiseNonneg ∧
      (∀ i, P i i = 0) ∧ (∀ j, (∑ i, P i j) = (D *ᵥ 1) j) ∧
      (patankarMatrix P D x *ᵥ x = pdsFlux P D) ∧
      (mpeStepMatrix Δt P D x).IsNonsingularMMatrix ∧
      0 < (mpeStepMatrix Δt P D x).det ∧
      (mpeStepMatrix Δt P D x)⁻¹.IsEntrywiseNonneg ∧
      (∀ i, 0 < mpeStep Δt P D x i) ∧
      (∑ i, mpeStep Δt P D x i = ∑ i, x i) ∧
      (∀ i, mpeStep Δt P D x i ∈ Set.Icc 0 (∑ j, x j)) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1 / 10, 1 / 20], ![7 / 25, 0, 1 / 10], ![1 / 20, 3 / 10, 0]]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Pᵀ
  let x : Fin 3 → ℝ := ![7 / 10, 1 / 5, 1 / 10]
  let Δt : ℝ := 1
  have hxpos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ (hxpos i).le
  have hP : P.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P]
  have hD : D.IsEntrywiseNonneg := hP.transpose
  have hPdiag : ∀ i, P i i = 0 := fun i ↦ by fin_cases i <;> norm_num [P]
  have hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j := colBalance_of_transpose rfl
  have hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0) :=
    fun i hi ↦ absurd hi (hxpos i).ne'
  refine ⟨P, D, x, Δt, zero_le_one, hxpos, hP, hD, hPdiag, hbal,
    patankarMatrix_mulVec_self hzero,
    isNonsingularMMatrix_mpeStepMatrix zero_le_one hP hbal hx0,
    det_mpeStepMatrix_pos zero_le_one hP hbal hx0,
    isEntrywiseNonneg_inv_mpeStepMatrix zero_le_one hP hbal hx0,
    mpeStep_pos zero_le_one hP hbal hxpos,
    sum_mpeStep zero_le_one hP hbal hx0,
    mpeStep_mem_Icc_sum zero_le_one hP hbal hx0⟩

/-- Boundary witness on a 3-compartment Michaelis–Menten-style PDS (`Fin 3`) at a boundary state
`x = ![7 / 10, 0, 3 / 10]` (`x 1 = 0`), verifying exact flux consistency, M-matrix structure,
nonnegativity, conservation, and explicit rational update `![1 / 2, 1 / 5, 3 / 10]`. -/
theorem mpe_finThree_boundary_witness :
    ∃ (P D : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (Δt : ℝ),
      x 1 = 0 ∧ 0 ≤ Δt ∧ (∀ i, 0 ≤ x i) ∧ P.IsEntrywiseNonneg ∧ D.IsEntrywiseNonneg ∧
      (∀ i, P i i = 0) ∧ (∀ j, (∑ i, P i j) = (D *ᵥ 1) j) ∧
      (patankarMatrix P D x *ᵥ x = pdsFlux P D) ∧
      (mpeStepMatrix Δt P D x).IsNonsingularMMatrix ∧
      mpeStep Δt P D x = ![1 / 2, 1 / 5, 3 / 10] ∧
      (∀ i, 0 ≤ mpeStep Δt P D x i) ∧
      (∑ i, mpeStep Δt P D x i = ∑ i, x i) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![7 / 25, 0, 0], ![0, 0, 0]]
  let D : Matrix (Fin 3) (Fin 3) ℝ := Pᵀ
  let x : Fin 3 → ℝ := ![7 / 10, 0, 3 / 10]
  let Δt : ℝ := 1
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hP : P.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P]
  have hD : D.IsEntrywiseNonneg := hP.transpose
  have hPdiag : ∀ i, P i i = 0 := fun i ↦ by fin_cases i <;> norm_num [P]
  have hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j := colBalance_of_transpose rfl
  have hzero : ∀ i, x i = 0 → (∀ j, P j i = 0) ∧ (∀ j, D i j = 0) := fun i hi ↦ by
    fin_cases i
    · norm_num [x] at hi
    · refine ⟨fun j ↦ by fin_cases j <;> norm_num [P], fun j ↦ by fin_cases j <;> norm_num [D, P]⟩
    · norm_num [x] at hi
  have hsol : mpeStepMatrix Δt P D x *ᵥ ![1 / 2, 1 / 5, 3 / 10] = x := by
    ext i
    fin_cases i <;>
      simp [mpeStepMatrix, patankarMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, P, D, x, Δt] <;> norm_num
  have hmpe_eq : mpeStep Δt P D x = ![1 / 2, 1 / 5, 3 / 10] :=
    (eq_mpeStep_of_mpeStepMatrix_mulVec_eq zero_le_one hP hbal hx0 hsol).symm
  refine ⟨P, D, x, Δt, rfl, zero_le_one, hx0, hP, hD, hPdiag, hbal,
    patankarMatrix_mulVec_self hzero,
    isNonsingularMMatrix_mpeStepMatrix zero_le_one hP hbal hx0,
    hmpe_eq,
    mpeStep_nonneg zero_le_one hP hbal hx0,
    sum_mpeStep zero_le_one hP hbal hx0⟩

/-- Sharpness witness for the boundary-vanishing hypothesis `hzero`: when `x 1 = 0` but `P 0 1 ≠ 0`,
`patankarMatrix P D x *ᵥ x ≠ pdsFlux P D` even though `P, D ≥ 0`, `P = Dᵀ`, `P i i = 0`, and
`0 ≤ x`. -/
theorem patankarMatrix_boundary_guard_sharpness :
    ∃ (P D : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      P.IsEntrywiseNonneg ∧ D.IsEntrywiseNonneg ∧ P = Dᵀ ∧ (∀ i, P i i = 0) ∧
      (∀ i, 0 ≤ x i) ∧ x 1 = 0 ∧ (patankarMatrix P D x *ᵥ x) 0 ≠ pdsFlux P D 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Pᵀ
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨P, D, x,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [D, P],
    rfl, fun i ↦ by fin_cases i <;> norm_num [P], fun i ↦ by fin_cases i <;> norm_num [x],
    rfl, ?_⟩
  simp [patankarMatrix_apply, pdsFlux_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, D, x]

/-- Sharpness contrast against explicit Euler on `Fin 2`: for `Δt = 10`, explicit Euler loses
positivity (`(x + Δt • pdsFlux P D) 0 = -9 < 0`), while `mpeStep Δt P D x = ![1 / 11, 21 / 11]`
remains strictly positive and conservative. -/
theorem mpe_sharpness_vs_explicit_euler_finTwo :
    ∃ (P D : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (Δt : ℝ),
      0 < Δt ∧ (∀ i, 0 < x i) ∧ P.IsEntrywiseNonneg ∧ D.IsEntrywiseNonneg ∧
      (∀ i, P i i = 0) ∧ P = Dᵀ ∧
      (x + Δt • pdsFlux P D) 0 < 0 ∧
      mpeStep Δt P D x = ![1 / 11, 21 / 11] ∧
      (∀ i, 0 < mpeStep Δt P D x i) ∧
      (∑ i, mpeStep Δt P D x i = ∑ i, x i) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Pᵀ
  let x : Fin 2 → ℝ := ![1, 1]
  have hxpos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ (hxpos i).le
  have hP : P.IsEntrywiseNonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P]
  have hPdiag : ∀ i, P i i = 0 := fun i ↦ by fin_cases i <;> norm_num [P]
  have hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j := colBalance_of_transpose rfl
  have heuler : (x + (10 : ℝ) • pdsFlux P D) 0 < 0 := by
    simp [Pi.add_apply, Pi.smul_apply, pdsFlux_apply, Fin.sum_univ_two, P, D, x]
  have hsol : mpeStepMatrix 10 P D x *ᵥ ![1 / 11, 21 / 11] = x := by
    ext i; fin_cases i <;>
      simp [mpeStepMatrix, patankarMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, P, D, x] <;> norm_num
  have hmpe_eq : mpeStep 10 P D x = ![1 / 11, 21 / 11] :=
    (eq_mpeStep_of_mpeStepMatrix_mulVec_eq (by norm_num) hP hbal hx0 hsol).symm
  refine ⟨P, D, x, 10, by norm_num, hxpos, hP, hP.transpose, hPdiag, rfl, heuler, hmpe_eq,
    mpeStep_pos (by norm_num) hP hbal hxpos, sum_mpeStep (by norm_num) hP hbal hx0⟩

/-- Sharpness of `0 ≤ Δt`: at `Δt = -1 < 0`, `mpeStepMatrix Δt P D x` can become singular and fail
the Z-matrix condition. -/
theorem mpeStepMatrix_neg_step_sharpness :
    ∃ (P D : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (Δt : ℝ),
      Δt < 0 ∧ (∀ i, 0 < x i) ∧ P.IsEntrywiseNonneg ∧ P = Dᵀ ∧ (∀ i, P i i = 0) ∧
      (mpeStepMatrix Δt P D x).det = 0 ∧
      ¬ IsUnit (mpeStepMatrix Δt P D x) ∧
      ¬ (mpeStepMatrix Δt P D x).IsZMatrix := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Pᵀ
  let x : Fin 2 → ℝ := ![1, 1]
  have hdet : (mpeStepMatrix (-1) P D x).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [mpeStepMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P, D, x]
  have hnotUnit : ¬ IsUnit (mpeStepMatrix (-1) P D x) := fun hu ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet
  have hnotZ : ¬ (mpeStepMatrix (-1) P D x).IsZMatrix := fun hZ ↦ by
    have h10 := hZ.offDiag_nonpos (by decide : (1 : Fin 2) ≠ 0)
    simp [mpeStepMatrix_apply_of_ne, P, x] at h10; norm_num at h10
  refine ⟨P, D, x, -1, by norm_num, fun i ↦ by fin_cases i <;> norm_num [x],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P], rfl,
    fun i ↦ by fin_cases i <;> norm_num [P], hdet, hnotUnit, hnotZ⟩

end Witnesses

end NumericalAnalysis
