module

public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetric Sinkhorn–Knopp Diagonal Scaling

This module develops symmetric diagonal matrix scaling (`Matrix.IsSymmetricDiagonalScaling`) on top
of `TauCeti.Data.Matrix.Scaling.Basic` and proves the symmetric Sinkhorn–Knopp theorem for
strictly positive real symmetric kernels under standard Lean axioms.

Given a finite index type `ι`, a real symmetric matrix `K : Matrix ι ι ℝ` (`Kᵀ = K`) with strictly
positive entries, and a strictly positive marginal vector `a : ι → ℝ`, there exists a strictly
positive scaling vector `v : ι → ℝ` such that the symmetrically scaled matrix
`P = diagonal v * K * diagonal v` (entrywise `P i j = v i * K i j * v j`) has both row sums and
column sums equal to `a` (`Matrix.exists_symmetric_sinkhorn_scaling`).

Specializing `a` to the all-ones vector yields a symmetric doubly stochastic scaling
(`Matrix.exists_symmetric_bistochastic_scaling`), and specializing `a` to the uniform probability
vector on a nonempty finite index type yields a symmetric bistochastic scaling leaving the uniform
distribution invariant (`Matrix.exists_symmetric_uniform_invariant_scaling`). Moreover, both the
scaled matrix `P` and the positive scaling vector `v` are uniquely determined by the prescribed
marginals (`Matrix.IsSymmetricDiagonalScaling.eq_of_hasMarginals`).

## Main declarations

* `Matrix.IsSymmetricDiagonalScaling`: `P` is a symmetric diagonal scaling of `K` by `v`, defined
  as `IsDiagonalScaling P K v v`.
* `Matrix.isSymmetricDiagonalScaling_def` and `Matrix.isSymmetricDiagonalScaling_iff`:
  definitional and entrywise characterizations of `Matrix.IsSymmetricDiagonalScaling`.
* `Matrix.IsSymmetricDiagonalScaling.symm`, `Matrix.IsSymmetricDiagonalScaling.pos`,
  `Matrix.IsSymmetricDiagonalScaling.eq_diagonal_mul_mul_diagonal`, and
  `Matrix.isSymmetricDiagonalScaling_diagonal_mul_mul_diagonal`: symmetry, entrywise positivity,
  and equivalence with `diagonal v * K * diagonal v`.
* `Matrix.exists_symmetric_sinkhorn_scaling`: existence of a strictly positive symmetric diagonal
  scaling `diagonal v * K * diagonal v` with prescribed strictly positive marginals `a`.
* `Matrix.exists_symmetric_bistochastic_scaling`: existence of a strictly positive symmetric
  doubly stochastic scaling (`P *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)` and
  `Pᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)`).
* `Matrix.exists_symmetric_uniform_invariant_scaling`: existence of a strictly positive symmetric
  diagonal scaling preserving the uniform vector `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` when
  `NeZero (Fintype.card ι)`.
* `Matrix.IsSymmetricDiagonalScaling.eq_of_hasMarginals`: uniqueness of both the symmetrically
  scaled matrix `P` and the strictly positive scaling vector `v` for fixed marginals `a`.
* `Matrix.exists_finTwo_symmetric_bistochastic_scaling` and
  `Matrix.not_exists_symmetric_bistochastic_scaling_finTwo`: non-vacuity witness on a `2 × 2`
  positive symmetric matrix and sharpness counterexample showing that the symmetry assumption
  `Kᵀ = K` cannot be omitted.

## References

* R. Sinkhorn and P. Knopp, *Concerning nonnegative matrices and doubly stochastic matrices*,
  Pacific J. Math. 21 (1967), 343--348.
* P. A. Knight, *The Sinkhorn–Knopp algorithm: convergence and applications*,
  SIAM J. Matrix Anal. Appl. 30 (2008), 261--275.
* G. Peyré and M. Cuturi, *Computational Optimal Transport*,
  Found. Trends Mach. Learn. 11 (2019), Section 4.2.
* Georg A. Gottwald, Sebastian Reich, *Localized Schr\"odinger Bridge Sampler*, arXiv:2409.07968
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Matrix

section DefinitionAndBasic

variable {ι : Type*}

/-- `P` is a symmetric diagonal scaling of `K` by `v` when `P` is the two-sided diagonal scaling
of `K` with identical row and column factors `v`, i.e. `P i j = v i * K i j * v j`. -/
def IsSymmetricDiagonalScaling (P K : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  IsDiagonalScaling P K v v

/-- Definitional unfolding of `Matrix.IsSymmetricDiagonalScaling` to
`Matrix.IsDiagonalScaling`. -/
@[simp, grind =]
theorem isSymmetricDiagonalScaling_def (P K : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsSymmetricDiagonalScaling P K v ↔ IsDiagonalScaling P K v v :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsSymmetricDiagonalScaling`: `P` is a symmetric
diagonal scaling of `K` by `v` if and only if `P i j = v i * K i j * v j` for all `i, j`. -/
theorem isSymmetricDiagonalScaling_iff (P K : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsSymmetricDiagonalScaling P K v ↔ ∀ i j, P i j = v i * K i j * v j :=
  isDiagonalScaling_def P K v v

/-- Symmetric diagonal scaling preserves matrix symmetry: if `P` is a symmetric diagonal scaling
of a symmetric matrix `K`, then `Pᵀ = P`. -/
theorem IsSymmetricDiagonalScaling.symm {P K : Matrix ι ι ℝ} {v : ι → ℝ}
    (h : IsSymmetricDiagonalScaling P K v) (hK : Kᵀ = K) : Pᵀ = P := by
  have hentry := (isSymmetricDiagonalScaling_iff P K v).1 h
  ext i j
  have hKij : K j i = K i j := by
    have h := congrFun (congrFun hK i) j
    simpa only [transpose_apply] using h
  rw [transpose_apply, hentry j i, hentry i j, hKij]
  ring

/-- A symmetric diagonal scaling of a strictly positive kernel `K` by a strictly positive vector
`v` is entrywise strictly positive. -/
theorem IsSymmetricDiagonalScaling.pos {P K : Matrix ι ι ℝ} {v : ι → ℝ}
    (h : IsSymmetricDiagonalScaling P K v) (hK : ∀ i j, 0 < K i j) (hv : ∀ i, 0 < v i)
    (i j : ι) : 0 < P i j :=
  ((isSymmetricDiagonalScaling_def P K v).1 h).pos hK hv hv i j

/-- Over a finite decidable index type, a symmetric diagonal scaling `P` of `K` by `v` equals the
matrix product `diagonal v * K * diagonal v`. -/
theorem IsSymmetricDiagonalScaling.eq_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    {P K : Matrix ι ι ℝ} {v : ι → ℝ} (h : IsSymmetricDiagonalScaling P K v) :
    P = diagonal v * K * diagonal v := by
  have hentry := (isSymmetricDiagonalScaling_iff P K v).1 h
  ext i j
  rw [hentry i j, mul_diagonal, diagonal_mul]

/-- For any square real matrix `K` and vector `v`, the product `diagonal v * K * diagonal v` is
a symmetric diagonal scaling of `K` by `v`. -/
theorem isSymmetricDiagonalScaling_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v :=
  (isSymmetricDiagonalScaling_iff _ _ _).2 fun i j ↦ by
    rw [mul_diagonal, diagonal_mul]

end DefinitionAndBasic

section MainTheorems

variable {ι : Type*}

/-- **Symmetric Sinkhorn–Knopp theorem**: for a finite index type `ι`, a strictly positive
symmetric matrix `K : Matrix ι ι ℝ` (`Kᵀ = K`), and a strictly positive marginal vector
`a : ι → ℝ`, there exists a strictly positive vector `v : ι → ℝ` such that
`P = diagonal v * K * diagonal v` is a symmetric diagonal scaling of `K` with row and column
marginals both equal to `a`. -/
theorem exists_symmetric_sinkhorn_scaling [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v ∧
      HasMarginals (diagonal v * K * diagonal v) a a := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨fun _ ↦ 1, fun i ↦ hEmpty.elim i, ?_, ?_⟩
    · exact (isSymmetricDiagonalScaling_iff _ _ _).2 fun i ↦ hEmpty.elim i
    · exact (hasMarginals_def _ _ _).2 ⟨fun i ↦ hEmpty.elim i, fun j ↦ hEmpty.elim j⟩
  obtain ⟨u, w, hu, hw, hrow, hcol⟩ := exists_sinkhorn_scaling hK ha ha rfl
  let P : Matrix ι ι ℝ := Matrix.of fun i j ↦ u i * K i j * w j
  have hP_scale : IsDiagonalScaling P K u w :=
    (isDiagonalScaling_def P K u w).2 fun i j ↦ of_apply _ i j
  have hP_marg : HasMarginals P a a := hP_scale.hasMarginals a a hrow hcol
  have hP_marg_pair := (hasMarginals_def P a a).1 hP_marg
  have hPt_scale : IsDiagonalScaling Pᵀ K w u := by
    simpa only [hKsymm] using hP_scale.transpose
  have hPt_marg : HasMarginals Pᵀ a a :=
    (hasMarginals_def Pᵀ a a).2 ⟨fun i ↦ hP_marg_pair.2 i, fun j ↦ hP_marg_pair.1 j⟩
  have hPPt : P = Pᵀ :=
    hP_scale.eq_of_hasMarginals hPt_scale hK hu hw hw hu hP_marg hPt_marg
  have hP_scale' : IsDiagonalScaling P K w u := by
    rwa [hPPt]
  obtain ⟨r, hr_ne, hur, _⟩ :=
    hP_scale.exists_eq_rescale_factors hP_scale' (fun i j ↦ (hK i j).ne')
      (fun i ↦ (hw i).ne') (fun j ↦ (hu j).ne')
  obtain ⟨i₀⟩ := hNonempty
  have hr_pos : 0 < r := by
    have hmul : 0 < r * w i₀ := hur i₀ ▸ hu i₀
    exact pos_of_mul_pos_left hmul (hw i₀).le
  let v : ι → ℝ := fun i ↦ Real.sqrt r * w i
  have hv_pos : ∀ i, 0 < v i := fun i ↦ mul_pos (Real.sqrt_pos.2 hr_pos) (hw i)
  have hP_symm_scale : IsSymmetricDiagonalScaling P K v := by
    refine (isSymmetricDiagonalScaling_iff P K v).2 fun i j ↦ ?_
    calc P i j = u i * K i j * w j := (isDiagonalScaling_def P K u w).1 hP_scale i j
      _ = (r * w i) * K i j * w j := by rw [hur i]
      _ = ((Real.sqrt r * Real.sqrt r) * w i) * K i j * w j := by rw [Real.mul_self_sqrt hr_pos.le]
      _ = (Real.sqrt r * w i) * K i j * (Real.sqrt r * w j) := by ring
      _ = v i * K i j * v j := rfl
  have hP_eq : P = diagonal v * K * diagonal v := hP_symm_scale.eq_diagonal_mul_mul_diagonal
  refine ⟨v, hv_pos, ?_, ?_⟩
  · rwa [← hP_eq]
  · rwa [← hP_eq]

/-- **Symmetric doubly stochastic Sinkhorn–Knopp scaling**: every strictly positive real symmetric
matrix `K` admits a strictly positive vector `v` such that `P = diagonal v * K * diagonal v` is
doubly stochastic, i.e., `P *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)` and
`Pᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1)`. -/
theorem exists_symmetric_bistochastic_scaling [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hK : ∀ i j, 0 < K i j) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v ∧
      (diagonal v * K * diagonal v) *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (diagonal v * K * diagonal v)ᵀ *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  obtain ⟨v, hv, hscale, hmarg⟩ :=
    exists_symmetric_sinkhorn_scaling hKsymm hK (a := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one
  have hmarg_pair := (hasMarginals_def _ _ _).1 hmarg
  refine ⟨v, hv, hscale, ?_, ?_⟩
  · ext i
    simpa [mulVec, dotProduct] using hmarg_pair.1 i
  · ext j
    simpa [mulVec, dotProduct, transpose_apply] using hmarg_pair.2 j

/-- **Symmetric uniform-invariant Sinkhorn–Knopp scaling**: on any finite index type `ι`, every
strictly positive symmetric matrix `K` admits a strictly positive vector `v` such that
`P = diagonal v * K * diagonal v` is a symmetric diagonal scaling leaving the uniform vector
`fun _ ↦ (Fintype.card ι : ℝ)⁻¹` invariant. -/
theorem exists_symmetric_uniform_invariant_scaling [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hK : ∀ i j, 0 < K i j) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v ∧
      (diagonal v * K * diagonal v) *ᵥ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) =
        (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  obtain ⟨v, hv, hscale, hrow, _⟩ := exists_symmetric_bistochastic_scaling hKsymm hK
  refine ⟨v, hv, hscale, ?_⟩
  ext i
  have hrow_i : (∑ j, (diagonal v * K * diagonal v) i j) = 1 := by
    simpa [mulVec, dotProduct] using congrFun hrow i
  simp only [mulVec, dotProduct, ← Finset.sum_mul, hrow_i, one_mul]

/-- **Uniqueness of symmetric Sinkhorn–Knopp scaling**: if `P` and `P'` are symmetric diagonal
scalings of a strictly positive matrix `K` by strictly positive vectors `v` and `v'` with the same
row and column marginals `a`, then `P = P'` and `v = v'`. -/
theorem IsSymmetricDiagonalScaling.eq_of_hasMarginals [Fintype ι] {P P' K : Matrix ι ι ℝ}
    {v v' : ι → ℝ} (h : IsSymmetricDiagonalScaling P K v)
    (h' : IsSymmetricDiagonalScaling P' K v')
    (hK : ∀ i j, 0 < K i j) (hv : ∀ i, 0 < v i) (hv' : ∀ i, 0 < v' i)
    {a : ι → ℝ} (hP : HasMarginals P a a) (hP' : HasMarginals P' a a) :
    P = P' ∧ v = v' := by
  have hPP' : P = P' :=
    IsDiagonalScaling.eq_of_hasMarginals
      ((isSymmetricDiagonalScaling_def P K v).1 h)
      ((isSymmetricDiagonalScaling_def P' K v').1 h')
      hK hv hv hv' hv' hP hP'
  refine ⟨hPP', funext fun i ↦ ?_⟩
  have hdiag : v i * K i i * v i = v' i * K i i * v' i := by
    rw [← (isSymmetricDiagonalScaling_iff P K v).1 h i i,
      ← (isSymmetricDiagonalScaling_iff P' K v').1 h' i i, hPP']
  have hsq : v i * v i = v' i * v' i :=
    mul_right_cancel₀ (hK i i).ne' (by linear_combination hdiag)
  nlinarith [hv i, hv' i]

end MainTheorems

section WitnessAndSharpness

/-- Concrete `2 × 2` positive symmetric matrix `[[2, 1], [1, 2]]` used for the non-vacuity
witness of symmetric doubly stochastic Sinkhorn–Knopp scaling. -/
private def finTwoSymmPosKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Concrete `2 × 2` positive non-symmetric matrix `[[1, 2], [1, 1]]` showing that symmetry of
the kernel is indispensable for symmetric doubly stochastic scaling. -/
private def finTwoAsymmPosKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1

/-- **Non-vacuity witness on `Fin 2`**: the positive symmetric matrix `[[2, 1], [1, 2]]` admits a
strictly positive symmetric diagonal scaling `P = diagonal v * K * diagonal v` that is doubly
stochastic. -/
theorem exists_finTwo_symmetric_bistochastic_scaling :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      Kᵀ = K ∧ (∀ i j, 0 < K i j) ∧ (∀ i, 0 < v i) ∧
      IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v ∧
      (diagonal v * K * diagonal v) *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  have hKsymm : finTwoSymmPosKernelᵀ = finTwoSymmPosKernel := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoSymmPosKernel]
  have hKpos : ∀ i j, 0 < finTwoSymmPosKernel i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [finTwoSymmPosKernel]
  obtain ⟨v, hv, hscale, hrow, _⟩ := exists_symmetric_bistochastic_scaling hKsymm hKpos
  exact ⟨finTwoSymmPosKernel, v, hKsymm, hKpos, hv, hscale, hrow⟩

/-- **Sharpness counterexample on `Fin 2`**: the entrywise positive non-symmetric matrix
`[[1, 2], [1, 1]]` admits no symmetric diagonal scaling `P` (`P i j = v i * K i j * v j`) with
doubly stochastic marginals `HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1)`. -/
theorem not_exists_symmetric_bistochastic_scaling_finTwo :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < K i j) ∧
      ¬∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
        IsSymmetricDiagonalScaling P K v ∧
        HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨finTwoAsymmPosKernel, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [finTwoAsymmPosKernel]
  · rintro ⟨P, v, hscale, hmarg⟩
    have hentry := (isSymmetricDiagonalScaling_iff P finTwoAsymmPosKernel v).1 hscale
    have hmarg_pair := (hasMarginals_def P (fun _ ↦ 1) (fun _ ↦ 1)).1 hmarg
    have hp00 : P 0 0 = v 0 * v 0 := by
      simpa [finTwoAsymmPosKernel] using hentry 0 0
    have hp01 : P 0 1 = 2 * (v 0 * v 1) := by
      have h := hentry 0 1
      simp only [finTwoAsymmPosKernel, of_apply, and_self, ↓reduceIte] at h
      linarith
    have hp10 : P 1 0 = v 0 * v 1 := by
      have h := hentry 1 0
      simp only [finTwoAsymmPosKernel, of_apply, one_ne_zero, false_and, ↓reduceIte] at h
      linarith
    have hp11 : P 1 1 = v 1 * v 1 := by
      simpa [finTwoAsymmPosKernel] using hentry 1 1
    have hr0 : P 0 0 + P 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using hmarg_pair.1 0
    have hr1 : P 1 0 + P 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using hmarg_pair.1 1
    have hc0 : P 0 0 + P 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using hmarg_pair.2 0
    have hprod_zero : v 0 * v 1 = 0 := by
      linarith
    have hv0_sq : v 0 * v 0 = 1 := by
      linarith
    have hv1_sq : v 1 * v 1 = 1 := by
      linarith
    have hsq : (v 0 * v 1) * (v 0 * v 1) = (v 0 * v 0) * (v 1 * v 1) := by
      ring
    rw [hprod_zero, hv0_sq, hv1_sq] at hsq
    norm_num at hsq

end WitnessAndSharpness

end Matrix
