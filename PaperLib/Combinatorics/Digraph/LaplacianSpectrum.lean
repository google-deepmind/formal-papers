module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Spectrum and Transverse Stability of Scaled Out-Laplacians

Spectral, Perron--Frobenius, and Hurwitz stability theory for weighted directed graph
out-Laplacians `A.outLaplacian` and their positive-diagonally scaled negations
`-(Matrix.diagonal d * A.outLaplacian)` over `ℝ`, reusing
`PaperLib.Combinatorics.Digraph.WeightedLaplacian`,
`PaperLib.LinearAlgebra.Matrix.Substochastic`,
`PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit`,
`PaperLib.Analysis.ODE.LocalStability`, and `PaperLib.Analysis.ODE.HyperbolicLinear`:

1. **Shifted primitive matrix**: for a strongly connected nonnegative weight matrix `A` on a
   nonempty finite vertex set `V` and strictly positive diagonal scaling `d : V → ℝ`, every shift
   `α` with `∀ i, d i * A.outLaplacian i i < α` (in particular the canonical shift
   `α = 1 + ∑ i, d i * A.outWeight i`) yields a nonnegative, positive-diagonal, strongly connected,
   and primitive matrix `P = α • 1 - Matrix.diagonal d * A.outLaplacian` with Perron eigenvector
   `fun _ ↦ 1` and Perron root `α`.
2. **Positive left stationary eigenvector**: existence and uniqueness of a strictly positive
   probability vector `π : V → ℝ` satisfying `∑ i, π i = 1` and
   `π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`, together with the unscaled `d = fun _ ↦ 1`
   specialization.
3. **Kernel rigidity and strict left-half-plane spectrum**: real and complex kernel rigidity
   `(Matrix.diagonal d * A.outLaplacian) *ᵥ v = 0 ↔ ∀ i j, v i = v j`, strict left-half-plane
   localization `z = 0 ∨ z.re < 0` for all complex eigenvalues and characteristic polynomial roots
   of `-(Matrix.diagonal d * A.outLaplacian)`, and simplicity of the root `0`.
4. **Canonical invariant splitting and transverse Hurwitz stability**: the transverse hyperplane
   `Matrix.dotProductKer π` (`x ∈ dotProductKer π ↔ π ⬝ᵥ x = 0`), the continuous linear equivalence
   `Matrix.consensusSplitEquiv π hπ : (V → ℝ) ≃L[ℝ] ℝ × dotProductKer π`, invariance of
   `dotProductKer π`, block conjugation to `0 × T_W`, characteristic polynomial factorization, and
   `ContinuousLinearMap.IsHurwitzStable` of the restricted operator `T_W`.
5. **Nontrivial positive and negative witnesses**: an asymmetric directed 3-cycle with non-uniform
   positive scaling `d = ![1, 2, 3]` and explicit stationary distribution `![6/11, 3/11, 2/11]`,
   contrasted with the disconnected zero weight matrix on `Fin 2`.

## Main declarations

* `Matrix.laplacianShift`, `Matrix.laplacianShift_pos`,
  `Matrix.mul_outLaplacian_diag_lt_laplacianShift`,
  `Matrix.pos_of_forall_mul_outLaplacian_diag_lt`,
  `Matrix.shiftedScaledOutLaplacian_mulVec_one`,
  `Matrix.shiftedScaledOutLaplacian_nonneg`,
  `Matrix.shiftedScaledOutLaplacian_diag_pos`,
  `Matrix.shiftedScaledOutLaplacian_pos_iff_of_ne`,
  `Matrix.isStronglyConnected_shiftedScaledOutLaplacian`,
  `Matrix.isPrimitive_shiftedScaledOutLaplacian`.
* `Matrix.exists_pos_vecMul_diagonal_mul_outLaplacian_eq_zero`,
  `Matrix.existsUnique_pos_vecMul_diagonal_mul_outLaplacian_eq_zero`,
  `Matrix.exists_pos_vecMul_outLaplacian_eq_zero`,
  `Matrix.existsUnique_pos_vecMul_outLaplacian_eq_zero`.
* `Matrix.diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq`,
  `Matrix.diagonal_mul_outLaplacian_mulVec_eq_zero_iff_exists_const`,
  `Matrix.map_diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq`,
  `Matrix.map_diagonal_mul_outLaplacian_mulVec_eq_zero_iff_exists_const`,
  `Matrix.eq_zero_or_re_neg_of_neg_diagonal_mul_outLaplacian_mulVec`,
  `Matrix.eq_zero_or_re_neg_of_aeval_charpoly_neg_diagonal_mul_outLaplacian`,
  `Matrix.rootMultiplicity_zero_charpoly_neg_diagonal_mul_outLaplacian`.
* `Matrix.dotProductKer`, `Matrix.mem_dotProductKer_iff`,
  `Matrix.consensusSplitEquiv`, `Matrix.consensusSplitEquiv_apply`,
  `Matrix.consensusSplitEquiv_symm_apply`,
  `Matrix.mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian`,
  `Matrix.consensusSplitEquiv_conj_neg_diagonal_mul_outLaplacian`,
  `Matrix.charpoly_neg_diagonal_mul_outLaplacian_eq_X_mul_restrict`,
  `Matrix.isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian`,
  `Matrix.exists_pos_stationary_and_isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian`.
* `Matrix.directedCycle3_scaled_laplacian_witness`,
  `Matrix.zero_fin_two_not_isHurwitzStable_restrict_witness`.

## References

* Yemi Ojo, Khaled Laib, Ioannis Lestas, *On the synchronization of the Kuramoto-type model of
  oscillators with lossy couplings*, arXiv:2212.09634 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Shifted primitive matrix for scaled out-Laplacians -/

section ShiftedPrimitive

variable {V : Type*} [Fintype V]

/-- Explicit positive shift `1 + ∑ i, d i * A.outWeight i` exceeding every diagonal entry of
`Matrix.diagonal d * A.outLaplacian`. -/
def laplacianShift (A : Matrix V V ℝ) (d : V → ℝ) : ℝ :=
  1 + ∑ i, d i * A.outWeight i

/-- Definitional expansion of `Matrix.laplacianShift`. -/
theorem laplacianShift_def (A : Matrix V V ℝ) (d : V → ℝ) :
    laplacianShift A d = 1 + ∑ i, d i * A.outWeight i := rfl

/-- For a nonnegative weight matrix `A` and positive scaling `d`, `laplacianShift A d` is strictly
positive. -/
theorem laplacianShift_pos {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) : 0 < laplacianShift A d := by
  rw [laplacianShift_def]
  have hsum : 0 ≤ ∑ i, d i * A.outWeight i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (outWeight_nonneg hA i)
  linarith

variable [DecidableEq V]

private lemma outLaplacian_diag_nonneg {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix) (i : V) :
    0 ≤ A.outLaplacian i i := by
  rw [outLaplacian_diag, outWeight_def]
  have herase : (∑ j, A i j) - A i i = ∑ j ∈ Finset.univ.erase i, A i j :=
    (eq_sub_of_add_eq' (Finset.add_sum_erase _ _ (Finset.mem_univ i))).symm
  rw [herase]
  exact Finset.sum_nonneg fun j _ ↦ hA i j

/-- For a nonnegative weight matrix `A` and positive scaling `d`, `laplacianShift A d` strictly
dominates every diagonal entry `d i * A.outLaplacian i i`. -/
theorem mul_outLaplacian_diag_lt_laplacianShift {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) (i : V) :
    d i * A.outLaplacian i i < laplacianShift A d := by
  have hdiag_le : A.outLaplacian i i ≤ A.outWeight i := by
    rw [outLaplacian_diag]
    linarith [hA i i]
  have hterm : d i * A.outLaplacian i i ≤ d i * A.outWeight i :=
    mul_le_mul_of_nonneg_left hdiag_le (hd i).le
  have hle_sum : d i * A.outWeight i ≤ ∑ j, d j * A.outWeight j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hd j).le (outWeight_nonneg hA j))
      (Finset.mem_univ i)
  rw [laplacianShift_def]
  linarith

/-- On a nonempty finite vertex set, any shift `α` strictly exceeding all `d i * A.outLaplacian i i`
is strictly positive. -/
theorem pos_of_forall_mul_outLaplacian_diag_lt [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {d : V → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ}
    (hα : ∀ i, d i * A.outLaplacian i i < α) : 0 < α := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact lt_of_le_of_lt (mul_nonneg (hd i₀).le (outLaplacian_diag_nonneg hA i₀)) (hα i₀)

/-- The shifted scaled out-Laplacian `α • 1 - Matrix.diagonal d * A.outLaplacian` sends the
all-ones vector to `α • (fun _ ↦ 1)`. -/
theorem shiftedScaledOutLaplacian_mulVec_one (A : Matrix V V ℝ) (d : V → ℝ) (α : ℝ) :
    (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) *ᵥ (fun _ ↦ (1 : ℝ)) =
      α • (fun _ ↦ (1 : ℝ)) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, outLaplacian_mulVec_const, mulVec_zero,
    sub_zero]

/-- For a nonnegative weight matrix `A`, positive scaling `d`, and shift `α` with
`∀ i, d i * A.outLaplacian i i < α`, every diagonal entry of
`α • 1 - Matrix.diagonal d * A.outLaplacian` is strictly positive. -/
theorem shiftedScaledOutLaplacian_diag_pos {A : Matrix V V ℝ} {d : V → ℝ} {α : ℝ}
    (hα : ∀ i, d i * A.outLaplacian i i < α) (i : V) :
    0 < (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) i i := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.diagonal_mul]
  linarith [hα i]

/-- For `i ≠ j`, the `(i, j)` entry of `α • 1 - Matrix.diagonal d * A.outLaplacian` equals
`d i * A i j`. -/
theorem shiftedScaledOutLaplacian_apply_of_ne (A : Matrix V V ℝ) (d : V → ℝ) (α : ℝ)
    {i j : V} (hij : i ≠ j) :
    (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) i j = d i * A i j := by
  simp [hij, Matrix.diagonal_mul]

/-- For `i ≠ j` and positive scaling `d`, the off-diagonal entry of
`α • 1 - Matrix.diagonal d * A.outLaplacian` is strictly positive iff `0 < A i j`. -/
theorem shiftedScaledOutLaplacian_pos_iff_of_ne (A : Matrix V V ℝ) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) {i j : V} (hij : i ≠ j) :
    0 < (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) i j ↔ 0 < A i j := by
  rw [shiftedScaledOutLaplacian_apply_of_ne A d α hij]
  exact mul_pos_iff_of_pos_left (hd i)

/-- Every entry of `α • 1 - Matrix.diagonal d * A.outLaplacian` is nonnegative when `A` is
nonnegative, `d > 0`, and `∀ i, d i * A.outLaplacian i i < α`. -/
theorem shiftedScaledOutLaplacian_nonneg {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : ∀ i, d i * A.outLaplacian i i < α)
    (i j : V) : 0 ≤ (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) i j := by
  by_cases hij : i = j
  · subst hij
    exact (shiftedScaledOutLaplacian_diag_pos hα i).le
  · rw [shiftedScaledOutLaplacian_apply_of_ne A d α hij]
    exact mul_nonneg (hd i).le (hA i j)

/-- For a strongly connected weight matrix `A` and positive scaling `d`,
`α • 1 - Matrix.diagonal d * A.outLaplacian` is strongly connected. -/
theorem isStronglyConnected_shiftedScaledOutLaplacian {A : Matrix V V ℝ}
    (hA_sc : A.IsStronglyConnected) {d : V → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) :
    (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian).IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_ne_reflTransGen] at hA_sc ⊢
  have hrel :
      (fun x y ↦ x ≠ y ∧ 0 < (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian) x y) =
        fun x y ↦ x ≠ y ∧ 0 < A x y := by
    ext x y
    exact and_congr_right fun hxy ↦ shiftedScaledOutLaplacian_pos_iff_of_ne A hd α hxy
  rwa [hrel]

/-- **Primitivity of the shifted scaled out-Laplacian**: on a nonempty finite vertex set `V`, for a
strongly connected nonnegative weight matrix `A`, positive scaling `d`, and shift `α` satisfying
`∀ i, d i * A.outLaplacian i i < α`, the matrix `α • 1 - Matrix.diagonal d * A.outLaplacian` is
primitive. -/
theorem isPrimitive_shiftedScaledOutLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {α : ℝ} (hα : ∀ i, d i * A.outLaplacian i i < α) :
    (α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian).IsPrimitive := by
  set P := α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian
  have hP_nn : ∀ i j, 0 ≤ P i j := shiftedScaledOutLaplacian_nonneg hA_nn hd hα
  have hP_diag : ∀ i, 0 < P i i := shiftedScaledOutLaplacian_diag_pos hα
  obtain ⟨i₀⟩ := ‹Nonempty V›
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨hP_nn, 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one, Subsingleton.elim j i]
    exact hP_diag i
  · have hP_sc : P.supportDigraph.IsStronglyConnected :=
      isStronglyConnected_shiftedScaledOutLaplacian hA_sc hd α
    have hP_irr : P.IsIrreducible :=
      (isIrreducible_iff_isStronglyConnected_supportDigraph hP_nn).mpr hP_sc
    exact isPrimitive_of_isIrreducible_of_pos_diag hP_irr ⟨i₀, hP_diag i₀⟩

end ShiftedPrimitive

/-! ### 2. Positive left stationary eigenvector -/

section PositiveStationary

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Unique positive left stationary probability vector for scaled out-Laplacians**: for a
strongly connected nonnegative weight matrix `A` on a nonempty finite vertex set `V` and positive
scaling `d`, there exists a unique strictly positive probability vector `π : V → ℝ` with
`∑ i, π i = 1` and `π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`. -/
theorem existsUnique_pos_vecMul_diagonal_mul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃! π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 := by
  set α := laplacianShift A d
  have hα_pos : 0 < α := laplacianShift_pos hA_nn hd
  have hα_lt : ∀ i, d i * A.outLaplacian i i < α :=
    mul_outLaplacian_diag_lt_laplacianShift hA_nn hd
  set P := α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian
  have hP_prim : P.IsPrimitive := isPrimitive_shiftedScaledOutLaplacian hA_nn hA_sc hd hα_lt
  have hP_one : P *ᵥ (fun _ ↦ (1 : ℝ)) = α • (fun _ ↦ (1 : ℝ)) :=
    shiftedScaledOutLaplacian_mulVec_one A d α
  set Q := α⁻¹ • P
  have hQ_nn : ∀ i j, 0 ≤ Q i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hα_pos.le) (hP_prim.nonneg i j)
  have hQ_sto : Q ∈ rowStochastic ℝ V := by
    refine ⟨fun {i j} ↦ hQ_nn i j, ?_⟩
    change Q *ᵥ (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ))
    rw [smul_mulVec, hP_one, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
  have hQ_irr : Q.IsIrreducible := by
    obtain ⟨_, k, hk, hPk⟩ := hP_prim
    have hQ_prim : Q.IsPrimitive := by
      refine ⟨hQ_nn, k, hk, fun i j ↦ ?_⟩
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos (inv_pos.mpr hα_pos) k) (hPk i j)
    exact hQ_prim.isIrreducible
  have hequiv (π : V → ℝ) : π ᵥ* Q = π ↔ π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 := by
    constructor
    · intro hπQ
      have hπP : π ᵥ* P = α • π := by
        have h := congrArg (α • ·) hπQ
        simpa [Q, vecMul_smul, smul_smul, mul_inv_cancel₀ hα_pos.ne'] using h
      rw [vecMul_sub, vecMul_smul, vecMul_one] at hπP
      have hsub : α • π - π ᵥ* (Matrix.diagonal d * A.outLaplacian) = α • π - 0 := by
        rwa [sub_zero]
      exact sub_right_inj.mp hsub
    · intro hπL
      have hπP : π ᵥ* P = α • π := by
        simp [P, vecMul_sub, vecMul_smul, vecMul_one, hπL]
      rw [show Q = α⁻¹ • P from rfl, vecMul_smul, hπP, smul_smul, inv_mul_cancel₀ hα_pos.ne',
        one_smul]
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπQ⟩, huniq⟩ :=
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic hQ_sto hQ_irr
  exact ⟨π, ⟨hπ_pos, hπ_sum, (hequiv π).mp hπQ⟩, fun π' ⟨h1, h2, h3⟩ ↦
    huniq π' ⟨h1, h2, (hequiv π').mpr h3⟩⟩

/-- **Existence of a positive left stationary probability vector for scaled out-Laplacians**:
for a strongly connected nonnegative weight matrix `A` on a nonempty finite vertex set `V` and
positive scaling `d`, there exists `π : V → ℝ` with `∀ i, 0 < π i`, `∑ i, π i = 1`, and
`π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`. -/
theorem exists_pos_vecMul_diagonal_mul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 := by
  obtain ⟨π, hπ, _⟩ := existsUnique_pos_vecMul_diagonal_mul_outLaplacian_eq_zero hA_nn hA_sc hd
  exact ⟨π, hπ⟩

/-- **Unique positive left stationary probability vector for unscaled out-Laplacians**: for a
strongly connected nonnegative weight matrix `A` on a nonempty finite vertex set `V`, there exists
a unique strictly positive probability vector `π : V → ℝ` with `∑ i, π i = 1` and
`π ᵥ* A.outLaplacian = 0`. -/
theorem existsUnique_pos_vecMul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) :
    ∃! π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A.outLaplacian = 0 := by
  simpa [Matrix.diagonal_one] using
    existsUnique_pos_vecMul_diagonal_mul_outLaplacian_eq_zero hA_nn hA_sc
      (d := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)

/-- **Existence of a positive left stationary probability vector for unscaled out-Laplacians**:
for a strongly connected nonnegative weight matrix `A` on a nonempty finite vertex set `V`, there
exists `π : V → ℝ` with `∀ i, 0 < π i`, `∑ i, π i = 1`, and `π ᵥ* A.outLaplacian = 0`. -/
theorem exists_pos_vecMul_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A.outLaplacian = 0 := by
  obtain ⟨π, hπ, _⟩ := existsUnique_pos_vecMul_outLaplacian_eq_zero hA_nn hA_sc
  exact ⟨π, hπ⟩

end PositiveStationary

/-! ### 3. Kernel rigidity and strict left-half-plane spectrum -/

section SpectrumLHP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real right-kernel characterization for positively scaled out-Laplacians of strongly connected
nonnegative weight matrices. -/
theorem diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {v : V → ℝ} :
    (Matrix.diagonal d * A.outLaplacian) *ᵥ v = 0 ↔ ∀ i j, v i = v j := by
  rw [← outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc]
  simp only [← mulVec_mulVec, mulVec_diagonal, funext_iff, Pi.zero_apply, mul_eq_zero]
  exact forall_congr' fun i ↦ or_iff_right (hd i).ne'

/-- Constant-vector form of the real right-kernel characterization for positively scaled
out-Laplacians. -/
theorem diagonal_mul_outLaplacian_mulVec_eq_zero_iff_exists_const {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {v : V → ℝ} :
    (Matrix.diagonal d * A.outLaplacian) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by
  rw [diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ i j ↦ by simp [hc]⟩
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨0, funext fun i ↦ hE.elim i⟩
  · obtain ⟨i₀⟩ := hN
    exact ⟨v i₀, funext fun i ↦ h i i₀⟩

/-- Complex right-kernel characterization for positively scaled out-Laplacians of strongly
connected nonnegative weight matrices. -/
theorem map_diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {v : V → ℂ} :
    (Matrix.diagonal d * A.outLaplacian).map (algebraMap ℝ ℂ) *ᵥ v = 0 ↔ ∀ i j, v i = v j := by
  set M := Matrix.diagonal d * A.outLaplacian
  constructor
  · intro hv
    have hre : M *ᵥ (fun i ↦ (v i).re) = 0 := by
      ext i
      simpa [mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hv i)
    have him : M *ᵥ (fun i ↦ (v i).im) = 0 := by
      ext i
      simpa [mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun hv i)
    have hre_eq := (diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd).mp hre
    have him_eq := (diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd).mp him
    intro i j
    exact Complex.ext (hre_eq i j) (him_eq i j)
  · intro hv
    ext i
    have hre : (M *ᵥ (fun k ↦ (v k).re)) i = 0 := by
      have h0 := (diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd).mpr
        (fun a b ↦ congrArg Complex.re (hv a b))
      exact congrFun h0 i
    have him : (M *ᵥ (fun k ↦ (v k).im)) i = 0 := by
      have h0 := (diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd).mpr
        (fun a b ↦ congrArg Complex.im (hv a b))
      exact congrFun h0 i
    apply Complex.ext
    · simpa [mulVec, dotProduct, Complex.re_sum] using hre
    · simpa [mulVec, dotProduct, Complex.im_sum] using him

/-- Constant-vector form of the complex right-kernel characterization for positively scaled
out-Laplacians. -/
theorem map_diagonal_mul_outLaplacian_mulVec_eq_zero_iff_exists_const {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {v : V → ℂ} :
    (Matrix.diagonal d * A.outLaplacian).map (algebraMap ℝ ℂ) *ᵥ v = 0 ↔
      ∃ c : ℂ, v = fun _ ↦ c := by
  rw [map_diagonal_mul_outLaplacian_mulVec_eq_zero_iff_forall_eq hA_nn hA_sc hd]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ i j ↦ by simp [hc]⟩
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨0, funext fun i ↦ hE.elim i⟩
  · obtain ⟨i₀⟩ := hN
    exact ⟨v i₀, funext fun i ↦ h i i₀⟩

/-- **Strict left-half-plane nonzero spectrum (`mulVec` form)**: for a strongly connected
nonnegative weight matrix `A` on a nonempty finite vertex set `V` and positive scaling `d`, every
complex eigenvalue `z` of `-(Matrix.diagonal d * A.outLaplacian)` satisfies `z = 0 ∨ z.re < 0`. -/
theorem eq_zero_or_re_neg_of_neg_diagonal_mul_outLaplacian_mulVec [Nonempty V] {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d : V → ℝ}
    (hd : ∀ i, 0 < d i) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (hmv : (-(Matrix.diagonal d * A.outLaplacian)).map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    z = 0 ∨ z.re < 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    set α := laplacianShift A d
    have hα_lt : ∀ i, d i * A.outLaplacian i i < α :=
      mul_outLaplacian_diag_lt_laplacianShift hA_nn hd
    set P := α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian
    have hP_prim : P.IsPrimitive := isPrimitive_shiftedScaledOutLaplacian hA_nn hA_sc hd hα_lt
    have hP_one : P *ᵥ (fun _ ↦ (1 : ℝ)) = α • (fun _ ↦ (1 : ℝ)) :=
      shiftedScaledOutLaplacian_mulVec_one A d α
    have hPv : P.map ((↑) : ℝ → ℂ) *ᵥ v = ((α : ℂ) + z) • v := by
      have hPmap : P.map ((↑) : ℝ → ℂ) =
          (α : ℂ) • (1 : Matrix V V ℂ) +
            (-(Matrix.diagonal d * A.outLaplacian)).map (algebraMap ℝ ℂ) := by
        ext i j
        by_cases hij : i = j <;> simp [P, hij, sub_eq_add_neg]
      rw [hPmap, add_mulVec, smul_mulVec, one_mulVec, hmv, add_smul]
    have hne : (α : ℂ) + z ≠ (α : ℂ) := fun heq ↦ hz (by simpa using heq)
    have hnorm : ‖(α : ℂ) + z‖ < α :=
      hP_prim.norm_lt_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hP_one hv hPv hne
    have hre : α + z.re ≤ ‖(α : ℂ) + z‖ := by
      have h1 : ((α : ℂ) + z).re = α + z.re := by simp
      rw [← h1]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith

/-- **Strict left-half-plane nonzero spectrum (`charpoly` form)**: for a strongly connected
nonnegative weight matrix `A` on a nonempty finite vertex set `V` and positive scaling `d`, every
complex root `z` of `(-(Matrix.diagonal d * A.outLaplacian)).charpoly` satisfies
`z = 0 ∨ z.re < 0`. -/
theorem eq_zero_or_re_neg_of_aeval_charpoly_neg_diagonal_mul_outLaplacian [Nonempty V]
    {A : Matrix V V ℝ} (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) {z : ℂ}
    (hz : aeval z (-(Matrix.diagonal d * A.outLaplacian)).charpoly = 0) :
    z = 0 ∨ z.re < 0 := by
  set M := -(Matrix.diagonal d * A.outLaplacian)
  have hdet : (Matrix.scalar V z - M.map (algebraMap ℝ ℂ)).det = 0 := by
    have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rwa [haeval, Matrix.eval_charpoly] at hz
  obtain ⟨v, hv, hsub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hmv : M.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hsub
  exact eq_zero_or_re_neg_of_neg_diagonal_mul_outLaplacian_mulVec hA_nn hA_sc hd hv hmv

/-- `0` is a simple root of the characteristic polynomial of `-(Matrix.diagonal d * A.outLaplacian)`
for every strongly connected nonnegative weight matrix `A` on a nonempty finite vertex set `V` and
positive scaling `d`. -/
theorem rootMultiplicity_zero_charpoly_neg_diagonal_mul_outLaplacian [Nonempty V]
    {A : Matrix V V ℝ} (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (-(Matrix.diagonal d * A.outLaplacian)).charpoly.rootMultiplicity 0 = 1 := by
  set α := laplacianShift A d
  have hα_lt : ∀ i, d i * A.outLaplacian i i < α :=
    mul_outLaplacian_diag_lt_laplacianShift hA_nn hd
  set P := α • (1 : Matrix V V ℝ) - Matrix.diagonal d * A.outLaplacian
  have hP_irr : P.IsIrreducible :=
    (isPrimitive_shiftedScaledOutLaplacian hA_nn hA_sc hd hα_lt).isIrreducible
  have hP_one : P *ᵥ (fun _ ↦ (1 : ℝ)) = α • (fun _ ↦ (1 : ℝ)) :=
    shiftedScaledOutLaplacian_mulVec_one A d α
  have hmultP : P.charpoly.rootMultiplicity α = 1 :=
    hP_irr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hP_one
  have hM : -(Matrix.diagonal d * A.outLaplacian) = P - Matrix.scalar V α := by
    ext i j
    by_cases hij : i = j <;> simp [P, Matrix.scalar_apply, hij]
  have hcp : (-(Matrix.diagonal d * A.outLaplacian)).charpoly = P.charpoly.comp (X + C α) := by
    rw [hM, Matrix.charpoly_sub_scalar]
  rw [hcp]
  have hne : P.charpoly ≠ 0 := (Matrix.charpoly_monic P).ne_zero
  have hcomp_ne : P.charpoly.comp (X + C α) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p ↦ p.comp (X - C α)) h0
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
    exact hne h1
  have hdvd_iff (k : ℕ) : (X - C (0 : ℝ)) ^ k ∣ P.charpoly.comp (X + C α) ↔
      (X - C α) ^ k ∣ P.charpoly := by
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X - C α), ?_⟩
      have h1 := congrArg (fun p ↦ p.comp (X - C α)) hq
      simpa [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp] using h1
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X + C α), ?_⟩
      have h1 := congrArg (fun p ↦ p.comp (X + C α)) hq
      simpa [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp, add_sub_cancel_right]
        using h1
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hcomp_ne, hdvd_iff]
    exact (Polynomial.rootMultiplicity_le_iff hne α 1).mp hmultP.le
  · rw [Polynomial.le_rootMultiplicity_iff hcomp_ne, hdvd_iff]
    exact (Polynomial.le_rootMultiplicity_iff hne).mp hmultP.ge

end SpectrumLHP

/-! ### 4. Canonical invariant splitting and transverse Hurwitz stability -/

section InvariantSplitting

variable {V : Type*} [Fintype V]

/-- The transverse hyperplane `{x : V → ℝ | π ⬝ᵥ x = 0}` orthogonal to a weight vector `π : V → ℝ`.
-/
def dotProductKer (π : V → ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | π ⬝ᵥ x = 0}
  add_mem' {a b} ha hb := by
    change π ⬝ᵥ (a + b) = 0
    rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := dotProduct_zero π
  smul_mem' c {x} hx := by
    change π ⬝ᵥ (c • x) = 0
    rw [dotProduct_smul, hx, smul_zero]

/-- Definitional expansion of the carrier of `Matrix.dotProductKer`. -/
theorem dotProductKer_def (π : V → ℝ) :
    (dotProductKer π : Set (V → ℝ)) = {x : V → ℝ | π ⬝ᵥ x = 0} := rfl

/-- Membership in `Matrix.dotProductKer π` is equivalent to `π ⬝ᵥ x = 0`. -/
@[simp, grind =]
theorem mem_dotProductKer_iff (π x : V → ℝ) : x ∈ dotProductKer π ↔ π ⬝ᵥ x = 0 := Iff.rfl

/-- Canonical linear equivalence `(V → ℝ) ≃ₗ[ℝ] ℝ × dotProductKer π` decomposing any vector into
its `π`-weighted consensus component and transverse residual when `∑ i, π i = 1`. -/
noncomputable def consensusSplitLinearEquiv (π : V → ℝ) (hπ : ∑ i, π i = 1) :
    (V → ℝ) ≃ₗ[ℝ] ℝ × dotProductKer π where
  toFun x := (π ⬝ᵥ x, ⟨x - (π ⬝ᵥ x) • (fun _ ↦ (1 : ℝ)), by
    rw [mem_dotProductKer_iff, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdot1 : π ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by simpa [dotProduct] using hπ
    rw [hdot1, mul_one, sub_self]⟩)
  invFun p := p.1 • (fun _ ↦ (1 : ℝ)) + p.2.val
  map_add' x y := by
    ext
    · exact dotProduct_add π x y
    · simp only [Prod.snd_add, Submodule.coe_add, dotProduct_add, add_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      ring
  map_smul' c x := by
    ext
    · simp [dotProduct_smul]
    · simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, dotProduct_smul, smul_eq_mul,
        Pi.smul_apply, Pi.sub_apply, mul_one]
      ring
  left_inv x := by
    ext i
    simp
  right_inv p := by
    rcases p with ⟨c, ⟨w, hw⟩⟩
    have hdot1 : π ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by simpa [dotProduct] using hπ
    have hdot : π ⬝ᵥ (c • (fun _ ↦ (1 : ℝ)) + w) = c := by
      rw [dotProduct_add, dotProduct_smul, hdot1, smul_eq_mul, mul_one,
        (mem_dotProductKer_iff π w).mp hw, add_zero]
    ext
    · exact hdot
    · simp [hdot]

/-- **Canonical consensus splitting**: for `π : V → ℝ` with `∑ i, π i = 1`, the continuous linear
equivalence `(V → ℝ) ≃L[ℝ] ℝ × dotProductKer π` mapping
`x ↦ (π ⬝ᵥ x, ⟨x - (π ⬝ᵥ x) • (fun _ ↦ 1), _⟩)` with inverse `(c, w) ↦ c • (fun _ ↦ 1) + w.1`. -/
noncomputable def consensusSplitEquiv (π : V → ℝ) (hπ : ∑ i, π i = 1) :
    (V → ℝ) ≃L[ℝ] ℝ × dotProductKer π :=
  (consensusSplitLinearEquiv π hπ).toContinuousLinearEquiv

/-- Forward formula for `Matrix.consensusSplitEquiv`. -/
@[simp]
theorem consensusSplitEquiv_apply (π : V → ℝ) (hπ : ∑ i, π i = 1) (x : V → ℝ) :
    consensusSplitEquiv π hπ x =
      (π ⬝ᵥ x, ⟨x - (π ⬝ᵥ x) • (fun _ ↦ (1 : ℝ)), by
        rw [mem_dotProductKer_iff, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hdot1 : π ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by simpa [dotProduct] using hπ
        rw [hdot1, mul_one, sub_self]⟩) := rfl

/-- Inverse formula for `Matrix.consensusSplitEquiv`. -/
@[simp]
theorem consensusSplitEquiv_symm_apply (π : V → ℝ) (hπ : ∑ i, π i = 1)
    (p : ℝ × dotProductKer π) :
    (consensusSplitEquiv π hπ).symm p = p.1 • (fun _ ↦ (1 : ℝ)) + p.2.val := rfl

variable [DecidableEq V]

/-- If `π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`, then the transverse hyperplane
`dotProductKer π` is invariant under `(-(Matrix.diagonal d * A.outLaplacian)).mulVecLin`. -/
theorem mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian {A : Matrix V V ℝ} {d π : V → ℝ}
    (hπL : π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0) :
    ∀ x ∈ dotProductKer π,
      LinearMap.toContinuousLinearMap (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin x ∈
        dotProductKer π := by
  intro x _
  rw [mem_dotProductKer_iff]
  change π ⬝ᵥ ((-(Matrix.diagonal d * A.outLaplacian)) *ᵥ x) = 0
  rw [dotProduct_mulVec, vecMul_neg, hπL, neg_zero, zero_dotProduct]

/-- **Block conjugation identity**: when `∑ i, π i = 1` and
`π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`, `consensusSplitEquiv π hπ` conjugates
`T = (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin.toContinuousLinearMap` to `0 × T_W`, where
`T_W` is the restriction of `T` to `dotProductKer π`. -/
theorem consensusSplitEquiv_conj_neg_diagonal_mul_outLaplacian {A : Matrix V V ℝ} {d π : V → ℝ}
    (hπ_sum : ∑ i, π i = 1) (hπL : π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0)
    (c : ℝ) (w : dotProductKer π) :
    let T := LinearMap.toContinuousLinearMap (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin
    let hW := mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL
    consensusSplitEquiv π hπ_sum (T ((consensusSplitEquiv π hπ_sum).symm (c, w))) =
      (0, T.restrict hW w) := by
  intro T hW
  have hTc : T (c • (fun _ ↦ (1 : ℝ))) = 0 := by
    change (-(Matrix.diagonal d * A.outLaplacian)) *ᵥ (c • (fun _ ↦ (1 : ℝ))) = 0
    rw [mulVec_smul, neg_mulVec, ← mulVec_mulVec, outLaplacian_mulVec_const, mulVec_zero, neg_zero,
      smul_zero]
  have hTapply : T ((consensusSplitEquiv π hπ_sum).symm (c, w)) = T w.val := by
    rw [consensusSplitEquiv_symm_apply, map_add, hTc, zero_add]
  have hdot0 : π ⬝ᵥ T w.val = 0 := (mem_dotProductKer_iff π (T w.val)).mp (hW w.val w.property)
  rw [hTapply, consensusSplitEquiv_apply]
  ext
  · exact hdot0
  · simp [hdot0, ContinuousLinearMap.coe_restrict_apply]

/-- **Characteristic polynomial factorization**: for `∑ i, π i = 1` and
`π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`, the characteristic polynomial of
`-(Matrix.diagonal d * A.outLaplacian)` factors as `X * charpoly (T.restrict hW)`. -/
theorem charpoly_neg_diagonal_mul_outLaplacian_eq_X_mul_restrict {A : Matrix V V ℝ} {d π : V → ℝ}
    (hπ_sum : ∑ i, π i = 1) (hπL : π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0) :
    let T := LinearMap.toContinuousLinearMap (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin
    let hW := mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL
    (-(Matrix.diagonal d * A.outLaplacian)).charpoly =
      X * ((T.restrict hW : dotProductKer π →L[ℝ] dotProductKer π) :
        dotProductKer π →ₗ[ℝ] dotProductKer π).charpoly := by
  intro T hW
  set e := consensusSplitEquiv π hπ_sum
  set T_W := T.restrict hW
  have hconj_eq :
      ((e : (V → ℝ) →L[ℝ] ℝ × dotProductKer π).comp
        (T.comp (e.symm : ℝ × dotProductKer π →L[ℝ] (V → ℝ))) :
        ℝ × dotProductKer π →L[ℝ] ℝ × dotProductKer π).toLinearMap =
      LinearMap.prodMap (0 : ℝ →ₗ[ℝ] ℝ) (T_W : dotProductKer π →ₗ[ℝ] dotProductKer π) :=
    LinearMap.ext fun ⟨c, w⟩ ↦
      consensusSplitEquiv_conj_neg_diagonal_mul_outLaplacian hπ_sum hπL c w
  have hcp := ContinuousLinearMap.charpoly_conj e T
  rw [Matrix.charpoly_toContinuousLinearMap_mulVecLin] at hcp
  rw [← hcp, hconj_eq, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero, Module.finrank_self,
    pow_one]

/-- **Transverse Hurwitz stability**: for a strongly connected nonnegative weight matrix `A` on a
nonempty finite vertex set `V`, positive scaling `d`, and any `π : V → ℝ` satisfying
`∑ i, π i = 1` and `π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0`, the restriction of
`(-(Matrix.diagonal d * A.outLaplacian)).mulVecLin.toContinuousLinearMap` to `dotProductKer π` is
Hurwitz stable. -/
theorem isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA_nn : A.IsNonnegWeightMatrix) (hA_sc : A.IsStronglyConnected) {d π : V → ℝ}
    (hd : ∀ i, 0 < d i) (hπ_sum : ∑ i, π i = 1)
    (hπL : π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0) :
    let T := LinearMap.toContinuousLinearMap (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin
    let hW := mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL
    (T.restrict hW).IsHurwitzStable := by
  intro T hW
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  set p := ((T.restrict hW : dotProductKer π →L[ℝ] dotProductKer π) :
    dotProductKer π →ₗ[ℝ] dotProductKer π).charpoly
  have hfac : (-(Matrix.diagonal d * A.outLaplacian)).charpoly = X * p :=
    charpoly_neg_diagonal_mul_outLaplacian_eq_X_mul_restrict hπ_sum hπL
  have hM_root : aeval z (-(Matrix.diagonal d * A.outLaplacian)).charpoly = 0 := by
    rw [hfac, map_mul, hz, mul_zero]
  rcases eq_zero_or_re_neg_of_aeval_charpoly_neg_diagonal_mul_outLaplacian hA_nn hA_sc hd hM_root
    with rfl | hneg
  · exfalso
    have hp0 : p.coeff 0 = 0 := by
      have h0 : (p.coeff 0 : ℂ) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hz
      exact Complex.ofReal_eq_zero.mp h0
    have hXdvd : X ∣ p := Polynomial.X_dvd_iff.mpr hp0
    have hX2dvd : (X - C (0 : ℝ)) ^ 2 ∣ (-(Matrix.diagonal d * A.outLaplacian)).charpoly := by
      obtain ⟨q, hq⟩ := hXdvd
      refine ⟨q, ?_⟩
      rw [hfac, hq]
      simp [sq, mul_assoc]
    have hmult := rootMultiplicity_zero_charpoly_neg_diagonal_mul_outLaplacian hA_nn hA_sc hd
    have hne : (-(Matrix.diagonal d * A.outLaplacian)).charpoly ≠ 0 :=
      (Matrix.charpoly_monic _).ne_zero
    exact (Polynomial.rootMultiplicity_le_iff hne 0 1).mp hmult.le hX2dvd
  · exact hneg

/-- **Headline spectral-stability theorem for scaled digraph out-Laplacians**: for any strongly
connected nonnegative weight matrix `A` on a nonempty finite vertex set `V` and positive diagonal
scaling `d`, there exists a strictly positive probability vector `π : V → ℝ` with `∑ i, π i = 1`
and `π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0` such that `dotProductKer π` is invariant under
`T = (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin.toContinuousLinearMap` and the restriction
of `T` to `dotProductKer π` is Hurwitz stable. -/
theorem exists_pos_stationary_and_isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian
    [Nonempty V] {A : Matrix V V ℝ} (hA_nn : A.IsNonnegWeightMatrix)
    (hA_sc : A.IsStronglyConnected) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 ∧
      ∃ hW : ∀ x ∈ dotProductKer π,
        LinearMap.toContinuousLinearMap (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin x ∈
          dotProductKer π,
        ((LinearMap.toContinuousLinearMap
          (-(Matrix.diagonal d * A.outLaplacian)).mulVecLin).restrict hW).IsHurwitzStable := by
  obtain ⟨π, hπ_pos, hπ_sum, hπL⟩ :=
    exists_pos_vecMul_diagonal_mul_outLaplacian_eq_zero hA_nn hA_sc hd
  exact ⟨π, hπ_pos, hπ_sum, hπL, mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL,
    isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian hA_nn hA_sc hd hπ_sum hπL⟩

end InvariantSplitting

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: the asymmetric directed 3-cycle `directedCycle3` with non-uniform
positive diagonal scaling `d = ![1, 2, 3]` yields a nonsymmetric scaled generator
`-(Matrix.diagonal d * directedCycle3.outLaplacian)` admitting the explicit strictly positive
stationary probability vector `π = ![6 / 11, 3 / 11, 2 / 11]` on whose transverse hyperplane
`dotProductKer π` the restricted operator is Hurwitz stable. -/
theorem directedCycle3_scaled_laplacian_witness :
    let d : Fin 3 → ℝ := ![1, 2, 3]
    let π : Fin 3 → ℝ := ![6 / 11, 3 / 11, 2 / 11]
    let M : Matrix (Fin 3) (Fin 3) ℝ := -(Matrix.diagonal d * directedCycle3.outLaplacian)
    ¬ M.IsSymm ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      π ᵥ* (Matrix.diagonal d * directedCycle3.outLaplacian) = 0 ∧
      ∃ hW : ∀ x ∈ dotProductKer π, LinearMap.toContinuousLinearMap M.mulVecLin x ∈ dotProductKer π,
        ((LinearMap.toContinuousLinearMap M.mulVecLin).restrict hW).IsHurwitzStable := by
  intro d π M
  have hprops := directedCycle3_properties
  have hnn : directedCycle3.IsNonnegWeightMatrix := hprops.1
  have hsc : directedCycle3.IsStronglyConnected := hprops.2.2.1
  have hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ by fin_cases i <;> norm_num [π]
  have hπ_sum : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_three]
  have hπL : π ᵥ* (Matrix.diagonal d * directedCycle3.outLaplacian) = 0 := by
    ext j
    fin_cases j <;>
      simp [vecMul, dotProduct, Fin.sum_univ_three, d, π, Matrix.diagonal_mul,
        outLaplacian_apply, outWeight_def] <;>
      norm_num
  have hnsym : ¬ M.IsSymm := fun h ↦ by
    have h01 : M 1 0 = M 0 1 := h.apply 0 1
    simp [M, d, Matrix.diagonal_mul, outLaplacian_apply] at h01
  exact ⟨hnsym, hd, hπ_pos, hπ_sum, hπL,
    mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL,
    isHurwitzStable_restrict_neg_diagonal_mul_outLaplacian hnn hsc hd hπ_sum hπL⟩

/-- Negative sharpness witness on `Fin 2`: without strong connectivity, the zero weight matrix `0`
with scaling `d = ![1, 1]` and positive probability vector `π = ![1 / 2, 1 / 2]` satisfies
`π ᵥ* (Matrix.diagonal d * (0 : Matrix (Fin 2) (Fin 2) ℝ).outLaplacian) = 0`, yet the restriction
of `-(Matrix.diagonal d * (0 : Matrix (Fin 2) (Fin 2) ℝ).outLaplacian)` to `dotProductKer π` is
not Hurwitz stable because `0` is an eigenvalue on the nontrivial transverse hyperplane. -/
theorem zero_fin_two_not_isHurwitzStable_restrict_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let d : Fin 2 → ℝ := ![1, 1]
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := -(Matrix.diagonal d * A.outLaplacian)
    A.IsNonnegWeightMatrix ∧ ¬ A.IsStronglyConnected ∧
      (∀ i, 0 < d i) ∧ (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 ∧
      ∃ hW : ∀ x ∈ dotProductKer π, LinearMap.toContinuousLinearMap M.mulVecLin x ∈ dotProductKer π,
        ¬ ((LinearMap.toContinuousLinearMap M.mulVecLin).restrict hW).IsHurwitzStable := by
  intro A d π M
  have hnn : A.IsNonnegWeightMatrix := isNonnegWeightMatrix_zero
  have hnsc : ¬ A.IsStronglyConnected := fun hsc ↦ by
    have h01 := hsc 0 1
    rw [show A.supportDigraph = ⊥ from supportDigraph_zero] at h01
    cases Relation.reflTransGen_iff_eq_or_transGen.mp h01 with
    | inl h => exact absurd h (by decide)
    | inr h =>
      obtain ⟨_, hadj, _⟩ := Relation.TransGen.head'_iff.mp h
      exact hadj
  have hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ by fin_cases i <;> norm_num [π]
  have hπ_sum : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  have hM0 : M = 0 := by simp [M, A]
  have hπL : π ᵥ* (Matrix.diagonal d * A.outLaplacian) = 0 := by simp [A]
  have hW := mapsTo_dotProductKer_neg_diagonal_mul_outLaplacian hπL
  refine ⟨hnn, hnsc, hd, hπ_pos, hπ_sum, hπL, hW, fun hHurw ↦ ?_⟩
  have hnt : Nontrivial (dotProductKer π) := by
    refine ⟨⟨![1, -1], ?_⟩, 0, ?_⟩
    · rw [mem_dotProductKer_iff, dotProduct, Fin.sum_univ_two]
      norm_num [π]
    · intro heq
      have h0 := congrFun (congrArg Subtype.val heq) 0
      norm_num at h0
  have hR0 : ((LinearMap.toContinuousLinearMap M.mulVecLin).restrict hW :
      dotProductKer π →ₗ[ℝ] dotProductKer π) = 0 := by
    ext ⟨x, hx⟩ i
    simp [hM0]
  have hroot0 : aeval (0 : ℂ) ((LinearMap.toContinuousLinearMap M.mulVecLin).restrict hW :
      dotProductKer π →ₗ[ℝ] dotProductKer π).charpoly = 0 := by
    rw [hR0, LinearMap.charpoly_zero, map_pow, aeval_X,
      zero_pow (Module.finrank_pos (R := ℝ) (M := dotProductKer π)).ne']
  have hlt := ContinuousLinearMap.isHurwitzStable_iff.mp hHurw 0 hroot0
  norm_num at hlt

end Witnesses

end Matrix
