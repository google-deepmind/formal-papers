module

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hollow Canonical QUBO Forms and Positive-Orientation Bipolar Ising Reductions

Domain-agnostic optimization theory for reducing arbitrary Quadratic Unconstrained Binary
Optimization (QUBO) instances to symmetric hollow canonical form (`Mᵀ = M` and `diag(M) = 0`),
positive scalar rescaling invariance, and the positive-orientation (`+1 ↦ 1`, `-1 ↦ 0`) bipolar
Ising spin transformation and Hamiltonian reduction, proved under standard Lean axioms.

## Main declarations

- **Diagonal/off-diagonal binary decomposition and hollow matrices**:
  `dotProduct_mulVec_eq_sum_offDiag_add_diag`, `IsHollowMat`, `isHollowMat_def`,
  `isHollowMat_iff`, `IsHollowMat.diag_zero`, `isHollowMat_zero`, `IsHollowMat.add`,
  `IsHollowMat.neg`, `IsHollowMat.smul`.
- **Hollow symmetrization and QUBO canonicalization**:
  `hollowSymmMat`, `hollowSymmMat_def`, `hollowSymmMat_apply`, `hollowSymmMat_apply_self`,
  `hollowSymmMat_apply_of_ne`, `hollowLinVec`, `hollowLinVec_def`, `hollowLinVec_apply`,
  `isSymm_hollowSymmMat`, `isHollowMat_hollowSymmMat`, `hollowSymmMat_eq_self`,
  `dotProduct_mulVec_sub_eq_hollowSymmMat`, `dotProduct_mulVec_eq_hollowSymmMat_sub_diag`,
  `quboObj_hollowSymmMat`, `isQUBOMinSol_hollowSymmMat_iff`, `quboObj_smul`,
  `isQUBOMinSol_smul_iff`.
- **Positive-orientation bipolar Ising bijection, support, and Hamiltonian**:
  `bipolarToBinary`, `bipolarToBinary_def`, `bipolarToBinary_apply`, `binaryToBipolar`,
  `binaryToBipolar_def`, `binaryToBipolar_apply`, `binaryToBipolar_bipolarToBinary`,
  `bipolarToBinary_binaryToBipolar`, `bipolarBinaryEquiv`, `bipolarBinaryEquiv_apply`,
  `bipolarBinaryEquiv_symm_apply`, `bipolarToBinary_eq_isingToBinary_neg`,
  `isBinaryVec_bipolarToBinary_iff`, `isIsingSpinVec_binaryToBipolar_iff`, `bipolarSupport`,
  `bipolarSupport_def`, `mem_bipolarSupport_iff`, `bipolarSupport_eq_filter_bipolarToBinary`,
  `dotProduct_bipolarToBinary_eq_sum_bipolarSupport`, `isingObj`, `isingObj_def`,
  `isingObj_apply`, `IsIsingMinSol`, `isIsingMinSol_def`, `isIsingMinSol_iff`,
  `IsIsingMinSol.isIsingSpinVec`, `IsIsingMinSol.le_of_isIsingSpinVec`, `exists_isIsingMinSol`,
  `isingObj_eq_hollowSymmMat_add_trace`, `isIsingMinSol_hollowSymmMat_iff`, `isingObj_smul`,
  `isIsingMinSol_smul_iff`.
- **QUBO-to-Ising reduction and statistical-mechanics Hamiltonian bridge**:
  `quboToIsingMat`, `quboToIsingMat_def`, `quboToIsingMat_apply`, `quboToIsingVec`,
  `quboToIsingVec_def`, `quboToIsingVec_apply`, `dotProduct_mulVec_one_comm`,
  `qubo_bipolarToBinary_eq_isingObj_add_const`, `isIsingMinSol_quboToIsing_iff`,
  `quboToIsingVec_hollowSymmMat`, `quboToIsingMat_hollowSymmMat`, `isingHamiltonian_eq_isingObj`,
  `exists_hollowSymmMat_ising_fin_two_witness`.

## References

* David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem, Rafet Sifa, *Solving Subset
  Sum Problems using Quantum Inspired Optimization Algorithms with Applications in Auditing and
  Financial Data Analysis*, arXiv:2211.02653 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization.Qubo

/-! ### Diagonal/off-diagonal decomposition and hollow matrices -/

section HollowMatrix

/-- On any binary vector `z ∈ {0, 1}^ι`, the quadratic form `zᵀ P z` decomposes into the sum of
strictly off-diagonal products `P i j * z i * z j` (`j ≠ i`) plus the linear diagonal sum
`∑ i, P i i * z i` via `z i ^ 2 = z i`. -/
theorem dotProduct_mulVec_eq_sum_offDiag_add_diag {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (P : Matrix ι ι R) {z : ι → R} (hz : PaperLib.UnitCommitment.IsBinaryVec z) :
    z ⬝ᵥ P *ᵥ z = (∑ i, ∑ j ∈ Finset.univ.erase i, P i j * z i * z j) + ∑ i, P i i * z i := by
  have hquad : z ⬝ᵥ P *ᵥ z = ∑ i, ∑ j, P i j * z i * z j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow := Finset.add_sum_erase Finset.univ (fun j ↦ P i j * z i * z j) (Finset.mem_univ i)
  have hdiag : P i i * z i * z i = P i i * z i := by
    calc
      P i i * z i * z i = P i i * z i ^ 2 := by ring
      _ = P i i * z i := by rw [hz.sq_eq i]
  rw [← hrow, hdiag, add_comm]

/-- A square matrix `M : Matrix ι ι R` is hollow if all of its diagonal entries vanish. -/
@[expose] def IsHollowMat {ι R : Type*} [Zero R] (M : Matrix ι ι R) : Prop := ∀ i, M i i = 0

/-- Definitional unfolding of `IsHollowMat`. -/
theorem isHollowMat_def {ι R : Type*} [Zero R] (M : Matrix ι ι R) :
    IsHollowMat M = (∀ i, M i i = 0) := rfl

/-- Characterization of `IsHollowMat M` as vanishing of every diagonal entry `M i i`. -/
@[simp, grind =] theorem isHollowMat_iff {ι R : Type*} [Zero R] (M : Matrix ι ι R) :
    IsHollowMat M ↔ ∀ i, M i i = 0 := Iff.rfl

/-- Every diagonal entry of a hollow matrix is `0`. -/
theorem IsHollowMat.diag_zero {ι R : Type*} [Zero R] {M : Matrix ι ι R}
    (h : IsHollowMat M) (i : ι) : M i i = 0 := h i

/-- The zero matrix is hollow. -/
theorem isHollowMat_zero {ι R : Type*} [Zero R] : IsHollowMat (0 : Matrix ι ι R) := fun _ ↦ rfl

/-- The sum of two hollow matrices is hollow. -/
theorem IsHollowMat.add {ι R : Type*} [AddZeroClass R] {M N : Matrix ι ι R}
    (hM : IsHollowMat M) (hN : IsHollowMat N) : IsHollowMat (M + N) := fun i ↦ by
  simp [hM.diag_zero i, hN.diag_zero i]

/-- The negation of a hollow matrix is hollow. -/
theorem IsHollowMat.neg {ι R : Type*} [SubtractionMonoid R] {M : Matrix ι ι R}
    (hM : IsHollowMat M) : IsHollowMat (-M) := fun i ↦ by
  simp [hM.diag_zero i]

/-- Any scalar multiple of a hollow matrix is hollow. -/
theorem IsHollowMat.smul {ι R S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {M : Matrix ι ι R} (hM : IsHollowMat M) : IsHollowMat (c • M) := fun i ↦ by
  simp [hM.diag_zero i]

end HollowMatrix

/-! ### Hollow symmetrization and QUBO canonicalization -/

section HollowSymm

/-- Hollow symmetrization of a real matrix `M`, zeroing the diagonal and replacing off-diagonal
entries `(i, j)` (`i ≠ j`) by `(M i j + M j i) / 2`. -/
@[expose] noncomputable def hollowSymmMat {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (i = j) (Classical.propDecidable (i = j)) 0 ((M i j + M j i) / 2)

/-- Definitional unfolding of `hollowSymmMat`. -/
theorem hollowSymmMat_def {ι : Type*} (M : Matrix ι ι ℝ) :
    hollowSymmMat M =
      Matrix.of fun i j ↦
        @ite ℝ (i = j) (Classical.propDecidable (i = j)) 0 ((M i j + M j i) / 2) :=
  rfl

/-- Entrywise evaluation of `hollowSymmMat M`. -/
@[simp, grind =] theorem hollowSymmMat_apply {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    hollowSymmMat M i j =
      @ite ℝ (i = j) (Classical.propDecidable (i = j)) 0 ((M i j + M j i) / 2) := rfl

/-- Diagonal entries of `hollowSymmMat M` vanish identically. -/
theorem hollowSymmMat_apply_self {ι : Type*} (M : Matrix ι ι ℝ) (i : ι) :
    hollowSymmMat M i i = 0 := by
  rw [hollowSymmMat_apply]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Off-diagonal entries (`i ≠ j`) of `hollowSymmMat M` equal `(M i j + M j i) / 2`. -/
theorem hollowSymmMat_apply_of_ne {ι : Type*} (M : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    hollowSymmMat M i j = (M i j + M j i) / 2 := by
  rw [hollowSymmMat_apply]
  split_ifs with h
  · exact absurd h hij
  · rfl

/-- Linear coefficient adjustment `i ↦ p i - M i i` when absorbing the diagonal of `M` into a
subtracted linear QUBO term. -/
@[expose] def hollowLinVec {ι : Type*} (M : Matrix ι ι ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i - M i i

/-- Definitional unfolding of `hollowLinVec`. -/
theorem hollowLinVec_def {ι : Type*} (M : Matrix ι ι ℝ) (p : ι → ℝ) :
    hollowLinVec M p = fun i ↦ p i - M i i := rfl

/-- Coordinatewise evaluation of `hollowLinVec M p`. -/
@[simp, grind =] theorem hollowLinVec_apply {ι : Type*} (M : Matrix ι ι ℝ) (p : ι → ℝ) (i : ι) :
    hollowLinVec M p i = p i - M i i := rfl

/-- `hollowSymmMat M` is always symmetric. -/
theorem isSymm_hollowSymmMat {ι : Type*} (M : Matrix ι ι ℝ) : (hollowSymmMat M).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [hollowSymmMat_apply_of_ne M hij, hollowSymmMat_apply_of_ne M (Ne.symm hij)]
    ring

/-- `hollowSymmMat M` is always hollow. -/
theorem isHollowMat_hollowSymmMat {ι : Type*} (M : Matrix ι ι ℝ) :
    IsHollowMat (hollowSymmMat M) :=
  (isHollowMat_iff _).mpr fun i ↦ hollowSymmMat_apply_self M i

/-- A matrix `M` is fixed by `hollowSymmMat` whenever `M` is both symmetric and hollow. -/
theorem hollowSymmMat_eq_self {ι : Type*} {M : Matrix ι ι ℝ}
    (hSymm : M.IsSymm) (hHol : IsHollowMat M) : hollowSymmMat M = M := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [hollowSymmMat_apply_self, hHol.diag_zero i]
  · rw [hollowSymmMat_apply_of_ne M hij]
    have hji : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm i) j
    rw [hji]
    ring

/-- On any real vector `z`, subtracting the diagonal quadratic sum `∑ i, M i i * z i ^ 2` from
`zᵀ M z` yields `zᵀ (hollowSymmMat M) z`. -/
theorem dotProduct_mulVec_sub_eq_hollowSymmMat {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ M *ᵥ z - ∑ i, M i i * z i ^ 2 = z ⬝ᵥ hollowSymmMat M *ᵥ z := by
  classical
  have h1 : z ⬝ᵥ M *ᵥ z = ∑ i, ∑ j, M i j * z i * z j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : z ⬝ᵥ hollowSymmMat M *ᵥ z = ∑ i, ∑ j, hollowSymmMat M i j * z i * z j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiag :
      ∑ i, ∑ j, hollowSymmMat M i j * z i * z j =
        (∑ i, ∑ j, ((M i j + M j i) / 2) * z i * z j) - ∑ i, M i i * z i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr1 := Finset.add_sum_erase Finset.univ
      (fun j ↦ hollowSymmMat M i j * z i * z j) (Finset.mem_univ i)
    have hr2 := Finset.add_sum_erase Finset.univ
      (fun j ↦ ((M i j + M j i) / 2) * z i * z j) (Finset.mem_univ i)
    have hoff :
        ∑ j ∈ Finset.univ.erase i, hollowSymmMat M i j * z i * z j =
          ∑ j ∈ Finset.univ.erase i, ((M i j + M j i) / 2) * z i * z j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hollowSymmMat_apply_of_ne M (Finset.ne_of_mem_erase hj).symm]
    have hd1 : hollowSymmMat M i i * z i * z i = 0 := by simp
    have hd2 : ((M i i + M i i) / 2) * z i * z i = M i i * z i ^ 2 := by ring
    linarith
  have hcomm :
      ∑ i, ∑ j, ((M i j + M j i) / 2) * z i * z j = ∑ i, ∑ j, M i j * z i * z j := by
    have hsplit :
        ∑ i, ∑ j, ((M i j + M j i) / 2) * z i * z j =
          (1 / 2 : ℝ) * (∑ i, ∑ j, M i j * z i * z j) +
            (1 / 2 : ℝ) * (∑ i, ∑ j, M j i * z i * z j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i, ∑ j, M j i * z i * z j = ∑ i, ∑ j, M i j * z i * z j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap]
    ring
  rw [h1, h2, hdiag, hcomm]

/-- On any binary vector `z ∈ {0, 1}^ι`, `zᵀ M z` equals `zᵀ (hollowSymmMat M) z` minus the
diagonal linear form `hollowLinVec M 0 ⬝ᵥ z`. -/
theorem dotProduct_mulVec_eq_hollowSymmMat_sub_diag {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {z : ι → ℝ} (hz : PaperLib.UnitCommitment.IsBinaryVec z) :
    z ⬝ᵥ M *ᵥ z = z ⬝ᵥ hollowSymmMat M *ᵥ z - hollowLinVec M 0 ⬝ᵥ z := by
  have hsub := dotProduct_mulVec_sub_eq_hollowSymmMat M z
  have hsq : ∑ i, M i i * z i ^ 2 = ∑ i, M i i * z i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hz.sq_eq i]
  have hlin : hollowLinVec M 0 ⬝ᵥ z = -∑ i, M i i * z i := by
    simp only [dotProduct, hollowLinVec_apply, Pi.zero_apply, zero_sub, neg_mul,
      Finset.sum_neg_distrib]
  linarith

/-- On binary vectors `z ∈ {0, 1}^ι`, `quboObj M p c z` equals the symmetric hollow QUBO
objective `quboObj (hollowSymmMat M) (hollowLinVec (-M) p) c z`. -/
theorem quboObj_hollowSymmMat {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (p : ι → ℝ) (c : ℝ)
    {z : ι → ℝ} (hz : PaperLib.UnitCommitment.IsBinaryVec z) :
    quboObj M p c z = quboObj (hollowSymmMat M) (hollowLinVec (-M) p) c z := by
  have hquad := dotProduct_mulVec_eq_hollowSymmMat_sub_diag M hz
  have hlin : p ⬝ᵥ z - hollowLinVec M 0 ⬝ᵥ z = hollowLinVec (-M) p ⬝ᵥ z := by
    simp only [dotProduct, hollowLinVec_apply, Pi.zero_apply, zero_sub, Matrix.neg_apply,
      sub_neg_eq_add, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [quboObj_apply]
  linarith

/-- Binary minimizers of `(M, p, c)` coincide with binary minimizers of the symmetric hollow
canonical form `(hollowSymmMat M, hollowLinVec (-M) p, c)`. -/
theorem isQUBOMinSol_hollowSymmMat_iff {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (p : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    IsQUBOMinSol M p c z ↔ IsQUBOMinSol (hollowSymmMat M) (hollowLinVec (-M) p) c z := by
  simp only [isQUBOMinSol_iff]
  refine and_congr_right fun hz ↦ forall₂_congr fun z' hz' ↦ ?_
  rw [quboObj_hollowSymmMat M p c hz, quboObj_hollowSymmMat M p c hz']

/-- Scaling `(A, b, c)` by `α : ℝ` scales the QUBO objective by `α`. -/
theorem quboObj_smul {ι : Type*} [Fintype ι] (α : ℝ) (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (c : ℝ) (x : ι → ℝ) :
    quboObj (α • A) (α • b) (α • c) x = α * quboObj A b c x := by
  simp only [quboObj_apply, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Positive scalar rescaling (`0 < α`) preserves QUBO global minimizers. -/
theorem isQUBOMinSol_smul_iff {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    IsQUBOMinSol (α • A) (α • b) (α • c) z ↔ IsQUBOMinSol A b c z := by
  simp only [isQUBOMinSol_iff, quboObj_smul]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_of_pos_left hα

end HollowSymm

/-! ### Positive-orientation bipolar Ising bijection, support, and Hamiltonian -/

section BipolarIsing

/-- Positive-orientation affine map sending bipolar spins `s ∈ {-1, 1}^ι` to binary vectors via
`z i = (s i + 1) / 2` (`+1 ↦ 1`, `-1 ↦ 0`). -/
@[expose] noncomputable def bipolarToBinary {ι : Type*} (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ (s i + 1) / 2

/-- Definitional unfolding of `bipolarToBinary`. -/
theorem bipolarToBinary_def {ι : Type*} (s : ι → ℝ) :
    bipolarToBinary s = fun i ↦ (s i + 1) / 2 := rfl

/-- Coordinatewise evaluation of `bipolarToBinary s`. -/
@[simp, grind =] theorem bipolarToBinary_apply {ι : Type*} (s : ι → ℝ) (i : ι) :
    bipolarToBinary s i = (s i + 1) / 2 := rfl

/-- Positive-orientation affine map sending binary vectors `z ∈ {0, 1}^ι` to bipolar spins via
`s i = 2 * z i - 1` (`1 ↦ +1`, `0 ↦ -1`). -/
@[expose] def binaryToBipolar {ι : Type*} (z : ι → ℝ) : ι → ℝ := fun i ↦ 2 * z i - 1

/-- Definitional unfolding of `binaryToBipolar`. -/
theorem binaryToBipolar_def {ι : Type*} (z : ι → ℝ) :
    binaryToBipolar z = fun i ↦ 2 * z i - 1 := rfl

/-- Coordinatewise evaluation of `binaryToBipolar z`. -/
@[simp, grind =] theorem binaryToBipolar_apply {ι : Type*} (z : ι → ℝ) (i : ι) :
    binaryToBipolar z i = 2 * z i - 1 := rfl

/-- `binaryToBipolar` is left-inverse to `bipolarToBinary`. -/
@[simp] theorem binaryToBipolar_bipolarToBinary {ι : Type*} (s : ι → ℝ) :
    binaryToBipolar (bipolarToBinary s) = s := by
  ext i
  simp only [binaryToBipolar_apply, bipolarToBinary_apply]
  ring

/-- `bipolarToBinary` is left-inverse to `binaryToBipolar`. -/
@[simp] theorem bipolarToBinary_binaryToBipolar {ι : Type*} (z : ι → ℝ) :
    bipolarToBinary (binaryToBipolar z) = z := by
  ext i
  simp only [bipolarToBinary_apply, binaryToBipolar_apply]
  ring

/-- Explicit affine equivalence between bipolar spin space and binary space on `ℝ^ι` with
positive orientation (`+1 ↦ 1`, `-1 ↦ 0`). -/
@[expose] noncomputable def bipolarBinaryEquiv {ι : Type*} : (ι → ℝ) ≃ (ι → ℝ) where
  toFun := bipolarToBinary
  invFun := binaryToBipolar
  left_inv := binaryToBipolar_bipolarToBinary
  right_inv := bipolarToBinary_binaryToBipolar

/-- Forward application of `bipolarBinaryEquiv`. -/
@[simp, grind =] theorem bipolarBinaryEquiv_apply {ι : Type*} (s : ι → ℝ) :
    bipolarBinaryEquiv s = bipolarToBinary s := rfl

/-- Inverse application of `bipolarBinaryEquiv`. -/
@[simp, grind =] theorem bipolarBinaryEquiv_symm_apply {ι : Type*} (z : ι → ℝ) :
    bipolarBinaryEquiv.symm z = binaryToBipolar z := rfl

/-- Relation between positive-orientation `bipolarToBinary` and negative-orientation
`isingToBinary`: `bipolarToBinary s = isingToBinary (-s)`. -/
theorem bipolarToBinary_eq_isingToBinary_neg {ι : Type*} (s : ι → ℝ) :
    bipolarToBinary s = isingToBinary (-s) := by
  ext i
  simp only [bipolarToBinary_apply, isingToBinary_apply, Pi.neg_apply]
  ring

/-- `bipolarToBinary s` is a binary vector if and only if `s` is an Ising spin vector. -/
theorem isBinaryVec_bipolarToBinary_iff {ι : Type*} (s : ι → ℝ) :
    PaperLib.UnitCommitment.IsBinaryVec (bipolarToBinary s) ↔ IsIsingSpinVec s := by
  rw [bipolarToBinary_eq_isingToBinary_neg, isBinaryVec_isingToBinary_iff, isIsingSpinVec_iff,
    isIsingSpinVec_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg, or_comm]

/-- `binaryToBipolar z` is an Ising spin vector if and only if `z` is a binary vector. -/
theorem isIsingSpinVec_binaryToBipolar_iff {ι : Type*} (z : ι → ℝ) :
    IsIsingSpinVec (binaryToBipolar z) ↔ PaperLib.UnitCommitment.IsBinaryVec z := by
  rw [← isBinaryVec_bipolarToBinary_iff, bipolarToBinary_binaryToBipolar]

/-- The positive-spin support `{i | s i = 1}` of a vector `s : ι → ℝ`. -/
@[expose] noncomputable def bipolarSupport {ι : Type*} [Fintype ι] (s : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ s i = 1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `bipolarSupport`. -/
theorem bipolarSupport_def {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    bipolarSupport s = @Finset.filter ι (fun i ↦ s i = 1) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `bipolarSupport s`. -/
@[simp, grind =] theorem mem_bipolarSupport_iff {ι : Type*} [Fintype ι] (s : ι → ℝ) (i : ι) :
    i ∈ bipolarSupport s ↔ s i = 1 := by
  simp [bipolarSupport]

/-- `bipolarSupport s` equals the `1`-support of `bipolarToBinary s`. -/
theorem bipolarSupport_eq_filter_bipolarToBinary {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    bipolarSupport s =
      @Finset.filter ι (fun i ↦ bipolarToBinary s i = 1) (Classical.decPred _) Finset.univ := by
  ext i
  rw [mem_bipolarSupport_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, bipolarToBinary_apply]
  constructor <;> intro h <;> linarith

/-- For any Ising spin vector `s ∈ {-1, 1}^ι`, the inner product `w ⬝ᵥ bipolarToBinary s` equals
the sum of `w i` over `i ∈ bipolarSupport s`. -/
theorem dotProduct_bipolarToBinary_eq_sum_bipolarSupport {ι : Type*} [Fintype ι]
    (w s : ι → ℝ) (hs : IsIsingSpinVec s) :
    w ⬝ᵥ bipolarToBinary s = ∑ i ∈ bipolarSupport s, w i := by
  rw [bipolarSupport_def, Finset.sum_filter]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h1
  · simp [bipolarToBinary_apply, h1]
  · rcases (isIsingSpinVec_iff s).mp hs i with hpos | hneg
    · exact absurd hpos h1
    · simp [bipolarToBinary_apply, hneg]

/-- The quadratic-plus-linear Ising objective `s ↦ sᵀ Q s + qᵀ s` on `ℝ^ι`. -/
@[expose] def isingObj {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) : ℝ :=
  s ⬝ᵥ Q *ᵥ s + q ⬝ᵥ s

/-- Definitional unfolding of `isingObj`. -/
theorem isingObj_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    isingObj Q q s = s ⬝ᵥ Q *ᵥ s + q ⬝ᵥ s := rfl

/-- Evaluation of `isingObj Q q s`. -/
@[simp, grind =] theorem isingObj_apply {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    isingObj Q q s = s ⬝ᵥ Q *ᵥ s + q ⬝ᵥ s := rfl

/-- Predicate asserting that `s` is a global minimizer of `isingObj Q q` over `{-1, 1}^ι`. -/
@[expose] def IsIsingMinSol {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) : Prop :=
  IsIsingSpinVec s ∧ ∀ s', IsIsingSpinVec s' → isingObj Q q s ≤ isingObj Q q s'

/-- Definitional unfolding of `IsIsingMinSol`. -/
theorem isIsingMinSol_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    IsIsingMinSol Q q s =
      (IsIsingSpinVec s ∧ ∀ s', IsIsingSpinVec s' → isingObj Q q s ≤ isingObj Q q s') := rfl

/-- Equivalence characterization of `IsIsingMinSol Q q s`. -/
@[simp, grind =] theorem isIsingMinSol_iff {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    IsIsingMinSol Q q s ↔
      IsIsingSpinVec s ∧ ∀ s', IsIsingSpinVec s' → isingObj Q q s ≤ isingObj Q q s' := Iff.rfl

/-- Every Ising minimizer is an Ising spin vector. -/
theorem IsIsingMinSol.isIsingSpinVec {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} {q : ι → ℝ} {s : ι → ℝ} (h : IsIsingMinSol Q q s) :
    IsIsingSpinVec s := h.1

/-- Every Ising minimizer achieves objective value at most that of any Ising spin vector. -/
theorem IsIsingMinSol.le_of_isIsingSpinVec {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} {q : ι → ℝ} {s s' : ι → ℝ} (h : IsIsingMinSol Q q s)
    (hs' : IsIsingSpinVec s') : isingObj Q q s ≤ isingObj Q q s' := h.2 s' hs'

/-- **Unconditional Ising Minimizer Existence Theorem**: every finite-dimensional Ising problem
admits a global minimizer over `{-1, 1}^ι`. -/
theorem exists_isIsingMinSol {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q : ι → ℝ) :
    ∃ s, IsIsingMinSol Q q s := by
  have hfin : (binaryToBipolar '' {z : ι → ℝ | PaperLib.UnitCommitment.IsBinaryVec z}).Finite :=
    PaperLib.UnitCommitment.finite_isBinaryVec.image binaryToBipolar
  have hmem : ∀ s : ι → ℝ,
      s ∈ binaryToBipolar '' {z : ι →
        ℝ | PaperLib.UnitCommitment.IsBinaryVec z} ↔ IsIsingSpinVec s := by
    intro s
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (isIsingSpinVec_binaryToBipolar_iff z).mpr hz
    · intro hs
      exact ⟨bipolarToBinary s, (isBinaryVec_bipolarToBinary_iff s).mpr hs,
        binaryToBipolar_bipolarToBinary s⟩
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨1, (hmem 1).mpr isIsingSpinVec_one⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image hfin.toFinset (isingObj Q q) hne
  exact ⟨s, (hmem s).mp (hfin.mem_toFinset.mp hs), fun s' hs' ↦
    hmin s' (hfin.mem_toFinset.mpr ((hmem s').mpr hs'))⟩

/-- On any Ising spin vector `s ∈ {-1, 1}^ι`, `isingObj Q q s` equals the hollow symmetric
Ising objective `isingObj (hollowSymmMat Q) q s` plus `Q.trace`. -/
theorem isingObj_eq_hollowSymmMat_add_trace {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) {s : ι → ℝ} (hs : IsIsingSpinVec s) :
    isingObj Q q s = isingObj (hollowSymmMat Q) q s + Q.trace := by
  have hsub := dotProduct_mulVec_sub_eq_hollowSymmMat Q s
  have htr : ∑ i, Q i i * s i ^ 2 = Q.trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs.sq_eq_one i, mul_one]
  simp only [isingObj_apply]
  linarith

/-- Ising minimizers of `(Q, q)` coincide with Ising minimizers of `(hollowSymmMat Q, q)`. -/
theorem isIsingMinSol_hollowSymmMat_iff {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    IsIsingMinSol Q q s ↔ IsIsingMinSol (hollowSymmMat Q) q s := by
  simp only [isIsingMinSol_iff]
  refine and_congr_right fun hs ↦ forall₂_congr fun s' hs' ↦ ?_
  rw [isingObj_eq_hollowSymmMat_add_trace Q q hs, isingObj_eq_hollowSymmMat_add_trace Q q hs']
  exact add_le_add_iff_right Q.trace

/-- Scaling `(Q, q)` by `α : ℝ` scales the Ising objective by `α`. -/
theorem isingObj_smul {ι : Type*} [Fintype ι] (α : ℝ) (Q : Matrix ι ι ℝ) (q : ι → ℝ)
    (s : ι → ℝ) :
    isingObj (α • Q) (α • q) s = α * isingObj Q q s := by
  simp only [isingObj_apply, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Positive scalar rescaling (`0 < α`) preserves Ising global minimizers. -/
theorem isIsingMinSol_smul_iff {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    (Q : Matrix ι ι ℝ) (q : ι → ℝ) (s : ι → ℝ) :
    IsIsingMinSol (α • Q) (α • q) s ↔ IsIsingMinSol Q q s := by
  simp only [isIsingMinSol_iff, isingObj_smul]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_of_pos_left hα

end BipolarIsing

/-! ### QUBO-to-Ising reduction and statistical-mechanics Hamiltonian bridge -/

section QuboToIsing

/-- Quadratic interaction matrix `(1 / 4) • P` induced by a QUBO matrix `P` under the
positive-orientation map `z = (s + 1) / 2`. -/
@[expose] noncomputable def quboToIsingMat {ι : Type*} (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 4 : ℝ) • P

/-- Definitional unfolding of `quboToIsingMat`. -/
theorem quboToIsingMat_def {ι : Type*} (P : Matrix ι ι ℝ) :
    quboToIsingMat P = (1 / 4 : ℝ) • P := rfl

/-- Entrywise evaluation of `quboToIsingMat P`. -/
@[simp, grind =] theorem quboToIsingMat_apply {ι : Type*} (P : Matrix ι ι ℝ) (i j : ι) :
    quboToIsingMat P i j = (1 / 4 : ℝ) * P i j := rfl

/-- Linear magnetic-field vector `(1 / 2) • (P *ᵥ 1 - p)` induced by `(P, p)` when minimizing
`zᵀ P z - pᵀ z + c` under `z = (s + 1) / 2`. -/
@[expose] noncomputable def quboToIsingVec {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (p : ι → ℝ) :
    ι → ℝ :=
  (1 / 2 : ℝ) • (P *ᵥ 1 - p)

/-- Definitional unfolding of `quboToIsingVec`. -/
theorem quboToIsingVec_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (p : ι → ℝ) :
    quboToIsingVec P p = (1 / 2 : ℝ) • (P *ᵥ 1 - p) := rfl

/-- Coordinatewise evaluation of `quboToIsingVec P p`. -/
@[simp, grind =] theorem quboToIsingVec_apply {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (p : ι → ℝ) (i : ι) :
    quboToIsingVec P p i = (1 / 2 : ℝ) * ((P *ᵥ 1) i - p i) := rfl

/-- For a symmetric matrix `P`, `1ᵀ (P s) = sᵀ (P 1)`. -/
theorem dotProduct_mulVec_one_comm {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (s : ι → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ P *ᵥ s = s ⬝ᵥ P *ᵥ 1 := by
  have hsymm : ∀ i j, P j i = P i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP i) j
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hsymm j i]; ring

/-- **Exact QUBO-to-Ising Objective Reduction**: for symmetric `P` and arbitrary `s : ι → ℝ`,
evaluating `quboObj P (-p) c` at `bipolarToBinary s` equals `isingObj (quboToIsingMat P)
(quboToIsingVec P p) s` plus the constant offset
`(1 / 4) * (1ᵀ P 1) - (1 / 2) * (pᵀ 1) + c`. -/
theorem qubo_bipolarToBinary_eq_isingObj_add_const {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (p : ι → ℝ) (c : ℝ) (s : ι → ℝ) :
    quboObj P (-p) c (bipolarToBinary s) =
      isingObj (quboToIsingMat P) (quboToIsingVec P p) s +
        ((1 / 4 : ℝ) * ((1 : ι → ℝ) ⬝ᵥ P *ᵥ 1) - (1 / 2 : ℝ) * (p ⬝ᵥ 1) + c) := by
  have hsymm : ∀ i j, P j i = P i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP i) j
  have hquad :
      bipolarToBinary s ⬝ᵥ P *ᵥ bipolarToBinary s =
        (1 / 4 : ℝ) * (s ⬝ᵥ P *ᵥ s) + (1 / 2 : ℝ) * ((P *ᵥ 1) ⬝ᵥ s) +
          (1 / 4 : ℝ) * ((1 : ι → ℝ) ⬝ᵥ P *ᵥ 1) := by
    have hsum1 :
        bipolarToBinary s ⬝ᵥ P *ᵥ bipolarToBinary s =
          (1 / 4 : ℝ) * (∑ i, ∑ j, P i j * s i * s j) +
            (1 / 4 : ℝ) * (∑ i, ∑ j, P i j * s i) +
            (1 / 4 : ℝ) * (∑ i, ∑ j, P i j * s j) +
            (1 / 4 : ℝ) * (∑ i, ∑ j, P i j) := by
      simp only [dotProduct, Matrix.mulVec, bipolarToBinary_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hswap : ∑ i, ∑ j, P i j * s j = ∑ i, ∑ j, P i j * s i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]
    have hss : s ⬝ᵥ P *ᵥ s = ∑ i, ∑ j, P i j * s i * s j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hs1 : (P *ᵥ 1) ⬝ᵥ s = ∑ i, ∑ j, P i j * s i := by
      simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one, Finset.sum_mul]
    have h11 : (1 : ι → ℝ) ⬝ᵥ P *ᵥ 1 = ∑ i, ∑ j, P i j := by
      simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
    rw [hsum1, hswap, hss, hs1, h11]
    ring
  have hlin :
      (-p) ⬝ᵥ bipolarToBinary s =
        -(1 / 2 : ℝ) * (p ⬝ᵥ s) - (1 / 2 : ℝ) * (p ⬝ᵥ 1) := by
    simp only [dotProduct, Pi.neg_apply, bipolarToBinary_apply, Pi.one_apply, mul_one,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hising :
      isingObj (quboToIsingMat P) (quboToIsingVec P p) s =
        (1 / 4 : ℝ) * (s ⬝ᵥ P *ᵥ s) + (1 / 2 : ℝ) * ((P *ᵥ 1) ⬝ᵥ s) -
          (1 / 2 : ℝ) * (p ⬝ᵥ s) := by
    simp only [isingObj_apply, quboToIsingMat_def, quboToIsingVec_def, Matrix.smul_mulVec,
      dotProduct_smul, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  rw [quboObj_apply, hquad, hlin, hising]
  ring

/-- For symmetric `P`, minimizing `isingObj (quboToIsingMat P) (quboToIsingVec P p)` over
`{-1, 1}^ι` is equivalent to minimizing `quboObj P (-p) c` at `bipolarToBinary s` over
`{0, 1}^ι`. -/
theorem isIsingMinSol_quboToIsing_iff {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (p : ι → ℝ) (c : ℝ) (s : ι → ℝ) :
    IsIsingMinSol (quboToIsingMat P) (quboToIsingVec P p) s ↔
      IsQUBOMinSol P (-p) c (bipolarToBinary s) := by
  set K : ℝ := (1 / 4 : ℝ) * ((1 : ι → ℝ) ⬝ᵥ P *ᵥ 1) - (1 / 2 : ℝ) * (p ⬝ᵥ 1) + c
  rw [isIsingMinSol_iff, isQUBOMinSol_iff, isBinaryVec_bipolarToBinary_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h z' hz'
    have hs' : IsIsingSpinVec (binaryToBipolar z') :=
      (isIsingSpinVec_binaryToBipolar_iff z').mpr hz'
    have hle := add_le_add_iff_right K |>.mpr (h (binaryToBipolar z') hs')
    rw [← qubo_bipolarToBinary_eq_isingObj_add_const hP p c s,
      ← qubo_bipolarToBinary_eq_isingObj_add_const hP p c (binaryToBipolar z'),
      bipolarToBinary_binaryToBipolar] at hle
    exact hle
  · intro h s' hs'
    have hle := h (bipolarToBinary s') ((isBinaryVec_bipolarToBinary_iff s').mpr hs')
    rw [qubo_bipolarToBinary_eq_isingObj_add_const hP p c s,
      qubo_bipolarToBinary_eq_isingObj_add_const hP p c s'] at hle
    exact (add_le_add_iff_right K).mp hle

/-- For symmetric `M`, `quboToIsingVec` is invariant under hollow canonicalization
`(M, p) ↦ (hollowSymmMat M, hollowLinVec M p)`. -/
theorem quboToIsingVec_hollowSymmMat {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (p : ι → ℝ) :
    quboToIsingVec (hollowSymmMat M) (hollowLinVec M p) = quboToIsingVec M p := by
  classical
  have hsymm : ∀ i j, M j i = M i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  ext i
  simp only [quboToIsingVec_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    hollowLinVec_apply]
  have hrow : ∑ j, hollowSymmMat M i j = (∑ j, M i j) - M i i := by
    have hr1 := Finset.add_sum_erase Finset.univ (fun j ↦ hollowSymmMat M i j) (Finset.mem_univ i)
    have hr2 := Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i)
    have hoff :
        ∑ j ∈ Finset.univ.erase i, hollowSymmMat M i j =
          ∑ j ∈ Finset.univ.erase i, M i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hollowSymmMat_apply_of_ne M (Finset.ne_of_mem_erase hj).symm, hsymm j i]
      ring
    rw [hollowSymmMat_apply_self] at hr1
    linarith
  rw [hrow]
  ring

/-- `quboToIsingMat` commutes with `hollowSymmMat`. -/
theorem quboToIsingMat_hollowSymmMat {ι : Type*} (M : Matrix ι ι ℝ) :
    quboToIsingMat (hollowSymmMat M) = hollowSymmMat (quboToIsingMat M) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [quboToIsingMat_apply, hollowSymmMat_apply_self, hollowSymmMat_apply_self, mul_zero]
  · rw [quboToIsingMat_apply, hollowSymmMat_apply_of_ne M hij,
      hollowSymmMat_apply_of_ne (quboToIsingMat M) hij, quboToIsingMat_apply,
      quboToIsingMat_apply]
    ring

/-- **Bridge to Statistical-Mechanics Ising Hamiltonian**: for any interaction matrix `J`,
external field `h`, and spin configuration `ω : V → Bool`,
`ProbabilityTheory.isingHamiltonian J h ω` equals
`isingObj (-(1 / 2 : ℝ) • J) (-h) (fun i ↦ ProbabilityTheory.isingSpin (ω i))`. -/
theorem isingHamiltonian_eq_isingObj {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) :
    ProbabilityTheory.isingHamiltonian J h ω =
      isingObj (-(1 / 2 : ℝ) • J) (-h) (fun i ↦ ProbabilityTheory.isingSpin (ω i)) := by
  rw [ProbabilityTheory.isingHamiltonian_def, isingObj_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Pi.neg_apply, smul_eq_mul,
    Finset.mul_sum]
  have hquad :
      (∑ i : V, ∑ j : V,
          -(1 / 2 : ℝ) *
            (J i j * ProbabilityTheory.isingSpin (ω i) * ProbabilityTheory.isingSpin (ω j))) =
        ∑ i : V, ∑ j : V,
          ProbabilityTheory.isingSpin (ω i) *
            (-(1 / 2 : ℝ) * J i j * ProbabilityTheory.isingSpin (ω j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin :
      -(∑ i : V, h i * ProbabilityTheory.isingSpin (ω i)) =
        ∑ i : V, -h i * ProbabilityTheory.isingSpin (ω i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [sub_eq_add_neg, hquad, hlin]

end QuboToIsing

/-! ### Non-degenerate `Fin 2` witness -/

section Witnesses

private noncomputable def witnessMatFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (2 : ℝ)
    else if i = 0 ∧ j = 1 then (4 : ℝ)
    else if i = 1 ∧ j = 0 then (0 : ℝ)
    else (-2 : ℝ)

private lemma isingObj_witness_fin_two (s : Fin 2 → ℝ) :
    isingObj (quboToIsingMat (hollowSymmMat witnessMatFinTwo))
      (quboToIsingVec (hollowSymmMat witnessMatFinTwo) (hollowLinVec witnessMatFinTwo ![1, -1]))
      s = s 0 * s 1 + (3 / 2 : ℝ) * s 0 + (1 / 2 : ℝ) * s 1 := by
  simp only [isingObj_apply, dotProduct, Matrix.mulVec, quboToIsingMat_apply,
    quboToIsingVec_apply, hollowSymmMat_apply, hollowLinVec_apply, witnessMatFinTwo,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply]
  norm_num
  ring

private lemma witness_fin_two_ising_min :
    IsIsingMinSol (quboToIsingMat (hollowSymmMat witnessMatFinTwo))
      (quboToIsingVec (hollowSymmMat witnessMatFinTwo) (hollowLinVec witnessMatFinTwo ![1, -1]))
      ![-1, 1] := by
  refine ⟨fun i ↦ by fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl], fun s' hs' ↦ ?_⟩
  rw [isingObj_witness_fin_two, isingObj_witness_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (isIsingSpinVec_iff s').mp hs' 0 with h0 | h0 <;>
    rcases (isIsingSpinVec_iff s').mp hs' 1 with h1 | h1 <;>
    rw [h0, h1] <;> norm_num

/-- **Non-Degenerate `Fin 2` Witness**: there exist a non-symmetric, non-hollow `2 × 2` matrix
`M`, linear vector `p`, and Ising spin vector `s` such that `hollowSymmMat M` is symmetric and
hollow, `s` minimizes the induced hollow Ising objective, and `bipolarToBinary s` simultaneously
minimizes both the hollow canonical QUBO and the original asymmetric non-hollow QUBO. -/
theorem exists_hollowSymmMat_ising_fin_two_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) (s : Fin 2 → ℝ),
      ¬ M.IsSymm ∧ ¬ IsHollowMat M ∧
      (hollowSymmMat M).IsSymm ∧ IsHollowMat (hollowSymmMat M) ∧
      IsIsingMinSol (quboToIsingMat (hollowSymmMat M))
        (quboToIsingVec (hollowSymmMat M) (hollowLinVec M p)) s ∧
      IsQUBOMinSol (hollowSymmMat M) (-hollowLinVec M p) 0 (bipolarToBinary s) ∧
      IsQUBOMinSol M (-p) 0 (bipolarToBinary s) := by
  refine ⟨witnessMatFinTwo, ![1, -1], ![-1, 1], ?_, ?_,
    isSymm_hollowSymmMat witnessMatFinTwo, isHollowMat_hollowSymmMat witnessMatFinTwo,
    witness_fin_two_ising_min, ?_, ?_⟩
  · intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    simp [Matrix.transpose_apply, witnessMatFinTwo] at h01
  · intro hhol
    have h00 := hhol.diag_zero 0
    simp [witnessMatFinTwo] at h00
  · exact (isIsingMinSol_quboToIsing_iff (isSymm_hollowSymmMat witnessMatFinTwo)
      (hollowLinVec witnessMatFinTwo ![1, -1]) 0 ![-1, 1]).mp witness_fin_two_ising_min
  · have hqhol := (isIsingMinSol_quboToIsing_iff (isSymm_hollowSymmMat witnessMatFinTwo)
      (hollowLinVec witnessMatFinTwo ![1, -1]) 0 ![-1, 1]).mp witness_fin_two_ising_min
    have hneg : hollowLinVec (-witnessMatFinTwo) (-(![1, -1] : Fin 2 → ℝ)) =
        -hollowLinVec witnessMatFinTwo ![1, -1] := by
      ext i
      simp only [hollowLinVec_apply, Pi.neg_apply, Matrix.neg_apply]
      ring
    rw [isQUBOMinSol_hollowSymmMat_iff witnessMatFinTwo (-(![1, -1] : Fin 2 → ℝ)) 0, hneg]
    exact hqhol

end Witnesses

end Optimization.Qubo
