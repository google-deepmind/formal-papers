module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Finite-Difference Summation-by-Parts Operators and 1D SAT Regularization

Reusable finite-difference summation-by-parts (SBP) operators on uniform grids and 1D
simultaneous-approximation-term (SAT) boundary regularization on canonical Mathlib carriers
(`Matrix (Fin N) (Fin N) ℝ`, `Fin N → ℝ`, `Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ`):

1. **Uniform grids**: `uniformGridStep` with endpoint formulas,
   strict monotonicity, and `IsClosedGrid` certificates.
2. **General `N`-node `SBP121` (`N ≥ 2`)** (
 ): `sbp121Weights`, `sbp121Diff`, positivity, weight sum,
   SBP identity (`sbp121_sbp_eq`), affine FSBP exactness (`isFSBPOperator_sbp121`), nonzero `(0, 1)`
   entry, and truncated kernel `eq_const_of_sbp121Diff_init_zero`.
3. **General `N`-node `SBP242` (`N ≥ 8`)** (
 ): `sbp242Weights`, `sbp242LeftEntry`, `sbp242Diff`,
   positivity, weight sum, SBP identity (`sbp242_sbp_eq`), quadratic FSBP exactness
   (`isFSBPOperator_sbp242`), interior degree 3–4 exactness, nonzero `(0, 1)` entry, and truncated
   kernel `eq_const_of_sbp242Diff_init_zero`.
4. **1D SAT regularization and spectral positivity** (
 ): `satPenaltyMatrix`, `satDiffLinear`, `satDiffAffine`,
   `satAffineBlockMatrix`, real-part eigenvalue formula and spectral non-negativity/positivity
   (`satDiffLinear_eigenvalue_re_formula`, `satDiffLinear_eigenvalue_re_nonneg`,
   `satDiffLinear_sbp121_eigenvalue_re_pos`), `satDiffLinear_ker_eq_bot`, and invertibility
   (`isUnit_det_satDiffLinear_sbp121`, `isUnit_det_satDiffLinear_sbp242`).
5. **Non-vacuity and sharpness witnesses**: concrete `SBP121`/`SBP242` FSBP witnesses plus
   counterexamples for polynomial degree sharpness, `σ₀ ≠ 0`, `2⁻¹ ≤ σ₀`, and dropping `SBP121`
   rows.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `uniformGridStep`, `uniformGridStep_def`,
  `uniformGridStep_apply`, `uniformGridStep_zero`, `uniformGridStep_last`,
  `strictMono_uniformGridStep`, `isClosedGrid_uniformGridStep`, `sbp121Weights`,
  `sbp121Weights_def`, `sbp121Weights_apply`, `sbp121Diff`, `sbp121Diff_def`, `sbp121Diff_apply`,
  `sbp121Weights_pos`, `sbp121Weights_sum`, `sbp121_sbp_eq`, `sbp121Diff_mulVec_one`,
  `sbp121Diff_mulVec_uniformGridStep`, `isFSBPOperator_sbp121`, `sbp121Diff_zero_one_ne_zero`,
  `eq_const_of_sbp121Diff_init_zero`, `sbp242Weights`, `sbp242Weights_def`,
  `sbp242Weights_apply`, `sbp242LeftEntry`, `sbp242LeftEntry_def`, `sbp242Diff`, `sbp242Diff_def`,
  `sbp242Diff_apply`, `sbp242Weights_pos`, `sbp242Weights_sum`, `sbp242_sbp_eq`,
  `sbp242Diff_mulVec_one`, `sbp242Diff_mulVec_uniformGridStep`, `sbp242Diff_mulVec_sq`,
  `isFSBPOperator_sbp242`, `sbp242Diff_mulVec_pow_three_interior`,
  `sbp242Diff_mulVec_pow_four_interior`, `sbp242Diff_zero_one_ne_zero`,
  `eq_const_of_sbp242Diff_init_zero`, `satPenaltyMatrix`, `satPenaltyMatrix_def`,
  `satPenaltyMatrix_apply`, `satDiffLinear`, `satDiffLinear_def`, `satDiffLinear_apply`,
  `satDiffAffine`, `satDiffAffine_def`, `satDiffAffine_apply`, `satAffineBlockMatrix`,
  `satAffineBlockMatrix_def`, `satAffineBlockMatrix_mulVec_snoc`,
  `satDiffLinear_eigenvalue_re_formula`, `satDiffLinear_eigenvalue_re_nonneg`,
  `satDiffLinear_sbp121_eigenvalue_re_pos`, `satDiffLinear_ker_eq_bot`,
  `isUnit_det_satDiffLinear_sbp121`, `isUnit_det_satDiffLinear_sbp242`,
  `isClosedGrid_uniformGridStep_unit_four`, `isFSBPOperator_sbp121_unit_four`,
  `isFSBPOperator_sbp242_nine`, `not_isFSBPOperator_sbp121_polySubmodule_two`,
  `not_isFSBPOperator_sbp242_polySubmodule_three`, `not_isUnit_det_satDiffLinear_zero`,
  `satDiffLinear_neg_eigenvalue_witness`, `sbp121Diff_row_zero_vanish_nonconst`.

## References

* A. Rothkopf, W. A. Horowitz, J. Nordström, *Exact symmetry conservation and automatic mesh
  refinement in discrete initial boundary value problems*, arXiv:2404.18676 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix Polynomial

/-! ### 1. Uniform Grids -/

section UniformGrids

/-- Step-parameterized uniform `N`-node grid starting at `a` with spacing `Δ`. -/
def uniformGridStep (a Δ : ℝ) (N : ℕ) (i : Fin N) : ℝ := a + (i.val : ℝ) * Δ

theorem uniformGridStep_def (a Δ : ℝ) (N : ℕ) :
    uniformGridStep a Δ N = fun i ↦ a + (i.val : ℝ) * Δ := rfl

@[simp, grind =]
theorem uniformGridStep_apply (a Δ : ℝ) (N : ℕ) (i : Fin N) :
    uniformGridStep a Δ N i = a + (i.val : ℝ) * Δ := rfl

/-- The initial node of `uniformGridStep a Δ N` is `a` when `0 < N`. -/
theorem uniformGridStep_zero (a Δ : ℝ) {N : ℕ} (hN : 0 < N) :
    uniformGridStep a Δ N ⟨0, hN⟩ = a := by simp

/-- The final node of `uniformGridStep a Δ N` is `a + (N - 1) * Δ` when `0 < N`. -/
theorem uniformGridStep_last (a Δ : ℝ) {N : ℕ} (hN : 0 < N) :
    uniformGridStep a Δ N ⟨N - 1, by omega⟩ = a + ((N - 1 : ℕ) : ℝ) * Δ := rfl

/-- `uniformGridStep a Δ N` is strictly increasing whenever `0 < Δ`. -/
theorem strictMono_uniformGridStep (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    StrictMono (uniformGridStep a Δ N) := fun i j hij ↦ by
  simp only [uniformGridStep_apply]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hΔ) a

/-- For `2 ≤ N` and `0 < Δ`, `uniformGridStep a Δ N` is a closed grid on
`[a, a + (N - 1) * Δ]`. -/
theorem isClosedGrid_uniformGridStep (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {N : ℕ} (hN : 2 ≤ N) :
    IsClosedGrid a (a + ((N - 1 : ℕ) : ℝ) * Δ) (uniformGridStep a Δ N) :=
  ⟨hN, strictMono_uniformGridStep a hΔ N, uniformGridStep_zero a Δ (by omega),
    uniformGridStep_last a Δ (by omega)⟩

end UniformGrids

/-! ### 2. General `N`-Node `SBP121` Operator (`N ≥ 2`) -/

section SBP121

/-- Composite trapezoidal quadrature weights `p_0 = p_{N-1} = Δ / 2` and `p_i = Δ` in the
interior for the second-order `SBP121` operator on `N` nodes. -/
noncomputable def sbp121Weights (Δ : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.val = 0 ∨ i.val = N - 1 then Δ / 2 else Δ

theorem sbp121Weights_def (Δ : ℝ) (N : ℕ) :
    sbp121Weights Δ N = fun i ↦ if i.val = 0 ∨ i.val = N - 1 then Δ / 2 else Δ := rfl

@[simp, grind =]
theorem sbp121Weights_apply (Δ : ℝ) (N : ℕ) (i : Fin N) :
    sbp121Weights Δ N i = if i.val = 0 ∨ i.val = N - 1 then Δ / 2 else Δ := rfl

/-- Second-order `SBP121` differentiation matrix on `N` nodes with step `Δ`:
`(-1/Δ, 1/Δ)` at `0` and `N - 1`, and `(-1/(2Δ), 0, 1/(2Δ))` at interior nodes `0 < i < N - 1`. -/
noncomputable def sbp121Diff (Δ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then if j.val = 0 then -1 / Δ else if j.val = 1 then 1 / Δ else 0
    else if i.val = N - 1 then if j.val + 1 = N - 1 then -1 / Δ else if j.val =
        N - 1 then 1 / Δ else 0
    else if j.val + 1 = i.val then -1 / (2 * Δ) else if j.val = i.val + 1 then 1 / (2 * Δ) else 0

theorem sbp121Diff_def (Δ : ℝ) (N : ℕ) :
    sbp121Diff Δ N = Matrix.of fun i j ↦
      if i.val = 0 then if j.val = 0 then -1 / Δ else if j.val = 1 then 1 / Δ else 0
      else if i.val = N - 1 then
        if j.val + 1 = N - 1 then -1 / Δ else if j.val = N - 1 then 1 / Δ else 0
      else if j.val + 1 = i.val then -1 / (2 * Δ) else if j.val =
          i.val + 1 then 1 / (2 * Δ) else 0 := rfl

@[simp, grind =]
theorem sbp121Diff_apply (Δ : ℝ) (N : ℕ) (i j : Fin N) :
    sbp121Diff Δ N i j =
      if i.val = 0 then if j.val = 0 then -1 / Δ else if j.val = 1 then 1 / Δ else 0
      else if i.val = N - 1 then
        if j.val + 1 = N - 1 then -1 / Δ else if j.val = N - 1 then 1 / Δ else 0
      else if j.val + 1 = i.val then -1 / (2 * Δ) else if j.val =
          i.val + 1 then 1 / (2 * Δ) else 0 := rfl

/-- Strict positivity of all `SBP121` quadrature weights when `0 < Δ`. -/
theorem sbp121Weights_pos {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) (i : Fin N) :
    0 < sbp121Weights Δ N i := by
  rw [sbp121Weights_apply]; split_ifs <;> linarith

/-- Sum of all `SBP121` quadrature weights equals `(N - 1) * Δ` for `2 ≤ N`. -/
theorem sbp121Weights_sum (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, sbp121Weights Δ N i = ((N - 1 : ℕ) : ℝ) * Δ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : sbp121Weights Δ (m + 2) 0 = Δ / 2 := by simp [sbp121Weights_apply]
  have hL : sbp121Weights Δ (m + 2) (Fin.last m).succ = Δ / 2 := by simp [sbp121Weights_apply]
  have hinter : ∑ i : Fin m, sbp121Weights Δ (m + 2) i.castSucc.succ = (m : ℝ) * Δ := by
    have heq : ∀ i : Fin m, sbp121Weights Δ (m + 2) i.castSucc.succ = Δ := fun i ↦ by
      have hi := i.isLt
      rw [sbp121Weights_apply, ite_eq_right_iff]
      intro h; exfalso; simp only [Fin.val_succ, Fin.val_castSucc] at h; omega
    simp_rw [heq]; simp
  rw [h0, hL, hinter, show m + 2 - 1 = m + 1 by omega]; push_cast; ring

private lemma stiffnessMatrix_sbp121_apply {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (i j : Fin N) :
    stiffnessMatrix (sbp121Weights Δ N) (sbp121Diff Δ N) i j =
      if i.val = 0 then if j.val = 0 then -2⁻¹ else if j.val = 1 then 2⁻¹ else 0
      else if i.val = N - 1 then
        if j.val + 1 = N - 1 then -2⁻¹ else if j.val = N - 1 then 2⁻¹ else 0
      else if j.val + 1 = i.val then -2⁻¹ else if j.val = i.val + 1 then 2⁻¹ else 0 := by
  rw [stiffnessMatrix_apply, sbp121Weights_apply, sbp121Diff_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, true_or, ↓reduceIte]; split_ifs <;> field_simp; ring
  · by_cases hiN : i.val = N - 1
    · simp only [hiN, or_true, ↓reduceIte]; split_ifs <;> field_simp <;> ring
    · simp only [hi0, hiN, or_self, ↓reduceIte]; split_ifs <;> field_simp; ring

/-- Summation-by-parts identity `Q + Qᵀ = sbpBoundaryOp N` for `SBP121` (`2 ≤ N`, `Δ ≠ 0`). -/
theorem sbp121_sbp_eq (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (hΔ : Δ ≠ 0) :
    stiffnessMatrix (sbp121Weights Δ N) (sbp121Diff Δ N) +
        (stiffnessMatrix (sbp121Weights Δ N) (sbp121Diff Δ N))ᵀ =
      sbpBoundaryOp N := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_sbp121_apply hΔ i j,
    stiffnessMatrix_sbp121_apply hΔ j i, sbpBoundaryOp_apply_of_two_le hN i j]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp [hi0]; norm_num
    · by_cases hiN : i.val = N - 1
      · have hN0 : N - 1 ≠ 0 := by omega
        simp [hiN, hN0]; norm_num
      · simp [hi0, hiN]
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    split_ifs <;> first | (norm_num; done) | omega

private lemma sum_two_entries {N : ℕ} {a b : Fin N} (hab : a ≠ b) (f : Fin N → ℝ)
    (hzero : ∀ j : Fin N, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin N, f j = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hj; exact hzero j hj.2.1 hj.1),
    add_zero]

private lemma sbp121Diff_mulVec_row_zero (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (u : Fin N → ℝ) :
    (sbp121Diff Δ N *ᵥ u) ⟨0, by omega⟩ = (u ⟨1, by omega⟩ - u ⟨0, by omega⟩) / Δ := by
  rw [Matrix.mulVec, dotProduct, sum_two_entries (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)]
  · simp [sbp121Diff_apply]; ring
  · intro j hj0 hj1
    have h0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    simp [sbp121Diff_apply, h0, h1]

private lemma sbp121Diff_mulVec_row_last (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (u : Fin N → ℝ) :
    (sbp121Diff Δ N *ᵥ u) ⟨N - 1, by omega⟩ =
      (u ⟨N - 1, by omega⟩ - u ⟨N - 2, by omega⟩) / Δ := by
  have h0N : N - 1 ≠ 0 := by omega
  rw [Matrix.mulVec, dotProduct, sum_two_entries (a := ⟨N - 2, by omega⟩)
    (b := ⟨N - 1, by omega⟩) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · simp [sbp121Diff_apply, h0N, show N - 2 + 1 = N - 1 by omega]; ring
  · intro j hj2 hj1
    have h2 : j.val + 1 ≠ N - 1 := fun h ↦ hj2 (Fin.ext (by dsimp; omega))
    have h1 : j.val ≠ N - 1 := fun h ↦ hj1 (Fin.ext h)
    simp [sbp121Diff_apply, h0N, h2, h1]

private lemma sbp121Diff_mulVec_row_interior (Δ : ℝ) {N : ℕ} {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val < N - 1) (u : Fin N → ℝ) :
    (sbp121Diff Δ N *ᵥ u) i = (u ⟨i.val + 1, by omega⟩ - u ⟨i.val - 1, by omega⟩) / (2 * Δ) := by
  have hi0' : i.val ≠ 0 := hi0.ne'; have hiN' : i.val ≠ N - 1 := hiN.ne
  rw [Matrix.mulVec, dotProduct, sum_two_entries (a := ⟨i.val - 1, by omega⟩)
    (b := ⟨i.val + 1, by omega⟩) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · simp [sbp121Diff_apply, hi0', hiN', show i.val - 1 + 1 = i.val by omega,
      show i.val + 1 + 1 ≠ i.val by omega]; ring
  · intro j hjm hjp
    have hm : j.val + 1 ≠ i.val := fun h ↦ hjm (Fin.ext (by dsimp; omega))
    have hp : j.val ≠ i.val + 1 := fun h ↦ hjp (Fin.ext h)
    simp [sbp121Diff_apply, hi0', hiN', hm, hp]

private lemma sbp121Diff_mulVec_apply (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (u : Fin N → ℝ) (i : Fin N) :
    (sbp121Diff Δ N *ᵥ u) i =
      if hi0 : i.val = 0 then (u ⟨1, by omega⟩ - u ⟨0, by omega⟩) / Δ
      else if hiN : i.val = N - 1 then (u ⟨N - 1, by omega⟩ - u ⟨N - 2, by omega⟩) / Δ
      else (u ⟨i.val + 1, by have := i.isLt; omega⟩ - u ⟨i.val - 1, by omega⟩) / (2 * Δ) := by
  have hiLt := i.isLt
  split_ifs with hi0 hiN
  · exact Eq.trans (congrArg (sbp121Diff Δ N *ᵥ u) (Fin.ext hi0))
      (sbp121Diff_mulVec_row_zero Δ hN u)
  · exact Eq.trans (congrArg (sbp121Diff Δ N *ᵥ u) (Fin.ext hiN))
      (sbp121Diff_mulVec_row_last Δ hN u)
  · exact sbp121Diff_mulVec_row_interior Δ (Nat.pos_of_ne_zero hi0) (by omega) u

/-- `SBP121` annihilates every constant vector when `2 ≤ N`. -/
theorem sbp121Diff_mulVec_one (Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    sbp121Diff Δ N *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; rw [Pi.zero_apply, sbp121Diff_mulVec_apply Δ hN]; split_ifs <;> simp

/-- `SBP121` differentiates `uniformGridStep a Δ N` to `1` when `2 ≤ N` and `Δ ≠ 0`. -/
theorem sbp121Diff_mulVec_uniformGridStep (a Δ : ℝ) {N : ℕ} (hN : 2 ≤ N) (hΔ : Δ ≠ 0) :
    sbp121Diff Δ N *ᵥ uniformGridStep a Δ N = fun _ ↦ 1 := by
  ext i; have := i.isLt; rw [sbp121Diff_mulVec_apply Δ hN]
  split_ifs with hi0 hiN
  · simp [uniformGridStep_apply, hΔ]
  · simp only [uniformGridStep_apply]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; field_simp; ring
  · simp only [uniformGridStep_apply]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.pos_of_ne_zero hi0)]; field_simp; ring

/-- For `2 ≤ N` and `0 < Δ`, `(sbp121Weights Δ N, sbp121Diff Δ N)` is a diagonal-norm
`polySubmodule 1`-exact FSBP operator on `uniformGridStep a Δ N`. -/
theorem isFSBPOperator_sbp121 (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {N : ℕ} (hN : 2 ≤ N) :
    IsFSBPOperator (polySubmodule 1) (uniformGridStep a Δ N)
      (sbp121Weights Δ N) (sbp121Diff Δ N) := by
  rw [isFSBPOperator_iff]; refine ⟨?_, sbp121Weights_pos hΔ N, sbp121_sbp_eq Δ hN hΔ.ne'⟩
  intro u hu; obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff 1 u).mp hu
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    ext k; rcases k with _ | _ | m
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 2)]
  have hnodal : nodalEval (uniformGridStep a Δ N) (fun t ↦ p.eval t) =
      p.coeff 0 • (fun _ ↦ (1 : ℝ)) + p.coeff 1 • uniformGridStep a Δ N := by
    ext i; rw [nodalEval_apply, hp_eq]; simp [smul_eq_mul]
  have hderiv : ∀ i : Fin N, deriv (fun t ↦ p.eval t) (uniformGridStep a Δ N i) =
      p.derivative.eval (uniformGridStep a Δ N i) := fun i ↦ (p.hasDerivAt _).deriv
  rw [hnodal, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sbp121Diff_mulVec_one Δ hN, sbp121Diff_mulVec_uniformGridStep a Δ hN hΔ.ne',
    smul_zero, zero_add]
  ext i; rw [Pi.smul_apply, smul_eq_mul, mul_one, nodalDeriv_apply, hderiv i, hp_eq]; simp

/-- The `(0, 1)` entry of `sbp121Diff Δ N` is nonzero for `2 ≤ N` and `Δ ≠ 0`. -/
theorem sbp121Diff_zero_one_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    sbp121Diff Δ N ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by simp [sbp121Diff_apply, hΔ]

/-- **Truncated kernel theorem for `SBP121`**: if `2 ≤ N`, `Δ ≠ 0`, and `(sbp121Diff Δ N *ᵥ u) i`
vanishes on all rows `i.1 < N - 1`, then `u` is constant. -/
theorem eq_const_of_sbp121Diff_init_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {u : Fin N → ℝ} (hu : ∀ i : Fin N, i.val < N - 1 → (sbp121Diff Δ N *ᵥ u) i = 0) :
    ∀ i : Fin N, u i = u ⟨0, by omega⟩ := by
  have hstep : ∀ k : ℕ, (hk : k < N) → u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; rcases k with _ | _ | m
      · rfl
      · have h0 := hu ⟨0, by omega⟩ (by dsimp; omega)
        rw [sbp121Diff_mulVec_row_zero Δ hN u, div_eq_zero_iff] at h0
        linarith [h0.resolve_right hΔ]
      · have hm := hu ⟨m + 1, by omega⟩ (by dsimp; omega)
        rw [sbp121Diff_mulVec_row_interior Δ (by dsimp; omega) (by dsimp; omega) u,
          div_eq_zero_iff] at hm
        dsimp only at hm
        have hsub : u ⟨m + 2, hk⟩ - u ⟨m, by omega⟩ = 0 :=
          hm.resolve_right (mul_ne_zero two_ne_zero hΔ)
        linarith [ih m (by omega) (by omega)]
  exact fun i ↦ hstep i.val i.isLt

end SBP121

/-! ### 3. General `N`-Node `SBP242` Operator (`N ≥ 8`) -/

section SBP242

/-- Strand/Mattsson fourth-order `SBP242` diagonal quadrature weights on `N` nodes with step `Δ`:
boundary weights `(17/48, 59/48, 43/48, 49/48) * Δ` mirrored at both ends and `Δ` in the
interior. -/
noncomputable def sbp242Weights (Δ : ℝ) (N : ℕ) : Fin N → ℝ := fun i ↦
  (match min i.val (N - 1 - i.val) with
   | 0 => 17 / 48 | 1 => 59 / 48 | 2 => 43 / 48 | 3 => 49 / 48 | _ => 1) * Δ

theorem sbp242Weights_def (Δ : ℝ) (N : ℕ) : sbp242Weights Δ N = fun i ↦
    (match min i.val (N - 1 - i.val) with
     | 0 => 17 / 48 | 1 => 59 / 48 | 2 => 43 / 48 | 3 => 49 / 48 | _ => 1) * Δ := rfl

@[simp, grind =]
theorem sbp242Weights_apply (Δ : ℝ) (N : ℕ) (i : Fin N) : sbp242Weights Δ N i =
    (match min i.val (N - 1 - i.val) with
     | 0 => 17 / 48 | 1 => 59 / 48 | 2 => 43 / 48 | 3 => 49 / 48 | _ => 1) * Δ := rfl

/-- Left `4 × 6` unscaled boundary stencil of the Strand/Mattsson fourth-order `SBP242`
differentiation matrix, including the consistent `(3, 2) = -59 / 98` entry. -/
noncomputable def sbp242LeftEntry (r c : ℕ) : ℝ := match r, c with
  | 0, 0 => -24 / 17 | 0, 1 => 59 / 34 | 0, 2 => -4 / 17 | 0, 3 => -3 / 34
  | 1, 0 => -1 / 2 | 1, 2 => 1 / 2
  | 2, 0 => 4 / 43 | 2, 1 => -59 / 86 | 2, 3 => 59 / 86 | 2, 4 => -4 / 43
  | 3, 0 => 3 / 98 | 3, 2 => -59 / 98 | 3, 4 => 32 / 49 | 3, 5 => -4 / 49
  | _, _ => 0

theorem sbp242LeftEntry_def (r c : ℕ) : sbp242LeftEntry r c = match r, c with
    | 0, 0 => -24 / 17 | 0, 1 => 59 / 34 | 0, 2 => -4 / 17 | 0, 3 => -3 / 34
    | 1, 0 => -1 / 2 | 1, 2 => 1 / 2
    | 2, 0 => 4 / 43 | 2, 1 => -59 / 86 | 2, 3 => 59 / 86 | 2, 4 => -4 / 43
    | 3, 0 => 3 / 98 | 3, 2 => -59 / 98 | 3, 4 => 32 / 49 | 3, 5 => -4 / 49
    | _, _ => 0 := rfl

/-- Fourth-order `SBP242` differentiation matrix on `N` nodes with step `Δ`:
boundary rows `0..3` from `sbp242LeftEntry`, interior stencil `(1/12, -2/3, 0, 2/3, -1/12) / Δ`,
and anti-centrosymmetric right rows `D (N - 1 - r) (N - 1 - c) = -D r c`. -/
noncomputable def sbp242Diff (Δ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
  (if i.val < 4 then sbp242LeftEntry i.val j.val
   else if N - 4 ≤ i.val then -sbp242LeftEntry (N - 1 - i.val) (N - 1 - j.val)
   else if j.val + 2 = i.val then 1 / 12 else if j.val + 1 = i.val then -2 / 3
   else if j.val = i.val + 1 then 2 / 3 else if j.val = i.val + 2 then -1 / 12 else 0) / Δ

theorem sbp242Diff_def (Δ : ℝ) (N : ℕ) : sbp242Diff Δ N = Matrix.of fun i j ↦
    (if i.val < 4 then sbp242LeftEntry i.val j.val
     else if N - 4 ≤ i.val then -sbp242LeftEntry (N - 1 - i.val) (N - 1 - j.val)
     else if j.val + 2 = i.val then 1 / 12 else if j.val + 1 = i.val then -2 / 3
     else if j.val = i.val + 1 then 2 / 3 else if j.val = i.val + 2 then -1 / 12 else 0) / Δ := rfl

@[simp, grind =]
theorem sbp242Diff_apply (Δ : ℝ) (N : ℕ) (i j : Fin N) : sbp242Diff Δ N i j =
    (if i.val < 4 then sbp242LeftEntry i.val j.val
     else if N - 4 ≤ i.val then -sbp242LeftEntry (N - 1 - i.val) (N - 1 - j.val)
     else if j.val + 2 = i.val then 1 / 12 else if j.val + 1 = i.val then -2 / 3
     else if j.val = i.val + 1 then 2 / 3 else if j.val = i.val + 2 then -1 / 12 else 0) / Δ := rfl

private def sbp242Weight48Z (k : ℕ) : ℤ :=
  match k with | 0 => 17 | 1 => 59 | 2 => 43 | 3 => 49 | _ => 48

private def sbp242Q96Z (r c : ℕ) : ℤ := match r, c with
  | 0, 0 => -48 | 0, 1 => 59 | 0, 2 => -8 | 0, 3 => -3 | 1, 0 => -59 | 1, 2 => 59
  | 2, 0 => 8 | 2, 1 => -59 | 2, 3 => 59 | 2, 4 => -8
  | 3, 0 => 3 | 3, 2 => -59 | 3, 4 => 64 | 3, 5 => -8 | _, _ => 0

private def sbp242ColLt4Z (i j : ℕ) : ℤ :=
  if i = 4 then (if j = 2 then 8 else if j = 3 then -64 else 0) else (if j = 3 then 8 else 0)

private lemma sbp242_lt4_lt6_z : ∀ (i : Fin 4) (j : Fin 6), sbp242Q96Z i.val j.val +
    (if j.val < 4 then sbp242Q96Z j.val i.val else sbp242ColLt4Z j.val i.val) =
    if i.val = 0 ∧ j.val = 0 then -96 else 0 := by decide

private lemma sbp242_col_lt4_z : ∀ (N' : Fin 2) (i0 : Fin 2) (j0 : Fin 4),
    let Nv := N'.val + 8; let iv := i0.val + 4
    Nv - 4 ≤ iv → -sbp242Q96Z (Nv - 1 - iv) (Nv - 1 - j0.val) = sbp242ColLt4Z iv j0.val := by decide

private lemma sbp242_poly_z : ∀ (d : Fin 3) (r : Fin 4),
    ∑ k : Fin 6, sbp242Q96Z r.val k.val * (k.val : ℤ) ^ d.val = 2 * sbp242Weight48Z r.val *
      (if d.val = 0 then 0 else if d.val = 1 then 1 else 2 * (r.val : ℤ)) := by decide

private lemma sbp242Weights_eq_z (Δ : ℝ) (N : ℕ) (i : Fin N) :
    sbp242Weights Δ N i = ((sbp242Weight48Z (min i.val (N - 1 - i.val)) : ℝ) / 48) * Δ := by
  rw [sbp242Weights_apply]
  rcases min i.val (N - 1 - i.val) with _ | _ | _ | _ | k <;> simp [sbp242Weight48Z]

private lemma sbp242LeftEntry_eq_z {r : ℕ} (hr : r < 4) (c : ℕ) :
    sbp242LeftEntry r c = (sbp242Q96Z r c : ℝ) / (2 * (sbp242Weight48Z r : ℝ)) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
    (rcases c with _ | _ | _ | _ | _ | _ | c <;>
      simp [sbp242LeftEntry_def, sbp242Q96Z, sbp242Weight48Z] <;> norm_num)

private lemma sbp242Weights_symm (Δ : ℝ) {N : ℕ} (i : Fin N) :
    sbp242Weights Δ N ⟨N - 1 - i.val, by omega⟩ = sbp242Weights Δ N i := by
  have := i.isLt
  simp only [sbp242Weights_apply, show N - 1 - (N - 1 - i.val) = i.val by omega, min_comm]

private lemma sbp242Diff_anticentrosym (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (i j : Fin N) :
    sbp242Diff Δ N ⟨N - 1 - i.val, by omega⟩ ⟨N - 1 - j.val, by omega⟩ = -sbp242Diff Δ N i j := by
  have hiLt := i.isLt; have hjLt := j.isLt; simp only [sbp242Diff_apply]
  by_cases hiL : i.val < 4
  · simp [hiL, show ¬ (N - 1 - i.val < 4) by omega, show N - 4 ≤ N - 1 - i.val by omega,
      show N - 1 - (N - 1 - i.val) = i.val by omega, show N - 1 - (N - 1 - j.val) =
          j.val by omega, neg_div]
  · by_cases hiR : N - 4 ≤ i.val
    · simp [hiL, hiR, show N - 1 - i.val < 4 by omega, neg_div]
    · simp only [hiL, hiR, show ¬ (N - 1 - i.val < 4) by omega,
        show ¬ (N - 4 ≤ N - 1 - i.val) by omega, ↓reduceIte]
      have c1 : (N - 1 - j.val + 2 = N - 1 - i.val) ↔ (j.val = i.val + 2) := by omega
      have c2 : (N - 1 - j.val + 1 = N - 1 - i.val) ↔ (j.val = i.val + 1) := by omega
      have c3 : (N - 1 - j.val = N - 1 - i.val + 1) ↔ (j.val + 1 = i.val) := by omega
      have c4 : (N - 1 - j.val = N - 1 - i.val + 2) ↔ (j.val + 2 = i.val) := by omega
      simp only [c1, c2, c3, c4]; split_ifs <;> first | (ring; done) | omega

/-- Strict positivity of all `SBP242` quadrature weights when `0 < Δ`. -/
theorem sbp242Weights_pos {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) (i : Fin N) :
    0 < sbp242Weights Δ N i := by
  rw [sbp242Weights_apply]; refine mul_pos ?_ hΔ
  rcases min i.val (N - 1 - i.val) with _ | _ | _ | _ | k <;> norm_num

/-- Sum of all `SBP242` quadrature weights equals `(N - 1) * Δ` for `8 ≤ N`. -/
theorem sbp242Weights_sum (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) :
    ∑ i : Fin N, sbp242Weights Δ N i = ((N - 1 : ℕ) : ℝ) * Δ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 8 := ⟨N - 8, by omega⟩
  let bdy : Finset (Fin (m + 8)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      ⟨m + 4, by omega⟩, ⟨m + 5, by omega⟩, ⟨m + 6, by omega⟩, ⟨m + 7, by omega⟩}
  have hcorr : ∑ i : Fin (m + 8), (sbp242Weights Δ (m + 8) i - Δ) =
      ∑ i ∈ bdy, (sbp242Weights Δ (m + 8) i - Δ) := by
    refine (Finset.sum_subset (Finset.subset_univ bdy) fun i _ hi ↦ ?_).symm
    have h4 : 4 ≤ min i.val (m + 8 - 1 - i.val) := by
      by_contra hlt; push Not at hlt; apply hi
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = m + 4 ∨ i.val = m + 5 ∨ i.val = m + 6 ∨ i.val = m + 7) with
        h | h | h | h | h | h | h | h <;> simp [bdy, Fin.ext_iff, h]
    rw [sbp242Weights_eq_z]
    rcases hmin : min i.val (m + 8 - 1 - i.val) with _ | _ | _ | _ | k <;>
      first | omega | simp [sbp242Weight48Z]
  have hsplit : ∑ i : Fin (m + 8), sbp242Weights Δ (m + 8) i =
      (∑ _i : Fin (m + 8), Δ) + ∑ i : Fin (m + 8), (sbp242Weights Δ (m + 8) i - Δ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hcorr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [bdy]
  iterate 7 rw [Finset.sum_insert (by simp [Fin.ext_iff])]
  rw [Finset.sum_singleton]; simp only [sbp242Weights_apply]
  rw [Nat.zero_min, show min 1 (m + 8 - 1 - 1) = 1 by omega,
    show min 2 (m + 8 - 1 - 2) = 2 by omega, show min 3 (m + 8 - 1 - 3) = 3 by omega,
    show min (m + 4) (m + 8 - 1 - (m + 4)) = 3 by omega,
    show min (m + 5) (m + 8 - 1 - (m + 5)) = 2 by omega,
    show min (m + 6) (m + 8 - 1 - (m + 6)) = 1 by omega,
    show min (m + 7) (m + 8 - 1 - (m + 7)) = 0 by omega]
  push_cast; norm_num; ring

private lemma sbp242_stiffness_anticentrosym {Δ : ℝ} {N : ℕ} (hN : 8 ≤ N) (i j : Fin N) :
    stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N)
        ⟨N - 1 - i.val, by omega⟩ ⟨N - 1 - j.val, by omega⟩ =
      -stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) i j := by
  rw [stiffnessMatrix_apply, stiffnessMatrix_apply, sbp242Weights_symm Δ i,
    sbp242Diff_anticentrosym Δ hN i j]; ring

private lemma sbp242_stiffness_lt4 {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {i : Fin N} (hi : i.val < 4) (j : Fin N) :
    stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) i j =
        (sbp242Q96Z i.val j.val : ℝ) / 96 := by
  rw [stiffnessMatrix_apply, sbp242Weights_eq_z, sbp242Diff_apply, sbp242LeftEntry_eq_z hi]
  have hw0 : (sbp242Weight48Z i.val : ℝ) ≠ 0 := by
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h <;>
      simp [h, sbp242Weight48Z]
  simp only [hi, ↓reduceIte, show min i.val (N - 1 - i.val) = i.val by omega]; field_simp; ring

private lemma sbp242_stiffness_col_lt4 {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {i j : Fin N} (hj : j.val < 4) (hi4 : 4 ≤ i.val) (hi6 : i.val < 6) :
    stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) i j =
      (sbp242ColLt4Z i.val j.val : ℝ) / 96 := by
  by_cases hiR : N - 4 ≤ i.val
  · let i' : Fin N := ⟨N - 1 - i.val, by omega⟩; let j' : Fin N := ⟨N - 1 - j.val, by omega⟩
    have hanti := sbp242_stiffness_anticentrosym (Δ := Δ) hN i' j'
    have heqi : (⟨N - 1 - i'.val, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [i']; omega)
    have heqj : (⟨N - 1 - j'.val, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [j']; omega)
    rw [heqi, heqj] at hanti
    rw [hanti, sbp242_stiffness_lt4 hΔ hN (by dsimp [i']; omega) j']
    have hres := sbp242_col_lt4_z ⟨N - 8, by omega⟩ ⟨i.val -
        4, by omega⟩ ⟨j.val, hj⟩ (by dsimp; omega)
    rw [show N - 8 + 8 = N by omega, show i.val - 4 + 4 = i.val by omega] at hres
    have hcast : -(sbp242Q96Z (N - 1 - i.val) (N - 1 - j.val) : ℝ) =
        (sbp242ColLt4Z i.val j.val : ℝ) := by
      exact_mod_cast hres
    dsimp [i', j']; linarith
  · rw [stiffnessMatrix_apply, sbp242Weights_eq_z, sbp242Diff_apply]
    have hm : min i.val (N - 1 - i.val) = 4 ∨ 5 ≤ min i.val (N - 1 - i.val) := by omega
    have hw48 : sbp242Weight48Z (min i.val (N - 1 - i.val)) = 48 := by
      rcases hmin : min i.val (N - 1 - i.val) with _ | _ | _ | _ | k <;> first | omega | rfl
    simp only [show ¬ (i.val < 4) by omega, hiR, ↓reduceIte, hw48, Int.cast_ofNat]
    have h45 : i.val = 4 ∨ i.val = 5 := by omega
    have hj' : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
    rcases h45 with h | h <;> rcases hj' with h' | h' | h' | h' <;>
      simp [h, h', sbp242ColLt4Z] <;> field_simp <;> norm_num

private lemma sbp242Q96Z_eq_zero_of_ge_six {r c : ℕ} (hr : r < 4) (hc : 6 ≤ c) :
    sbp242Q96Z r c = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 6 := ⟨c - 6, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl

private lemma sbp242_sbp_lt4 {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {i : Fin N} (hi : i.val < 4) (j : Fin N) :
    stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) i j +
        stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) j i =
      sbpBoundaryOp N i j := by
  by_cases hj6 : j.val < 6
  · rw [sbp242_stiffness_lt4 hΔ hN hi j, sbpBoundaryOp_apply_of_two_le (by omega)]
    have hlhs : stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) j i =
        ((if j.val < 4 then sbp242Q96Z j.val i.val
          else sbp242ColLt4Z j.val i.val : ℤ) : ℝ) / 96 := by
      split_ifs with hj4
      · exact sbp242_stiffness_lt4 hΔ hN hj4 i
      · exact sbp242_stiffness_col_lt4 hΔ hN hi (by omega) hj6
    have hz : sbp242Q96Z i.val j.val +
        (if j.val < 4 then sbp242Q96Z j.val i.val else sbp242ColLt4Z j.val i.val) =
        if i.val = 0 ∧ j.val = 0 then (-96 : ℤ) else 0 := sbp242_lt4_lt6_z ⟨i.val, hi⟩ ⟨j.val, hj6⟩
    have hcast : (sbp242Q96Z i.val j.val : ℝ) +
        ((if j.val < 4 then sbp242Q96Z j.val i.val else sbp242ColLt4Z j.val i.val : ℤ) : ℝ) =
        ((if i.val = 0 ∧ j.val = 0 then (-96 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hz
    rw [hlhs, ← add_div, hcast]
    by_cases hij : i = j
    · subst hij; by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0, show i.val ≠ N - 1 by omega]
    · simp [hij, show ¬ (i.val = 0 ∧ j.val = 0) from fun ⟨h1, h2⟩ ↦ hij (Fin.ext (by omega))]
  · have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
    have hQji0 : stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) j i = 0 := by
      rw [stiffnessMatrix_apply, sbp242Diff_apply]
      simp only [show ¬ (j.val < 4) by omega, ↓reduceIte]
      by_cases hjR : N - 4 ≤ j.val
      · have hjLt := j.isLt
        have hzero : sbp242LeftEntry (N - 1 - j.val) (N - 1 - i.val) = 0 := by
          rw [sbp242LeftEntry_eq_z (by omega)]
          have hc : 5 < N - 1 - i.val ∨ (N - 1 - j.val = 0 ∧ 3 < N - 1 - i.val) ∨
              (N - 1 - j.val = 1 ∧ 2 < N - 1 - i.val) ∨ (N - 1 - j.val = 2 ∧
                  4 < N - 1 - i.val) := by
            omega
          have hq0 : sbp242Q96Z (N - 1 - j.val) (N - 1 - i.val) = 0 := by
            rcases hc with h | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
            · exact sbp242Q96Z_eq_zero_of_ge_six (by omega) (by omega)
            · simp only [sbp242Q96Z, h0]; split <;> first | rfl | omega
            · simp only [sbp242Q96Z, h0]; split <;> first | rfl | omega
            · simp only [sbp242Q96Z, h0]; split <;> first | rfl | omega
          simp [hq0]
        simp [hjR, hzero]
      · simp [hjR, show ¬ (i.val + 2 = j.val) by omega, show ¬ (i.val + 1 = j.val) by omega,
          show ¬ (i.val = j.val + 1) by omega, show ¬ (i.val = j.val + 2) by omega]
    rw [sbp242_stiffness_lt4 hΔ hN hi j, sbp242Q96Z_eq_zero_of_ge_six hi (by omega), Int.cast_zero,
      zero_div, hQji0, add_zero, sbpBoundaryOp_apply_of_ne (by omega) hne]

private lemma sbpBoundaryOp_anticentrosym {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    sbpBoundaryOp N ⟨N - 1 - i.val, by omega⟩ ⟨N - 1 - j.val, by omega⟩ = -sbpBoundaryOp N i j := by
  have hiLt := i.isLt; have hjLt := j.isLt
  rw [sbpBoundaryOp_apply_of_two_le hN, sbpBoundaryOp_apply_of_two_le hN]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp [hi0, show N - 1 ≠ 0 by omega]
    · by_cases hiL : i.val = N - 1
      · simp [hiL, show N - 1 ≠ 0 by omega]
      · simp [hi0, hiL, show N - 1 - i.val ≠ 0 by omega, show N - 1 - i.val ≠ N - 1 by omega]
  · have hne : (⟨N - 1 - i.val, by omega⟩ : Fin N) ≠ ⟨N - 1 - j.val, by omega⟩ := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    simp [hij, hne]

/-- Summation-by-parts identity `Q + Qᵀ = sbpBoundaryOp N` for `SBP242` (`8 ≤ N`, `Δ ≠ 0`). -/
theorem sbp242_sbp_eq (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (hΔ : Δ ≠ 0) :
    stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) +
        (stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N))ᵀ =
      sbpBoundaryOp N := by
  ext i j; have hiLt := i.isLt; have hjLt := j.isLt
  rw [Matrix.add_apply, Matrix.transpose_apply]
  by_cases hi4 : i.val < 4
  · exact sbp242_sbp_lt4 hΔ hN hi4 j
  · by_cases hiR : N - 4 ≤ i.val
    · have hi' : N - 1 - i.val < 4 := by omega
      have hsub := sbp242_sbp_lt4 hΔ hN (i := ⟨N - 1 - i.val, by omega⟩) hi'
        ⟨N - 1 - j.val, by omega⟩
      rw [sbp242_stiffness_anticentrosym hN i j, sbp242_stiffness_anticentrosym hN j i,
        sbpBoundaryOp_anticentrosym (by omega) i j] at hsub
      linarith
    · by_cases hj4 : j.val < 4
      · rw [add_comm, sbp242_sbp_lt4 hΔ hN hj4 i,
          sbpBoundaryOp_apply_of_ne (by omega) (fun h ↦ by subst h; exact hi4 hj4),
          sbpBoundaryOp_apply_of_ne (by omega) (fun h ↦ by subst h; exact hi4 hj4)]
      · by_cases hjR : N - 4 ≤ j.val
        · have hj' : N - 1 - j.val < 4 := by omega
          have hsub := sbp242_sbp_lt4 hΔ hN (i := ⟨N - 1 - j.val, by omega⟩) hj'
            ⟨N - 1 - i.val, by omega⟩
          rw [sbp242_stiffness_anticentrosym hN j i, sbp242_stiffness_anticentrosym hN i j,
            sbpBoundaryOp_anticentrosym (by omega) j i,
            sbpBoundaryOp_apply_of_ne (by omega) (fun h ↦ by subst h; exact hiR hjR)] at hsub
          rw [sbpBoundaryOp_apply_of_ne (by omega) (fun h ↦ by subst h; exact hiR hjR)]
          linarith
        · have hint : ∀ a b : Fin N, 4 ≤ a.val → a.val < N - 4 →
              stiffnessMatrix (sbp242Weights Δ N) (sbp242Diff Δ N) a b =
                if b.val + 2 = a.val then 1 / 12 else if b.val + 1 = a.val then -2 / 3
                else if b.val = a.val + 1 then 2 / 3 else if b.val =
                    a.val + 2 then -1 / 12 else 0 :=
            fun a b haL haR ↦ by
              rw [stiffnessMatrix_apply, sbp242Weights_eq_z, sbp242Diff_apply]
              have hw48 : sbp242Weight48Z (min a.val (N - 1 - a.val)) = 48 := by
                rcases hmin : min a.val (N - 1 -
                    a.val) with _ | _ | _ | _ | k <;> first | omega | rfl
              simp only [show ¬ (a.val < 4) by omega, show ¬ (N - 4 ≤ a.val) by omega, ↓reduceIte,
                hw48, Int.cast_ofNat]
              split_ifs <;> field_simp
          rw [hint i j (by omega) (by omega), hint j i (by omega) (by omega),
            sbpBoundaryOp_apply_of_two_le (by omega) i j]
          by_cases h : i = j
          · subst h; simp [show i.val ≠ 0 by omega, show i.val ≠ N - 1 by omega]
          · have hval : i.val ≠ j.val := fun heq ↦ h (Fin.ext heq)
            simp only [h, ↓reduceIte]; split_ifs <;> first | (norm_num; done) | omega

private lemma sbp242Diff_mulVec_lt4 (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N)
    {i : Fin N} (hi : i.val < 4) (u : Fin N → ℝ) :
    (sbp242Diff Δ N *ᵥ u) i =
        (∑ k : Fin 6, sbp242LeftEntry i.val k.val * u ⟨k.val, by omega⟩) / Δ := by
  let s : Finset (Fin N) := Finset.univ.image (fun k : Fin 6 ↦ ⟨k.val, by omega⟩)
  rw [Matrix.mulVec, dotProduct]
  have hsub : ∑ j : Fin N, sbp242Diff Δ N i j * u j = ∑ j ∈ s, sbp242Diff Δ N i j * u j := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
    have hj6 : 6 ≤ j.val := by
      by_contra hlt; push Not at hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [sbp242Diff_apply, hi, sbp242LeftEntry_eq_z hi, sbp242Q96Z_eq_zero_of_ge_six hi hj6]
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [sbp242Diff_apply, hi, div_mul_eq_mul_div]

private lemma sbp242Diff_mulVec_interior (Δ : ℝ) {N : ℕ} {i : Fin N}
    (hiL : 4 ≤ i.val) (hiR : i.val + 4 < N) (u : Fin N → ℝ) :
    (sbp242Diff Δ N *ᵥ u) i =
      ((1 / 12 : ℝ) * u ⟨i.val - 2, by omega⟩ - (2 / 3 : ℝ) * u ⟨i.val - 1, by omega⟩ +
        (2 / 3 : ℝ) * u ⟨i.val + 1, by omega⟩ - (1 / 12 : ℝ) * u ⟨i.val + 2, by omega⟩) / Δ := by
  have hi4 : ¬ (i.val < 4) := by omega
  have hiN : ¬ (N - 4 ≤ i.val) := by omega
  let s : Finset (Fin N) :=
    {⟨i.val - 2, by omega⟩, ⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩, ⟨i.val + 2, by omega⟩}
  rw [Matrix.mulVec, dotProduct]
  have hsub : ∑ j : Fin N, sbp242Diff Δ N i j * u j = ∑ j ∈ s, sbp242Diff Δ N i j * u j := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hj; push Not at hj
    simp [sbp242Diff_apply, hi4, hiN, show j.val + 2 ≠ i.val by omega, show j.val +
        1 ≠ i.val by omega,
      show j.val ≠ i.val + 1 by omega, show j.val ≠ i.val + 2 by omega]
  rw [hsub]; dsimp only [s]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
  simp only [sbp242Diff_apply, hi4, hiN, ↓reduceIte, show i.val - 2 + 2 = i.val by omega,
    show i.val - 1 + 2 ≠ i.val by omega, show i.val - 1 + 1 = i.val by omega,
    show i.val + 1 + 2 ≠ i.val by omega, show i.val + 1 + 1 ≠ i.val by omega,
    show i.val + 2 + 2 ≠ i.val by omega, show i.val + 2 ≠ i.val + 1 by omega]
  ring

private lemma sbp242Diff_mulVec_reverse (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (u : Fin N → ℝ) (i : Fin N) :
    (sbp242Diff Δ N *ᵥ u) ⟨N - 1 - i.val, by omega⟩ =
      -(sbp242Diff Δ N *ᵥ (fun k ↦ u ⟨N - 1 - k.val, by omega⟩)) i := by
  let e : Fin N ≃ Fin N :=
    { toFun := fun k ↦ ⟨N - 1 - k.val, by omega⟩, invFun := fun k ↦ ⟨N - 1 - k.val, by omega⟩,
      left_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega),
      right_inv := fun k ↦ Fin.ext (by have := k.isLt; dsimp; omega) }
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change sbp242Diff Δ N ⟨N - 1 - i.val, _⟩ ⟨N - 1 - k.val, _⟩ * u ⟨N - 1 - k.val, _⟩ =
    -(sbp242Diff Δ N i k * u ⟨N - 1 - k.val, _⟩)
  rw [sbp242Diff_anticentrosym Δ hN i k, neg_mul]

private lemma sbp242Diff_mulVec_index_pow (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (hΔ : Δ ≠ 0) :
    (sbp242Diff Δ N *ᵥ (fun _ ↦ 1) = 0) ∧
    (sbp242Diff Δ N *ᵥ (fun j : Fin N ↦ (j.val : ℝ)) = fun _ ↦ 1 / Δ) ∧
    (sbp242Diff Δ N *ᵥ (fun j : Fin N ↦ (j.val : ℝ) ^ 2) = fun i ↦ 2 * (i.val : ℝ) / Δ) := by
  have hlt4 : ∀ d : ℕ, d ≤ 2 → ∀ i : Fin N, i.val < 4 →
      (sbp242Diff Δ N *ᵥ (fun j : Fin N ↦ (j.val : ℝ) ^ d)) i =
        (if d = 0 then 0 else if d = 1 then 1 else 2 * (i.val : ℝ)) / Δ := by
    intro d hd i hi; rw [sbp242Diff_mulVec_lt4 Δ hN hi]
    have hw0 : (2 * (sbp242Weight48Z i.val : ℝ)) ≠ 0 := by
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h <;>
        simp [h, sbp242Weight48Z]
    have hcast : ∑ k : Fin 6, (sbp242Q96Z i.val k.val : ℝ) * (k.val : ℝ) ^ d =
        ((∑ k : Fin 6, sbp242Q96Z i.val k.val * (k.val : ℤ) ^ d : ℤ) : ℝ) := by push_cast; rfl
    have hnum : ∑ k : Fin 6, sbp242LeftEntry i.val k.val * ((k.val : ℝ) ^ d) =
        if d = 0 then 0 else if d = 1 then 1 else 2 * (i.val : ℝ) := by
      simp_rw [sbp242LeftEntry_eq_z hi, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hcast, sbp242_poly_z ⟨d, by omega⟩ ⟨i.val, hi⟩]
      dsimp only; push_cast; exact mul_div_cancel_left₀ _ hw0
    rw [hnum]
  have hrev_eq : ∀ (u : Fin N → ℝ) (i : Fin N),
      (sbp242Diff Δ N *ᵥ u) i =
        -(sbp242Diff Δ N *ᵥ (fun k ↦ u ⟨N - 1 - k.val, by omega⟩)) ⟨N - 1 - i.val, by omega⟩ := by
    intro u i; have hiLt := i.isLt
    have hrev := sbp242Diff_mulVec_reverse Δ hN u ⟨N - 1 - i.val, by omega⟩
    rw [show (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N) =
        i from Fin.ext (by dsimp; omega)] at hrev
    exact hrev
  have h1 : sbp242Diff Δ N *ᵥ (fun _ ↦ 1) = 0 := by
    ext i; have := i.isLt
    by_cases hiL : i.val < 4
    · simpa using hlt4 0 (by omega) i hiL
    · by_cases hiR : N - 4 ≤ i.val
      · have hi' : N - 1 - i.val < 4 := by omega
        rw [hrev_eq]; have h0 := hlt4 0 (by omega) ⟨N - 1 - i.val, by omega⟩ hi'
        simp only [pow_zero] at h0; simp [h0]
      · rw [sbp242Diff_mulVec_interior Δ (by omega) (by omega)]; norm_num
  have hx : sbp242Diff Δ N *ᵥ (fun j : Fin N ↦ (j.val : ℝ)) = fun _ ↦ 1 / Δ := by
    ext i; have := i.isLt
    by_cases hiL : i.val < 4
    · simpa using hlt4 1 (by omega) i hiL
    · by_cases hiR : N - 4 ≤ i.val
      · have hi' : N - 1 - i.val < 4 := by omega
        rw [hrev_eq]
        have hfun : (fun k : Fin N ↦ ((N - 1 - k.val : ℕ) : ℝ)) =
            ((N - 1 : ℕ) : ℝ) • (fun _ ↦ 1) - (fun k : Fin N ↦ (k.val : ℝ)) := by
          ext k; simp [Nat.cast_sub (by omega : k.val ≤ N - 1)]
        rw [hfun, Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, zero_sub, Pi.neg_apply,
          neg_neg]
        simpa using hlt4 1 (by omega) ⟨N - 1 - i.val, by omega⟩ hi'
      · rw [sbp242Diff_mulVec_interior Δ (by omega) (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; norm_num; ring
  have hx2 : sbp242Diff Δ N *ᵥ (fun j : Fin N ↦ (j.val : ℝ) ^ 2) = fun i ↦ 2 * (i.val : ℝ) / Δ := by
    ext i; have := i.isLt
    by_cases hiL : i.val < 4
    · simpa using hlt4 2 (by omega) i hiL
    · by_cases hiR : N - 4 ≤ i.val
      · have hi' : N - 1 - i.val < 4 := by omega
        rw [hrev_eq]
        have hfun : (fun k : Fin N ↦ ((N - 1 - k.val : ℕ) : ℝ) ^ 2) =
            (((N - 1 : ℕ) : ℝ) ^ 2) • (fun _ ↦ 1) -
              (2 * ((N - 1 : ℕ) : ℝ)) • (fun k : Fin N ↦ (k.val : ℝ)) +
              (fun k : Fin N ↦ (k.val : ℝ) ^ 2) := by
          ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          rw [Nat.cast_sub (by omega)]; ring
        rw [hfun, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          h1, smul_zero, zero_sub, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul, congrFun hx ⟨N - 1 - i.val, by omega⟩]
        have hL2 := hlt4 2 (by omega) ⟨N - 1 - i.val, by omega⟩ hi'
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one] at hL2
        rw [hL2, Nat.cast_sub (by omega : i.val ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
        field_simp; ring
      · rw [sbp242Diff_mulVec_interior Δ (by omega) (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; norm_num; ring
  exact ⟨h1, hx, hx2⟩

/-- `SBP242` annihilates every constant vector when `8 ≤ N`. -/
theorem sbp242Diff_mulVec_one (Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) :
    sbp242Diff Δ N *ᵥ (fun _ ↦ 1) = 0 := by
  by_cases hΔ : Δ = 0
  · subst hΔ; ext i; simp [Matrix.mulVec, dotProduct, sbp242Diff_apply]
  · exact (sbp242Diff_mulVec_index_pow Δ hN hΔ).1

/-- `SBP242` differentiates `uniformGridStep a Δ N` to `1` when `8 ≤ N` and `Δ ≠ 0`. -/
theorem sbp242Diff_mulVec_uniformGridStep (a Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (hΔ : Δ ≠ 0) :
    sbp242Diff Δ N *ᵥ uniformGridStep a Δ N = fun _ ↦ 1 := by
  have hgrid : uniformGridStep a Δ N = a • (fun _ ↦ 1) + Δ • (fun j : Fin N ↦ (j.val : ℝ)) := by
    ext j; simp [uniformGridStep_apply, mul_comm]
  rw [hgrid, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    sbp242Diff_mulVec_one Δ hN, (sbp242Diff_mulVec_index_pow Δ hN hΔ).2.1]
  ext i; simp [hΔ]

/-- `SBP242` differentiates the nodal quadratic `t ↦ t^2` exactly on `uniformGridStep a Δ N`
when `8 ≤ N` and `Δ ≠ 0`. -/
theorem sbp242Diff_mulVec_sq (a Δ : ℝ) {N : ℕ} (hN : 8 ≤ N) (hΔ : Δ ≠ 0) :
    sbp242Diff Δ N *ᵥ (fun i ↦ (uniformGridStep a Δ N i) ^ 2) =
      fun i ↦ 2 * uniformGridStep a Δ N i := by
  have hgrid : (fun j : Fin N ↦ (uniformGridStep a Δ N j) ^ 2) =
      (a ^ 2) • (fun _ ↦ 1) + (2 * a * Δ) • (fun j : Fin N ↦ (j.val : ℝ)) +
        (Δ ^ 2) • (fun j : Fin N ↦ (j.val : ℝ) ^ 2) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformGridStep_apply]; ring
  have ⟨h1, hx, hx2⟩ := sbp242Diff_mulVec_index_pow Δ hN hΔ
  rw [hgrid, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, h1, hx, hx2]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add,
    uniformGridStep_apply]; field_simp

/-- For `8 ≤ N` and `0 < Δ`, `(sbp242Weights Δ N, sbp242Diff Δ N)` is a diagonal-norm
`polySubmodule 2`-exact FSBP operator on `uniformGridStep a Δ N`. -/
theorem isFSBPOperator_sbp242 (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {N : ℕ} (hN : 8 ≤ N) :
    IsFSBPOperator (polySubmodule 2) (uniformGridStep a Δ N)
      (sbp242Weights Δ N) (sbp242Diff Δ N) := by
  rw [isFSBPOperator_iff]; refine ⟨?_, sbp242Weights_pos hΔ N, sbp242_sbp_eq Δ hN hΔ.ne'⟩
  intro u hu; obtain ⟨p, hp, rfl⟩ := (mem_polySubmodule_iff 2 u).mp hu
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    ext k; rcases k with _ | _ | _ | m
    · simp
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 3)]
  have hnodal : nodalEval (uniformGridStep a Δ N) (fun t ↦ p.eval t) =
      p.coeff 0 • (fun _ ↦ 1) + p.coeff 1 • uniformGridStep a Δ N +
        p.coeff 2 • (fun i ↦ (uniformGridStep a Δ N i) ^ 2) := by
    ext i; rw [nodalEval_apply, hp_eq]; simp [smul_eq_mul]
  have hderiv : ∀ i : Fin N, deriv (fun t ↦ p.eval t) (uniformGridStep a Δ N i) =
      p.derivative.eval (uniformGridStep a Δ N i) := fun i ↦ (p.hasDerivAt _).deriv
  rw [hnodal, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, sbp242Diff_mulVec_one Δ hN, sbp242Diff_mulVec_uniformGridStep a Δ hN hΔ.ne',
    sbp242Diff_mulVec_sq a Δ hN hΔ.ne', smul_zero, zero_add]
  ext i; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one,
    nodalDeriv_apply, hderiv i]
  conv_rhs => rw [hp_eq]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num

/-- Interior cubic exactness of `SBP242`: for `4 ≤ i.1` and `i.1 + 4 < N`, `sbp242Diff Δ N`
differentiates `t ↦ t ^ 3` on `uniformGridStep a Δ N` exactly at node `i`. -/
theorem sbp242Diff_mulVec_pow_three_interior (a Δ : ℝ) {N : ℕ} (hΔ : Δ ≠ 0)
    {i : Fin N} (hiL : 4 ≤ i.val) (hiR : i.val + 4 < N) :
    (sbp242Diff Δ N *ᵥ (fun j ↦ (uniformGridStep a Δ N j) ^ 3)) i =
      3 * (uniformGridStep a Δ N i) ^ 2 := by
  rw [sbp242Diff_mulVec_interior Δ hiL hiR]; simp only [uniformGridStep_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
  field_simp; ring

/-- Interior quartic exactness of `SBP242`: for `4 ≤ i.1` and `i.1 + 4 < N`, `sbp242Diff Δ N`
differentiates `t ↦ t ^ 4` on `uniformGridStep a Δ N` exactly at node `i`. -/
theorem sbp242Diff_mulVec_pow_four_interior (a Δ : ℝ) {N : ℕ} (hΔ : Δ ≠ 0)
    {i : Fin N} (hiL : 4 ≤ i.val) (hiR : i.val + 4 < N) :
    (sbp242Diff Δ N *ᵥ (fun j ↦ (uniformGridStep a Δ N j) ^ 4)) i =
      4 * (uniformGridStep a Δ N i) ^ 3 := by
  rw [sbp242Diff_mulVec_interior Δ hiL hiR]; simp only [uniformGridStep_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
  field_simp; ring

/-- The `(0, 1)` entry of `sbp242Diff Δ N` is nonzero for `8 ≤ N` and `Δ ≠ 0`. -/
theorem sbp242Diff_zero_one_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N) :
    sbp242Diff Δ N ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  simp only [sbp242Diff_apply, show (⟨0, by omega⟩ : Fin N).val < 4 from by simp, ↓reduceIte,
    sbp242LeftEntry_def]; norm_num [hΔ]

private lemma sbp242_row0_sum (f : ∀ k < 6, ℝ) :
    ∑ k : Fin 6, sbp242LeftEntry 0 k.val * f k.val k.isLt = (-24 / 17) * f 0 (by decide) +
      (59 / 34) * f 1 (by decide) + (-4 / 17) * f 2 (by decide) + (-3 / 34) * f 3 (by decide) := by
  rw [Fin.sum_univ_six]; simp [sbp242LeftEntry_def]

private lemma sbp242_row1_sum (f : ∀ k < 6, ℝ) :
    ∑ k : Fin 6, sbp242LeftEntry 1 k.val * f k.val k.isLt =
      (-1 / 2) * f 0 (by decide) + (1 / 2) * f 2 (by decide) := by
  rw [Fin.sum_univ_six]; simp [sbp242LeftEntry_def]

private lemma sbp242_row2_sum (f : ∀ k < 6, ℝ) :
    ∑ k : Fin 6, sbp242LeftEntry 2 k.val * f k.val k.isLt = (4 / 43) * f 0 (by decide) +
      (-59 / 86) * f 1 (by decide) + (59 / 86) * f 3 (by decide) + (-4 / 43) * f 4 (by decide) := by
  rw [Fin.sum_univ_six]; simp [sbp242LeftEntry_def]

private lemma sbp242_row3_sum (f : ∀ k < 6, ℝ) :
    ∑ k : Fin 6, sbp242LeftEntry 3 k.val * f k.val k.isLt = (3 / 98) * f 0 (by decide) +
      (-59 / 98) * f 2 (by decide) + (32 / 49) * f 4 (by decide) + (-4 / 49) * f 5 (by decide) := by
  rw [Fin.sum_univ_six]; simp [sbp242LeftEntry_def]

private lemma sbp242_row_lt4_eq_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {w : Fin N → ℝ} (r : ℕ) (hr : r < 4)
    (hrow : (sbp242Diff Δ N *ᵥ w) ⟨r, by omega⟩ = 0) :
    ∑ k : Fin 6, sbp242LeftEntry r k.val * w ⟨k.val, by omega⟩ = 0 := by
  rw [sbp242Diff_mulVec_lt4 Δ hN (i := ⟨r, by omega⟩) hr, div_eq_zero_iff] at hrow
  exact hrow.resolve_right hΔ

private lemma sbp242_row_rev_eq_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {w : Fin N → ℝ} (r : ℕ) (hr : r < 4)
    (hrow : (sbp242Diff Δ N *ᵥ w) ⟨N - 1 - r, by omega⟩ = 0) :
    ∑ k : Fin 6, sbp242LeftEntry r k.val * w ⟨N - 1 - k.val, by omega⟩ = 0 := by
  rw [sbp242Diff_mulVec_reverse Δ hN w ⟨r, by omega⟩, neg_eq_zero] at hrow
  exact sbp242_row_lt4_eq_zero hΔ hN r hr hrow

private lemma sbp242Diff_init_zero_pos_false {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {w : Fin N → ℝ} (hw0 : w ⟨0, by omega⟩ = 0)
    (hw : ∀ i : Fin N, i.val < N - 1 → (sbp242Diff Δ N *ᵥ w) i = 0)
    (hw1 : 0 < w ⟨1, by omega⟩) : False := by
  have h0 := sbp242_row_lt4_eq_zero hΔ hN 0 (by decide) (hw ⟨0, by omega⟩ (by dsimp; omega))
  have h1 := sbp242_row_lt4_eq_zero hΔ hN 1 (by decide) (hw ⟨1, by omega⟩ (by dsimp; omega))
  have h2 := sbp242_row_lt4_eq_zero hΔ hN 2 (by decide) (hw ⟨2, by omega⟩ (by dsimp; omega))
  have h3 := sbp242_row_lt4_eq_zero hΔ hN 3 (by decide) (hw ⟨3, by omega⟩ (by dsimp; omega))
  rw [sbp242_row0_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0] at h0
  rw [sbp242_row1_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0] at h1
  rw [sbp242_row2_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0] at h2
  rw [sbp242_row3_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0] at h3
  have hw2 : w ⟨2, by omega⟩ = 0 := by linarith
  have hw3 : w ⟨3, by omega⟩ = (59 / 3 : ℝ) * w ⟨1, by omega⟩ := by linarith
  have hw4 : w ⟨4, by omega⟩ = 7 * w ⟨3, by omega⟩ := by linarith
  have hw5 : w ⟨5, by omega⟩ = 8 * w ⟨4, by omega⟩ := by linarith
  have hgrowth : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hkN : k + 2 < N) →
      0 ≤ w ⟨k, by omega⟩ ∧ (3 ≤ k → 0 < w ⟨k, by omega⟩) ∧
        (4 ≤ k → 7 * w ⟨k - 1, by omega⟩ ≤ w ⟨k, by omega⟩) := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk2 hkN; rcases k with _ | _ | _ | _ | _ | _ | m
      · omega
      · omega
      · exact ⟨by linarith, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
      · exact ⟨by linarith, fun _ ↦ by linarith, fun h ↦ absurd h (by omega)⟩
      · exact ⟨by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · exact ⟨by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · have hprev1 := ih (m + 5) (by omega) (by omega) (by omega)
        have hprev2 := ih (m + 4) (by omega) (by omega) (by omega)
        have hprev4 := ih (m + 2) (by omega) (by omega) (by omega)
        have hp1 := hprev1.2.2 (by omega); have hp2 := hprev2.2.2 (by omega)
        rw [show (⟨m + 5 - 1, by omega⟩ : Fin N) = ⟨m + 4, by omega⟩ from Fin.ext rfl] at hp1
        rw [show (⟨m + 4 - 1, by omega⟩ : Fin N) = ⟨m + 3, by omega⟩ from Fin.ext rfl] at hp2
        have hi_eq := hw ⟨m + 4, by omega⟩ (by dsimp; omega)
        rw [sbp242Diff_mulVec_interior Δ (by dsimp; omega) (by dsimp; omega),
          div_eq_zero_iff] at hi_eq
        have hrec := hi_eq.resolve_right hΔ
        rw [show (⟨↑(⟨m + 4, by omega⟩ : Fin N) - 2, by dsimp; omega⟩ : Fin N) = ⟨m + 2, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) - 1, by dsimp; omega⟩ : Fin N) = ⟨m + 3, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) + 1, by dsimp; omega⟩ : Fin N) = ⟨m + 5, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) + 2, by dsimp; omega⟩ : Fin N) = ⟨m + 6, by omega⟩
          from Fin.ext rfl] at hrec
        have h7 : 7 * w ⟨m + 5, by omega⟩ ≤ w ⟨m + 6, by omega⟩ := by
          linarith [hp1, hp2, hprev1.1, hprev2.1, hprev4.1]
        exact ⟨by linarith [hprev1.2.1 (by omega)], fun _ ↦ by linarith [hprev1.2.1 (by omega)],
          fun _ ↦ h7⟩
  have hN3 := hgrowth (N - 3) (by omega) (by omega)
  have hN4 := hgrowth (N - 4) (by omega) (by omega)
  have hN6 := hgrowth (N - 6) (by omega) (by omega)
  have eN4 : (⟨N - 3 - 1, by omega⟩ : Fin N) = ⟨N - 4, by omega⟩ := Fin.ext (by dsimp; omega)
  have eN5 : (⟨N - 4 - 1, by omega⟩ : Fin N) = ⟨N - 5, by omega⟩ := Fin.ext (by dsimp; omega)
  have h49 : 49 * w ⟨N - 5, by omega⟩ ≤ w ⟨N - 3, by omega⟩ := by
    have ha := hN3.2.2 (by omega); have hb := hN4.2.2 (by omega)
    rw [eN4] at ha; rw [eN5] at hb; linarith
  have heq3 := sbp242_row_rev_eq_zero hΔ hN 3 (by decide)
    (hw ⟨N - 1 - 3, by omega⟩ (by dsimp; omega))
  have heq1 := sbp242_row_rev_eq_zero hΔ hN 1 (by decide)
    (hw ⟨N - 1 - 1, by omega⟩ (by dsimp; omega))
  rw [sbp242_row3_sum (fun k _ ↦ w ⟨N - 1 - k, by omega⟩)] at heq3
  rw [sbp242_row1_sum (fun k _ ↦ w ⟨N - 1 - k, by omega⟩)] at heq1
  have hf : ∀ a : ℕ, a ≤ 5 → (⟨N - 1 - a, by omega⟩ : Fin N) = ⟨N - (a + 1), by omega⟩ :=
    fun _ _ ↦ Fin.ext (by dsimp; omega)
  rw [hf 0 (by omega), hf 2 (by omega), hf 4 (by omega), hf 5 (by omega)] at heq3
  rw [hf 0 (by omega), hf 2 (by omega)] at heq1; linarith [hN3.2.1 (by omega), hN6.1]

/-- **Truncated kernel theorem for `SBP242`**: if `8 ≤ N`, `Δ ≠ 0`, and `(sbp242Diff Δ N *ᵥ u) i`
vanishes on all rows `i.1 < N - 1`, then `u` is constant. -/
theorem eq_const_of_sbp242Diff_init_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {N : ℕ} (hN : 8 ≤ N)
    {u : Fin N → ℝ} (hu : ∀ i : Fin N, i.val < N - 1 → (sbp242Diff Δ N *ᵥ u) i = 0) :
    ∀ i : Fin N, u i = u ⟨0, by omega⟩ := by
  let w : Fin N → ℝ := fun i ↦ u i - u ⟨0, by omega⟩
  have hw0 : w ⟨0, by omega⟩ = 0 := sub_self _
  have hw_eq : ∀ i : Fin N, i.val < N - 1 → (sbp242Diff Δ N *ᵥ w) i = 0 := fun i hi ↦ by
    have hlin : w = u - (u ⟨0, by omega⟩) • (fun _ ↦ (1 : ℝ)) := by ext j; simp [w]
    rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_smul, sbp242Diff_mulVec_one Δ hN, smul_zero,
      sub_zero]; exact hu i hi
  have hw1 : w ⟨1, by omega⟩ = 0 := by
    rcases lt_trichotomy (w ⟨1, by omega⟩) 0 with hlt | heq | hgt
    · exact False.elim (sbp242Diff_init_zero_pos_false hΔ hN (w := -w) (by simp [hw0])
        (fun i hi ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hw_eq i hi, neg_zero]) (by simp [hlt]))
    · exact heq
    · exact False.elim (sbp242Diff_init_zero_pos_false hΔ hN hw0 hw_eq hgt)
  have hw_lt : ∀ k : ℕ, (hk : k ≤ N - 3) → w ⟨k, by omega⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; rcases k with _ | _ | _ | _ | _ | _ | m
      · exact hw0
      · exact hw1
      · have h := sbp242_row_lt4_eq_zero hΔ hN 1 (by decide) (hw_eq ⟨1, by omega⟩ (by dsimp; omega))
        rw [sbp242_row1_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0] at h; linarith
      · have h := sbp242_row_lt4_eq_zero hΔ hN 0 (by decide) (hw_eq ⟨0, by omega⟩ (by dsimp; omega))
        rw [sbp242_row0_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0, hw1, ih 2 (by omega) (by omega)] at h
        linarith
      · have h := sbp242_row_lt4_eq_zero hΔ hN 2 (by decide) (hw_eq ⟨2, by omega⟩ (by dsimp; omega))
        rw [sbp242_row2_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0, hw1, ih 3 (by omega) (by omega)] at h
        linarith
      · have h := sbp242_row_lt4_eq_zero hΔ hN 3 (by decide) (hw_eq ⟨3, by omega⟩ (by dsimp; omega))
        rw [sbp242_row3_sum (fun k _ ↦ w ⟨k, by omega⟩), hw0, ih 2 (by omega) (by omega),
          ih 4 (by omega) (by omega)] at h; linarith
      · have hint := hw_eq ⟨m + 4, by omega⟩ (by dsimp; omega)
        rw [sbp242Diff_mulVec_interior Δ (by dsimp; omega) (by dsimp; omega),
          div_eq_zero_iff] at hint
        have h := hint.resolve_right hΔ
        rw [show (⟨↑(⟨m + 4, by omega⟩ : Fin N) - 2, by dsimp; omega⟩ : Fin N) = ⟨m + 2, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) - 1, by dsimp; omega⟩ : Fin N) = ⟨m + 3, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) + 1, by dsimp; omega⟩ : Fin N) = ⟨m + 5, by omega⟩
          from Fin.ext rfl,
          show (⟨↑(⟨m + 4, by omega⟩ : Fin N) + 2, by dsimp; omega⟩ : Fin N) = ⟨m + 6, by omega⟩
          from Fin.ext rfl, ih (m + 2) (by omega) (by omega), ih (m + 3) (by omega) (by omega),
          ih (m + 5) (by omega) (by omega)] at h; linarith
  have hf : ∀ a : ℕ, a ≤ 4 → (⟨N - 1 - a, by omega⟩ : Fin N) = ⟨N - (a + 1), by omega⟩ :=
    fun _ _ ↦ Fin.ext (by dsimp; omega)
  have hwNm1 : w ⟨N - 1, by omega⟩ = 0 := by
    have h1 := sbp242_row_rev_eq_zero hΔ hN 1 (by decide)
      (hw_eq ⟨N - 1 - 1, by omega⟩ (by dsimp; omega))
    rw [sbp242_row1_sum (fun k _ ↦ w ⟨N - 1 - k, by omega⟩), hf 0 (by omega), hf 2 (by omega),
      hw_lt (N - 3) (by omega)] at h1; linarith
  have hwNm2 : w ⟨N - 2, by omega⟩ = 0 := by
    have h2 := sbp242_row_rev_eq_zero hΔ hN 2 (by decide)
      (hw_eq ⟨N - 1 - 2, by omega⟩ (by dsimp; omega))
    rw [sbp242_row2_sum (fun k _ ↦ w ⟨N - 1 - k, by omega⟩), hf 0 (by omega), hf 1 (by omega),
      hf 3 (by omega), hf 4 (by omega), hwNm1, hw_lt (N - 4) (by omega),
      hw_lt (N - 5) (by omega)] at h2; linarith
  intro i; have := i.isLt; refine sub_eq_zero.mp ?_
  by_cases hi : i.val ≤ N - 3
  · simpa using hw_lt i.val hi
  · rcases (by omega : i.val = N - 2 ∨ i.val = N - 1) with h | h
    · exact (Fin.ext h : i = ⟨N - 2, by omega⟩) ▸ hwNm2
    · exact (Fin.ext h : i = ⟨N - 1, by omega⟩) ▸ hwNm1

end SBP242

/-! ### 4. 1D SAT Regularization & Spectral Positivity -/

section SATRegularization

/-- Left-boundary simultaneous-approximation-term (SAT) penalty matrix `σ₀ P⁻¹ E₀` with single
nonzero `(0, 0)` entry `σ₀ / p_0`. -/
noncomputable def satPenaltyMatrix {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then σ₀ / p i else 0

theorem satPenaltyMatrix_def {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) :
    satPenaltyMatrix σ₀ p = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then σ₀ / p i else 0 := rfl

@[simp, grind =]
theorem satPenaltyMatrix_apply {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (i j : Fin N) :
    satPenaltyMatrix σ₀ p i j = if i.val = 0 ∧ j.val = 0 then σ₀ / p i else 0 := rfl

/-- Linear part `D + σ₀ P⁻¹ E₀` of the left-boundary SAT-regularized SBP differentiation matrix. -/
noncomputable def satDiffLinear {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := D + satPenaltyMatrix σ₀ p

theorem satDiffLinear_def {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    satDiffLinear σ₀ p D = D + satPenaltyMatrix σ₀ p := rfl

@[simp, grind =]
theorem satDiffLinear_apply {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : satDiffLinear σ₀ p D i j = D i j + satPenaltyMatrix σ₀ p i j := rfl

/-- Affine SAT-regularized SBP derivative operator `u ↦ D u + σ₀ P⁻¹ E₀ (u - uBnd)`. -/
noncomputable def satDiffAffine {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uBnd u : Fin N → ℝ) : Fin N → ℝ := D *ᵥ u + satPenaltyMatrix σ₀ p *ᵥ (u - uBnd)

theorem satDiffAffine_def {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uBnd u : Fin N → ℝ) :
    satDiffAffine σ₀ p D uBnd u = D *ᵥ u + satPenaltyMatrix σ₀ p *ᵥ (u - uBnd) := rfl

@[simp, grind =]
theorem satDiffAffine_apply {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uBnd u : Fin N → ℝ) (i : Fin N) :
    satDiffAffine σ₀ p D uBnd u i = (D *ᵥ u) i + (satPenaltyMatrix σ₀ p *ᵥ (u - uBnd)) i := rfl

/-- Linear-plus-shift decomposition of `satDiffAffine`:
`satDiffAffine σ₀ p D uBnd u = satDiffLinear σ₀ p D *ᵥ u - satPenaltyMatrix σ₀ p *ᵥ uBnd`. -/
theorem satDiffAffine_eq_satDiffLinear_sub {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd u : Fin N → ℝ) :
    satDiffAffine σ₀ p D uBnd u = satDiffLinear σ₀ p D *ᵥ u - satPenaltyMatrix σ₀ p *ᵥ uBnd := by
  rw [satDiffAffine_def, satDiffLinear_def, Matrix.add_mulVec, Matrix.mulVec_sub]; abel

/-- Augmented `(N + 1) × (N + 1)` affine block matrix representation of `satDiffAffine`. -/
noncomputable def satAffineBlockMatrix {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (-(satPenaltyMatrix σ₀ p *ᵥ uBnd) i')
        (fun j' ↦ satDiffLinear σ₀ p D i' j') j) i

theorem satAffineBlockMatrix_def {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) :
    satAffineBlockMatrix σ₀ p D uBnd = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (-(satPenaltyMatrix σ₀ p *ᵥ uBnd) i')
          (fun j' ↦ satDiffLinear σ₀ p D i' j') j) i := rfl

/-- Action of `satAffineBlockMatrix` on `Fin.snoc u 1` equals
`Fin.snoc (satDiffAffine σ₀ p D uBnd u) 1`. -/
theorem satAffineBlockMatrix_mulVec_snoc {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd u : Fin N → ℝ) :
    satAffineBlockMatrix σ₀ p D uBnd *ᵥ Fin.snoc u 1 =
      Fin.snoc (satDiffAffine σ₀ p D uBnd u) 1 := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
    simp [satAffineBlockMatrix_def]
  · intro i'
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [satAffineBlockMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Fin.snoc_castSucc, mul_one]
    rw [satDiffAffine_eq_satDiffLinear_sub, Pi.sub_apply, sub_eq_add_neg]; rfl

private lemma satPenaltyMatrix_mulVec_apply {N : ℕ} (hN : 0 < N) (σ₀ : ℝ) (p u : Fin N → ℝ)
    (i : Fin N) :
    (satPenaltyMatrix σ₀ p *ᵥ u) i = if i.val = 0 then (σ₀ / p i) * u ⟨0, hN⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]; by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp [satPenaltyMatrix_apply, hi]
    · intro j _ hj; simp [satPenaltyMatrix_apply, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [satPenaltyMatrix_apply, hi]

private lemma dotProduct_diagonal_satPenaltyMatrix {N : ℕ} (hN : 2 ≤ N) (σ₀ : ℝ)
    {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) (v u : Fin N → ℝ) :
    v ⬝ᵥ (Matrix.diagonal p *ᵥ (satPenaltyMatrix σ₀ p *ᵥ u)) =
      σ₀ * v ⟨0, by omega⟩ * u ⟨0, by omega⟩ := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [satPenaltyMatrix_mulVec_apply (by omega)]; simp only [↓reduceIte]
    field_simp [hp ⟨0, by omega⟩]
  · intro i _ hi; rw [satPenaltyMatrix_mulVec_apply (by omega)]
    simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma satDiffLinear_dotProduct_diagonal_mulVec {N : ℕ} (hN : 2 ≤ N) (σ₀ : ℝ)
    {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N) (w : Fin N → ℝ) :
    w ⬝ᵥ (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ w)) =
      (σ₀ - 2⁻¹) * w ⟨0, by omega⟩ ^ 2 + 2⁻¹ * w ⟨N - 1, by omega⟩ ^ 2 := by
  have hQ : w ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ w)) =
      2⁻¹ * (w ⟨N - 1, by omega⟩ ^ 2 - w ⟨0, by omega⟩ ^ 2) := by
    have hsym : w ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ w) = w ⬝ᵥ (stiffnessMatrix p D *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hadd : 2 * (w ⬝ᵥ (stiffnessMatrix p D *ᵥ w)) =
        w ⟨N - 1, by omega⟩ ^ 2 - w ⟨0, by omega⟩ ^ 2 := by
      calc 2 * (w ⬝ᵥ (stiffnessMatrix p D *ᵥ w))
          = w ⬝ᵥ (stiffnessMatrix p D *ᵥ w) + w ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ w) := by
            rw [hsym]; ring
        _ = w ⬝ᵥ (sbpBoundaryOp N *ᵥ w) := by rw [← dotProduct_add, ← Matrix.add_mulVec, hsbp]
        _ = w ⟨N - 1, by omega⟩ ^ 2 - w ⟨0, by omega⟩ ^ 2 := by
            rw [sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (by omega)]; ring
    rw [stiffnessMatrix_def, ← Matrix.mulVec_mulVec] at hadd; linarith
  rw [satDiffLinear_def, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, hQ,
    dotProduct_diagonal_satPenaltyMatrix hN σ₀ hp w w]; ring

/-- **Real-part eigenvalue identity for 1D SAT-regularized SBP operators**: for any complex
eigenpair `(μ, v)` of `satDiffLinear σ₀ p D` under `Q + Qᵀ = E_N` and `∀ i, p i ≠ 0`,
`μ.re * ∑ i, p i * ‖v i‖ ^ 2 = (σ₀ - 1/2) * ‖v 0‖ ^ 2 + (1/2) * ‖v (N - 1)‖ ^ 2`. -/
theorem satDiffLinear_eigenvalue_re_formula {N : ℕ} (hN : 2 ≤ N) (σ₀ : ℝ)
    {p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N)
    (hp : ∀ i, p i ≠ 0) {μ : ℂ} {v : Fin N → ℂ}
    (hv : (satDiffLinear σ₀ p D).map Complex.ofReal *ᵥ v = μ • v) :
    μ.re * (∑ i : Fin N, p i * ‖v i‖ ^ 2) =
      (σ₀ - 2⁻¹) * ‖v ⟨0, by omega⟩‖ ^ 2 + 2⁻¹ * ‖v ⟨N - 1, by omega⟩‖ ^ 2 := by
  let S : ℂ := ∑ i : Fin N, (p i : ℂ) * star (v i) *
    (((satDiffLinear σ₀ p D).map Complex.ofReal *ᵥ v) i)
  have hRHS : S.re = μ.re * (∑ i : Fin N, p i * ‖v i‖ ^ 2) := by
    have hS : S = μ * ((∑ i : Fin N, p i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [S, hv, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconj : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [← hconj]; ring
    rw [hS, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hLHS : S.re =
      (fun i ↦ (v i).re) ⬝ᵥ (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ fun i ↦ (v i).re)) +
      (fun i ↦ (v i).im) ⬝ᵥ (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ fun i ↦ (v i).im)) := by
    have hdot : ∀ w : Fin N → ℝ,
        w ⬝ᵥ (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ w)) =
          ∑ i : Fin N, ∑ j : Fin N, w i * (p i * (satDiffLinear σ₀ p D i j * w j)) := fun w ↦ by
      rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]; simp_rw [Finset.mul_sum]
    rw [hdot, hdot, ← Finset.sum_add_distrib]
    simp only [S, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.re_sum,
      ← mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hreorder : (p i : ℂ) * star (v i) * ((satDiffLinear σ₀ p D i j : ℝ) : ℂ) * v j =
        ((p i * satDiffLinear σ₀ p D i j : ℝ) : ℂ) * (star (v i) * v j) := by push_cast; ring
    rw [hreorder, Complex.re_ofReal_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  rw [← hRHS, hLHS, satDiffLinear_dotProduct_diagonal_mulVec hN σ₀ hp hsbp,
    satDiffLinear_dotProduct_diagonal_mulVec hN σ₀ hp hsbp]
  have hsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  linear_combination (σ₀ - 2⁻¹) * hsq (v ⟨0, by omega⟩) + 2⁻¹ * hsq (v ⟨N - 1, by omega⟩)

/-- **Spectral non-negativity for 1D SAT-regularized SBP operators**: when `2 ≤ N`, `2⁻¹ ≤ σ₀`,
`∀ i, 0 < p i`, and `stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N`, every
complex eigenvalue `μ` of `satDiffLinear σ₀ p D` satisfies `0 ≤ μ.re`. -/
theorem satDiffLinear_eigenvalue_re_nonneg {N : ℕ} (hN : 2 ≤ N) {σ₀ : ℝ} (hσ : 2⁻¹ ≤ σ₀)
    {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((satDiffLinear σ₀ p D).map Complex.ofReal)) μ) :
    0 ≤ μ.re := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : (satDiffLinear σ₀ p D).map Complex.ofReal *ᵥ v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv.1
  have hform := satDiffLinear_eigenvalue_re_formula hN σ₀ hsbp (fun i ↦ (hp i).ne') hv_eq
  have hnorm_pos : 0 < ∑ i : Fin N, p i * ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv.2 (funext h0)
    exact lt_of_lt_of_le (mul_pos (hp i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀)))
      (Finset.single_le_sum (f := fun i ↦ p i * ‖v i‖ ^ 2)
        (fun i _ ↦ mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ i₀))
  have hnonneg : 0 ≤ (σ₀ - 2⁻¹) * ‖v ⟨0, by omega⟩‖ ^ 2 + 2⁻¹ * ‖v ⟨N - 1, by omega⟩‖ ^ 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  rw [← hform] at hnonneg; exact nonneg_of_mul_nonneg_left hnonneg hnorm_pos

/-- **Strict spectral positivity for 1D SAT-regularized `SBP121`**: for `0 < Δ`, `2⁻¹ ≤ σ₀`, and
`2 ≤ N`, every complex eigenvalue `μ` of `satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N)`
has strictly positive real part `0 < μ.re`. -/
theorem satDiffLinear_sbp121_eigenvalue_re_pos {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀)
    {N : ℕ} (hN : 2 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N)).map Complex.ofReal)) μ) :
    0 < μ.re := by
  have hnonneg := satDiffLinear_eigenvalue_re_nonneg hN hσ (sbp121Weights_pos hΔ N)
    (sbp121_sbp_eq Δ hN hΔ.ne') hμ
  refine lt_of_le_of_ne hnonneg fun hre0 ↦ ?_
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : (satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N)).map Complex.ofReal *ᵥ v =
      μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hform := satDiffLinear_eigenvalue_re_formula hN σ₀ (sbp121_sbp_eq Δ hN hΔ.ne')
    (fun i ↦ (sbp121Weights_pos hΔ N i).ne') hv_eq
  rw [← hre0, zero_mul] at hform
  have h1 : 0 ≤ (σ₀ - 2⁻¹) * ‖v ⟨0, by omega⟩‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg _)
  have hlast_sq : 2⁻¹ * ‖v ⟨N - 1, by omega⟩‖ ^ 2 = 0 := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (sq_nonneg ‖v ⟨N - 1, by omega⟩‖)]
  have hlast : v ⟨N - 1, by omega⟩ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hlast_sq).resolve_left (by norm_num)))
  have hD_re_im : ∀ i : Fin N, 0 < i.val →
      (sbp121Diff Δ N *ᵥ fun j ↦ (v j).re) i = (μ * v i).re ∧
      (sbp121Diff Δ N *ᵥ fun j ↦ (v j).im) i = (μ * v i).im := fun i hi0 ↦ by
    have hrow := congrFun hv_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, satDiffLinear_apply,
      satPenaltyMatrix_apply, show i.val ≠ 0 from hi0.ne', false_and, ↓reduceIte, add_zero,
      Pi.smul_apply, smul_eq_mul] at hrow
    have hre := congrArg Complex.re hrow; have him := congrArg Complex.im hrow
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      at hre him; exact ⟨hre, him⟩
  have hvanish : ∀ m : ℕ, (hm : m < N) → v ⟨N - 1 - m, by omega⟩ = 0 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm; rcases m with _ | _ | k
      · exact hlast
      · obtain ⟨hr, hi⟩ := hD_re_im ⟨N - 1, by omega⟩ (by dsimp; omega)
        rw [sbp121Diff_mulVec_row_last Δ hN, hlast, mul_zero, Complex.zero_re, div_eq_zero_iff]
          at hr
        rw [sbp121Diff_mulVec_row_last Δ hN, hlast, mul_zero, Complex.zero_im, div_eq_zero_iff]
          at hi
        rw [show (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact Complex.ext (by simp only [Complex.zero_re]; linarith [hr.resolve_right hΔ.ne'])
          (by simp only [Complex.zero_im]; linarith [hi.resolve_right hΔ.ne'])
      · have hk_lt : N - 2 - k < N := by omega
        obtain ⟨hr, hi⟩ := hD_re_im ⟨N - 2 - k, hk_lt⟩ (by dsimp; omega)
        have ha : v ⟨N - 1 - k, by omega⟩ = 0 := ih k (by omega) (by omega)
        have hb : v ⟨N - 2 - k, hk_lt⟩ = 0 := (Fin.ext (by dsimp; omega) :
          (⟨N - 1 - (k + 1), by omega⟩ : Fin N) = ⟨N - 2 - k, hk_lt⟩) ▸
            ih (k + 1) (by omega) (by omega)
        have ha' : v ⟨N - 2 - k + 1, by omega⟩ = 0 := (Fin.ext (by dsimp; omega) :
          (⟨N - 2 - k + 1, by omega⟩ : Fin N) = ⟨N - 1 - k, by omega⟩) ▸ ha
        rw [sbp121Diff_mulVec_row_interior Δ (by dsimp; omega) (by dsimp; omega),
          hb, mul_zero, Complex.zero_re, div_eq_zero_iff] at hr
        rw [sbp121Diff_mulVec_row_interior Δ (by dsimp; omega) (by dsimp; omega),
          hb, mul_zero, Complex.zero_im, div_eq_zero_iff] at hi
        dsimp only at hr hi
        have hr0 := hr.resolve_right (mul_ne_zero two_ne_zero hΔ.ne')
        have hi0 := hi.resolve_right (mul_ne_zero two_ne_zero hΔ.ne')
        rw [ha', Complex.zero_re, zero_sub, neg_eq_zero] at hr0
        rw [ha', Complex.zero_im, zero_sub, neg_eq_zero] at hi0
        rw [show (⟨N - 1 - (k + 2), by omega⟩ : Fin N) = ⟨N - 2 - k - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact Complex.ext hr0 hi0
  exact hv.2 (funext fun j ↦ by
    have := j.isLt
    simpa [show N - 1 - (N - 1 - j.val) = j.val by omega] using hvanish (N - 1 - j.val) (by omega))

/-- **Kernel triviality for SAT-regularized null-space-consistent SBP operators**: for `2 ≤ N`,
`σ₀ ≠ 0`, nonzero weights `p`, `Q + Qᵀ = E_N`, `D *ᵥ 1 = 0`, and `ker D ⊆ span{1}`,
`satDiffLinear σ₀ p D` has trivial kernel. -/
theorem satDiffLinear_ker_eq_bot {N : ℕ} (hN : 2 ≤ N) {σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) {D : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N)
    (h1 : D *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ u : Fin N → ℝ, D *ᵥ u = 0 → ∀ i : Fin N, u i = u ⟨0, by omega⟩) :
    LinearMap.ker (Matrix.toLin' (satDiffLinear σ₀ p D)) = ⊥ := by
  change (satDiffLinear σ₀ p D).mulVecLin.ker = ⊥
  rw [Matrix.ker_mulVecLin_eq_bot_iff]; intro u hu
  have hQ1 : stiffnessMatrix p D *ᵥ (fun _ ↦ 1) = 0 := by
    rw [stiffnessMatrix_def, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  have hlin1 : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ
      (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ u)) = 0 := by
    rw [hu, Matrix.mulVec_zero, dotProduct_zero]
  have hD1 : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ u)) =
      u ⟨N - 1, by omega⟩ - u ⟨0, by omega⟩ := by
    have hsym : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (stiffnessMatrix p D *ᵥ u) +
        (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ u) =
        u ⟨N - 1, by omega⟩ - u ⟨0, by omega⟩ := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hsbp, sbpBoundaryOp_dotProduct_mulVec,
        boundary_bilinear_eq (by omega)]; simp
    have hT : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hQ1, zero_dotProduct]
    rw [hT, add_zero, stiffnessMatrix_def, ← Matrix.mulVec_mulVec] at hsym; exact hsym
  rw [satDiffLinear_def, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, hD1,
    dotProduct_diagonal_satPenaltyMatrix hN σ₀ hp (fun _ ↦ 1) u] at hlin1
  have hquad : u ⬝ᵥ (Matrix.diagonal p *ᵥ (satDiffLinear σ₀ p D *ᵥ u)) = 0 := by
    rw [hu, Matrix.mulVec_zero, dotProduct_zero]
  rw [satDiffLinear_dotProduct_diagonal_mulVec hN σ₀ hp hsbp u] at hquad
  have hu0 : u ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
    σ₀ ^ 2 * u ⟨0, by omega⟩ ^ 2 = 0 by
      linear_combination 2 * hquad - (u ⟨N - 1, by omega⟩ + (1 - σ₀) * u ⟨0, by omega⟩) * hlin1
    )).resolve_left (pow_ne_zero 2 hσ))
  have hSu : satPenaltyMatrix σ₀ p *ᵥ u = 0 := by
    ext i; rw [satPenaltyMatrix_mulVec_apply (by omega), hu0]; split_ifs <;> simp
  have hDu : D *ᵥ u = 0 := by
    have h := hu; rw [satDiffLinear_def, Matrix.add_mulVec, hSu, add_zero] at h; exact h
  ext i; rw [Pi.zero_apply, hker u hDu i, hu0]

private lemma isUnit_det_of_ker_toLin'_eq_bot {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hker : LinearMap.ker (Matrix.toLin' M) = ⊥) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne ((Matrix.ker_mulVecLin_eq_bot_iff.mp hker) v hv_eq)

/-- Invertibility (`IsUnit det`) of the 1D SAT-regularized `SBP121` matrix for `2 ≤ N`, `Δ ≠ 0`,
and `σ₀ ≠ 0`. -/
theorem isUnit_det_satDiffLinear_sbp121 {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (satDiffLinear σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N)).det := by
  refine isUnit_det_of_ker_toLin'_eq_bot (satDiffLinear_ker_eq_bot hN hσ ?_
    (sbp121_sbp_eq Δ hN hΔ) (sbp121Diff_mulVec_one Δ hN)
    (fun u hu ↦ eq_const_of_sbp121Diff_init_zero hΔ hN (fun i _ ↦ congrFun hu i)))
  intro i; rw [sbp121Weights_apply]; split_ifs <;> simp [hΔ]

/-- Invertibility (`IsUnit det`) of the 1D SAT-regularized `SBP242` matrix for `8 ≤ N`, `Δ ≠ 0`,
and `σ₀ ≠ 0`. -/
theorem isUnit_det_satDiffLinear_sbp242 {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0)
    {N : ℕ} (hN : 8 ≤ N) :
    IsUnit (satDiffLinear σ₀ (sbp242Weights Δ N) (sbp242Diff Δ N)).det := by
  refine isUnit_det_of_ker_toLin'_eq_bot (satDiffLinear_ker_eq_bot (by omega) hσ ?_
    (sbp242_sbp_eq Δ hN hΔ) (sbp242Diff_mulVec_one Δ hN)
    (fun u hu ↦ eq_const_of_sbp242Diff_init_zero hΔ hN (fun i _ ↦ congrFun hu i)))
  intro i; rw [sbp242Weights_apply]
  rcases min i.val (N - 1 - i.val) with _ | _ | _ | _ | k <;> simp [hΔ]

end SATRegularization

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `uniformGridStep 0 (1 / 3) 4` is a closed grid on `[0, 1]`. -/
theorem isClosedGrid_uniformGridStep_unit_four :
    IsClosedGrid 0 1 (uniformGridStep 0 (1 / 3) 4) := by
  have h := isClosedGrid_uniformGridStep 0 (by norm_num : (0 : ℝ) < 1 / 3) (by omega : 2 ≤ 4)
  simpa [show (0 : ℝ) + ((4 - 1 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num] using h

/-- Positive witness: `SBP121` on `[0, 1]` with `4` nodes (`Δ = 1 / 3`) is a diagonal-norm
`polySubmodule 1`-exact FSBP operator. -/
theorem isFSBPOperator_sbp121_unit_four : IsFSBPOperator (polySubmodule 1)
    (uniformGridStep 0 (1 / 3) 4) (sbp121Weights (1 / 3) 4) (sbp121Diff (1 / 3) 4) :=
  isFSBPOperator_sbp121 0 (by norm_num) (by omega)

/-- Positive witness: `SBP242` on `9` nodes (`Δ = 1`) is a diagonal-norm `polySubmodule 2`-exact
FSBP operator. -/
theorem isFSBPOperator_sbp242_nine : IsFSBPOperator (polySubmodule 2)
    (uniformGridStep 0 1 9) (sbp242Weights 1 9) (sbp242Diff 1 9) :=
  isFSBPOperator_sbp242 0 zero_lt_one (by omega)

/-- Sharpness witness: `SBP121` fails exactness on `polySubmodule 2` (quadratic `t ↦ t^2`). -/
theorem not_isFSBPOperator_sbp121_polySubmodule_two :
    ¬ IsFSBPOperator (polySubmodule 2) (uniformGridStep 0 1 3)
      (sbp121Weights 1 3) (sbp121Diff 1 3) := by
  intro h; have hmem : (fun t : ℝ ↦ t ^ 2) ∈ polySubmodule 2 :=
    (mem_polySubmodule_iff 2 _).mpr ⟨Polynomial.X ^ 2, by simp, by ext t; simp⟩
  have h0 := congrFun (h.exact hmem) 0
  rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, sbp121Diff_mulVec_row_zero 1 (by omega)] at h0
  simp only [nodalEval_apply, uniformGridStep_apply, nodalDeriv_apply, Nat.cast_zero,
    Nat.cast_one, one_mul, zero_mul, zero_add] at h0
  rw [show deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 by simp] at h0; norm_num at h0

/-- Sharpness witness: `SBP242` fails exactness on `polySubmodule 3` at boundary node `0`. -/
theorem not_isFSBPOperator_sbp242_polySubmodule_three :
    ¬ IsFSBPOperator (polySubmodule 3) (uniformGridStep 0 1 8)
      (sbp242Weights 1 8) (sbp242Diff 1 8) := by
  intro h; have hmem : (fun t : ℝ ↦ t ^ 3) ∈ polySubmodule 3 :=
    (mem_polySubmodule_iff 3 _).mpr ⟨Polynomial.X ^ 3, by simp, by ext t; simp⟩
  have h0 := congrFun (h.exact hmem) 0
  rw [sbp242Diff_mulVec_lt4 1 (by omega) (by decide), Fin.val_zero,
    sbp242_row0_sum (fun k _ ↦ nodalEval (uniformGridStep 0 1 8) (fun t ↦ t ^ 3) ⟨k, by omega⟩)]
    at h0
  simp only [nodalEval_apply, uniformGridStep_apply, nodalDeriv_apply, Fin.val_zero, Nat.cast_zero,
    zero_mul, zero_add] at h0
  rw [show deriv (fun t : ℝ ↦ t ^ 3) 0 = 0 by simp] at h0; norm_num at h0

/-- Sharpness witness for `σ₀ ≠ 0`: at `σ₀ = 0`, `satDiffLinear` annihilates `1` and fails
invertibility. -/
theorem not_isUnit_det_satDiffLinear_zero :
    ¬ IsUnit (satDiffLinear 0 (sbp121Weights 1 2) (sbp121Diff 1 2)).det := by
  intro hunit
  have hmul : satDiffLinear 0 (sbp121Weights 1 2) (sbp121Diff 1 2) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [satDiffLinear_def, Matrix.add_mulVec, sbp121Diff_mulVec_one 1 (by omega), zero_add]
    ext i; rw [satPenaltyMatrix_mulVec_apply (by omega)]; split_ifs <;> simp
  exact one_ne_zero (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hmul) 0)

/-- Sharpness witness for `2⁻¹ ≤ σ₀`: at `σ₀ = -2 / 3`, `satDiffLinear` on 2-node `SBP121` admits
the strictly negative real eigenvalue `μ = -2`. -/
theorem satDiffLinear_neg_eigenvalue_witness :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((satDiffLinear (-2 / 3 : ℝ) (sbp121Weights 1 2)
        (sbp121Diff 1 2)).map Complex.ofReal)) (-2 : ℂ) := by
  rw [Module.End.hasEigenvalue_iff]; intro hbot
  let v : Fin 2 → ℂ := ![(1 : ℂ), (1 / 3 : ℂ)]
  have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' ((satDiffLinear (-2 / 3 : ℝ)
      (sbp121Weights 1 2) (sbp121Diff 1 2)).map Complex.ofReal)) (-2 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]; ext i
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, satDiffLinear_apply, sbp121Diff_apply,
        satPenaltyMatrix_apply, sbp121Weights_apply] <;>
      norm_num
  rw [hbot, Submodule.mem_bot] at hv_mem; have h0 := congrFun hv_mem 0; simp [v] at h0

/-- Sharpness witness for `eq_const_of_sbp121Diff_init_zero`: on `3` nodes, vanishing only on
row `0` (`i.1 < N - 2`) permits the nonconstant vector `![0, 0, 1]`. -/
theorem sbp121Diff_row_zero_vanish_nonconst :
    (sbp121Diff 1 3 *ᵥ ![0, 0, 1]) 0 = 0 ∧
      (![0, 0, 1] : Fin 3 → ℝ) 2 ≠ (![0, 0, 1] : Fin 3 → ℝ) 0 := by
  refine ⟨?_, by norm_num⟩
  change (sbp121Diff 1 3 *ᵥ ![0, 0, 1]) ⟨0, by decide⟩ = 0
  rw [sbp121Diff_mulVec_row_zero 1 (by omega)]; norm_num

end Witnesses

end NumericalAnalysis.SummationByParts
