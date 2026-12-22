module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SymmVec
public import Mathlib.Basic.Real.Sign

/-!
# Vector RMS Norms and Induced Matrix Operator Norms

This module develops finite-dimensional real vector root-mean-square (RMS) norms, general induced
matrix operator norms, exact norm-conversion bounds, RMS/mixed matrix norms, and closed-form
evaluations across pairs from $\{\ell_1, \ell_2, \mathrm{RMS}, \ell_\infty\}$:

1. **Vector RMS norm & vector-norm equivalence chain**: `Matrix.rmsVecNorm` on `n → ℝ`
   ($\|v\|_{\mathrm{RMS}} = \|v\|_2 / \sqrt{|n|}$, totalized to `0` on empty index types) and the
   complete equivalence chain $\|v\|_\infty \le \|v\|_2 \le \|v\|_1 \le \sqrt{|n|}\|v\|_2 \le
   |n|\|v\|_\infty$ and $\|v\|_{\mathrm{RMS}} \le \|v\|_\infty \le \sqrt{|n|}\|v\|_{\mathrm{RMS}}$,
   $\|v\|_1 \le |n|\|v\|_{\mathrm{RMS}}$.
2. **General induced operator norm**: `Matrix.inducedMatOpNorm p q A` as the unit-ball supremum
   $\sup \{q(Ax) \mid p(x) \le 1\}$, algebraic laws, and output/input comparison lemmas
   `Matrix.inducedMatOpNorm_le_mul_of_output_le` and
   `Matrix.inducedMatOpNorm_le_mul_of_input_le`.
3. **RMS and mixed matrix operator norms**: `Matrix.rmsOpNorm` ($\sqrt{|n|/|m|}\,\|A\|_2$),
   `Matrix.l2ToRmsOpNorm` ($\|A\|_2 / \sqrt{|m|}$), `Matrix.colRMSNorm`, `Matrix.rowRMSNorm`,
   `Matrix.maxColRMSNorm`, `Matrix.maxRowRMSNorm`, and `Matrix.rmsToLinftyOpNorm`
   ($\sqrt{|n|}\,r_{\max}(A)$).
4. **Closed-form induced operator-norm identifications**: exact evaluations of
   `Matrix.inducedMatOpNorm` across all ten pairs: $(\ell_2 \to \ell_2)$,
   $(\mathrm{RMS} \to \mathrm{RMS})$, $(\ell_2 \to \mathrm{RMS})$, $(\ell_1 \to \ell_\infty)$,
   $(\ell_1 \to \ell_2)$, $(\ell_1 \to \mathrm{RMS})$, $(\ell_2 \to \ell_\infty)$,
   $(\mathrm{RMS} \to \ell_\infty)$, $(\ell_1 \to \ell_1)$, and $(\ell_\infty \to \ell_\infty)$.

## Main declarations

* `Matrix.rmsVecNorm`, `Matrix.inducedMatOpNorm`, `Matrix.rmsOpNorm`, `Matrix.l2ToRmsOpNorm`,
  `Matrix.colRMSNorm`, `Matrix.rowRMSNorm`, `Matrix.maxColRMSNorm`, `Matrix.maxRowRMSNorm`,
  `Matrix.rmsToLinftyOpNorm`.
* `Matrix.linfty_le_l2`, `Matrix.l2_le_l1`, `Matrix.l1_le_sqrt_card_mul_l2`,
  `Matrix.l1_le_card_mul_rmsVecNorm`, `Matrix.inducedMatOpNorm_le_mul_of_output_le`,
  `Matrix.inducedMatOpNorm_le_mul_of_input_le`.
* `Matrix.inducedMatOpNorm_l2_l2`, `Matrix.inducedMatOpNorm_rms_rms`,
  `Matrix.inducedMatOpNorm_l2_rms`, `Matrix.inducedMatOpNorm_l1_linfty`,
  `Matrix.inducedMatOpNorm_l1_l2`, `Matrix.inducedMatOpNorm_l1_rms`,
  `Matrix.inducedMatOpNorm_l2_linfty`, `Matrix.inducedMatOpNorm_rms_linfty`,
  `Matrix.inducedMatOpNorm_l1_l1`, `Matrix.inducedMatOpNorm_linfty_linfty`.

## References

* Thomas Pethick, Wanyun Xie, Kimon Antonakopoulos, Zhenyu Zhu, Antonio Silveti-Falls, et al.,
  *Training Deep Learning Models with Norm-Constrained LMOs*, arXiv:2502.07529 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma mul_real_sign_self (t : ℝ) : t * Real.sign t = |t| := by
  obtain hn | rfl | hp := lt_trichotomy t 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma norm_toLp_two_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : n, v i ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_two_eq_sqrt {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : n, v i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma norm_toLp_one_eq_sum {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ i : n, |v i| := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs (v i)

private lemma norm_toLp_top_le_iff {n : Type*} [Fintype n] {v : n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖WithLp.toLp ⊤ v‖ ≤ c ↔ ∀ i : n, |v i| ≤ c := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [PiLp.norm_eq_ciSup, hc]
  · rw [PiLp.norm_eq_ciSup]
    simp only [Real.norm_eq_abs]
    exact ⟨fun h i ↦ (le_ciSup (Finite.bddAbove_range _) i).trans h, fun h ↦ ciSup_le h⟩

private lemma abs_apply_le_norm_toLp_top {n : Type*} [Fintype n] (v : n → ℝ) (i : n) :
    |v i| ≤ ‖WithLp.toLp ⊤ v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) i

private lemma norm_toLp_one_single {n : Type*} [Fintype n] [DecidableEq n] (j : n) (c : ℝ) :
    ‖WithLp.toLp 1 (Pi.single j c : n → ℝ)‖ = |c| := by
  rw [norm_toLp_one_eq_sum]
  exact (Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp)

private lemma abs_dotProduct_le_norm_toLp_two {n : Type*} [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma abs_dotProduct_le_l1_mul_linfty {n : Type*} [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp ⊤ v‖ := by
  calc |u ⬝ᵥ v| = |∑ i : n, u i * v i| := rfl
    _ ≤ ∑ i : n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |u i| * |v i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : n, |u i| * ‖WithLp.toLp ⊤ v‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_norm_toLp_top v i) (abs_nonneg _)
    _ = ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp ⊤ v‖ := by
        rw [← Finset.sum_mul, norm_toLp_one_eq_sum]

private lemma spectralNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℝ) (em : m' ≃ m) (en : n' ≃ n) :
    spectralNorm (A.submatrix em en) = spectralNorm A := by
  refine le_antisymm ((spectralNorm_le_iff (spectralNorm_nonneg A)).mpr fun x' ↦ ?_)
    ((spectralNorm_le_iff (spectralNorm_nonneg _)).mpr fun x ↦ ?_)
  · let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ x'.ofLp (en.symm j))
    have hx : ‖x‖ = ‖x'‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa [x, Real.norm_eq_abs, sq_abs] using en.symm.sum_comp fun j' ↦ x'.ofLp j' ^ 2
    have hAx : ‖(A.submatrix em en).toEuclideanLin x'‖ = ‖A.toEuclideanLin x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← em.sum_comp]
        refine Finset.sum_congr rfl fun i' _ ↦ congrArg (fun t ↦ ‖t‖ ^ 2) ?_
        simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, x, WithLp.ofLp_toLp]
        simpa [Equiv.symm_apply_apply] using
          en.sum_comp fun j ↦ A (em i') j * x'.ofLp (en.symm j)
    rw [hAx, ← hx]
    exact norm_toEuclideanLin_le_spectralNorm A x
  · let x' : EuclideanSpace ℝ n' := WithLp.toLp 2 (fun j' ↦ x.ofLp (en j'))
    have hx' : ‖x'‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact en.sum_comp fun j ↦ ‖x.ofLp j‖ ^ 2
    have hAx : ‖A.toEuclideanLin x‖ = ‖(A.submatrix em en).toEuclideanLin x'‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← em.sum_comp]
        refine Finset.sum_congr rfl fun i' _ ↦ congrArg (fun t ↦ ‖t‖ ^ 2) ?_
        simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, x', WithLp.ofLp_toLp]
        exact (en.sum_comp fun j ↦ A (em i') j * x.ofLp j).symm
    rw [hAx, ← hx']
    exact norm_toEuclideanLin_le_spectralNorm (A.submatrix em en) x'

/-- Exists left and right unit Euclidean vectors `u`, `v` attaining `A *ᵥ v = spectralNorm A • u`.
-/
theorem exists_unit_pair_dotProduct_eq_spectralNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : A ≠ 0) :
    ∃ (u : m → ℝ) (v : n → ℝ), ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
      A *ᵥ v = spectralNorm A • u ∧ u ⬝ᵥ (A *ᵥ v) = spectralNorm A := by
  have hm : Nonempty m := by
    by_contra hm'; exact hA (Matrix.ext fun i _ ↦ (not_nonempty_iff.mp hm').elim i)
  have hn : Nonempty n := by
    by_contra hn'; exact hA (Matrix.ext fun _ j ↦ (not_nonempty_iff.mp hn').elim j)
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let A' := A.submatrix em.symm en.symm
  let D := canonicalThinSVD A'
  have hD : D.IsOrderedThinSVD A' := isOrderedThinSVD_canonicalThinSVD A'
  have h0 : 0 < min (Fintype.card m) (Fintype.card n) := lt_min Fintype.card_pos Fintype.card_pos
  let k₀ : Fin (min (Fintype.card m) (Fintype.card n)) := ⟨0, h0⟩
  let u : m → ℝ := fun i ↦ D.U (em i) k₀
  let v : n → ℝ := fun j ↦ D.V (en j) k₀
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_toLp_two_sq, one_pow, em.sum_comp (fun a ↦ D.U a k₀ ^ 2)]
    simpa only [dotProduct, ← sq, ↓reduceIte] using hD.1.dotProduct_col_U k₀ k₀
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_toLp_two_sq, one_pow, en.sum_comp (fun b ↦ D.V b k₀ ^ 2)]
    simpa only [dotProduct, ← sq, ↓reduceIte] using hD.1.dotProduct_col_V k₀ k₀
  have hs : D.s k₀ = spectralNorm A := by
    have hsp := hD.singularValues_zero_eq_l2_opNorm h0
    rw [← spectralNorm_def] at hsp
    exact hsp.trans (spectralNorm_submatrix_equiv A em.symm en.symm)
  have hmul : A *ᵥ v = spectralNorm A • u := by
    ext i
    have hi := congrFun (hD.1.mulVec_col_V k₀) (em i)
    simp only [mulVec, dotProduct, A', submatrix_apply, Equiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul, hs] at hi ⊢
    calc ∑ j : n, A i j * v j = ∑ b : Fin (Fintype.card n), A i (en.symm b) * D.V b k₀ := by
          simpa [u, v, Equiv.apply_symm_apply] using
            (en.symm.sum_comp fun j : n ↦ A i j * v j).symm
      _ = spectralNorm A * u i := hi
  refine ⟨u, v, hu_norm, hv_norm, hmul, ?_⟩
  have hu_dot : u ⬝ᵥ u = 1 := by
    calc u ⬝ᵥ u = ∑ i : m, u i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm
      _ = ‖WithLp.toLp 2 u‖ ^ 2 := (norm_toLp_two_sq u).symm
      _ = 1 := by rw [hu_norm, one_pow]
  rw [hmul, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]

private lemma exists_colL2Norm_eq_maxColEuclideanNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] (A : Matrix m n ℝ) : ∃ j : n, A.colL2Norm j = A.maxColEuclideanNorm := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : n ↦ ‖WithLp.toLp 2 (fun i : m ↦ A i k)‖₊)
  refine ⟨j, ?_⟩
  rw [maxColEuclideanNorm_def, colL2Norm_def, rowL2Norm_eq_norm_toLp]
  have hcol : Aᵀ j = fun i : m ↦ A i j := rfl
  rw [hcol]
  simpa only [coe_nnNorm] using congrArg (fun x : NNReal ↦ (x : ℝ)) hj.symm

private lemma exists_rowL2Norm_eq_maxRowEuclideanNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] (A : Matrix m n ℝ) : ∃ i : m, A.rowL2Norm i = A.maxRowEuclideanNorm := by
  obtain ⟨i, hi⟩ := exists_colL2Norm_eq_maxColEuclideanNorm Aᵀ
  exact ⟨i, by simpa only [colL2Norm_transpose, maxColEuclideanNorm_transpose] using hi⟩

private lemma exists_colL1Norm_eq_maxColL1Norm {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    (A : Matrix m n ℝ) : ∃ j : n, colL1Norm A j = maxColL1Norm A := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : n ↦ (⟨colL1Norm A k, colL1Norm_nonneg A k⟩ : NNReal))
  refine ⟨j, ?_⟩
  rw [maxColL1Norm_def]
  exact congrArg (fun x : NNReal ↦ (x : ℝ)) hj.symm

private lemma exists_rowL1Norm_eq_maxRowL1Norm {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (A : Matrix m n ℝ) : ∃ i : m, rowL1Norm A i = maxRowL1Norm A := by
  obtain ⟨i, hi⟩ := exists_colL1Norm_eq_maxColL1Norm Aᵀ
  exact ⟨i, by simpa only [colL1Norm_transpose, maxColL1Norm_transpose] using hi⟩

private lemma maxColEuclideanNorm_smul_real {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).maxColEuclideanNorm = |c| * A.maxColEuclideanNorm := by
  refine le_antisymm ?_ ?_
  · rw [maxColEuclideanNorm_le_iff_colL2Norm _ (mul_nonneg (abs_nonneg c)
      (maxColEuclideanNorm_nonneg A))]
    intro j
    rw [colL2Norm_smul]
    exact mul_le_mul_of_nonneg_left (colL2Norm_le_maxColEuclideanNorm A j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcpos), ← mul_assoc,
        inv_mul_cancel₀ hcpos.ne', one_mul, maxColEuclideanNorm_le_iff_colL2Norm _
          (mul_nonneg (inv_nonneg.mpr hcpos.le) (maxColEuclideanNorm_nonneg _))]
      intro j
      have hcol : A.colL2Norm j = |c⁻¹| * (c • A).colL2Norm j := by
        rw [← colL2Norm_smul, inv_smul_smul₀ hc]
      rw [hcol, abs_inv]
      exact mul_le_mul_of_nonneg_left (colL2Norm_le_maxColEuclideanNorm (c • A) j)
        (inv_nonneg.mpr hcpos.le)

private lemma maxRowEuclideanNorm_smul_real {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A : Matrix m n ℝ) : (c • A).maxRowEuclideanNorm = |c| * A.maxRowEuclideanNorm := by
  rw [← maxColEuclideanNorm_transpose, transpose_smul, maxColEuclideanNorm_smul_real,
    maxColEuclideanNorm_transpose]

private lemma maxColEuclideanNorm_add_le_real {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A + B).maxColEuclideanNorm ≤ A.maxColEuclideanNorm + B.maxColEuclideanNorm := by
  rw [maxColEuclideanNorm_le_iff_colL2Norm _
    (add_nonneg (maxColEuclideanNorm_nonneg A) (maxColEuclideanNorm_nonneg B))]
  intro j
  exact (colL2Norm_add_le A B j).trans
    (add_le_add (colL2Norm_le_maxColEuclideanNorm A j) (colL2Norm_le_maxColEuclideanNorm B j))

private lemma maxRowEuclideanNorm_add_le_real {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [← maxColEuclideanNorm_transpose, transpose_add]
  exact (maxColEuclideanNorm_add_le_real Aᵀ Bᵀ).trans_eq (by
    rw [maxColEuclideanNorm_transpose, maxColEuclideanNorm_transpose])

end PrivateHelpers

/-! ### 1. Vector RMS Norm, Equivalence Chain, and General Induced Operator Norm -/

section VectorRMSAndInduced

variable {m n : Type*} [Fintype n]

/-- The root-mean-square vector norm
$\|v\|_{\mathrm{RMS}} = \|v\|_2 / \sqrt{|n|} = (\frac{1}{|n|} \sum_{i \in n} v_i^2)^{1/2}$ on
`n → ℝ` (evaluating cleanly to `0` when `n` is empty). -/
noncomputable def rmsVecNorm (v : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖ / Real.sqrt (Fintype.card n : ℝ)

/-- Definitional expansion of `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_def (v : n → ℝ) :
    rmsVecNorm v = ‖WithLp.toLp 2 v‖ / Real.sqrt (Fintype.card n : ℝ) := rfl

/-- Explicit root-mean-square formula
`rmsVecNorm v = Real.sqrt ((∑ i, v i ^ 2) / (Fintype.card n : ℝ))`. -/
theorem rmsVecNorm_eq_sqrt_mean_sq (v : n → ℝ) :
    rmsVecNorm v = Real.sqrt ((∑ i : n, v i ^ 2) / (Fintype.card n : ℝ)) := by
  rw [rmsVecNorm_def, norm_toLp_two_eq_sqrt,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Squared root-mean-square norm: `rmsVecNorm v ^ 2 = (∑ i, v i ^ 2) / (Fintype.card n : ℝ)`. -/
theorem rmsVecNorm_sq (v : n → ℝ) :
    rmsVecNorm v ^ 2 = (∑ i : n, v i ^ 2) / (Fintype.card n : ℝ) := by
  rw [rmsVecNorm_eq_sqrt_mean_sq,
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))]

/-- Nonnegativity of `Matrix.rmsVecNorm`. -/
@[simp]
theorem rmsVecNorm_nonneg (v : n → ℝ) : 0 ≤ rmsVecNorm v := by
  rw [rmsVecNorm_def]
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp, grind =]
theorem rmsVecNorm_of_isEmpty [IsEmpty n] (v : n → ℝ) : rmsVecNorm v = 0 := by
  simp [rmsVecNorm_def]

@[simp, grind =]
theorem rmsVecNorm_zero : rmsVecNorm (0 : n → ℝ) = 0 := by
  simp [rmsVecNorm_def]

@[simp]
theorem rmsVecNorm_eq_zero_iff {v : n → ℝ} : rmsVecNorm v = 0 ↔ v = 0 := by
  rcases isEmpty_or_nonempty n with h | _
  · simp [Subsingleton.elim v 0]
  · have hden : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [rmsVecNorm_def, div_eq_zero_iff, or_iff_left hden.ne', norm_eq_zero]
    exact ⟨fun h ↦ funext fun i ↦ congrArg (fun w : WithLp 2 (n → ℝ) ↦ w.ofLp i) h,
      fun h ↦ by subst h; rfl⟩

@[simp, grind =]
theorem rmsVecNorm_neg (v : n → ℝ) : rmsVecNorm (-v) = rmsVecNorm v := by
  simp [rmsVecNorm_def, show WithLp.toLp 2 (-v) = -WithLp.toLp 2 v from rfl]

@[simp, grind =]
theorem rmsVecNorm_smul (c : ℝ) (v : n → ℝ) :
    rmsVecNorm (c • v) = |c| * rmsVecNorm v := by
  rw [rmsVecNorm_def, rmsVecNorm_def, show WithLp.toLp 2 (c • v) = c • WithLp.toLp 2 v from rfl,
    norm_smul, Real.norm_eq_abs, mul_div_assoc]

/-- Triangle inequality for `Matrix.rmsVecNorm`. -/
theorem rmsVecNorm_add_le (u v : n → ℝ) :
    rmsVecNorm (u + v) ≤ rmsVecNorm u + rmsVecNorm v := by
  rw [rmsVecNorm_def, rmsVecNorm_def, rmsVecNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)) (Real.sqrt_nonneg _)

/-- On a nonempty finite type, the RMS norm of a constant vector `fun _ ↦ c` is `|c|`. -/
theorem rmsVecNorm_const [Nonempty n] (c : ℝ) : rmsVecNorm (fun _ : n ↦ c) = |c| := by
  have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rmsVecNorm_eq_sqrt_mean_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hne, Real.sqrt_sq_eq_abs]

/-- On a nonempty finite type, the all-ones vector has unit RMS norm. -/
@[simp]
theorem rmsVecNorm_const_one [Nonempty n] : rmsVecNorm (fun _ : n ↦ (1 : ℝ)) = 1 := by
  simpa only [abs_one] using rmsVecNorm_const (n := n) 1

/-- Bridge between Euclidean and RMS vector norms: `‖WithLp.toLp 2 v‖ = √|n| * rmsVecNorm v`. -/
theorem norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm v := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Subsingleton.elim v 0]; simp
  · have hne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    rw [rmsVecNorm_def, mul_div_cancel₀ _ hne]

/-- Vector norm inequality `‖v‖_∞ ≤ ‖v‖_2` on `n → ℝ`. -/
theorem linfty_le_l2 (v : n → ℝ) : ‖WithLp.toLp ⊤ v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (norm_toLp_top_le_iff (norm_nonneg _)).mpr fun i ↦ ?_
  rw [← Real.sqrt_sq_eq_abs, norm_toLp_two_eq_sqrt]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Vector norm inequality `‖v‖_2 ≤ ‖v‖_1` on `n → ℝ`. -/
theorem l2_le_l1 (v : n → ℝ) : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 1 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq, norm_toLp_one_eq_sum]
  calc ∑ i : n, v i ^ 2 = ∑ i : n, |v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    _ ≤ (∑ i : n, |v i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _

/-- Vector norm inequality `‖v‖_1 ≤ √|n| * ‖v‖_2` on `n → ℝ` (Cauchy–Schwarz). -/
theorem l1_le_sqrt_card_mul_l2 (v : n → ℝ) :
    ‖WithLp.toLp 1 v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp 2 v‖ := by
  rw [norm_toLp_one_eq_sum, norm_toLp_two_eq_sqrt]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc (∑ i : n, |v i|) ^ 2
      = (∑ i : n, 1 * |v i|) ^ 2 := by simp
    _ ≤ (∑ _i : n, (1 : ℝ) ^ 2) * ∑ i : n, |v i| ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (Fintype.card n : ℝ) * ∑ i : n, v i ^ 2 := by
        simp [sq_abs]

/-- Vector norm inequality `‖v‖_2 ≤ √|n| * ‖v‖_∞` on `n → ℝ`. -/
theorem l2_le_sqrt_card_mul_linfty (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_toLp_two_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : n, v i ^ 2 ≤ ∑ _i : n, ‖WithLp.toLp ⊤ v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm_toLp_top v i) 2
    _ = (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Vector norm inequality `‖v‖_1 ≤ |n| * ‖v‖_∞` on `n → ℝ`. -/
theorem l1_le_card_mul_linfty (v : n → ℝ) :
    ‖WithLp.toLp 1 v‖ ≤ (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
  rw [norm_toLp_one_eq_sum]
  calc ∑ i : n, |v i| ≤ ∑ _i : n, ‖WithLp.toLp ⊤ v‖ :=
        Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm_toLp_top v i
    _ = (Fintype.card n : ℝ) * ‖WithLp.toLp ⊤ v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The RMS norm never exceeds the `ℓ_∞` norm: `rmsVecNorm v ≤ ‖WithLp.toLp ⊤ v‖`. -/
theorem rmsVecNorm_le_linfty (v : n → ℝ) : rmsVecNorm v ≤ ‖WithLp.toLp ⊤ v‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [rmsVecNorm_def, div_le_iff₀ hpos, mul_comm]
    exact l2_le_sqrt_card_mul_linfty v

/-- The `ℓ_∞` norm never exceeds `√|n|` times the RMS norm. -/
theorem linfty_le_sqrt_card_mul_rmsVecNorm (v : n → ℝ) :
    ‖WithLp.toLp ⊤ v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm v := by
  rw [← norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm]
  exact linfty_le_l2 v

/-- The `ℓ_1` norm never exceeds `|n|` times the RMS norm. -/
theorem l1_le_card_mul_rmsVecNorm (v : n → ℝ) :
    ‖WithLp.toLp 1 v‖ ≤ (Fintype.card n : ℝ) * rmsVecNorm v := by
  calc ‖WithLp.toLp 1 v‖ ≤ Real.sqrt (Fintype.card n : ℝ) * ‖WithLp.toLp 2 v‖ :=
        l1_le_sqrt_card_mul_l2 v
    _ = Real.sqrt (Fintype.card n : ℝ) *
          (Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm v) := by
        rw [norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm]
    _ = (Fintype.card n : ℝ) * rmsVecNorm v := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Induced matrix operator norm of `A : Matrix m n ℝ` from input gauge `p : (n → ℝ) → ℝ` to
output gauge `q : (m → ℝ) → ℝ`:
$\|A\|_{p \to q} = \sup \{q(A x) \mid p(x) \le 1\}$. -/
noncomputable def inducedMatOpNorm (p : (n → ℝ) → ℝ) (q : (m → ℝ) → ℝ)
    (A : Matrix m n ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)}

/-- Definitional expansion of `Matrix.inducedMatOpNorm`. -/
theorem inducedMatOpNorm_def (p : (n → ℝ) → ℝ) (q : (m → ℝ) → ℝ) (A : Matrix m n ℝ) :
    inducedMatOpNorm p q A = sSup {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)} := rfl

/-- When the unit-ball image attains a greatest value `C`, `inducedMatOpNorm p q A = C`. -/
theorem inducedMatOpNorm_eq_of_isGreatest {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    {A : Matrix m n ℝ} {C : ℝ}
    (hC : IsGreatest {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)} C) :
    inducedMatOpNorm p q A = C :=
  inducedMatOpNorm_def p q A ▸ hC.csSup_eq

/-- Nonnegativity of `Matrix.inducedMatOpNorm` when `p 0 ≤ 1`, `0 ≤ q 0`, and the image set is
bounded above. -/
theorem inducedMatOpNorm_nonneg {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) (hq0 : 0 ≤ q 0) (A : Matrix m n ℝ)
    (hbdd : BddAbove {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)}) :
    0 ≤ inducedMatOpNorm p q A :=
  inducedMatOpNorm_def p q A ▸ hq0.trans (le_csSup hbdd ⟨0, hp0, by rw [mulVec_zero]⟩)

/-- Vanishing of `Matrix.inducedMatOpNorm` at `A = 0` when `p 0 ≤ 1` and `q 0 = 0`. -/
theorem inducedMatOpNorm_zero {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) (hq0 : q 0 = 0) :
    inducedMatOpNorm p q (0 : Matrix m n ℝ) = 0 :=
  inducedMatOpNorm_eq_of_isGreatest ⟨⟨0, hp0, by rw [zero_mulVec, hq0]⟩, fun _ ⟨_, _, ht⟩ ↦ by
    rw [ht, zero_mulVec, hq0]⟩

/-- Upper bound `q (A *ᵥ x) ≤ inducedMatOpNorm p q A` for every `x` with `p x ≤ 1`. -/
theorem apply_le_inducedMatOpNorm_of_le_one {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    {A : Matrix m n ℝ}
    (hbdd : BddAbove {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)})
    {x : n → ℝ} (hx : p x ≤ 1) :
    q (A *ᵥ x) ≤ inducedMatOpNorm p q A :=
  inducedMatOpNorm_def p q A ▸ le_csSup hbdd ⟨x, hx, rfl⟩

/-- Homogeneous operator bound `q (A *ᵥ x) ≤ inducedMatOpNorm p q A * p x`. -/
theorem apply_le_inducedMatOpNorm_mul {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    {A : Matrix m n ℝ}
    (hbdd : BddAbove {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)})
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_smul : ∀ (c : ℝ) (x : n → ℝ), p (c • x) = |c| * p x)
    (hq_smul : ∀ (c : ℝ) (y : m → ℝ), q (c • y) = |c| * q y)
    (hker : ∀ x : n → ℝ, p x = 0 → q (A *ᵥ x) = 0)
    (x : n → ℝ) :
    q (A *ᵥ x) ≤ inducedMatOpNorm p q A * p x := by
  rcases eq_or_lt_of_le (hp_nonneg x) with hp0 | hp_pos
  · rw [hker x hp0.symm, ← hp0, mul_zero]
  · let u : n → ℝ := (p x)⁻¹ • x
    have hu : p u ≤ 1 := by
      rw [hp_smul, abs_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    have hbound := apply_le_inducedMatOpNorm_of_le_one (A := A) hbdd hu
    rw [mulVec_smul, hq_smul, abs_of_nonneg (inv_nonneg.mpr hp_pos.le)] at hbound
    exact ((inv_mul_le_iff₀ hp_pos).mp hbound).trans_eq (mul_comm _ _)

/-- Sufficient upper bound for `Matrix.inducedMatOpNorm`: if `q (A *ᵥ x) ≤ C * p x` for all `x`,
then `inducedMatOpNorm p q A ≤ C`. -/
theorem inducedMatOpNorm_le_of_forall {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : n → ℝ, q (A *ᵥ x) ≤ C * p x) :
    inducedMatOpNorm p q A ≤ C := by
  rw [inducedMatOpNorm_def]
  refine csSup_le ⟨q (A *ᵥ 0), 0, hp0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hbound x).trans (mul_le_of_le_one_right hC hx)

/-- Universal upper-bound characterization of `Matrix.inducedMatOpNorm` when the unit-ball image
is bounded above. -/
theorem inducedMatOpNorm_le_iff {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_smul : ∀ (c : ℝ) (x : n → ℝ), p (c • x) = |c| * p x)
    (hq_smul : ∀ (c : ℝ) (y : m → ℝ), q (c • y) = |c| * q y)
    {A : Matrix m n ℝ}
    (hbdd : BddAbove {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)})
    (hker : ∀ x : n → ℝ, p x = 0 → q (A *ᵥ x) = 0)
    {C : ℝ} (hC : 0 ≤ C) :
    inducedMatOpNorm p q A ≤ C ↔ ∀ x : n → ℝ, q (A *ᵥ x) ≤ C * p x := by
  have hp0 : p 0 ≤ 1 := by
    have hz := hp_smul 0 0
    rw [zero_smul, abs_zero, zero_mul] at hz
    linarith
  refine ⟨fun hAC x ↦ (apply_le_inducedMatOpNorm_mul hbdd hp_nonneg hp_smul hq_smul hker x).trans
      (mul_le_mul_of_nonneg_right hAC (hp_nonneg x)),
    inducedMatOpNorm_le_of_forall hp0 hC⟩

/-- Negation invariance of `Matrix.inducedMatOpNorm` when `q` is even. -/
theorem inducedMatOpNorm_neg {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hq_neg : ∀ y : m → ℝ, q (-y) = q y) (A : Matrix m n ℝ) :
    inducedMatOpNorm p q (-A) = inducedMatOpNorm p q A := by
  rw [inducedMatOpNorm_def, inducedMatOpNorm_def]
  congr 1; ext t
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [neg_mulVec, hq_neg]

/-- Absolute homogeneity of `Matrix.inducedMatOpNorm` when `q` is absolutely homogeneous. -/
theorem inducedMatOpNorm_smul {p : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) (hq0 : q 0 = 0)
    (hq_smul : ∀ (c : ℝ) (y : m → ℝ), q (c • y) = |c| * q y)
    (c : ℝ) (A : Matrix m n ℝ) :
    inducedMatOpNorm p q (c • A) = |c| * inducedMatOpNorm p q A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [inducedMatOpNorm_zero hp0 hq0]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    let S := {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q (A *ᵥ x)}
    let Sc := {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = q ((c • A) *ᵥ x)}
    change sSup Sc = |c| * sSup S
    by_cases hbdd : BddAbove S
    · have hbdd_c : BddAbove Sc := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨|c| * M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [smul_mulVec, hq_smul]
        exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hc_pos.le
      have hne : S.Nonempty := ⟨q (A *ᵥ 0), 0, hp0, rfl⟩
      have hne_c : Sc.Nonempty := ⟨q ((c • A) *ᵥ 0), 0, hp0, rfl⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le hne_c ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [smul_mulVec, hq_smul]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc_pos.le
      · rw [← le_inv_mul_iff₀ hc_pos, mul_comm]
        refine csSup_le hne ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [le_mul_inv_iff₀ hc_pos, mul_comm, ← hq_smul, ← smul_mulVec]
        exact le_csSup hbdd_c ⟨x, hx, rfl⟩
    · have hnb_c : ¬ BddAbove Sc := by
        rintro ⟨M, hM⟩
        apply hbdd
        refine ⟨|c|⁻¹ * M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have ht' := hM ⟨x, hx, rfl⟩
        rw [smul_mulVec, hq_smul] at ht'
        exact (le_inv_mul_iff₀ hc_pos).mpr ht'
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb_c, mul_zero]

/-- Output gauge comparison for induced operator norms: if `q y ≤ ρ * c y` for all `y` with
`0 ≤ ρ`, then `inducedMatOpNorm p q A ≤ ρ * inducedMatOpNorm p c A`. -/
theorem inducedMatOpNorm_le_mul_of_output_le {p : (n → ℝ) → ℝ} {q c : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hqc : ∀ y : m → ℝ, q y ≤ ρ * c y) (A : Matrix m n ℝ)
    (hbdd_c : BddAbove {t : ℝ | ∃ x : n → ℝ, p x ≤ 1 ∧ t = c (A *ᵥ x)}) :
    inducedMatOpNorm p q A ≤ ρ * inducedMatOpNorm p c A := by
  rw [inducedMatOpNorm_def]
  refine csSup_le ⟨q (A *ᵥ 0), 0, hp0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hqc (A *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (apply_le_inducedMatOpNorm_of_le_one hbdd_c hx) hρ)

/-- Input gauge comparison for induced operator norms: if `c x ≤ ρ * p x` for all `x` with `0 ≤ ρ`,
then `inducedMatOpNorm p q A ≤ ρ * inducedMatOpNorm c q A`. -/
theorem inducedMatOpNorm_le_mul_of_input_le {p c : (n → ℝ) → ℝ} {q : (m → ℝ) → ℝ}
    (hp0 : p 0 ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hcp : ∀ x : n → ℝ, c x ≤ ρ * p x)
    (hc_nonneg : ∀ x, 0 ≤ c x)
    (hc_smul : ∀ (a : ℝ) (x : n → ℝ), c (a • x) = |a| * c x)
    (hq_smul : ∀ (a : ℝ) (y : m → ℝ), q (a • y) = |a| * q y)
    (A : Matrix m n ℝ)
    (hbdd_c : BddAbove {t : ℝ | ∃ x : n → ℝ, c x ≤ 1 ∧ t = q (A *ᵥ x)})
    (hker_c : ∀ x : n → ℝ, c x = 0 → q (A *ᵥ x) = 0) :
    inducedMatOpNorm p q A ≤ ρ * inducedMatOpNorm c q A := by
  rw [inducedMatOpNorm_def]
  refine csSup_le ⟨q (A *ᵥ 0), 0, hp0, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  calc q (A *ᵥ x)
      ≤ inducedMatOpNorm c q A * c x :=
        apply_le_inducedMatOpNorm_mul hbdd_c hc_nonneg hc_smul hq_smul hker_c x
    _ ≤ inducedMatOpNorm c q A * (ρ * p x) := by
        refine mul_le_mul_of_nonneg_left (hcp x) ?_
        have h0 : c 0 = 0 := by simpa using hc_smul 0 0
        have hq0 : q 0 = 0 := by simpa using hq_smul 0 0
        exact inducedMatOpNorm_nonneg (by rw [h0]; exact zero_le_one) (by rw [hq0]) A hbdd_c
    _ ≤ inducedMatOpNorm c q A * ρ := by
        have hnn : 0 ≤ inducedMatOpNorm c q A := by
          have h0 : c 0 = 0 := by simpa using hc_smul 0 0
          have hq0 : q 0 = 0 := by simpa using hq_smul 0 0
          exact inducedMatOpNorm_nonneg (by rw [h0]; exact zero_le_one) (by rw [hq0]) A hbdd_c
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ hx) hnn
    _ = ρ * inducedMatOpNorm c q A := mul_comm _ _

end VectorRMSAndInduced

/-! ### 2. Matrix RMS and Mixed Operator Norms -/

section MatrixRMSNorms

variable {m n k : Type*}

/-- The $\mathrm{RMS} \to \mathrm{RMS}$ operator norm
$\|A\|_{\mathrm{RMS} \to \mathrm{RMS}} = \sqrt{|n|/|m|}\,\|A\|_2$ of `A : Matrix m n ℝ`
(evaluating cleanly to `0` when `m` or `n` is empty). -/
noncomputable def rmsOpNorm [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * spectralNorm A

/-- Definitional expansion of `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_def [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    rmsOpNorm A = Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * spectralNorm A := rfl

@[simp]
theorem rmsOpNorm_nonneg [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ rmsOpNorm A :=
  mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg A)

@[simp, grind =]
theorem rmsOpNorm_of_isEmpty_left [Fintype m] [IsEmpty m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : rmsOpNorm A = 0 := by
  simp [rmsOpNorm_def]

@[simp, grind =]
theorem rmsOpNorm_of_isEmpty_right [Fintype m] [Fintype n] [IsEmpty n] [DecidableEq n]
    (A : Matrix m n ℝ) : rmsOpNorm A = 0 := by
  simp [rmsOpNorm_def]

@[simp, grind =]
theorem rmsOpNorm_zero [Fintype m] [Fintype n] [DecidableEq n] :
    rmsOpNorm (0 : Matrix m n ℝ) = 0 := by
  simp [rmsOpNorm_def]

@[simp]
theorem rmsOpNorm_eq_zero_iff [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} : rmsOpNorm A = 0 ↔ A = 0 := by
  rcases isEmpty_or_nonempty m with _ | _
  · have hA : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i; subst hA; simp
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j; subst hA; simp
    · have hpos : 0 < Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr Fintype.card_pos)
          (Nat.cast_pos.mpr Fintype.card_pos))
      rw [rmsOpNorm_def, mul_eq_zero, or_iff_right hpos.ne', spectralNorm_eq_zero_iff]

@[simp, grind =]
theorem rmsOpNorm_neg [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    rmsOpNorm (-A) = rmsOpNorm A := by
  simp [rmsOpNorm_def]

@[simp, grind =]
theorem rmsOpNorm_smul [Fintype m] [Fintype n] [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    rmsOpNorm (c • A) = |c| * rmsOpNorm A := by
  rw [rmsOpNorm_def, rmsOpNorm_def, spectralNorm_smul]; ring

/-- Triangle inequality for `Matrix.rmsOpNorm`. -/
theorem rmsOpNorm_add_le [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    rmsOpNorm (A + B) ≤ rmsOpNorm A + rmsOpNorm B := by
  rw [rmsOpNorm_def, rmsOpNorm_def, rmsOpNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (spectralNorm_add_le A B) (Real.sqrt_nonneg _)

/-- Submultiplicativity of `Matrix.rmsOpNorm` across compatible matrix dimensions. -/
theorem rmsOpNorm_mul_le [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    rmsOpNorm (A * B) ≤ rmsOpNorm A * rmsOpNorm B := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hAB : A * B = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [hAB, rmsOpNorm_zero]
    exact mul_nonneg (rmsOpNorm_nonneg A) (rmsOpNorm_nonneg B)
  · have hn0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
        ((Fintype.card k : ℝ) / (Fintype.card n : ℝ)) =
        (Fintype.card k : ℝ) / (Fintype.card m : ℝ) := by field_simp [hn0]
    rw [rmsOpNorm_def, rmsOpNorm_def, rmsOpNorm_def]
    calc Real.sqrt ((Fintype.card k : ℝ) / (Fintype.card m : ℝ)) * spectralNorm (A * B)
        ≤ Real.sqrt ((Fintype.card k : ℝ) / (Fintype.card m : ℝ)) *
            (spectralNorm A * spectralNorm B) :=
          mul_le_mul_of_nonneg_left (spectralNorm_mul_le A B) (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) *
            Real.sqrt ((Fintype.card k : ℝ) / (Fintype.card n : ℝ))) *
            (spectralNorm A * spectralNorm B) := by
          rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hmul]
      _ = (Real.sqrt ((Fintype.card n : ℝ) / (Fintype.card m : ℝ)) * spectralNorm A) *
            (Real.sqrt ((Fintype.card k : ℝ) / (Fintype.card n : ℝ)) * spectralNorm B) := by
          ring

/-- Vector RMS action bound: `rmsVecNorm (A *ᵥ x) ≤ rmsOpNorm A * rmsVecNorm x`. -/
theorem rmsVecNorm_mulVec_le_rmsOpNorm_mul [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    rmsVecNorm (A *ᵥ x) ≤ rmsOpNorm A * rmsVecNorm x := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp
  · rcases isEmpty_or_nonempty n with _ | _
    · have hAx : A *ᵥ x = 0 := by ext i; simp [mulVec, dotProduct]
      simp [hAx]
    · have hm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have hlin : ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ :=
        norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)
      have hAx_norm : ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
      rw [rmsVecNorm_def, hAx_norm, rmsOpNorm_def, rmsVecNorm_def,
        Real.sqrt_div (Nat.cast_nonneg _)]
      calc ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ / Real.sqrt (Fintype.card m : ℝ)
          ≤ (spectralNorm A * ‖WithLp.toLp 2 x‖) / Real.sqrt (Fintype.card m : ℝ) :=
            div_le_div_of_nonneg_right hlin hm_pos.le
        _ = Real.sqrt (Fintype.card n : ℝ) / Real.sqrt (Fintype.card m : ℝ) * spectralNorm A *
              (‖WithLp.toLp 2 x‖ / Real.sqrt (Fintype.card n : ℝ)) := by
            field_simp [hm_pos.ne', hn_pos.ne']

/-- The induced $\ell_2 \to \mathrm{RMS}$ operator norm
$\|A\|_{2 \to \mathrm{RMS}} = \|A\|_2 / \sqrt{|m|}$. -/
noncomputable def l2ToRmsOpNorm [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  spectralNorm A / Real.sqrt (Fintype.card m : ℝ)

/-- Definitional expansion of `Matrix.l2ToRmsOpNorm`. -/
theorem l2ToRmsOpNorm_def [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    A.l2ToRmsOpNorm = spectralNorm A / Real.sqrt (Fintype.card m : ℝ) := rfl

@[simp]
theorem l2ToRmsOpNorm_nonneg [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    0 ≤ A.l2ToRmsOpNorm :=
  div_nonneg (spectralNorm_nonneg A) (Real.sqrt_nonneg _)

@[simp, grind =]
theorem l2ToRmsOpNorm_zero [Fintype m] [Fintype n] [DecidableEq n] :
    (0 : Matrix m n ℝ).l2ToRmsOpNorm = 0 := by
  simp [l2ToRmsOpNorm_def]

@[simp, grind =]
theorem l2ToRmsOpNorm_neg [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (-A).l2ToRmsOpNorm = A.l2ToRmsOpNorm := by
  simp [l2ToRmsOpNorm_def]

@[simp, grind =]
theorem l2ToRmsOpNorm_smul [Fintype m] [Fintype n] [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).l2ToRmsOpNorm = |c| * A.l2ToRmsOpNorm := by
  rw [l2ToRmsOpNorm_def, l2ToRmsOpNorm_def, spectralNorm_smul, mul_div_assoc]

/-- Columnwise RMS norm $\|A_{\cdot j}\|_{\mathrm{RMS}} = \|A_{\cdot j}\|_2 / \sqrt{|m|}$. -/
noncomputable def colRMSNorm [Fintype m] (A : Matrix m n ℝ) (j : n) : ℝ :=
  A.colL2Norm j / Real.sqrt (Fintype.card m : ℝ)

/-- Definitional expansion of `Matrix.colRMSNorm`. -/
theorem colRMSNorm_def [Fintype m] (A : Matrix m n ℝ) (j : n) :
    A.colRMSNorm j = A.colL2Norm j / Real.sqrt (Fintype.card m : ℝ) := rfl

/-- `A.colRMSNorm j` equals `rmsVecNorm (A.col j)`. -/
theorem colRMSNorm_eq_rmsVecNorm [Fintype m] (A : Matrix m n ℝ) (j : n) :
    A.colRMSNorm j = rmsVecNorm (A.col j) := by
  rw [colRMSNorm_def, rmsVecNorm_def, colL2Norm_def, rowL2Norm_eq_norm_toLp]; rfl

/-- Rowwise RMS norm $\|A_{i \cdot}\|_{\mathrm{RMS}} = \|A_{i \cdot}\|_2 / \sqrt{|n|}$. -/
noncomputable def rowRMSNorm [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ :=
  A.rowL2Norm i / Real.sqrt (Fintype.card n : ℝ)

/-- Definitional expansion of `Matrix.rowRMSNorm`. -/
theorem rowRMSNorm_def [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowRMSNorm i = A.rowL2Norm i / Real.sqrt (Fintype.card n : ℝ) := rfl

/-- `A.rowRMSNorm i` equals `rmsVecNorm (A i)`. -/
theorem rowRMSNorm_eq_rmsVecNorm [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowRMSNorm i = rmsVecNorm (A i) := by
  rw [rowRMSNorm_def, rmsVecNorm_def, rowL2Norm_eq_norm_toLp]

@[simp, grind =]
theorem colRMSNorm_transpose [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Aᵀ.colRMSNorm i = A.rowRMSNorm i := by
  rw [colRMSNorm_def, rowRMSNorm_def, colL2Norm_transpose]

@[simp, grind =]
theorem rowRMSNorm_transpose [Fintype m] (A : Matrix m n ℝ) (j : n) :
    Aᵀ.rowRMSNorm j = A.colRMSNorm j := by
  rw [rowRMSNorm_def, colRMSNorm_def, rowL2Norm_transpose]

@[simp] theorem colRMSNorm_nonneg [Fintype m] (A : Matrix m n ℝ) (j : n) :
    0 ≤ A.colRMSNorm j := by rw [colRMSNorm_eq_rmsVecNorm]; exact rmsVecNorm_nonneg _

@[simp] theorem rowRMSNorm_nonneg [Fintype n] (A : Matrix m n ℝ) (i : m) :
    0 ≤ A.rowRMSNorm i := by rw [rowRMSNorm_eq_rmsVecNorm]; exact rmsVecNorm_nonneg _

@[simp, grind =] theorem colRMSNorm_zero [Fintype m] (j : n) :
    (0 : Matrix m n ℝ).colRMSNorm j = 0 := by simp [colRMSNorm_def]

@[simp, grind =] theorem rowRMSNorm_zero [Fintype n] (i : m) :
    (0 : Matrix m n ℝ).rowRMSNorm i = 0 := by simp [rowRMSNorm_def]

@[simp, grind =] theorem colRMSNorm_neg [Fintype m] (A : Matrix m n ℝ) (j : n) :
    (-A).colRMSNorm j = A.colRMSNorm j := by simp [colRMSNorm_def]

@[simp, grind =] theorem rowRMSNorm_neg [Fintype n] (A : Matrix m n ℝ) (i : m) :
    (-A).rowRMSNorm i = A.rowRMSNorm i := by simp [rowRMSNorm_def]

@[simp, grind =] theorem colRMSNorm_smul [Fintype m] (c : ℝ) (A : Matrix m n ℝ) (j : n) :
    (c • A).colRMSNorm j = |c| * A.colRMSNorm j := by
  rw [colRMSNorm_def, colRMSNorm_def, colL2Norm_smul, mul_div_assoc]

@[simp, grind =] theorem rowRMSNorm_smul [Fintype n] (c : ℝ) (A : Matrix m n ℝ) (i : m) :
    (c • A).rowRMSNorm i = |c| * A.rowRMSNorm i := by
  rw [rowRMSNorm_def, rowRMSNorm_def, rowL2Norm_smul, mul_div_assoc]

/-- Triangle inequality for `Matrix.colRMSNorm`. -/
theorem colRMSNorm_add_le [Fintype m] (A B : Matrix m n ℝ) (j : n) :
    (A + B).colRMSNorm j ≤ A.colRMSNorm j + B.colRMSNorm j := by
  rw [colRMSNorm_def, colRMSNorm_def, colRMSNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (colL2Norm_add_le A B j) (Real.sqrt_nonneg _)

/-- Triangle inequality for `Matrix.rowRMSNorm`. -/
theorem rowRMSNorm_add_le [Fintype n] (A B : Matrix m n ℝ) (i : m) :
    (A + B).rowRMSNorm i ≤ A.rowRMSNorm i + B.rowRMSNorm i := by
  rw [rowRMSNorm_def, rowRMSNorm_def, rowRMSNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (rowL2Norm_add_le A B i) (Real.sqrt_nonneg _)

/-- Maximum column RMS norm $\max_j \|A_{\cdot j}\|_{\mathrm{RMS}}$ (the induced
$\ell_1 \to \mathrm{RMS}$ operator norm). -/
noncomputable def maxColRMSNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  A.maxColEuclideanNorm / Real.sqrt (Fintype.card m : ℝ)

/-- Definitional expansion of `Matrix.maxColRMSNorm`. -/
theorem maxColRMSNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.maxColRMSNorm = A.maxColEuclideanNorm / Real.sqrt (Fintype.card m : ℝ) := rfl

/-- Maximum row RMS norm $\max_i \|A_{i \cdot}\|_{\mathrm{RMS}}$. -/
noncomputable def maxRowRMSNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  A.maxRowEuclideanNorm / Real.sqrt (Fintype.card n : ℝ)

/-- Definitional expansion of `Matrix.maxRowRMSNorm`. -/
theorem maxRowRMSNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.maxRowRMSNorm = A.maxRowEuclideanNorm / Real.sqrt (Fintype.card n : ℝ) := rfl

@[simp, grind =] theorem maxRowRMSNorm_transpose [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ.maxRowRMSNorm = A.maxColRMSNorm := by
  rw [maxRowRMSNorm_def, maxColRMSNorm_def, maxRowEuclideanNorm_transpose]

@[simp, grind =] theorem maxColRMSNorm_transpose [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ.maxColRMSNorm = A.maxRowRMSNorm := by
  rw [maxColRMSNorm_def, maxRowRMSNorm_def, maxColEuclideanNorm_transpose]

@[simp] theorem maxColRMSNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.maxColRMSNorm := div_nonneg (maxColEuclideanNorm_nonneg A) (Real.sqrt_nonneg _)

@[simp] theorem maxRowRMSNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.maxRowRMSNorm := div_nonneg (maxRowEuclideanNorm_nonneg A) (Real.sqrt_nonneg _)

@[simp, grind =] theorem maxColRMSNorm_zero [Fintype m] [Fintype n] :
    (0 : Matrix m n ℝ).maxColRMSNorm = 0 := by simp [maxColRMSNorm_def]

@[simp, grind =] theorem maxRowRMSNorm_zero [Fintype m] [Fintype n] :
    (0 : Matrix m n ℝ).maxRowRMSNorm = 0 := by simp [maxRowRMSNorm_def]

@[simp, grind =]
theorem maxColRMSNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).maxColRMSNorm = |c| * A.maxColRMSNorm := by
  rw [maxColRMSNorm_def, maxColRMSNorm_def, maxColEuclideanNorm_smul_real, mul_div_assoc]

@[simp, grind =]
theorem maxRowRMSNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).maxRowRMSNorm = |c| * A.maxRowRMSNorm := by
  rw [maxRowRMSNorm_def, maxRowRMSNorm_def, maxRowEuclideanNorm_smul_real, mul_div_assoc]

@[simp, grind =]
theorem maxColRMSNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).maxColRMSNorm = A.maxColRMSNorm := by
  rw [show (-A : Matrix m n ℝ) = (-1 : ℝ) • A by simp, maxColRMSNorm_smul, abs_neg, abs_one,
    one_mul]

@[simp, grind =]
theorem maxRowRMSNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).maxRowRMSNorm = A.maxRowRMSNorm := by
  rw [← maxColRMSNorm_transpose, transpose_neg, maxColRMSNorm_neg, maxColRMSNorm_transpose]

/-- Triangle inequality for `Matrix.maxColRMSNorm`. -/
theorem maxColRMSNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).maxColRMSNorm ≤ A.maxColRMSNorm + B.maxColRMSNorm := by
  rw [maxColRMSNorm_def, maxColRMSNorm_def, maxColRMSNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (maxColEuclideanNorm_add_le_real A B) (Real.sqrt_nonneg _)

/-- Triangle inequality for `Matrix.maxRowRMSNorm`. -/
theorem maxRowRMSNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).maxRowRMSNorm ≤ A.maxRowRMSNorm + B.maxRowRMSNorm := by
  rw [maxRowRMSNorm_def, maxRowRMSNorm_def, maxRowRMSNorm_def, ← add_div]
  exact div_le_div_of_nonneg_right (maxRowEuclideanNorm_add_le_real A B) (Real.sqrt_nonneg _)

/-- Every column RMS norm is bounded above by `Matrix.maxColRMSNorm`. -/
theorem colRMSNorm_le_maxColRMSNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) (j : n) :
    A.colRMSNorm j ≤ A.maxColRMSNorm :=
  div_le_div_of_nonneg_right (colL2Norm_le_maxColEuclideanNorm A j) (Real.sqrt_nonneg _)

/-- Every row RMS norm is bounded above by `Matrix.maxRowRMSNorm`. -/
theorem rowRMSNorm_le_maxRowRMSNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    A.rowRMSNorm i ≤ A.maxRowRMSNorm :=
  div_le_div_of_nonneg_right (rowL2Norm_le_maxRowEuclideanNorm A i) (Real.sqrt_nonneg _)

theorem maxColRMSNorm_le_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.maxColRMSNorm ≤ c ↔ ∀ j : n, A.colRMSNorm j ≤ c := by
  rcases isEmpty_or_nonempty m with _ | _
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
    subst hA0; simp [hc]
  · have hpos : 0 < Real.sqrt (Fintype.card m : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [maxColRMSNorm_def, div_le_iff₀ hpos,
      maxColEuclideanNorm_le_iff_colL2Norm _ (mul_nonneg hc hpos.le)]
    exact forall_congr' fun j ↦ by rw [colRMSNorm_def, div_le_iff₀ hpos]

theorem maxRowRMSNorm_le_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.maxRowRMSNorm ≤ c ↔ ∀ i : m, A.rowRMSNorm i ≤ c := by
  rw [← maxColRMSNorm_transpose, maxColRMSNorm_le_iff Aᵀ hc]
  exact forall_congr' fun i ↦ by rw [colRMSNorm_transpose]

/-- The induced $\mathrm{RMS} \to \ell_\infty$ operator norm
$\|A\|_{\mathrm{RMS} \to \ell_\infty} = \sqrt{|n|}\,r_{\max}(A)$. -/
noncomputable def rmsToLinftyOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (Fintype.card n : ℝ) * A.maxRowEuclideanNorm

/-- Definitional expansion of `Matrix.rmsToLinftyOpNorm`. -/
theorem rmsToLinftyOpNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.rmsToLinftyOpNorm = Real.sqrt (Fintype.card n : ℝ) * A.maxRowEuclideanNorm := rfl

/-- `A.rmsToLinftyOpNorm` equals `|n| * A.maxRowRMSNorm`. -/
theorem rmsToLinftyOpNorm_eq_card_mul_maxRowRMSNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    A.rmsToLinftyOpNorm = (Fintype.card n : ℝ) * A.maxRowRMSNorm := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [rmsToLinftyOpNorm_def]
  · have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hsq : Real.sqrt (Fintype.card n : ℝ) ^ 2 = (Fintype.card n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    rw [rmsToLinftyOpNorm_def, maxRowRMSNorm_def]
    field_simp [hpos.ne']
    rw [hsq, mul_comm]

@[simp] theorem rmsToLinftyOpNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ A.rmsToLinftyOpNorm := mul_nonneg (Real.sqrt_nonneg _) (maxRowEuclideanNorm_nonneg A)

@[simp, grind =] theorem rmsToLinftyOpNorm_zero [Fintype m] [Fintype n] :
    (0 : Matrix m n ℝ).rmsToLinftyOpNorm = 0 := by simp [rmsToLinftyOpNorm_def]

@[simp, grind =]
theorem rmsToLinftyOpNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).rmsToLinftyOpNorm = |c| * A.rmsToLinftyOpNorm := by
  rw [rmsToLinftyOpNorm_def, rmsToLinftyOpNorm_def, maxRowEuclideanNorm_smul_real]; ring

@[simp, grind =]
theorem rmsToLinftyOpNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).rmsToLinftyOpNorm = A.rmsToLinftyOpNorm := by
  rw [show (-A : Matrix m n ℝ) = (-1 : ℝ) • A by simp, rmsToLinftyOpNorm_smul, abs_neg, abs_one,
    one_mul]

/-- Triangle inequality for `Matrix.rmsToLinftyOpNorm`. -/
theorem rmsToLinftyOpNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rmsToLinftyOpNorm ≤ A.rmsToLinftyOpNorm + B.rmsToLinftyOpNorm := by
  rw [rmsToLinftyOpNorm_def, rmsToLinftyOpNorm_def, rmsToLinftyOpNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (maxRowEuclideanNorm_add_le_real A B) (Real.sqrt_nonneg _)

theorem rmsToLinftyOpNorm_le_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    A.rmsToLinftyOpNorm ≤ c ↔ ∀ i : m, Real.sqrt (Fintype.card n : ℝ) * A.rowL2Norm i ≤ c := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j; subst hA0; simp [hc]
  · have hpos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rw [rmsToLinftyOpNorm_def, mul_comm, ← le_div_iff₀ hpos,
      maxRowEuclideanNorm_le_iff_rowL2Norm _ (div_nonneg hc hpos.le)]
    exact forall_congr' fun i ↦ by rw [le_div_iff₀ hpos, mul_comm]

end MatrixRMSNorms

/-! ### 3. Closed-Form Evaluation of Ten Induced Matrix Operator Norms -/

section InducedOperatorNormEvals

private lemma toLp_two_mulVec_eq_sum {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    WithLp.toLp 2 (A *ᵥ x) = ∑ j : n, x j • WithLp.toLp 2 (A.col j) := by
  apply (WithLp.linearEquiv 2 ℝ (m → ℝ)).injective
  ext i
  rw [map_sum]
  simp only [WithLp.linearEquiv_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma norm_toLp_two_mulVec_le_maxColEuclideanNorm (A : Matrix m n ℝ) {x : n → ℝ}
    (hx : ‖WithLp.toLp 1 x‖ ≤ 1) : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ A.maxColEuclideanNorm := by
  rw [toLp_two_mulVec_eq_sum]
  calc ‖∑ j : n, x j • WithLp.toLp 2 (A.col j)‖
      ≤ ∑ j : n, ‖x j • WithLp.toLp 2 (A.col j)‖ := norm_sum_le _ _
    _ = ∑ j : n, |x j| * A.colL2Norm j := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, colL2Norm_def, rowL2Norm_eq_norm_toLp]; rfl
    _ ≤ ∑ j : n, |x j| * A.maxColEuclideanNorm := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (colL2Norm_le_maxColEuclideanNorm A j) (abs_nonneg _)
    _ = ‖WithLp.toLp 1 x‖ * A.maxColEuclideanNorm := by
        rw [← Finset.sum_mul, norm_toLp_one_eq_sum]
    _ ≤ A.maxColEuclideanNorm := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (maxColEuclideanNorm_nonneg A)

/-- The induced $\ell_2 \to \ell_2$ operator norm equals `Matrix.spectralNorm`. -/
theorem inducedMatOpNorm_l2_l2 [DecidableEq n] (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp 2 w‖) A = spectralNorm A := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · by_cases hA : A = 0
    · subst hA; exact ⟨0, by simp, by simp⟩
    · obtain ⟨u, v, hu, hv, hmul, _⟩ := exists_unit_pair_dotProduct_eq_spectralNorm hA
      refine ⟨v, hv.le, ?_⟩
      rw [hmul, show WithLp.toLp 2 (spectralNorm A • u) = spectralNorm A • WithLp.toLp 2 u from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (spectralNorm_nonneg A), hu, mul_one]
  · rintro _ ⟨x, hx, rfl⟩
    have hlin : ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
    rw [hlin]
    exact (norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)).trans
      (mul_le_of_le_one_right (spectralNorm_nonneg A) hx)

/-- The induced $\mathrm{RMS} \to \mathrm{RMS}$ operator norm equals `Matrix.rmsOpNorm`. -/
theorem inducedMatOpNorm_rms_rms [DecidableEq n] (A : Matrix m n ℝ) :
    inducedMatOpNorm rmsVecNorm rmsVecNorm A = rmsOpNorm A := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · by_cases hA : A = 0
    · subst hA; exact ⟨0, by simp, by simp⟩
    · have hm : Nonempty m := by
        by_contra hm'; exact hA (Matrix.ext fun i _ ↦ (not_nonempty_iff.mp hm').elim i)
      have hn : Nonempty n := by
        by_contra hn'; exact hA (Matrix.ext fun _ j ↦ (not_nonempty_iff.mp hn').elim j)
      obtain ⟨u, v, hu, hv, hmul, _⟩ := exists_unit_pair_dotProduct_eq_spectralNorm hA
      let x : n → ℝ := Real.sqrt (Fintype.card n : ℝ) • v
      have hx : rmsVecNorm x ≤ 1 := by
        rw [rmsVecNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _), rmsVecNorm_def, hv,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne']
      refine ⟨x, hx, ?_⟩
      have hAx : A *ᵥ x = (Real.sqrt (Fintype.card n : ℝ) * spectralNorm A) • u := by
        rw [mulVec_smul, hmul, smul_smul]
      rw [hAx, rmsVecNorm_smul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (spectralNorm_nonneg A)), rmsVecNorm_def, hu, rmsOpNorm_def,
        Real.sqrt_div (Nat.cast_nonneg _), mul_one_div, mul_div_right_comm]
  · rintro _ ⟨x, hx, rfl⟩
    exact (rmsVecNorm_mulVec_le_rmsOpNorm_mul A x).trans
      (mul_le_of_le_one_right (rmsOpNorm_nonneg A) hx)

/-- The induced $\ell_2 \to \mathrm{RMS}$ operator norm equals `Matrix.l2ToRmsOpNorm`. -/
theorem inducedMatOpNorm_l2_rms [DecidableEq n] (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖) rmsVecNorm A = A.l2ToRmsOpNorm := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · by_cases hA : A = 0
    · subst hA; exact ⟨0, by simp, by simp⟩
    · obtain ⟨u, v, hu, hv, hmul, _⟩ := exists_unit_pair_dotProduct_eq_spectralNorm hA
      refine ⟨v, hv.le, ?_⟩
      rw [hmul, rmsVecNorm_smul, abs_of_nonneg (spectralNorm_nonneg A), rmsVecNorm_def, hu,
        mul_one_div, l2ToRmsOpNorm_def]
  · rintro _ ⟨x, hx, rfl⟩
    rw [rmsVecNorm_def, l2ToRmsOpNorm_def]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hlin : ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
    rw [hlin]
    exact (norm_toEuclideanLin_le_spectralNorm A (WithLp.toLp 2 x)).trans
      (mul_le_of_le_one_right (spectralNorm_nonneg A) hx)

/-- The induced $\ell_1 \to \ell_\infty$ operator norm equals `Matrix.entryMaxNorm`. -/
theorem inducedMatOpNorm_l1_linfty (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 1 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp ⊤ w‖) A = A.entryMaxNorm := by
  classical
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA0; exact ⟨0, by simp, by simp⟩
    · rcases isEmpty_or_nonempty n with _ | _
      · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
        subst hA0; exact ⟨0, by simp, by simp⟩
      · obtain ⟨i₀, j₀, hij⟩ := exists_abs_entry_eq_entryMaxNorm A
        let x : n → ℝ := Pi.single j₀ 1
        refine ⟨x, by rw [norm_toLp_one_single, abs_one], ?_⟩
        refine le_antisymm ?_ ?_
        · rw [← hij]
          have hmv : (A *ᵥ x) i₀ = A i₀ j₀ := by simp [x, mulVec_single]
          rw [← hmv]
          exact abs_apply_le_norm_toLp_top (A *ᵥ x) i₀
        · rw [norm_toLp_top_le_iff (entryMaxNorm_nonneg A)]
          intro i
          have hmv : (A *ᵥ x) i = A i j₀ := by simp [x, mulVec_single]
          rw [hmv]
          exact abs_entry_le_entryMaxNorm A i j₀
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_toLp_top_le_iff (entryMaxNorm_nonneg A)]
    intro i
    calc |(A *ᵥ x) i| = |A i ⬝ᵥ x| := rfl
      _ ≤ ‖WithLp.toLp 1 x‖ * ‖WithLp.toLp ⊤ (A i)‖ := by
          simpa only [dotProduct_comm] using abs_dotProduct_le_l1_mul_linfty x (A i)
      _ ≤ 1 * A.entryMaxNorm := by
          refine mul_le_mul hx ?_ (norm_nonneg _) zero_le_one
          rw [norm_toLp_top_le_iff (entryMaxNorm_nonneg A)]
          exact fun j ↦ abs_entry_le_entryMaxNorm A i j
      _ = A.entryMaxNorm := one_mul _

/-- The induced $\ell_1 \to \ell_2$ operator norm equals `Matrix.maxColEuclideanNorm`. -/
theorem inducedMatOpNorm_l1_l2 (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 1 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp 2 w‖) A = A.maxColEuclideanNorm := by
  classical
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
      subst hA0; exact ⟨0, by simp, by simp⟩
    · obtain ⟨j₀, hj₀⟩ := exists_colL2Norm_eq_maxColEuclideanNorm A
      refine ⟨Pi.single j₀ (1 : ℝ), by rw [norm_toLp_one_single, abs_one], ?_⟩
      have hmv : A *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = A.col j₀ := by ext i; simp [mulVec_single]
      rw [hmv, ← hj₀, colL2Norm_def, rowL2Norm_eq_norm_toLp]; rfl
  · exact fun _ ⟨_, hx, ht⟩ ↦ ht ▸ norm_toLp_two_mulVec_le_maxColEuclideanNorm A hx

/-- The induced $\ell_1 \to \mathrm{RMS}$ operator norm equals `Matrix.maxColRMSNorm`. -/
theorem inducedMatOpNorm_l1_rms (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 1 v‖) rmsVecNorm A = A.maxColRMSNorm := by
  classical
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
      subst hA0; exact ⟨0, by simp, by simp⟩
    · obtain ⟨j₀, hj₀⟩ := exists_colL2Norm_eq_maxColEuclideanNorm A
      refine ⟨Pi.single j₀ (1 : ℝ), by rw [norm_toLp_one_single, abs_one], ?_⟩
      have hmv : A *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = A.col j₀ := by ext i; simp [mulVec_single]
      rw [hmv, ← colRMSNorm_eq_rmsVecNorm, colRMSNorm_def, hj₀, maxColRMSNorm_def]
  · rintro _ ⟨x, hx, rfl⟩
    rw [rmsVecNorm_def, maxColRMSNorm_def]
    exact div_le_div_of_nonneg_right (norm_toLp_two_mulVec_le_maxColEuclideanNorm A hx)
      (Real.sqrt_nonneg _)

private noncomputable def rowDirNormalize (A : Matrix m n ℝ) (i : m) : n → ℝ :=
  (‖WithLp.toLp 2 (A i)‖)⁻¹ • A i

/-- The induced $\ell_2 \to \ell_\infty$ operator norm equals `Matrix.maxRowEuclideanNorm`. -/
theorem inducedMatOpNorm_l2_linfty (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp ⊤ w‖) A = A.maxRowEuclideanNorm := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA0; exact ⟨0, by simp, by simp⟩
    · obtain ⟨i₀, hi₀⟩ := exists_rowL2Norm_eq_maxRowEuclideanNorm A
      let x : n → ℝ := rowDirNormalize A i₀
      have hx_le : ‖WithLp.toLp 2 x‖ ≤ 1 := by
        change ‖(‖WithLp.toLp 2 (A i₀)‖)⁻¹ • WithLp.toLp 2 (A i₀)‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        by_cases h0 : ‖WithLp.toLp 2 (A i₀)‖ = 0
        · simp [h0]
        · rw [inv_mul_cancel₀ h0]
      refine ⟨x, hx_le, le_antisymm ?_ ?_⟩
      · have hdot : A i₀ ⬝ᵥ x = A.rowL2Norm i₀ := by
          have hsq : A i₀ ⬝ᵥ A i₀ = ‖WithLp.toLp 2 (A i₀)‖ ^ 2 := by
            rw [norm_toLp_two_sq]; exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
          change A i₀ ⬝ᵥ ((‖WithLp.toLp 2 (A i₀)‖)⁻¹ • A i₀) = A.rowL2Norm i₀
          rw [dotProduct_smul, smul_eq_mul, hsq]
          by_cases h0 : ‖WithLp.toLp 2 (A i₀)‖ = 0
          · simp [h0, rowL2Norm_eq_norm_toLp]
          · rw [sq, mul_left_comm, inv_mul_cancel₀ h0, mul_one, rowL2Norm_eq_norm_toLp]
        rw [← hi₀, ← hdot]
        exact (le_abs_self _).trans (abs_apply_le_norm_toLp_top (A *ᵥ x) i₀)
      · rw [norm_toLp_top_le_iff (maxRowEuclideanNorm_nonneg A)]
        intro i
        calc |(A *ᵥ x) i| = |A i ⬝ᵥ x| := rfl
          _ ≤ ‖WithLp.toLp 2 (A i)‖ * ‖WithLp.toLp 2 x‖ := abs_dotProduct_le_norm_toLp_two _ _
          _ ≤ A.rowL2Norm i * 1 := by
              rw [← rowL2Norm_eq_norm_toLp]
              exact mul_le_mul_of_nonneg_left hx_le (rowL2Norm_nonneg _ _)
          _ ≤ A.maxRowEuclideanNorm := by rw [mul_one]; exact rowL2Norm_le_maxRowEuclideanNorm A i
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_toLp_top_le_iff (maxRowEuclideanNorm_nonneg A)]
    intro i
    calc |(A *ᵥ x) i| = |A i ⬝ᵥ x| := rfl
      _ ≤ ‖WithLp.toLp 2 (A i)‖ * ‖WithLp.toLp 2 x‖ := abs_dotProduct_le_norm_toLp_two _ _
      _ ≤ A.rowL2Norm i * 1 := by
          rw [← rowL2Norm_eq_norm_toLp]
          exact mul_le_mul_of_nonneg_left hx (rowL2Norm_nonneg _ _)
      _ ≤ A.maxRowEuclideanNorm := by rw [mul_one]; exact rowL2Norm_le_maxRowEuclideanNorm A i

/-- The induced $\mathrm{RMS} \to \ell_\infty$ operator norm equals `Matrix.rmsToLinftyOpNorm`. -/
theorem inducedMatOpNorm_rms_linfty (A : Matrix m n ℝ) :
    inducedMatOpNorm rmsVecNorm (fun w : m → ℝ ↦ ‖WithLp.toLp ⊤ w‖) A = A.rmsToLinftyOpNorm := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA0; exact ⟨0, by simp, by simp⟩
    · rcases isEmpty_or_nonempty n with _ | _
      · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
        subst hA0; exact ⟨0, by simp, by simp⟩
      · have hn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        obtain ⟨i₀, hi₀⟩ := exists_rowL2Norm_eq_maxRowEuclideanNorm A
        let x : n → ℝ := Real.sqrt (Fintype.card n : ℝ) • rowDirNormalize A i₀
        have hdir_le : ‖WithLp.toLp 2 (rowDirNormalize A i₀)‖ ≤ 1 := by
          change ‖(‖WithLp.toLp 2 (A i₀)‖)⁻¹ • WithLp.toLp 2 (A i₀)‖ ≤ 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          by_cases h0 : ‖WithLp.toLp 2 (A i₀)‖ = 0
          · simp [h0]
          · rw [inv_mul_cancel₀ h0]
        have hx : rmsVecNorm x ≤ 1 := by
          rw [rmsVecNorm_smul, abs_of_nonneg hn_pos.le, rmsVecNorm_def,
            mul_div_cancel₀ _ hn_pos.ne']
          exact hdir_le
        refine ⟨x, hx, le_antisymm ?_ ?_⟩
        · have hdot : A i₀ ⬝ᵥ x = A.rmsToLinftyOpNorm := by
            have hsq : A i₀ ⬝ᵥ A i₀ = ‖WithLp.toLp 2 (A i₀)‖ ^ 2 := by
              rw [norm_toLp_two_sq]; exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
            change A i₀ ⬝ᵥ (Real.sqrt (Fintype.card n : ℝ) •
                ((‖WithLp.toLp 2 (A i₀)‖)⁻¹ • A i₀)) = A.rmsToLinftyOpNorm
            rw [dotProduct_smul, smul_eq_mul, dotProduct_smul, smul_eq_mul, hsq]
            by_cases h0 : ‖WithLp.toLp 2 (A i₀)‖ = 0
            · have hi_norm : A.rowL2Norm i₀ = 0 := by rw [rowL2Norm_eq_norm_toLp, h0]
              rw [rmsToLinftyOpNorm_def, ← hi₀, hi_norm, h0]; norm_num
            · rw [sq, mul_left_comm (‖WithLp.toLp 2 (A i₀)‖)⁻¹, inv_mul_cancel₀ h0, mul_one,
                ← rowL2Norm_eq_norm_toLp, hi₀, rmsToLinftyOpNorm_def]
          rw [← hdot]
          exact (le_abs_self _).trans (abs_apply_le_norm_toLp_top (A *ᵥ x) i₀)
        · rw [norm_toLp_top_le_iff (rmsToLinftyOpNorm_nonneg A)]
          intro i
          calc |(A *ᵥ x) i| = |A i ⬝ᵥ x| := rfl
            _ ≤ ‖WithLp.toLp 2 (A i)‖ * ‖WithLp.toLp 2 x‖ := abs_dotProduct_le_norm_toLp_two _ _
            _ = A.rowL2Norm i * (Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm x) := by
                rw [rowL2Norm_eq_norm_toLp A i, norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm x]
            _ ≤ A.rowL2Norm i * Real.sqrt (Fintype.card n : ℝ) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn_pos.le hx)
                  (rowL2Norm_nonneg _ _)
            _ ≤ A.rmsToLinftyOpNorm := by
                rw [rmsToLinftyOpNorm_def, mul_comm (A.rowL2Norm i)]
                exact mul_le_mul_of_nonneg_left (rowL2Norm_le_maxRowEuclideanNorm A i)
                  (Real.sqrt_nonneg (Fintype.card n : ℝ))
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_toLp_top_le_iff (rmsToLinftyOpNorm_nonneg A)]
    intro i
    calc |(A *ᵥ x) i| = |A i ⬝ᵥ x| := rfl
      _ ≤ ‖WithLp.toLp 2 (A i)‖ * ‖WithLp.toLp 2 x‖ := abs_dotProduct_le_norm_toLp_two _ _
      _ = A.rowL2Norm i * (Real.sqrt (Fintype.card n : ℝ) * rmsVecNorm x) := by
          rw [rowL2Norm_eq_norm_toLp A i, norm_toLp_two_eq_sqrt_card_mul_rmsVecNorm x]
      _ ≤ A.rowL2Norm i * Real.sqrt (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx)
            (rowL2Norm_nonneg _ _)
      _ ≤ A.rmsToLinftyOpNorm := by
          rw [rmsToLinftyOpNorm_def, mul_comm (A.rowL2Norm i)]
          exact mul_le_mul_of_nonneg_left (rowL2Norm_le_maxRowEuclideanNorm A i)
            (Real.sqrt_nonneg (Fintype.card n : ℝ))

/-- The induced $\ell_1 \to \ell_1$ operator norm equals `Matrix.maxColL1Norm`. -/
theorem inducedMatOpNorm_l1_l1 (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 1 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp 1 w‖) A = maxColL1Norm A := by
  classical
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty n with _ | _
    · have hA0 : A = 0 := Matrix.ext fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j
      subst hA0; exact ⟨0, by simp, by simp⟩
    · obtain ⟨j₀, hj₀⟩ := exists_colL1Norm_eq_maxColL1Norm A
      refine ⟨Pi.single j₀ (1 : ℝ), by rw [norm_toLp_one_single, abs_one], ?_⟩
      have hmv : A *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = A.col j₀ := by ext i; simp [mulVec_single]
      rw [hmv, norm_toLp_one_eq_sum, ← hj₀, colL1Norm_def]
      exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_toLp_one_eq_sum]
    calc ∑ i : m, |(A *ᵥ x) i|
        ≤ maxColL1Norm A * ∑ j : n, |x j| := by
          simpa only [Real.norm_eq_abs] using sum_norm_mulVec_le_maxColL1Norm_mul A x
      _ = maxColL1Norm A * ‖WithLp.toLp 1 x‖ := by rw [norm_toLp_one_eq_sum]
      _ ≤ maxColL1Norm A * 1 := mul_le_mul_of_nonneg_left hx (maxColL1Norm_nonneg A)
      _ = maxColL1Norm A := mul_one _

/-- The induced $\ell_\infty \to \ell_\infty$ operator norm equals `Matrix.maxRowL1Norm`. -/
theorem inducedMatOpNorm_linfty_linfty (A : Matrix m n ℝ) :
    inducedMatOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp ⊤ v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp ⊤ w‖) A = maxRowL1Norm A := by
  refine inducedMatOpNorm_eq_of_isGreatest ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty m with _ | _
    · have hA0 : A = 0 := Matrix.ext fun i _ ↦ IsEmpty.elim ‹IsEmpty m› i
      subst hA0; exact ⟨0, by simp, by simp⟩
    · obtain ⟨i₀, hi₀⟩ := exists_rowL1Norm_eq_maxRowL1Norm A
      let x : n → ℝ := fun j ↦ Real.sign (A i₀ j)
      have hx : ‖WithLp.toLp ⊤ x‖ ≤ 1 :=
        (norm_toLp_top_le_iff zero_le_one).mpr fun j ↦ abs_real_sign_le_one _
      refine ⟨x, hx, le_antisymm ?_ ?_⟩
      · have hval : (A *ᵥ x) i₀ = maxRowL1Norm A := by
          rw [← hi₀, rowL1Norm_def]
          calc ∑ j : n, A i₀ j * x j = ∑ j : n, |A i₀ j| :=
                Finset.sum_congr rfl fun j _ ↦ mul_real_sign_self _
            _ = ∑ j : n, ‖A i₀ j‖ := Finset.sum_congr rfl fun j _ ↦ (Real.norm_eq_abs _).symm
        rw [← hval]
        exact (le_abs_self _).trans (abs_apply_le_norm_toLp_top (A *ᵥ x) i₀)
      · rw [norm_toLp_top_le_iff (maxRowL1Norm_nonneg A)]
        intro i
        simpa only [Real.norm_eq_abs, PiLp.norm_toLp] using
          (norm_le_pi_norm (A *ᵥ x) i).trans
            ((norm_mulVec_le_maxRowL1Norm_mul A x).trans
              (mul_le_of_le_one_right (maxRowL1Norm_nonneg A) (by
                simpa only [PiLp.norm_toLp] using hx)))
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_toLp_top_le_iff (maxRowL1Norm_nonneg A)]
    intro i
    simpa only [Real.norm_eq_abs, PiLp.norm_toLp] using
      (norm_le_pi_norm (A *ᵥ x) i).trans
        ((norm_mulVec_le_maxRowL1Norm_mul A x).trans
          (mul_le_of_le_one_right (maxRowL1Norm_nonneg A) (by
            simpa only [PiLp.norm_toLp] using hx)))

end InducedOperatorNormEvals

end Matrix
