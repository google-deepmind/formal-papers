module

public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Deterministic Greedy DEIM Selection and Rank-One Argmax Separation

Deterministic smallest-index tie-breaking 1D and rank-one 2D Discrete Empirical Interpolation Method
(DEIM) index selection on real vectors and matrices:

1. **Deterministic 1D and 2D coordinate argmax
   (`Matrix.deimFirstArgmax`, `Matrix.deimFirstArgmaxMat`)**:
   smallest-index global maximizers of `|r i|` and lexicographically smallest maximizers of
   `|R i j|`, plus rank-one outer-product separation
   `deimFirstArgmaxMat (vecMulVec a b) = (deimFirstArgmax a, deimFirstArgmax b)` for nonzero `a, b`.
2. **Deterministic 1D DEIM greedy index selection (`Matrix.deimFirstIndices`)**:
   inductive prefix construction `Matrix.deimFirstIndicesPrefix`, prefix compatibility
   `Matrix.deimFirstIndicesPrefix_castLE`, residual nonvanishing, distinctness of selected rows
   (`Matrix.deimFirstIndices_injective`), and unconditional invertibility of the sampled basis
   matrix `(deimSelectionMatrix (deimFirstIndices U))ᵀ * U` whenever `U.col` is linearly
   independent (`Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices`).

## Main declarations

* `Matrix.deimFirstArgmax`, `Matrix.le_abs_deimFirstArgmax`,
  `Matrix.deimFirstArgmax_le_of_forall_le`, `Matrix.deimFirstArgmax_apply_ne_zero`.
* `Matrix.deimFirstArgmaxMat`, `Matrix.deimFirstArgmaxMat_def`,
  `Matrix.le_abs_deimFirstArgmaxMat`, `Matrix.deimFirstArgmaxMat_vecMulVec`.
* `Matrix.deimFirstGreedyStep`, `Matrix.deimFirstGreedyStep_def`, `Matrix.deimFirstGreedyStep_last`,
  `Matrix.deimFirstIndicesPrefix`, `Matrix.deimFirstIndicesPrefix_zero`,
  `Matrix.deimFirstIndicesPrefix_succ`, `Matrix.deimFirstIndices`, `Matrix.deimFirstIndices_def`,
  `Matrix.deimFirstIndicesPrefix_castLE`, `Matrix.deimFirstResidual_apply_prev_eq_zero`,
  `Matrix.deimFirstResidual_ne_zero_of_linearIndependent`,
  `Matrix.deimFirstIndicesPrefix_injective_and_isUnit`, `Matrix.deimFirstIndices_injective`,
  `Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices`,
  `Matrix.deimFirstIndices_one_eq_id`.

## References

* Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland, *Tensor-based empirical
  interpolation method and its application in model reduction*, arXiv:2410.21770 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section DeterministicArgmax

/-- Smallest index in `Fin n` (`[NeZero n]`) maximizing `|r i|`. -/
noncomputable def deimFirstArgmax {n : ℕ} [NeZero n] (r : Fin n → ℝ) : Fin n := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, |r j| ≤ |r i|).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n ↦ |r k|)
      Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩)

/-- Maximality of `Matrix.deimFirstArgmax`: `|r j| ≤ |r (deimFirstArgmax r)|` for all `j`. -/
theorem le_abs_deimFirstArgmax {n : ℕ} [NeZero n] (r : Fin n → ℝ) (j : Fin n) :
    |r j| ≤ |r (deimFirstArgmax r)| := by
  classical
  have hmem : deimFirstArgmax r ∈
      Finset.univ.filter (fun i : Fin n ↦ ∀ k : Fin n, |r k| ≤ |r i|) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 j

/-- Minimality of `Matrix.deimFirstArgmax` among maximizers of `|r|`. -/
theorem deimFirstArgmax_le_of_forall_le {n : ℕ} [NeZero n] (r : Fin n → ℝ) {i : Fin n}
    (hi : ∀ j : Fin n, |r j| ≤ |r i|) :
    deimFirstArgmax r ≤ i := by
  classical
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every nonzero vector has a nonzero entry at `Matrix.deimFirstArgmax r`. -/
theorem deimFirstArgmax_apply_ne_zero {n : ℕ} [NeZero n] {r : Fin n → ℝ} (hr : r ≠ 0) :
    r (deimFirstArgmax r) ≠ 0 := by
  intro h0
  apply hr
  ext i
  have hle := le_abs_deimFirstArgmax r i
  rw [h0, abs_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- Lexicographically smallest `(i, j) : Fin n₁ × Fin n₂` maximizing `|R i j|`. -/
noncomputable def deimFirstArgmaxMat {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (R : Matrix (Fin n₁) (Fin n₂) ℝ) : Fin n₁ × Fin n₂ :=
  finProdFinEquiv.symm
    (deimFirstArgmax fun s ↦ R (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)

/-- Definitional expansion of `Matrix.deimFirstArgmaxMat`. -/
theorem deimFirstArgmaxMat_def {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (R : Matrix (Fin n₁) (Fin n₂) ℝ) :
    deimFirstArgmaxMat R =
      finProdFinEquiv.symm
        (deimFirstArgmax fun s ↦ R (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) := by
  rfl

/-- Maximality of `Matrix.deimFirstArgmaxMat`:
`|R i j| ≤ |R (deimFirstArgmaxMat R).1 (deimFirstArgmaxMat R).2|` for all `i, j`. -/
theorem le_abs_deimFirstArgmaxMat {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (R : Matrix (Fin n₁) (Fin n₂) ℝ) (i : Fin n₁) (j : Fin n₂) :
    |R i j| ≤ |R (deimFirstArgmaxMat R).1 (deimFirstArgmaxMat R).2| := by
  have h := le_abs_deimFirstArgmax
    (fun s ↦ R (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
    (finProdFinEquiv (i, j))
  simpa only [deimFirstArgmaxMat, Equiv.symm_apply_apply] using h

/-- **Rank-one outer-product argmax separation**: for nonzero `a : Fin n₁ → ℝ` and
`b : Fin n₂ → ℝ`, `deimFirstArgmaxMat (vecMulVec a b) = (deimFirstArgmax a, deimFirstArgmax b)`. -/
theorem deimFirstArgmaxMat_vecMulVec {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {a : Fin n₁ → ℝ} {b : Fin n₂ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    deimFirstArgmaxMat (vecMulVec a b) = (deimFirstArgmax a, deimFirstArgmax b) := by
  let r : Fin (n₁ * n₂) → ℝ :=
    fun s ↦ (vecMulVec a b) (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  let i₀ := deimFirstArgmax a
  let j₀ := deimFirstArgmax b
  change finProdFinEquiv.symm (deimFirstArgmax r) = (i₀, j₀)
  rw [Equiv.symm_apply_eq]
  refine le_antisymm ?_ ?_
  · refine deimFirstArgmax_le_of_forall_le r fun s ↦ ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    simp only [r, Equiv.symm_apply_apply, vecMulVec_apply, abs_mul]
    exact mul_le_mul (le_abs_deimFirstArgmax a i) (le_abs_deimFirstArgmax b j)
      (abs_nonneg _) (abs_nonneg _)
  · obtain ⟨⟨i₁, j₁⟩, hij₁⟩ := finProdFinEquiv.surjective (deimFirstArgmax r)
    rw [← hij₁]
    have hmax : |a i₀| * |b j₀| ≤ |a i₁| * |b j₁| := by
      have h := le_abs_deimFirstArgmax r (finProdFinEquiv (i₀, j₀))
      rw [← hij₁] at h
      simpa only [r, Equiv.symm_apply_apply, vecMulVec_apply, abs_mul] using h
    have ha₀ : 0 < |a i₀| := abs_pos.mpr (deimFirstArgmax_apply_ne_zero ha)
    have hb₀ : 0 < |b j₀| := abs_pos.mpr (deimFirstArgmax_apply_ne_zero hb)
    have ha₁ : |a i₁| ≤ |a i₀| := le_abs_deimFirstArgmax a i₁
    have hb₁ : |b j₁| ≤ |b j₀| := le_abs_deimFirstArgmax b j₁
    have hi : i₀ ≤ i₁ := by
      refine deimFirstArgmax_le_of_forall_le a fun k ↦ (le_abs_deimFirstArgmax a k).trans ?_
      by_contra hlt
      push Not at hlt
      have hprod : |a i₁| * |b j₁| < |a i₀| * |b j₀| :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb₁ (abs_nonneg _))
          (mul_lt_mul_of_pos_right hlt hb₀)
      exact hprod.not_ge hmax
    have hj : j₀ ≤ j₁ := by
      refine deimFirstArgmax_le_of_forall_le b fun k ↦ (le_abs_deimFirstArgmax b k).trans ?_
      by_contra hlt
      push Not at hlt
      have hprod : |a i₁| * |b j₁| < |a i₀| * |b j₀| :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))
          (mul_lt_mul_of_pos_left hlt ha₀)
      exact hprod.not_ge hmax
    change (finProdFinEquiv (i₀, j₀)).val ≤ (finProdFinEquiv (i₁, j₁)).val
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    exact Nat.add_le_add hj (Nat.mul_le_mul_left n₂ hi)

end DeterministicArgmax

section Deterministic1DDeim

/-- One deterministic 1D DEIM greedy step using `Matrix.deimFirstArgmax`. -/
noncomputable def deimFirstGreedyStep {n j : ℕ} [NeZero n]
    (U_prev : Matrix (Fin n) (Fin j) ℝ) (p_prev : Fin j → Fin n) (u : Fin n → ℝ) :
    Fin (j + 1) → Fin n :=
  Fin.snoc p_prev (deimFirstArgmax (deimResidual U_prev p_prev u))

/-- Definitional expansion of `Matrix.deimFirstGreedyStep`. -/
theorem deimFirstGreedyStep_def {n j : ℕ} [NeZero n]
    (U_prev : Matrix (Fin n) (Fin j) ℝ) (p_prev : Fin j → Fin n) (u : Fin n → ℝ) :
    deimFirstGreedyStep U_prev p_prev u =
      Fin.snoc p_prev (deimFirstArgmax (deimResidual U_prev p_prev u)) := by rfl

/-- Last coordinate selected by `Matrix.deimFirstGreedyStep`. -/
theorem deimFirstGreedyStep_last {n j : ℕ} [NeZero n]
    (U_prev : Matrix (Fin n) (Fin j) ℝ) (p_prev : Fin j → Fin n) (u : Fin n → ℝ) :
    deimFirstGreedyStep U_prev p_prev u (Fin.last j) =
      deimFirstArgmax (deimResidual U_prev p_prev u) := by
  simp [deimFirstGreedyStep]

/-- Prefix of the first `j` deterministic 1D DEIM indices for `U : Matrix (Fin n) (Fin k) ℝ`. -/
noncomputable def deimFirstIndicesPrefix {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) : (j : ℕ) → j ≤ k → (Fin j → Fin n)
  | 0, _ => Fin.elim0
  | j + 1, hj =>
    deimFirstGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
      (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)

@[simp]
theorem deimFirstIndicesPrefix_zero {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) (h0 : 0 ≤ k) :
    deimFirstIndicesPrefix U 0 h0 = Fin.elim0 := by rfl

/-- Recursive step of `Matrix.deimFirstIndicesPrefix`. -/
theorem deimFirstIndicesPrefix_succ {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) (j : ℕ) (hj : j + 1 ≤ k) :
    deimFirstIndicesPrefix U (j + 1) hj =
      deimFirstGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
        (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩) := by
  rfl

/-- Complete tuple of deterministic 1D DEIM indices for `U : Matrix (Fin n) (Fin k) ℝ`. -/
noncomputable def deimFirstIndices {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) : Fin k → Fin n :=
  deimFirstIndicesPrefix U k le_rfl

/-- Definitional expansion of `Matrix.deimFirstIndices`. -/
theorem deimFirstIndices_def {n k : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin k) ℝ) :
    deimFirstIndices U = deimFirstIndicesPrefix U k le_rfl := by rfl

/-- Prefix restriction compatibility of `Matrix.deimFirstIndicesPrefix`. -/
theorem deimFirstIndicesPrefix_castLE {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) :
    ∀ (m j : ℕ) (hjm : j ≤ m) (hm : m ≤ k) (a : Fin j),
      deimFirstIndicesPrefix U m hm (a.castLE hjm) =
        deimFirstIndicesPrefix U j (hjm.trans hm) a := by
  intro m
  induction m with
  | zero =>
    intro j hjm hm a
    obtain rfl : j = 0 := Nat.le_zero.mp hjm
    rfl
  | succ m ih =>
    intro j hjm hm a
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hjm' : j ≤ m := Nat.lt_succ_iff.mp hlt
      have hcast : a.castLE hjm = (a.castLE hjm').castSucc := Fin.ext rfl
      rw [hcast]
      simp only [deimFirstIndicesPrefix, deimFirstGreedyStep, Fin.snoc_castSucc]
      exact ih j hjm' (Nat.le_of_succ_le hm) a

/-- Vanishing of the 1D DEIM residual on previously selected interpolation indices. -/
theorem deimFirstResidual_apply_prev_eq_zero {n j : ℕ}
    {U_prev : Matrix (Fin n) (Fin j) ℝ} {p_prev : Fin j → Fin n}
    (hInv : IsUnit ((deimSelectionMatrix p_prev)ᵀ * U_prev)) (u : Fin n → ℝ) (a : Fin j) :
    deimResidual U_prev p_prev u (p_prev a) = 0 := by
  let E := deimSelectionMatrix p_prev
  have h1 : Eᵀ *ᵥ deimResidual U_prev p_prev u = 0 := by
    rw [deimResidual_def, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv (Eᵀ * U_prev) ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
      one_mulVec, sub_self]
  have h2 := congrFun h1 a
  rwa [transpose_deimSelectionMatrix_mulVec] at h2

/-- Nonvanishing of the greedy 1D DEIM residual when `U.col` is linearly independent. -/
theorem deimFirstResidual_ne_zero_of_linearIndependent {n k j : ℕ}
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) (hj : j + 1 ≤ k)
    (p_prev : Fin j → Fin n) :
    deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj)) p_prev
      (fun i ↦ U i ⟨j, hj⟩) ≠ 0 := by
  intro h0
  rw [deimResidual_def] at h0
  let hj' : j ≤ k := Nat.le_of_succ_le hj
  let U_prev := deimPrefixMatrix U j hj'
  obtain ⟨c, hUc⟩ : ∃ c : Fin j → ℝ, (fun i ↦ U i ⟨j, hj⟩) = U_prev *ᵥ c :=
    ⟨_, sub_eq_zero.mp h0⟩
  have hcol : U.col ⟨j, hj⟩ = ∑ a : Fin j, c a • U.col (Fin.castLE hj' a) := by
    ext i
    simpa [U_prev, mulVec, dotProduct, mul_comm] using congrFun hUc i
  have hmem : U.col ⟨j, hj⟩ ∈ Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj')) := by
    rw [hcol]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj' a, ⟨a, rfl⟩, rfl⟩)
  have hnotmem : (⟨j, hj⟩ : Fin k) ∉ Set.range (Fin.castLE hj') := by
    rintro ⟨a, ha⟩
    exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
  exact hU.notMem_span_image hnotmem hmem

private lemma det_deimFirstPrefix_succ {n k j : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) (hj : j + 1 ≤ k)
    (hInv : IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
      deimPrefixMatrix U j (Nat.le_of_succ_le hj))) :
    ((deimSelectionMatrix (deimFirstIndicesPrefix U (j + 1) hj))ᵀ *
      deimPrefixMatrix U (j + 1) hj).det =
      ((deimSelectionMatrix (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
        deimPrefixMatrix U j (Nat.le_of_succ_le hj)).det *
        deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
          (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)
          (deimFirstArgmax (deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
            (deimFirstIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩))) := by
  let hj' : j ≤ k := Nat.le_of_succ_le hj
  let U_prev := deimPrefixMatrix U j hj'
  let p_prev := deimFirstIndicesPrefix U j hj'
  let u : Fin n → ℝ := fun i ↦ U i ⟨j, hj⟩
  let r : Fin n → ℝ := deimResidual U_prev p_prev u
  let p_last : Fin n := deimFirstArgmax r
  let M_next := (deimSelectionMatrix (deimFirstIndicesPrefix U (j + 1) hj))ᵀ *
    deimPrefixMatrix U (j + 1) hj
  let A : Matrix (Fin j) (Fin j) ℝ := (deimSelectionMatrix p_prev)ᵀ * U_prev
  let B : Matrix (Fin j) (Fin 1) ℝ := Matrix.of fun a _ ↦ u (p_prev a)
  let C : Matrix (Fin 1) (Fin j) ℝ := Matrix.of fun _ b ↦ U_prev p_last b
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ u p_last
  have hcast : ∀ a : Fin j, Fin.castAdd 1 a = a.castSucc := fun _ ↦ Fin.ext rfl
  have hlast : ∀ h : 0 < 1, Fin.natAdd j (⟨0, h⟩ : Fin 1) = Fin.last j :=
    fun _ ↦ Fin.ext (Nat.add_zero j)
  have hsub : M_next.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A B C D := by
    ext (a | a) (b | b)
    · simp only [M_next, A, U_prev, transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq,
        deimPrefixMatrix_apply, fromBlocks_apply₁₁, finSumFinEquiv_apply_left, hcast,
        deimFirstIndicesPrefix, deimFirstGreedyStep, Fin.snoc_castSucc, Fin.castLE_castSucc]
      rfl
    · fin_cases b
      simp only [M_next, B, u, transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq,
        deimPrefixMatrix_apply, fromBlocks_apply₁₂, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hcast, deimFirstIndicesPrefix, deimFirstGreedyStep,
        Fin.snoc_castSucc, of_apply]
      rfl
    · fin_cases a
      simp only [M_next, C, U_prev, p_last, r, transpose_deimSelectionMatrix_mul, submatrix_apply,
        id_eq, deimPrefixMatrix_apply, fromBlocks_apply₂₁, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hcast, hlast, deimFirstIndicesPrefix, deimFirstGreedyStep,
        Fin.snoc_last, Fin.castLE_castSucc, of_apply]
      rfl
    · fin_cases a; fin_cases b
      simp only [M_next, D, u, p_last, r, transpose_deimSelectionMatrix_mul, submatrix_apply,
        id_eq, deimPrefixMatrix_apply, fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hlast,
        deimFirstIndicesPrefix, deimFirstGreedyStep, Fin.snoc_last, of_apply]
      rfl
  have hC : C * A⁻¹ * A = C := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hInv),
      Matrix.mul_one]
  have hdet : M_next.det = A.det * (D - C * A⁻¹ * B).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv M_next, hsub]
    exact det_fromBlocks_of_mul_eq_left B D hC
  have hschur : (D - C * A⁻¹ * B).det = r p_last := by
    rw [det_unique, Matrix.sub_apply]
    have hD0 : D default default = u p_last := rfl
    have hr0 : r p_last =
        u p_last - (U_prev *ᵥ (A⁻¹ *ᵥ ((deimSelectionMatrix p_prev)ᵀ *ᵥ u))) p_last := by
      dsimp only [r]
      rw [deimResidual_def, Pi.sub_apply]
    rw [hD0, hr0]
    congr 1
    rw [transpose_deimSelectionMatrix_mulVec]
    simp only [C, B, of_apply, Matrix.mul_apply, mulVec, dotProduct, Function.comp_apply]
    calc ∑ x : Fin j, (∑ y : Fin j, U_prev p_last y * A⁻¹ y x) * u (p_prev x)
        = ∑ x : Fin j, ∑ y : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : Fin j, ∑ x : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) := Finset.sum_comm
      _ = ∑ y : Fin j, U_prev p_last y * ∑ x : Fin j, A⁻¹ y x * u (p_prev x) :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  rw [hdet, hschur]

/-- Inductive invariant for deterministic 1D DEIM (`Matrix.deimFirstIndicesPrefix`). -/
theorem deimFirstIndicesPrefix_injective_and_isUnit {n k : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    ∀ (j : ℕ) (hj : j ≤ k),
      Function.Injective (deimFirstIndicesPrefix U j hj) ∧
        IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U j hj))ᵀ *
          deimPrefixMatrix U j hj) := by
  intro j
  induction j with
  | zero =>
    intro h0
    refine ⟨fun a _ ↦ a.elim0, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, det_isEmpty]
    exact isUnit_one
  | succ j ih =>
    intro hj
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    obtain ⟨hinj_prev, hInv_prev⟩ := ih hj'
    let U_prev := deimPrefixMatrix U j hj'
    let p_prev := deimFirstIndicesPrefix U j hj'
    let u : Fin n → ℝ := fun i ↦ U i ⟨j, hj⟩
    let r : Fin n → ℝ := deimResidual U_prev p_prev u
    have hr_max_ne : r (deimFirstArgmax r) ≠ 0 :=
      deimFirstArgmax_apply_ne_zero (deimFirstResidual_ne_zero_of_linearIndependent hU hj p_prev)
    have hnotmem : ∀ a : Fin j, p_prev a ≠ deimFirstArgmax r := fun a heq ↦
      hr_max_ne (heq ▸ deimFirstResidual_apply_prev_eq_zero hInv_prev u a)
    have hinj : Function.Injective (deimFirstIndicesPrefix U (j + 1) hj) := by
      change Function.Injective (deimFirstGreedyStep U_prev p_prev u)
      rw [deimFirstGreedyStep]
      intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab' ↦ ?_) b
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
        exact absurd hab'.symm (hnotmem b')
      · refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab'
          exact absurd hab' (hnotmem a')
        · simp only [Fin.snoc_castSucc] at hab'
          exact congrArg Fin.castSucc (hinj_prev hab')
    have hdet_next : IsUnit ((deimSelectionMatrix (deimFirstIndicesPrefix U (j + 1) hj))ᵀ *
        deimPrefixMatrix U (j + 1) hj).det := by
      rw [det_deimFirstPrefix_succ U hj hInv_prev]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev).mul (Ne.isUnit hr_max_ne)
    exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_next⟩

/-- Distinctness of deterministic 1D DEIM indices (`Matrix.deimFirstIndices`). -/
theorem deimFirstIndices_injective {n k : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    Function.Injective (deimFirstIndices U) :=
  (deimFirstIndicesPrefix_injective_and_isUnit hU k le_rfl).1

/-- Unconditional invertibility of `(deimSelectionMatrix (deimFirstIndices U))ᵀ * U` when `U.col`
is linearly independent. -/
theorem isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices {n k : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    IsUnit ((deimSelectionMatrix (deimFirstIndices U))ᵀ * U) := by
  simpa only [deimFirstIndices_def, deimPrefixMatrix_self] using
    (deimFirstIndicesPrefix_injective_and_isUnit hU k le_rfl).2

/-- On the `n × n` identity matrix, deterministic 1D DEIM selects the identity permutation `id`. -/
theorem deimFirstIndices_one_eq_id (n : ℕ) [NeZero n] :
    deimFirstIndices (1 : Matrix (Fin n) (Fin n) ℝ) = id := by
  have hpref : ∀ (j : ℕ) (hj : j ≤ n) (a : Fin j),
      deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj a = a.castLE hj := by
    intro j
    induction j with
    | zero =>
      intro _ a
      exact a.elim0
    | succ j ih =>
      intro hj a
      have hj' : j ≤ n := Nat.le_of_succ_le hj
      have hp : deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj' =
          fun x : Fin j ↦ x.castLE hj' := funext (ih hj')
      let u : Fin n → ℝ := fun i ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i ⟨j, hj⟩
      have hres : deimResidual (deimPrefixMatrix 1 j hj')
          (deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj') u = u := by
        rw [deimResidual_def]
        have hmul0 : (deimSelectionMatrix
            (deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj'))ᵀ *ᵥ u = 0 := by
          ext x
          rw [transpose_deimSelectionMatrix_mulVec, Function.comp_apply, hp]
          simp [u, Matrix.one_apply, Fin.ext_iff, Nat.ne_of_lt x.isLt]
        rw [hmul0, mulVec_zero, mulVec_zero, sub_zero]
      have harg : deimFirstArgmax u = ⟨j, hj⟩ := by
        apply le_antisymm
        · exact deimFirstArgmax_le_of_forall_le u fun i ↦ by
            by_cases hi : i = ⟨j, hj⟩ <;> simp [u, hi]
        · have hu0 : u ≠ 0 := fun hz ↦ by
            have hj1 := congrFun hz ⟨j, hj⟩
            simp [u] at hj1
          have hne := deimFirstArgmax_apply_ne_zero hu0
          have heq : deimFirstArgmax u = ⟨j, hj⟩ := by
            by_contra hne'
            simp [u, hne'] at hne
          exact le_of_eq heq.symm
      change Fin.snoc (α := fun _ ↦ Fin n)
        (deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj')
        (deimFirstArgmax (deimResidual (deimPrefixMatrix 1 j hj')
          (deimFirstIndicesPrefix (1 : Matrix (Fin n) (Fin n) ℝ) j hj') u)) a =
        a.castLE hj
      rw [hres, harg]
      refine Fin.lastCases ?_ (fun x ↦ ?_) a
      · simp [Fin.snoc_last]; rfl
      · simp [Fin.snoc_castSucc, hp]
  ext a
  rw [deimFirstIndices_def, hpref n le_rfl a]
  rfl

end Deterministic1DDeim

end Matrix
