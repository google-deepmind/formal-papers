module

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Deterministic DEIM Selection, Basis Invariance, and CUR Error Bounds

Deterministic smallest-index DEIM selection with diagonal column-scaling invariance, basis
invariance and Euclidean spectral norm bridges for DEIM projectors, Frobenius and sequential
spectral optimality of the Moore–Penrose CUR middle matrix `Matrix.curMiddleMatrix`, SVD
subspace-angle truncation error bounds, Sorensen–Embree (2016) right and left DEIM-CUR spectral
error upper and lower bounds, and explicit `Fin 2` non-vacuity and sharpness witnesses inside
`namespace Matrix`.

## Main declarations

- **Basis invariance and Euclidean norm bridges**:
  `Matrix.deimProj_eq_of_eq_mul`, `Matrix.deimProj_eq_of_isOrthonormalCols_of_range_eq`,
  `Matrix.qNorm_one_eq_norm_toLp`, `Matrix.qOpNormFromTo_one_eq_spectralNorm`,
  `Matrix.qOpNorm_one_eq_spectralNorm`, `Matrix.spectralNorm_deimProj_eq_spectralNorm_inv`,
  `Matrix.spectralNorm_one_sub_deimProj_eq_deimProj`, `Matrix.spectralNorm_one_sub_deimProj_eq`.
- **Deterministic smallest-index DEIM selection**:
  `Matrix.deimSmallestArgmax`, `Matrix.le_abs_deimSmallestArgmax`,
  `Matrix.deimSmallestArgmax_le_of_le`, `Matrix.deimSmallestArgmax_apply_ne_zero`,
  `Matrix.deimSmallestArgmax_smul`, `Matrix.deimDetGreedyStep`, `Matrix.deimDetIndicesPrefix`,
  `Matrix.deimDetIndices`, `Matrix.deimDetIndicesPrefix_injective_and_isUnit`,
  `Matrix.deimDetIndices_injective`,
  `Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices`,
  `Matrix.deimDetIndices_mul_diagonal`.
- **CUR middle matrix and Frobenius / spectral optimality**:
  `Matrix.curMiddleMatrix`, `Matrix.curMiddleMatrix_eq_gram_inv`,
  `Matrix.mul_deimSelectionMatrix_eq_submatrix`, `Matrix.curApprox_eq_pinvCurApprox`,
  `Matrix.frobenius_norm_sq_sub_curMiddleMatrix`,
  `Matrix.frobenius_norm_sub_curMiddleMatrix_le`, `Matrix.spectralNorm_one_sub_mul_pinv_mul_le`,
  `Matrix.spectralNorm_mul_one_sub_pinv_mul_le`.
- **SVD subspace-angle and DEIM-CUR error bounds**:
  `Matrix.sin_principalAngles_span_singleton_zero`,
  `Matrix.singularValue_sq_le_spectralNorm_mul_one_sub_sq`,
  `Matrix.spectralNorm_mul_one_sub_sq_le_add_sin_maxPrincipalAngle`,
  `Matrix.spectralNorm_mul_one_sub_sq_le_add_sum_sin_principalAngles`,
  `Matrix.spectralNorm_sub_mul_deimProj_transpose_le`,
  `Matrix.singularValue_mul_spectralNorm_inv_le_spectralNorm_sub_mul_deimProj`,
  `Matrix.spectralNorm_sub_deimProj_mul_le`, `Matrix.spectralNorm_one_sub_deimProj_mul_compl_eq`,
  `Matrix.spectralNorm_compl_mul_minSingularValue_le_spectralNorm_sub_deimProj`,
  `Matrix.spectralNorm_one_sub_mul_pinv_mul_le_sub_mul_deimProj`,
  `Matrix.spectralNorm_mul_one_sub_pinv_mul_le_sub_deimProj_mul`,
  `Matrix.spectralNorm_sub_curMiddleMatrix_le`, `Matrix.spectralNorm_sub_curMiddleMatrix_deim_le`.
- **Witnesses**:
  `Matrix.deimDetIndices_scale_invariance_witness_fin_two`,
  `Matrix.curMiddleMatrix_optimality_witness_fin_two`,
  `Matrix.deim_cur_spectral_bound_witness_fin_two`.

## References

* Perfect Y. Gidisu, Michiel E. Hochstenbach, *A Generalized CUR decomposition for matrix
  pairs*, arXiv:2107.03126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. DEIM Basis Invariance, Norm Bridges, and Deterministic Selection -/

section BasisInvarianceAndNorms

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **DEIM projector basis invariance under right multiplication by an invertible matrix**:
if `U = Q * R` with `IsUnit R` and `IsUnit (Eᵀ * U)`, then `IsUnit (Eᵀ * Q)` and
`deimProj U E = deimProj Q E`. -/
theorem deimProj_eq_of_eq_mul {U Q E : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hU : U = Q * R) (hR : IsUnit R) (hInv : IsUnit (Eᵀ * U)) :
    IsUnit (Eᵀ * Q) ∧ deimProj U E = deimProj Q E := by
  have hEQ_unit : IsUnit (Eᵀ * Q) := by
    have hprod : (Eᵀ * Q) * R = Eᵀ * U := by rw [Matrix.mul_assoc, ← hU]
    have hdet : IsUnit ((Eᵀ * Q).det * R.det) := by
      rw [← det_mul, hprod]; exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
  have hdetEQ : IsUnit (Eᵀ * Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hEQ_unit
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hinv_eq : (Eᵀ * U)⁻¹ = R⁻¹ * (Eᵀ * Q)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Eᵀ * U) * (R⁻¹ * (Eᵀ * Q)⁻¹)
        = (Eᵀ * Q) * (R * R⁻¹) * (Eᵀ * Q)⁻¹ := by rw [hU]; simp only [Matrix.mul_assoc]
      _ = (Eᵀ * Q) * (Eᵀ * Q)⁻¹ := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]
      _ = 1 := mul_nonsing_inv (Eᵀ * Q) hdetEQ
  refine ⟨hEQ_unit, ?_⟩
  rw [deimProj_def, deimProj_def, hinv_eq, hU]
  calc Q * R * (R⁻¹ * (Eᵀ * Q)⁻¹) * Eᵀ
      = Q * (R * R⁻¹) * (Eᵀ * Q)⁻¹ * Eᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Eᵀ * Q)⁻¹ * Eᵀ := by rw [mul_nonsing_inv R hdetR, Matrix.mul_one]

/-- **DEIM projector basis invariance for equal-range orthonormal bases**: if `U.mulVec` is
injective, `Q.IsOrthonormalCols`, `range U.mulVecLin = range Q.mulVecLin`, and
`IsUnit (Eᵀ * U)`, then `IsUnit (Eᵀ * Q)` and `deimProj U E = deimProj Q E`. -/
theorem deimProj_eq_of_isOrthonormalCols_of_range_eq {U Q E : Matrix n m ℝ}
    (hU : Function.Injective U.mulVec) (hQ : Q.IsOrthonormalCols)
    (hrange : LinearMap.range U.mulVecLin = LinearMap.range Q.mulVecLin)
    (hInv : IsUnit (Eᵀ * U)) :
    IsUnit (Eᵀ * Q) ∧ deimProj U E = deimProj Q E := by
  let R : Matrix m m ℝ := Qᵀ * U
  have hUR : U = Q * R := by
    refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
    have hx : U *ᵥ x ∈ LinearMap.range Q.mulVecLin := by
      rw [← hrange]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have hy_eq : y = R *ᵥ x := by
      calc y = (Qᵀ * Q) *ᵥ y := by rw [isOrthonormalCols_iff.mp hQ, one_mulVec]
        _ = Qᵀ *ᵥ (Q *ᵥ y) := (mulVec_mulVec y Qᵀ Q).symm
        _ = Qᵀ *ᵥ (U *ᵥ x) := by rw [mulVecLin_apply] at hy; rw [hy]
        _ = R *ᵥ x := mulVec_mulVec x Qᵀ U
    simpa only [mulVecLin_apply, hy_eq, mulVec_mulVec] using hy.symm
  have hR_inj : Function.Injective R.mulVec := fun x y hxy ↦ hU <| by
    have hmul : Q *ᵥ (R *ᵥ x) = Q *ᵥ (R *ᵥ y) := congrArg (Q *ᵥ ·) hxy
    rwa [mulVec_mulVec, mulVec_mulVec, ← hUR] at hmul
  exact deimProj_eq_of_eq_mul hUR (Matrix.mulVec_injective_iff_isUnit.mp hR_inj) hInv

/-- Euclidean bridge between `Matrix.qNorm 1 x` and `‖WithLp.toLp 2 x‖`. -/
theorem qNorm_one_eq_norm_toLp [DecidableEq n] (x : n → ℝ) :
    qNorm (1 : Matrix n n ℝ) x = ‖WithLp.toLp 2 x‖ := by
  rw [qNorm_def, qNormSq_one]
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rw [Real.sq_sqrt hnn, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Bridge equating the unweighted rectangular `qOpNormFromTo 1 1 M` with `spectralNorm M`. -/
theorem qOpNormFromTo_one_eq_spectralNorm [DecidableEq n] (M : Matrix m n ℝ) :
    qOpNormFromTo (1 : Matrix n n ℝ) (1 : Matrix m m ℝ) M = spectralNorm M := by
  refine le_antisymm ?_ ?_
  · refine qOpNormFromTo_le_of_forall_le (spectralNorm_nonneg M) fun x ↦ ?_
    rw [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp]
    exact norm_toEuclideanLin_le_spectralNorm M (WithLp.toLp 2 x)
  · rw [spectralNorm_def, ContinuousLinearMap.opNorm_le_iff (qOpNormFromTo_nonneg _ _ _)]
    intro y
    have hle := qNorm_mulVec_le_qOpNormFromTo (PosDef.one (n := n) (R := ℝ))
      (PosDef.one (n := m) (R := ℝ)).posSemidef M y.ofLp
    rwa [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp] at hle

/-- Bridge equating `Matrix.qOpNorm 1 M` with `Matrix.spectralNorm M`. -/
theorem qOpNorm_one_eq_spectralNorm [DecidableEq n] (M : Matrix n n ℝ) :
    qOpNorm (1 : Matrix n n ℝ) M = spectralNorm M := by
  rw [qOpNorm_def, qOpNormFromTo_one_eq_spectralNorm]

/-- **Euclidean DEIM projector spectral norm identity**: for `Q.IsOrthonormalCols` and injective
`p : m → n`, `spectralNorm (deimProj Q (deimSelectionMatrix p)) =
spectralNorm ((deimSelectionMatrix p)ᵀ * Q)⁻¹`. -/
theorem spectralNorm_deimProj_eq_spectralNorm_inv [DecidableEq n] {Q : Matrix n m ℝ}
    (hQ : Q.IsOrthonormalCols) {p : m → n} (hp : Function.Injective p) :
    spectralNorm (deimProj Q (deimSelectionMatrix p)) =
      spectralNorm ((deimSelectionMatrix p)ᵀ * Q)⁻¹ := by
  have hQ1 : IsQOrthonormal (1 : Matrix n n ℝ) Q := by
    rw [isQOrthonormal_def, Matrix.mul_one]; exact isOrthonormalCols_iff.mp hQ
  rw [← qOpNorm_one_eq_spectralNorm, ← qOpNorm_one_eq_spectralNorm]
  exact qOpNorm_deimProj_eq_qOpNorm_inv hQ1 hp

/-- **Szyld spectral norm equality for DEIM**: for `[Nonempty m]`, `card m < card n`, and
invertible `Eᵀ * U`, `spectralNorm (1 - deimProj U E) = spectralNorm (deimProj U E)`. -/
theorem spectralNorm_one_sub_deimProj_eq_deimProj [DecidableEq n] [Nonempty m]
    (hcard : Fintype.card m < Fintype.card n) {U E : Matrix n m ℝ} (hInv : IsUnit (Eᵀ * U)) :
    spectralNorm (1 - deimProj U E) = spectralNorm (deimProj U E) := by
  have hne : deimProj U E ≠ 1 := by
    intro h1
    have hle : (deimProj U E).rank ≤ Fintype.card m := by
      rw [deimProj_def]
      exact (rank_mul_le_left _ _).trans
        ((rank_mul_le_left _ _).trans (rank_le_card_width U))
    rw [h1, Matrix.rank_one] at hle
    exact hcard.not_ge hle
  rw [← qOpNorm_one_eq_spectralNorm, ← qOpNorm_one_eq_spectralNorm]
  exact qOpNorm_one_sub_deimProj_eq_qOpNorm_deimProj (PosDef.one (n := n) (R := ℝ)) hInv hne

/-- Combined Szyld–Chaturantabut–Sorensen DEIM spectral norm identity:
`spectralNorm (1 - deimProj Q (deimSelectionMatrix p)) =
spectralNorm ((deimSelectionMatrix p)ᵀ * Q)⁻¹`. -/
theorem spectralNorm_one_sub_deimProj_eq [DecidableEq n] [Nonempty m]
    (hcard : Fintype.card m < Fintype.card n) {Q : Matrix n m ℝ} (hQ : Q.IsOrthonormalCols)
    {p : m → n} (hp : Function.Injective p) (hInv : IsUnit ((deimSelectionMatrix p)ᵀ * Q)) :
    spectralNorm (1 - deimProj Q (deimSelectionMatrix p)) =
      spectralNorm ((deimSelectionMatrix p)ᵀ * Q)⁻¹ :=
  (spectralNorm_one_sub_deimProj_eq_deimProj hcard hInv).trans
    (spectralNorm_deimProj_eq_spectralNorm_inv hQ hp)

end BasisInvarianceAndNorms

section DeterministicDeimSelection

variable {n : Type*}

private lemma deimSmallestArgmax_set_nonempty [Fintype n] [Nonempty n] (r : n → ℝ) :
    (Finset.univ.filter fun i : n ↦ ∀ j : n, |r j| ≤ |r i|).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ |r i|)
    Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

/-- Deterministic smallest-index argmax of `|r i|` over a nonempty linearly ordered finite index
type `n`. -/
noncomputable def deimSmallestArgmax [Fintype n] [LinearOrder n] [Nonempty n]
    (r : n → ℝ) : n :=
  (Finset.univ.filter fun i : n ↦ ∀ j : n, |r j| ≤ |r i|).min'
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ |r i|)
        Finset.univ_nonempty
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩)

/-- Unfolded definition of `Matrix.deimSmallestArgmax`. -/
theorem deimSmallestArgmax_def [Fintype n] [LinearOrder n] [Nonempty n] (r : n → ℝ)
    (h : (Finset.univ.filter fun i : n ↦ ∀ j : n, |r j| ≤ |r i|).Nonempty) :
    deimSmallestArgmax r =
      (Finset.univ.filter fun i : n ↦ ∀ j : n, |r j| ≤ |r i|).min' h := by rfl

/-- Maximality of `Matrix.deimSmallestArgmax`: `|r j| ≤ |r (deimSmallestArgmax r)|`. -/
theorem le_abs_deimSmallestArgmax [Fintype n] [LinearOrder n] [Nonempty n]
    (r : n → ℝ) (j : n) : |r j| ≤ |r (deimSmallestArgmax r)| := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun i : n ↦ ∀ j : n, |r j| ≤ |r i|)
    (deimSmallestArgmax_set_nonempty r)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Smallest-index property of `Matrix.deimSmallestArgmax`: any maximizer `i` satisfies
`deimSmallestArgmax r ≤ i`. -/
theorem deimSmallestArgmax_le_of_le [Fintype n] [LinearOrder n] [Nonempty n] (r : n → ℝ)
    {i : n} (hi : ∀ j : n, |r j| ≤ |r i|) : deimSmallestArgmax r ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every nonzero vector has a nonzero entry at `Matrix.deimSmallestArgmax r`. -/
theorem deimSmallestArgmax_apply_ne_zero [Fintype n] [LinearOrder n] [Nonempty n] {r : n → ℝ}
    (hr : r ≠ 0) : r (deimSmallestArgmax r) ≠ 0 := by
  intro h0; apply hr; ext i
  have hle := le_abs_deimSmallestArgmax r i; rw [h0, abs_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- **Scale invariance of `Matrix.deimSmallestArgmax`**: nonzero scaling preserves the selected
smallest maximizing index. -/
theorem deimSmallestArgmax_smul [Fintype n] [LinearOrder n] [Nonempty n] {c : ℝ} (hc : c ≠ 0)
    (r : n → ℝ) : deimSmallestArgmax (c • r) = deimSmallestArgmax r := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm (deimSmallestArgmax_le_of_le (c • r) fun j ↦ ?_)
    (deimSmallestArgmax_le_of_le r fun j ↦ ?_)
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_deimSmallestArgmax r j) hc_pos.le
  · have h := le_abs_deimSmallestArgmax (c • r) j
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at h
    exact (mul_le_mul_iff_right₀ hc_pos).mp h

/-- One deterministic greedy DEIM step appending
`deimSmallestArgmax (deimResidual U_prev p_prev u)`. -/
noncomputable def deimDetGreedyStep [Fintype n] [LinearOrder n] [Nonempty n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) : Fin (j + 1) → n :=
  Fin.snoc p_prev (deimSmallestArgmax (deimResidual U_prev p_prev u))

/-- Unfolded definition of `Matrix.deimDetGreedyStep`. -/
theorem deimDetGreedyStep_def [Fintype n] [LinearOrder n] [Nonempty n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) :
    deimDetGreedyStep U_prev p_prev u =
      Fin.snoc p_prev (deimSmallestArgmax (deimResidual U_prev p_prev u)) := by rfl

/-- Recursive prefix of the first `j` deterministic greedy DEIM indices for `U`. -/
noncomputable def deimDetIndicesPrefix [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : (j : ℕ) → j ≤ k → (Fin j → n)
  | 0, _ => Fin.elim0
  | j + 1, hj =>
    deimDetGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
      (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)

@[simp, grind =] theorem deimDetIndicesPrefix_zero [Fintype n] [LinearOrder n] [Nonempty n]
    {k : ℕ} (U : Matrix n (Fin k) ℝ) (h0 : 0 ≤ k) :
    deimDetIndicesPrefix U 0 h0 = Fin.elim0 := by rfl

/-- Recursive step equation for `Matrix.deimDetIndicesPrefix`. -/
theorem deimDetIndicesPrefix_succ [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) (j : ℕ) (hj : j + 1 ≤ k) :
    deimDetIndicesPrefix U (j + 1) hj =
      deimDetGreedyStep (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
        (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩) := by rfl

/-- Complete tuple of deterministic smallest-index greedy DEIM interpolation indices for `U`. -/
noncomputable def deimDetIndices [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : Fin k → n := deimDetIndicesPrefix U k le_rfl

/-- Unfolded definition of `Matrix.deimDetIndices`. -/
theorem deimDetIndices_def [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    (U : Matrix n (Fin k) ℝ) : deimDetIndices U = deimDetIndicesPrefix U k le_rfl := by rfl

private lemma deimResidual_apply_prev_eq_zero_det [Fintype n] [DecidableEq n] {j : ℕ}
    {U_prev : Matrix n (Fin j) ℝ} {p_prev : Fin j → n}
    (hInv : IsUnit ((deimSelectionMatrix p_prev)ᵀ * U_prev)) (u : n → ℝ) (a : Fin j) :
    deimResidual U_prev p_prev u (p_prev a) = 0 := by
  let E := deimSelectionMatrix p_prev
  have h1 : Eᵀ *ᵥ deimResidual U_prev p_prev u = 0 := by
    rw [deimResidual_def, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv (Eᵀ * U_prev) ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
      one_mulVec, sub_self]
  have h2 := congrFun h1 a; rwa [transpose_deimSelectionMatrix_mulVec] at h2

private lemma deimResidual_ne_zero_of_linearIndependent_det [Fintype n] [DecidableEq n] {k j : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) (hj : j + 1 ≤ k)
    (p_prev : Fin j → n) :
    deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj)) p_prev
      (fun i ↦ U i ⟨j, hj⟩) ≠ 0 := by
  intro h0
  rw [deimResidual_def] at h0
  let hj' : j ≤ k := Nat.le_of_succ_le hj; let U_prev := deimPrefixMatrix U j hj'
  obtain ⟨c, hUc⟩ : ∃ c : Fin j → ℝ, (fun i ↦ U i ⟨j, hj⟩) = U_prev *ᵥ c :=
    ⟨_, sub_eq_zero.mp h0⟩
  have hcol : U.col ⟨j, hj⟩ = ∑ a : Fin j, c a • U.col (Fin.castLE hj' a) := by
    ext i; simpa [U_prev, mulVec, dotProduct, mul_comm] using congrFun hUc i
  have hmem : U.col ⟨j, hj⟩ ∈ Submodule.span ℝ (U.col '' Set.range (Fin.castLE hj')) := by
    rw [hcol]; exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castLE hj' a, ⟨a, rfl⟩, rfl⟩)
  have hnotmem : (⟨j, hj⟩ : Fin k) ∉ Set.range (Fin.castLE hj') := by
    rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
  exact hU.notMem_span_image hnotmem hmem

private lemma det_deimDetPrefix_succ [Fintype n] [LinearOrder n] [Nonempty n] {k j : ℕ}
    (U : Matrix n (Fin k) ℝ) (hj : j + 1 ≤ k)
    (hInv : IsUnit ((deimSelectionMatrix (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
      deimPrefixMatrix U j (Nat.le_of_succ_le hj))) :
    ((deimSelectionMatrix (deimDetIndicesPrefix U (j + 1) hj))ᵀ *
      deimPrefixMatrix U (j + 1) hj).det =
      ((deimSelectionMatrix (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)))ᵀ *
        deimPrefixMatrix U j (Nat.le_of_succ_le hj)).det *
        deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
          (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩)
          (deimSmallestArgmax (deimResidual (deimPrefixMatrix U j (Nat.le_of_succ_le hj))
            (deimDetIndicesPrefix U j (Nat.le_of_succ_le hj)) (fun i ↦ U i ⟨j, hj⟩))) := by
  let hj' : j ≤ k := Nat.le_of_succ_le hj
  let U_prev := deimPrefixMatrix U j hj'; let p_prev := deimDetIndicesPrefix U j hj'
  let u : n → ℝ := fun i ↦ U i ⟨j, hj⟩; let r : n → ℝ := deimResidual U_prev p_prev u
  let p_last : n := deimSmallestArgmax r
  let M_next := (deimSelectionMatrix (deimDetIndicesPrefix U (j + 1) hj))ᵀ *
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
        deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_castSucc,
        Fin.castLE_castSucc]; rfl
    · fin_cases b; simp only [M_next, B, u, transpose_deimSelectionMatrix_mul, submatrix_apply,
        id_eq, deimPrefixMatrix_apply, fromBlocks_apply₁₂, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hcast, deimDetIndicesPrefix_succ, deimDetGreedyStep_def,
        Fin.snoc_castSucc, of_apply]; rfl
    · fin_cases a; simp only [M_next, C, U_prev, p_last, r, transpose_deimSelectionMatrix_mul,
        submatrix_apply, id_eq, deimPrefixMatrix_apply, fromBlocks_apply₂₁,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast,
        deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_last, Fin.castLE_castSucc,
        of_apply]; rfl
    · fin_cases a; fin_cases b; simp only [M_next, D, u, p_last, r,
        transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq, deimPrefixMatrix_apply,
        fromBlocks_apply₂₂, finSumFinEquiv_apply_right, hlast, deimDetIndicesPrefix_succ,
        deimDetGreedyStep_def, Fin.snoc_last, of_apply]; rfl
  have hC : C * A⁻¹ * A = C := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hInv),
      Matrix.mul_one]
  have hdet : M_next.det = A.det * (D - C * A⁻¹ * B).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv M_next, hsub]
    exact det_fromBlocks_of_mul_eq_left B D hC
  have hschur : (D - C * A⁻¹ * B).det = r p_last := by
    rw [det_unique, Fin.default_eq_zero, Matrix.sub_apply]
    dsimp only [r]
    rw [deimResidual_def]
    simp only [D, of_apply, Pi.sub_apply]
    congr 1; rw [transpose_deimSelectionMatrix_mulVec]
    simp only [C, B, of_apply, Matrix.mul_apply, mulVec, dotProduct, Function.comp_apply]
    calc ∑ x : Fin j, (∑ y : Fin j, U_prev p_last y * A⁻¹ y x) * u (p_prev x)
        = ∑ x : Fin j, ∑ y : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y : Fin j, ∑ x : Fin j, U_prev p_last y * (A⁻¹ y x * u (p_prev x)) := Finset.sum_comm
      _ = ∑ y : Fin j, U_prev p_last y * ∑ x : Fin j, A⁻¹ y x * u (p_prev x) :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  rw [hdet, hschur]

/-- Inductive invariant of deterministic greedy DEIM: when `U.col` is linearly independent, every
prefix `j ≤ k` yields distinct indices and an invertible matrix `E_jᵀ * U_j`. -/
theorem deimDetIndicesPrefix_injective_and_isUnit [Fintype n] [LinearOrder n] [Nonempty n]
    {k : ℕ} {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    ∀ (j : ℕ) (hj : j ≤ k),
      Function.Injective (deimDetIndicesPrefix U j hj) ∧
        IsUnit ((deimSelectionMatrix (deimDetIndicesPrefix U j hj))ᵀ *
          deimPrefixMatrix U j hj) := by
  intro j; induction j with
  | zero =>
    intro h0; refine ⟨fun a _ ↦ a.elim0, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one
  | succ j ih =>
    intro hj; have hj' : j ≤ k := Nat.le_of_succ_le hj
    obtain ⟨hinj_prev, hInv_prev⟩ := ih hj'
    let U_prev := deimPrefixMatrix U j hj'; let p_prev := deimDetIndicesPrefix U j hj'
    let u : n → ℝ := fun i ↦ U i ⟨j, hj⟩; let r : n → ℝ := deimResidual U_prev p_prev u
    have hr_max_ne : r (deimSmallestArgmax r) ≠ 0 :=
      deimSmallestArgmax_apply_ne_zero (deimResidual_ne_zero_of_linearIndependent_det hU hj p_prev)
    have hnotmem : ∀ a : Fin j, p_prev a ≠ deimSmallestArgmax r := fun a heq ↦
      hr_max_ne (heq ▸ deimResidual_apply_prev_eq_zero_det hInv_prev u a)
    have hinj : Function.Injective (deimDetIndicesPrefix U (j + 1) hj) := by
      rw [deimDetIndicesPrefix_succ, deimDetGreedyStep_def]; intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab' ↦ ?_) b
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab'
        exact absurd hab'.symm (hnotmem b')
      · refine Fin.lastCases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab'
          exact absurd hab' (hnotmem a')
        · simp only [Fin.snoc_castSucc] at hab'; exact congrArg Fin.castSucc (hinj_prev hab')
    have hdet_next : IsUnit ((deimSelectionMatrix (deimDetIndicesPrefix U (j + 1) hj))ᵀ *
        deimPrefixMatrix U (j + 1) hj).det := by
      rw [det_deimDetPrefix_succ U hj hInv_prev]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hInv_prev).mul (Ne.isUnit hr_max_ne)
    exact ⟨hinj, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_next⟩

/-- **Distinctness of deterministic greedy DEIM indices**: if `U.col` is linearly independent,
then `deimDetIndices U : Fin k → n` is injective. -/
theorem deimDetIndices_injective [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) :
    Function.Injective (deimDetIndices U) :=
  (deimDetIndicesPrefix_injective_and_isUnit hU k le_rfl).1

/-- **Unconditional invertibility for deterministic DEIM**: when `U.col` is linearly independent,
`(deimSelectionMatrix (deimDetIndices U))ᵀ * U` is a unit. -/
theorem isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices
    [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ} {U : Matrix n (Fin k) ℝ}
    (hU : LinearIndependent ℝ U.col) :
    IsUnit ((deimSelectionMatrix (deimDetIndices U))ᵀ * U) := by
  simpa only [deimDetIndices_def, deimPrefixMatrix_self] using
    (deimDetIndicesPrefix_injective_and_isUnit hU k le_rfl).2

private lemma deimResidual_eq_one_sub_deimProj_mulVec [Fintype n] [DecidableEq n] {j : ℕ}
    (U_prev : Matrix n (Fin j) ℝ) (p_prev : Fin j → n) (u : n → ℝ) :
    deimResidual U_prev p_prev u = (1 - deimProj U_prev (deimSelectionMatrix p_prev)) *ᵥ u := by
  rw [deimResidual_def, sub_mulVec, one_mulVec, deimProj_def, mulVec_mulVec, mulVec_mulVec]

/-- **Diagonal column-scaling invariance of deterministic DEIM**: scaling the columns of `U` by
nonzero entries `d` preserves `deimDetIndices U`. -/
theorem deimDetIndices_mul_diagonal [Fintype n] [LinearOrder n] [Nonempty n] {k : ℕ}
    {U : Matrix n (Fin k) ℝ} (hU : LinearIndependent ℝ U.col) {d : Fin k → ℝ}
    (hd : ∀ j : Fin k, d j ≠ 0) :
    deimDetIndices (U * Matrix.diagonal d) = deimDetIndices U := by
  suffices h : ∀ (j : ℕ) (hj : j ≤ k),
      deimDetIndicesPrefix (U * Matrix.diagonal d) j hj = deimDetIndicesPrefix U j hj by
    exact h k le_rfl
  intro j; induction j with
  | zero => intro h0; rfl
  | succ j ih =>
    intro hj
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have hprev := ih hj'
    rw [deimDetIndicesPrefix_succ, deimDetIndicesPrefix_succ, deimDetGreedyStep_def,
      deimDetGreedyStep_def, hprev]
    congr 1
    let p_prev := deimDetIndicesPrefix U j hj'
    let E := deimSelectionMatrix p_prev
    let U_prev := deimPrefixMatrix U j hj'
    let U'_prev := deimPrefixMatrix (U * Matrix.diagonal d) j hj'
    let D : Matrix (Fin j) (Fin j) ℝ := Matrix.diagonal fun a ↦ d (Fin.castLE hj' a)
    have hUD : U'_prev = U_prev * D := by
      ext i a
      simp only [U'_prev, U_prev, D, deimPrefixMatrix_apply, Matrix.mul_diagonal]
    have hD_unit : IsUnit D := by
      rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
      exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hd _)
    have hInv : IsUnit (Eᵀ * U_prev) :=
      (deimDetIndicesPrefix_injective_and_isUnit hU j hj').2
    have hInv' : IsUnit (Eᵀ * U'_prev) := by
      rw [hUD, ← Matrix.mul_assoc]; exact hInv.mul hD_unit
    have hP_eq : deimProj U'_prev E = deimProj U_prev E :=
      (deimProj_eq_of_eq_mul hUD hD_unit hInv').2
    have hu_eq : (fun i ↦ (U * Matrix.diagonal d) i ⟨j, hj⟩) =
        d ⟨j, hj⟩ • (fun i ↦ U i ⟨j, hj⟩) := by
      ext i; simp [Matrix.mul_diagonal, mul_comm]
    have hres_eq : deimResidual U'_prev p_prev (fun i ↦ (U * Matrix.diagonal d) i ⟨j, hj⟩) =
        d ⟨j, hj⟩ • deimResidual U_prev p_prev (fun i ↦ U i ⟨j, hj⟩) := by
      rw [deimResidual_eq_one_sub_deimProj_mulVec, deimResidual_eq_one_sub_deimProj_mulVec,
        hP_eq, hu_eq, mulVec_smul]
    rw [hres_eq, deimSmallestArgmax_smul (hd ⟨j, hj⟩)]

end DeterministicDeimSelection

/-! ### 2. CUR Middle Matrix and Exact Frobenius / Spectral Optimality -/

section CurMiddleAndOptimality

section SelectionSubmatrix

variable {m n k : Type*} [Fintype n]

/-- Right multiplication by `deimSelectionMatrix p` selects columns indexed by `p`. -/
theorem mul_deimSelectionMatrix_eq_submatrix [DecidableEq n] (A : Matrix m n ℝ) (p : k → n) :
    A * deimSelectionMatrix p = A.submatrix id p := by
  ext i j
  simp only [Matrix.mul_apply, deimSelectionMatrix_apply, submatrix_apply, id_eq, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Compatibility of `C * M * R` with submatrix CUR products when `C = A * E_p` and
`R = E_sᵀ * A`. -/
theorem curApprox_eq_pinvCurApprox [Fintype m] [DecidableEq m] [DecidableEq n] {k₁ k₂ : Type*}
    [Fintype k₁] [Fintype k₂] (A : Matrix m n ℝ) (s : k₂ → m) (p : k₁ → n)
    (M : Matrix k₁ k₂ ℝ) :
    A.submatrix id p * M * A.submatrix s id =
      (A * deimSelectionMatrix p) * M * ((deimSelectionMatrix s)ᵀ * A) := by
  rw [mul_deimSelectionMatrix_eq_submatrix, transpose_deimSelectionMatrix_mul]

end SelectionSubmatrix

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The Moore–Penrose CUR middle matrix `U* = C⁺ * A * R⁺` minimizing `‖A - C * M * R‖_F`. -/
noncomputable def curMiddleMatrix (A : Matrix m n ℝ) (C : Matrix m k ℝ) (R : Matrix k n ℝ) :
    Matrix k k ℝ :=
  C.pinv * A * R.pinv

/-- Unfolded definition of `Matrix.curMiddleMatrix`. -/
theorem curMiddleMatrix_def (A : Matrix m n ℝ) (C : Matrix m k ℝ) (R : Matrix k n ℝ) :
    curMiddleMatrix A C R = C.pinv * A * R.pinv := rfl

@[simp, grind =] theorem curMiddleMatrix_zero (C : Matrix m k ℝ) (R : Matrix k n ℝ) :
    curMiddleMatrix (0 : Matrix m n ℝ) C R = 0 := by simp [curMiddleMatrix_def]

@[simp, grind =] theorem curMiddleMatrix_zero_left (A : Matrix m n ℝ) (R : Matrix k n ℝ) :
    curMiddleMatrix A (0 : Matrix m k ℝ) R = 0 := by simp [curMiddleMatrix_def]

@[simp, grind =] theorem curMiddleMatrix_zero_right (A : Matrix m n ℝ) (C : Matrix m k ℝ) :
    curMiddleMatrix A C (0 : Matrix k n ℝ) = 0 := by simp [curMiddleMatrix_def]

/-- Gram-inverse closed form for `curMiddleMatrix A C R` when `C` has full column rank and `R`
has full row rank. -/
theorem curMiddleMatrix_eq_gram_inv [DecidableEq k] (A : Matrix m n ℝ)
    {C : Matrix m k ℝ} {R : Matrix k n ℝ}
    (hC : Function.Injective C.mulVec) (hR : Function.Injective R.vecMul) :
    curMiddleMatrix A C R = (Cᵀ * C)⁻¹ * Cᵀ * A * Rᵀ * (R * Rᵀ)⁻¹ := by
  rw [curMiddleMatrix_def, pinv_eq_of_mulVec_injective hC, pinv_eq_of_vecMul_injective hR]
  simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

private lemma transpose_mul_sub_curMiddleMatrix_mul_transpose
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) (R : Matrix k n ℝ) :
    Cᵀ * (A - C * curMiddleMatrix A C R * R) * Rᵀ = 0 := by
  have hC : Cᵀ * (C * C.pinv) = Cᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      conjTranspose_mul_self_mul_pinv C
  have hR : (R.pinv * R) * Rᵀ = Rᵀ := by
    have hRpinv : (Rᵀ).pinvᵀ = R.pinv := by
      rw [← conjTranspose_eq_transpose_of_trivial (A := R), pinv_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    have hRt := congrArg Matrix.transpose (conjTranspose_mul_self_mul_pinv Rᵀ)
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      hRpinv, Matrix.mul_assoc] using hRt
  rw [curMiddleMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
    show Cᵀ * (C * (C.pinv * A * R.pinv) * R) * Rᵀ =
        (Cᵀ * (C * C.pinv)) * A * ((R.pinv * R) * Rᵀ) by simp only [Matrix.mul_assoc],
    hC, hR, sub_self]

/-- **Exact Pythagorean Frobenius optimality of `curMiddleMatrix`**: unconditionally for all
`A, C, R, M`, `‖A - C * M * R‖_F^2 = ‖A - C * curMiddleMatrix A C R * R‖_F^2 +
‖C * (curMiddleMatrix A C R - M) * R‖_F^2`. -/
theorem frobenius_norm_sq_sub_curMiddleMatrix (A : Matrix m n ℝ) (C : Matrix m k ℝ)
    (R : Matrix k n ℝ) (M : Matrix k k ℝ) :
    ‖A - C * M * R‖ ^ 2 =
      ‖A - C * curMiddleMatrix A C R * R‖ ^ 2 + ‖C * (curMiddleMatrix A C R - M) * R‖ ^ 2 := by
  let U := curMiddleMatrix A C R
  let E := A - C * U * R
  let D := C * (U - M) * R
  have hsplit : A - C * M * R = E + D := by
    simp only [E, D, Matrix.mul_sub, Matrix.sub_mul]; abel
  have horth : ⟪E, D⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    have hREtC : R * Eᵀ * C = 0 := by
      have h0 := congrArg Matrix.transpose (transpose_mul_sub_curMiddleMatrix_mul_transpose A C R)
      simpa only [E, transpose_mul, transpose_transpose, transpose_zero, Matrix.mul_assoc] using h0
    have hcyc : (Eᵀ * D).trace = (R * Eᵀ * C * (U - M)).trace := by
      dsimp only [D]
      rw [show Eᵀ * (C * (U - M) * R) = (Eᵀ * C * (U - M)) * R by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hREtC, Matrix.zero_mul, Matrix.trace_zero]
  rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero E D horth]

/-- **Joint Frobenius optimality of `curMiddleMatrix`**: `C * curMiddleMatrix A C R * R` minimizes
`‖A - C * M * R‖_F` over all `M : Matrix k k ℝ`. -/
theorem frobenius_norm_sub_curMiddleMatrix_le (A : Matrix m n ℝ) (C : Matrix m k ℝ)
    (R : Matrix k n ℝ) (M : Matrix k k ℝ) :
    ‖A - C * curMiddleMatrix A C R * R‖ ≤ ‖A - C * M * R‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_curMiddleMatrix A C R M]
  exact le_add_of_nonneg_right (sq_nonneg _)

end FrobeniusOptimality

private lemma spectralNorm_le_one_of_isSymm_isIdempotent [DecidableEq m]
    {P : Matrix m m ℝ} (hPs : P.IsSymm) (hPi : P * P = P) : spectralNorm P ≤ 1 := by
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]
  have hinner : ‖P.toEuclideanLin x‖ ^ 2 = ⟪x, P.toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hconj : Pᵀ = Pᴴ := (conjTranspose_eq_transpose_of_trivial P).symm
    have hcomp : (Pᴴ * P).toEuclideanLin x = Pᴴ.toEuclideanLin (P.toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    have hadj : ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℝ =
        ⟪x, (Pᵀ * P).toEuclideanLin x⟫_ℝ := by
      rw [hconj, hcomp, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj, hPs.eq, hPi]
  rcases (norm_nonneg (P.toEuclideanLin x)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg x
  · have hcs := hinner ▸ real_inner_le_norm x (P.toEuclideanLin x)
    rw [sq] at hcs
    exact le_of_mul_le_mul_right hcs hpos

/-- **Sequential left spectral 2-norm optimality**: `spectralNorm ((1 - C * C.pinv) * A) ≤
spectralNorm (A - C * X)` for all `A, C, X`. -/
theorem spectralNorm_one_sub_mul_pinv_mul_le [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (C : Matrix m k ℝ) (X : Matrix k n ℝ) :
    spectralNorm ((1 - C * C.pinv) * A) ≤ spectralNorm (A - C * X) := by
  have hkill : (1 - C * C.pinv) * (C * X) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (C * C.pinv),
      mul_pinv_mul_self, sub_self]
  have hfac : (1 - C * C.pinv) * (A - C * X) = (1 - C * C.pinv) * A := by
    rw [Matrix.mul_sub, hkill, sub_zero]
  have hPs : (1 - C * C.pinv).IsSymm := by
    rw [IsSymm]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_one (n := m) (α := ℝ)).sub (isHermitian_mul_pinv C)
  have hPi : (1 - C * C.pinv) * (1 - C * C.pinv) = 1 - C * C.pinv := by
    have hCC : (C * C.pinv) * (C * C.pinv) = C * C.pinv := by
      rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hCC]; abel
  rw [← hfac]
  exact (spectralNorm_mul_le _ _).trans <|
    (mul_le_of_le_one_left (spectralNorm_nonneg _)
      (spectralNorm_le_one_of_isSymm_isIdempotent hPs hPi))

/-- **Sequential right spectral 2-norm optimality**: `spectralNorm (B * (1 - R.pinv * R)) ≤
spectralNorm (B - Y * R)` for all `B, R, Y`. -/
theorem spectralNorm_mul_one_sub_pinv_mul_le [DecidableEq n]
    (B : Matrix m n ℝ) (R : Matrix k n ℝ) (Y : Matrix m k ℝ) :
    spectralNorm (B * (1 - R.pinv * R)) ≤ spectralNorm (B - Y * R) := by
  classical
  have htr : (B * (1 - R.pinv * R))ᵀ = (1 - Rᵀ * (Rᵀ).pinv) * Bᵀ := by
    rw [transpose_mul, transpose_sub, transpose_one, transpose_mul,
      ← conjTranspose_eq_transpose_of_trivial (A := R),
      ← conjTranspose_eq_transpose_of_trivial (A := R.pinv), ← pinv_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  rw [← spectralNorm_transpose, htr, ← spectralNorm_transpose (B - Y * R), transpose_sub,
    transpose_mul]
  exact spectralNorm_one_sub_mul_pinv_mul_le Bᵀ Rᵀ Yᵀ

end CurMiddleAndOptimality

/-! ### 3. SVD Subspace-Angle Bounds and General DEIM-CUR Error Bounds -/

section SvdSubspaceAngle

/-- For a unit vector `z` and orthonormal-column matrix `Q`, the sine of the largest directed
principal angle from `span ℝ {z}` to `range Q.toEuclideanLin` equals `‖(1 - Q * Qᵀ) z‖`. -/
theorem sin_principalAngles_span_singleton_zero {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {Q : Matrix n r ℝ} (hQ : Q.IsOrthonormalCols)
    {z : EuclideanSpace ℝ n} (hz : ‖z‖ = 1) :
    Real.sin ((Submodule.span ℝ {z}).principalAngles (LinearMap.range Q.toEuclideanLin) 0) =
      ‖(1 - Q * Qᵀ).toEuclideanLin z‖ := by
  let Z := Submodule.span ℝ {z}
  let 𝒬 := LinearMap.range Q.toEuclideanLin
  rw [Submodule.sin_principalAngles, Submodule.principalSines_zero]
  have hproj : ‖(1 - Q * Qᵀ).toEuclideanLin z‖ = ‖𝒬ᗮ.starProjection z‖ := by
    have hclm := ContinuousLinearMap.ext_iff.mp
      hQ.toEuclideanLin_one_sub_mul_transpose_eq_starProjection z
    change ‖LinearMap.toContinuousLinearMap (1 - Q * Qᵀ).toEuclideanLin z‖ = _
    rw [hclm]
  rw [hproj]
  refine le_antisymm ?_ ?_
  · refine (Submodule.directedProjectionGap_le_iff Z 𝒬 (norm_nonneg _)).mpr fun u hu ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, hz, mul_one, mul_comm]
  · have hle := (Submodule.directedProjectionGap_le_iff Z 𝒬
      (Submodule.directedProjectionGap_nonneg Z 𝒬)).mp le_rfl z
      (Submodule.subset_span (Set.mem_singleton z))
    rwa [hz, mul_one] at hle

/-- **Eckart–Young lower bound**: for any `A : Matrix (Fin m) (Fin n) ℝ` and
`Q_k : Matrix (Fin n) (Fin k) ℝ`,
`A.singularValue k ^ 2 ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2`. -/
theorem singularValue_sq_le_spectralNorm_mul_one_sub_sq {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Q_k : Matrix (Fin n) (Fin k) ℝ) :
    A.singularValue k ^ 2 ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 := by
  have hrank : (LinearMap.toContinuousLinearMap (A * Q_k * Q_kᵀ).toEuclideanLin).rank ≤ k := by
    change LinearMap.rank (A * Q_k * Q_kᵀ).toEuclideanLin ≤ k
    rw [LinearMap.rank, ← Module.finrank_eq_rank, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.cast_le.mpr <| (rank_mul_le_left (A * Q_k) Q_kᵀ).trans
      ((rank_mul_le_right A Q_k).trans ((rank_le_card_width Q_k).trans_eq (Fintype.card_fin k)))
  have hle : A.singularValue k ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) := by
    let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    let R := LinearMap.toContinuousLinearMap (A * Q_k * Q_kᵀ).toEuclideanLin
    have hsv := ContinuousLinearMap.singularValue_le_nnnorm_sub T hrank (R := R)
    rw [← NNReal.coe_le_coe, ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hsv
    change A.singularValue k ≤ ‖T - R‖ at hsv
    have hdiff : T - R = LinearMap.toContinuousLinearMap (A * (1 - Q_k * Q_kᵀ)).toEuclideanLin := by
      ext x i
      simp only [T, R, sub_apply, LinearMap.coe_toContinuousLinearMap',
        toEuclideanLin, toLpLin_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
        sub_mulVec, Pi.sub_apply, WithLp.ofLp_sub]
    rwa [hdiff, ← spectralNorm_def] at hsv
  exact pow_le_pow_left₀ (A.singularValue_nonneg k) hle 2

private lemma sum_sq_col_inner_eq {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (V : Matrix n r ℝ) (w : EuclideanSpace ℝ n) :
    ∑ i : r, ⟪WithLp.toLp 2 (fun l ↦ V l i), w⟫_ℝ ^ 2 = ‖Vᵀ.toEuclideanLin w‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
  congr 1
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]

private lemma norm_toEuclideanLin_svd_sq_split {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A) (hk : k ≤ min m n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin w‖ ^ 2 ≤
      A.singularValue k ^ 2 * ‖w‖ ^ 2 +
        ∑ j : Fin k, A.singularValue j ^ 2 *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 := by
  have hU_iso : D.U.IsOrthonormalCols := hD.1.1
  have hV_orth : D.V.IsOrthonormalCols := hD.1.2.1
  have hA_eq : A = D.U * Matrix.diagonal D.s * D.Vᵀ := hD.1.2.2.2
  have hnorm_U : ‖A.toEuclideanLin w‖ ^ 2 =
      ∑ i : Fin (min m n),
        D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 := by
    have hmul : A.toEuclideanLin w =
        D.U.toEuclideanLin ((Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w) := by
      apply WithLp.ofLp_injective 2
      simp only [hA_eq, toEuclideanLin, toLpLin_apply, Matrix.mul_assoc, mulVec_mulVec]
    rw [hmul, hU_iso.norm_toEuclideanLin, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry : ((Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w).ofLp i =
        D.s i * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ := by
      change ((Matrix.diagonal D.s * D.Vᵀ) *ᵥ w.ofLp) i = _
      rw [← mulVec_mulVec, mulVec_diagonal, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
        transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Real.norm_eq_abs, sq_abs, hentry, mul_pow]
  rw [hnorm_U]
  let S_lt := Finset.univ.filter fun i : Fin (min m n) ↦ i.val < k
  let S_ge := Finset.univ.filter fun i : Fin (min m n) ↦ k ≤ i.val
  have hsplit : (∑ i : Fin (min m n),
        D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2) =
      (∑ i ∈ S_ge, D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2) +
        (∑ i ∈ S_lt, D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (min m n) ↦ i.val < k) _).symm.trans (by
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp [S_ge])
  rw [hsplit]
  have hge : ∑ i ∈ S_ge, D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 ≤
      A.singularValue k ^ 2 * ‖w‖ ^ 2 := by
    have hterm : ∀ i ∈ S_ge,
        D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 ≤
          A.singularValue k ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 := by
      intro i hi
      have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
      have hk_lt : k < min m n := lt_of_le_of_lt hik i.isLt
      have hs_le : D.s i ≤ A.singularValue k := by
        rw [singularValue_def, ← hD.singularValues_eq ⟨k, hk_lt⟩]
        exact hD.2 (show (⟨k, hk_lt⟩ : Fin (min m n)) ≤ i from hik)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hD.1.2.2.1 i) hs_le 2) (sq_nonneg _)
    calc ∑ i ∈ S_ge, D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2
        ≤ ∑ i ∈ S_ge, A.singularValue k ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = A.singularValue k ^ 2 * ∑ i ∈ S_ge, ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ A.singularValue k ^ 2 * ∑ i : Fin (min m n),
            ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = A.singularValue k ^ 2 * ‖D.Vᵀ.toEuclideanLin w‖ ^ 2 := by
          rw [sum_sq_col_inner_eq D.V w]
      _ ≤ A.singularValue k ^ 2 * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hnorm_V : spectralNorm D.Vᵀ ≤ 1 := by
            rw [spectralNorm_transpose]; exact hV_orth.spectralNorm_le_one
          have hVw := (norm_toEuclideanLin_le_spectralNorm D.Vᵀ w).trans
            (mul_le_of_le_one_left (norm_nonneg w) hnorm_V)
          exact pow_le_pow_left₀ (norm_nonneg _) hVw 2
  have hlt : ∑ i ∈ S_lt, D.s i ^ 2 * ⟪WithLp.toLp 2 (fun l ↦ D.V l i), w⟫_ℝ ^ 2 =
      ∑ j : Fin k, A.singularValue j ^ 2 *
        ⟪WithLp.toLp 2 (fun l ↦ D.V l ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 := by
    symm
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ by rw [hD.singularValues_eq ⟨j.val, lt_of_lt_of_le j.isLt hk⟩]; rfl)
  rw [hlt]
  exact add_le_add_left hge _

private lemma spectralNorm_sq_le_of_forall {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ v : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin v‖ ^ 2 ≤ c * ‖v‖ ^ 2) :
    spectralNorm M ^ 2 ≤ c := by
  have hnorm : spectralNorm M ≤ Real.sqrt c :=
    (spectralNorm_le_iff (Real.sqrt_nonneg c)).mpr fun v ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg v))).mp ?_
      rw [mul_pow, Real.sq_sqrt hc]
      exact h v
  exact (pow_le_pow_left₀ (spectralNorm_nonneg M) hnorm 2).trans_eq (Real.sq_sqrt hc)

/-- **SVD subspace-angle upper bound**:
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤ A.singularValue k ^ 2 +
spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2`. -/
theorem spectralNorm_mul_one_sub_sq_le_add_sin_maxPrincipalAngle {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A)
    (hk : k ≤ min m n) {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols) :
    let 𝒵_k := LinearMap.range (deimPrefixMatrix D.V k hk).toEuclideanLin
    let 𝒬_k := LinearMap.range Q_k.toEuclideanLin
    spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
      A.singularValue k ^ 2 + spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 := by
  intro 𝒵_k 𝒬_k
  let V_k := deimPrefixMatrix D.V k hk
  have hVk_orth : V_k.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext a b
    have hV := isOrthonormalCols_iff.mp hD.1.2.1
    have hab := congrFun (congrFun hV (Fin.castLE hk a)) (Fin.castLE hk b)
    simpa only [V_k, Matrix.mul_apply, transpose_apply, deimPrefixMatrix_apply, Matrix.one_apply,
      (Fin.castLE_injective hk).eq_iff] using hab
  refine spectralNorm_sq_le_of_forall (by positivity) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := (1 - Q_k * Q_kᵀ).toEuclideanLin v
  have hAw : (A * (1 - Q_k * Q_kᵀ)).toEuclideanLin v = A.toEuclideanLin w := by
    apply WithLp.ofLp_injective 2
    simp only [w, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hw_le : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le_spectralNorm _ v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hQ.spectralNorm_one_sub_mul_transpose_self_le_one)) 2
  have hsum_le : ∑ j : Fin k, A.singularValue j ^ 2 *
        ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 ≤
      spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 * ‖v‖ ^ 2 := by
    have hterm : ∀ j : Fin k, A.singularValue j ^ 2 *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 ≤
        spectralNorm A ^ 2 *
          ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 := fun j ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← singularValue_zero_eq_spectralNorm]
      exact pow_le_pow_left₀ (A.singularValue_nonneg j) (A.singularValue_antitone (Nat.zero_le _)) 2
    have hVk_sum : ∑ j : Fin k,
          ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 =
        ‖(V_k * V_kᵀ).toEuclideanLin w‖ ^ 2 := by
      have h1 : ∀ j : Fin k, (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = fun i ↦ V_k i j :=
        fun j ↦ funext fun i ↦ (deimPrefixMatrix_apply D.V k hk i j).symm
      simp_rw [h1, sum_sq_col_inner_eq V_k w]
      have hmul : (V_k * V_kᵀ).toEuclideanLin w = V_k.toEuclideanLin (V_kᵀ.toEuclideanLin w) := by
        apply WithLp.ofLp_injective 2; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
      rw [hmul, hVk_orth.norm_toEuclideanLin]
    have hproj_comp : (V_k * V_kᵀ).toEuclideanLin w =
        (𝒵_k.starProjection ∘L 𝒬_kᗮ.starProjection) v := by
      have h1 : (V_k * V_kᵀ).toEuclideanLin w =
          LinearMap.toContinuousLinearMap (V_k * V_kᵀ).toEuclideanLin w := rfl
      have h2 : w = LinearMap.toContinuousLinearMap (1 - Q_k * Q_kᵀ).toEuclideanLin v := rfl
      rw [h1, h2, hVk_orth.toEuclideanLin_mul_transpose_eq_starProjection,
        hQ.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]
      rfl
    have hcomp_norm : ‖𝒵_k.starProjection ∘L 𝒬_kᗮ.starProjection‖ ≤
        Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) := by
      have hcomm : ‖𝒵_k.starProjection ∘L 𝒬_kᗮ.starProjection‖ =
          ‖𝒬_kᗮ.starProjection ∘L 𝒵_k.starProjection‖ :=
        Submodule.norm_starProjection_comp_starProjection_comm 𝒵_k 𝒬_kᗮ
      rw [hcomm, ← Submodule.directedProjectionGap_def 𝒵_k 𝒬_k, Submodule.sin_maxPrincipalAngle]
      exact Submodule.directedProjectionGap_le_projectionGap 𝒵_k 𝒬_k
    have hw_angle : ‖(V_k * V_kᵀ).toEuclideanLin w‖ ^ 2 ≤
        Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 * ‖v‖ ^ 2 := by
      rw [hproj_comp, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((𝒵_k.starProjection ∘L 𝒬_kᗮ.starProjection).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hcomp_norm (norm_nonneg v))) 2
    calc ∑ j : Fin k, A.singularValue j ^ 2 *
            ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2
        ≤ ∑ j : Fin k, spectralNorm A ^ 2 *
            ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = spectralNorm A ^ 2 * ∑ j : Fin k,
            ⟪WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), w⟫_ℝ ^ 2 :=
          (Finset.mul_sum ..).symm
      _ = spectralNorm A ^ 2 * ‖(V_k * V_kᵀ).toEuclideanLin w‖ ^ 2 := by rw [hVk_sum]
      _ ≤ spectralNorm A ^ 2 * (Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_angle (sq_nonneg _)
      _ = spectralNorm A ^ 2 * Real.sin (𝒵_k.maxPrincipalAngle 𝒬_k) ^ 2 * ‖v‖ ^ 2 := by ring
  rw [hAw]
  have h1 := norm_toEuclideanLin_svd_sq_split hD hk w
  have h2 := mul_le_mul_of_nonneg_left hw_le (sq_nonneg (A.singularValue k))
  linarith

/-- **SVD per-vector principal-angle upper bound**:
`spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤ A.singularValue k ^ 2 +
∑ j : Fin k, A.singularValue j ^ 2 * Real.sin ((span {z_j}).principalAngles 𝒬_k 0) ^ 2`. -/
theorem spectralNorm_mul_one_sub_sq_le_add_sum_sin_principalAngles {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A)
    (hk : k ≤ min m n) {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols) :
    let 𝒬_k := LinearMap.range Q_k.toEuclideanLin
    let z : Fin k → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ WithLp.toLp 2 (fun i ↦ D.V i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
    spectralNorm (A * (1 - Q_k * Q_kᵀ)) ^ 2 ≤
      A.singularValue k ^ 2 +
        ∑ j : Fin k, A.singularValue j ^ 2 *
          Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2 := by
  intro 𝒬_k z
  refine spectralNorm_sq_le_of_forall (by positivity) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := (1 - Q_k * Q_kᵀ).toEuclideanLin v
  have hAw : (A * (1 - Q_k * Q_kᵀ)).toEuclideanLin v = A.toEuclideanLin w := by
    apply WithLp.ofLp_injective 2
    simp only [w, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hw_le : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le_spectralNorm _ v).trans
      (mul_le_of_le_one_left (norm_nonneg v) hQ.spectralNorm_one_sub_mul_transpose_self_le_one)) 2
  have hterm : ∀ j : Fin k,
      ⟪z j, w⟫_ℝ ^ 2 ≤
        Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2 * ‖v‖ ^ 2 := by
    intro j
    have hz_norm : ‖z j‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hdot := hD.1.dotProduct_col_V ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
      simp only [↓reduceIte] at hdot
      rw [EuclideanSpace.norm_sq_eq]
      simp only [z, Real.norm_eq_abs, sq_abs]
      simpa only [sq, dotProduct, one_pow, one_mul] using hdot
    have hsin := sin_principalAngles_span_singleton_zero hQ hz_norm
    have hadj : ⟪z j, w⟫_ℝ = ⟪(1 - Q_k * Q_kᵀ).toEuclideanLin (z j), v⟫_ℝ := by
      have hP_symm : (1 - Q_k * Q_kᵀ)ᵀ = 1 - Q_k * Q_kᵀ := by
        rw [transpose_sub, transpose_one, transpose_mul, transpose_transpose]
      have hconj : (1 - Q_k * Q_kᵀ) = (1 - Q_k * Q_kᵀ)ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial, hP_symm]
      rw [show w = (1 - Q_k * Q_kᵀ).toEuclideanLin v from rfl]
      nth_rw 1 [hconj]
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj, hsin]
    let a : ℝ := ⟪(1 - Q_k * Q_kᵀ).toEuclideanLin (z j), v⟫_ℝ
    let b : ℝ := ‖(1 - Q_k * Q_kᵀ).toEuclideanLin (z j)‖
    have hcs : |a| ≤ b * ‖v‖ := abs_real_inner_le_norm _ v
    have hsq : a ^ 2 ≤ (b * ‖v‖) ^ 2 := by
      rw [← sq_abs a, sq, sq]
      exact mul_self_le_mul_self (abs_nonneg a) hcs
    exact hsq.trans_eq (mul_pow b ‖v‖ 2)
  have hsum_le : ∑ j : Fin k, A.singularValue j ^ 2 * ⟪z j, w⟫_ℝ ^ 2 ≤
      (∑ j : Fin k, A.singularValue j ^ 2 *
        Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2) * ‖v‖ ^ 2 := by
    calc ∑ j : Fin k, A.singularValue j ^ 2 * ⟪z j, w⟫_ℝ ^ 2
        ≤ ∑ j : Fin k, A.singularValue j ^ 2 *
            (Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2 * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (sq_nonneg _)
      _ = (∑ j : Fin k, A.singularValue j ^ 2 *
            Real.sin ((Submodule.span ℝ {z j}).principalAngles 𝒬_k 0) ^ 2) * ‖v‖ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hAw]
  have h1 := norm_toEuclideanLin_svd_sq_split hD hk w
  have h2 := mul_le_mul_of_nonneg_left hw_le (sq_nonneg (A.singularValue k))
  linarith

end SvdSubspaceAngle

section DeimCurBounds

/-- Transpose identity `(deimProj Q P)ᵀ = P * (Qᵀ * P)⁻¹ * Qᵀ`. -/
theorem transpose_deimProj_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (Q P : Matrix n m ℝ) :
    (deimProj Q P)ᵀ = P * (Qᵀ * P)⁻¹ * Qᵀ := by
  rw [deimProj_def, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma spectralNorm_mul_transpose_minSingularValue_aux {a r b : Type*} [Fintype a]
    [Fintype r] [Fintype b] [DecidableEq r] [DecidableEq b]
    (X : Matrix a r ℝ) (Y : Matrix r b ℝ) :
    spectralNorm X * Yᵀ.minSingularValue ≤ spectralNorm (X * Y) := by
  classical
  rcases (Yᵀ.minSingularValue_nonneg).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact spectralNorm_nonneg _
  · have hbound : spectralNorm X ≤ spectralNorm (X * Y) / Yᵀ.minSingularValue := by
      rw [← spectralNorm_transpose X]
      refine (spectralNorm_le_iff (div_nonneg (spectralNorm_nonneg _) hpos.le)).mpr fun z ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
      have h1 := Yᵀ.minSingularValue_mul_norm_le (Xᵀ.toEuclideanLin z)
      have h2 : Yᵀ.toEuclideanLin (Xᵀ.toEuclideanLin z) = (X * Y)ᵀ.toEuclideanLin z := by
        apply WithLp.ofLp_injective 2
        simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec, transpose_mul]
      rw [h2] at h1
      exact h1.trans ((norm_toEuclideanLin_le_spectralNorm (X * Y)ᵀ z).trans_eq
        (by rw [spectralNorm_transpose]))
    exact (le_div_iff₀ hpos).mp hbound

/-- **Left DEIM residual spectral upper bound**: for `U_k : Matrix (Fin m) (Fin k) ℝ` with
orthonormal columns, injective `s : Fin k → Fin m`, `1 ≤ k`, `k < m`, and invertible
`Sᵀ * U_k` (`S = deimSelectionMatrix s`, `𝕊 = deimProj U_k S`),
`spectralNorm (A - 𝕊 * A) ≤ spectralNorm ((1 - U_k * U_kᵀ) * A) * spectralNorm (Sᵀ * U_k)⁻¹`. -/
theorem spectralNorm_sub_deimProj_mul_le {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (A : Matrix (Fin m) (Fin n) ℝ) {U_k : Matrix (Fin m) (Fin k) ℝ} (hU : U_k.IsOrthonormalCols)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    (hInv : IsUnit ((deimSelectionMatrix s)ᵀ * U_k)) :
    let S := deimSelectionMatrix s
    let 𝕊 := deimProj U_k S
    spectralNorm (A - 𝕊 * A) ≤
      spectralNorm ((1 - U_k * U_kᵀ) * A) * spectralNorm (Sᵀ * U_k)⁻¹ := by
  intro S 𝕊
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin m) := by simpa using hkm
  have hfac : A - 𝕊 * A = (1 - 𝕊) * ((1 - U_k * U_kᵀ) * A) := by
    have h1 := one_sub_deimProj_mul_one_sub_qOrthProj (1 : Matrix (Fin m) (Fin m) ℝ) hInv
    rw [qOrthProj_def, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc, h1, Matrix.sub_mul, Matrix.one_mul]
  rw [hfac]
  calc spectralNorm ((1 - 𝕊) * ((1 - U_k * U_kᵀ) * A))
      ≤ spectralNorm (1 - 𝕊) * spectralNorm ((1 - U_k * U_kᵀ) * A) := spectralNorm_mul_le _ _
    _ = spectralNorm ((1 - U_k * U_kᵀ) * A) * spectralNorm (Sᵀ * U_k)⁻¹ := by
        rw [spectralNorm_one_sub_deimProj_eq hcard hU hs hInv, mul_comm]

/-- **Complement-projection norm identity for DEIM**: if `1 ≤ k < m`, `U_k.IsOrthonormalCols`,
`s : Fin k → Fin m` is injective with `IsUnit (Sᵀ * U_k)`, and `U_perp` is an orthonormal
complement (`U_k * U_kᵀ + U_perp * U_perpᵀ = 1`), then
`spectralNorm ((1 - deimProj U_k S) * U_perp) = spectralNorm (Sᵀ * U_k)⁻¹`. -/
theorem spectralNorm_one_sub_deimProj_mul_compl_eq {m k r : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {U_k : Matrix (Fin m) (Fin k) ℝ} (hU : U_k.IsOrthonormalCols)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    (hInv : IsUnit ((deimSelectionMatrix s)ᵀ * U_k))
    {U_perp : Matrix (Fin m) (Fin r) ℝ} (hUp : U_perp.IsOrthonormalCols)
    (hsum : U_k * U_kᵀ + U_perp * U_perpᵀ = 1) :
    let S := deimSelectionMatrix s
    spectralNorm ((1 - deimProj U_k S) * U_perp) = spectralNorm (Sᵀ * U_k)⁻¹ := by
  intro S
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin m) := by simpa using hkm
  have hkill : (1 - deimProj U_k S) * U_k = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, deimProj_mul_left hInv, sub_self]
  have hsplit : 1 - deimProj U_k S = ((1 - deimProj U_k S) * U_perp) * U_perpᵀ := by
    calc 1 - deimProj U_k S = (1 - deimProj U_k S) * (U_k * U_kᵀ + U_perp * U_perpᵀ) := by
          rw [hsum, Matrix.mul_one]
      _ = ((1 - deimProj U_k S) * U_k) * U_kᵀ + ((1 - deimProj U_k S) * U_perp) * U_perpᵀ := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((1 - deimProj U_k S) * U_perp) * U_perpᵀ := by
          rw [hkill, Matrix.zero_mul, zero_add]
  calc spectralNorm ((1 - deimProj U_k S) * U_perp)
      = spectralNorm (((1 - deimProj U_k S) * U_perp) * U_perpᵀ) :=
        (hUp.spectralNorm_mul_transpose_right _).symm
    _ = spectralNorm (1 - deimProj U_k S) := by rw [← hsplit]
    _ = spectralNorm (Sᵀ * U_k)⁻¹ := spectralNorm_one_sub_deimProj_eq hcard hU hs hInv

/-- **Left DEIM residual complement-projection lower bound**: if `IsUnit (Sᵀ * U_k)` and
`U_k * U_kᵀ + U_perp * U_perpᵀ = 1`, then
`spectralNorm ((1 - 𝕊) * U_perp) * (U_perpᵀ * A)ᵀ.minSingularValue ≤ spectralNorm (A - 𝕊 * A)`. -/
theorem spectralNorm_compl_mul_minSingularValue_le_spectralNorm_sub_deimProj {m n k r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (U_k : Matrix (Fin m) (Fin k) ℝ)
    {s : Fin k → Fin m} (hInv : IsUnit ((deimSelectionMatrix s)ᵀ * U_k))
    (U_perp : Matrix (Fin m) (Fin r) ℝ) (hsum : U_k * U_kᵀ + U_perp * U_perpᵀ = 1) :
    let 𝕊 := deimProj U_k (deimSelectionMatrix s)
    spectralNorm ((1 - 𝕊) * U_perp) * (U_perpᵀ * A)ᵀ.minSingularValue ≤
      spectralNorm (A - 𝕊 * A) := by
  intro 𝕊
  have hkill : (1 - 𝕊) * U_k = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, deimProj_mul_left hInv, sub_self]
  have hfac : A - 𝕊 * A = ((1 - 𝕊) * U_perp) * (U_perpᵀ * A) := by
    calc A - 𝕊 * A = (1 - 𝕊) * (U_k * U_kᵀ + U_perp * U_perpᵀ) * A := by
          rw [hsum, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
      _ = ((1 - 𝕊) * U_k * U_kᵀ + (1 - 𝕊) * U_perp * U_perpᵀ) * A := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((1 - 𝕊) * U_perp) * (U_perpᵀ * A) := by
          rw [hkill, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
  rw [hfac]
  exact spectralNorm_mul_transpose_minSingularValue_aux ((1 - 𝕊) * U_perp) (U_perpᵀ * A)

/-- **Right DEIM residual spectral upper bound**: for `Q_k : Matrix (Fin n) (Fin k) ℝ` with
orthonormal columns, injective `p : Fin k → Fin n`, `1 ≤ k`, `k < n`, and invertible
`Q_kᵀ * P` (`P = deimSelectionMatrix p`, `ℙ = P * (Q_kᵀ * P)⁻¹ * Q_kᵀ`),
`spectralNorm (A - A * ℙ) ≤ spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * P)⁻¹`. -/
theorem spectralNorm_sub_mul_deimProj_transpose_le {m n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    (hInv : IsUnit (Q_kᵀ * deimSelectionMatrix p)) :
    let P := deimSelectionMatrix p
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    spectralNorm (A - A * ℙ) ≤
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * P)⁻¹ := by
  intro P ℙ
  have hInvT : IsUnit (Pᵀ * Q_k) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hInv ⊢
    rwa [← det_transpose, transpose_mul, transpose_transpose]
  have htr : (A - A * ℙ)ᵀ = Aᵀ - deimProj Q_k P * Aᵀ := by
    dsimp only [ℙ]
    rw [transpose_sub, transpose_mul, ← transpose_deimProj_eq, transpose_transpose]
  have htrQ : ((1 - Q_k * Q_kᵀ) * Aᵀ)ᵀ = A * (1 - Q_k * Q_kᵀ) := by
    rw [transpose_mul, transpose_transpose, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose]
  have htrInv : (Pᵀ * Q_k)⁻¹ᵀ = (Q_kᵀ * P)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [← spectralNorm_transpose (A - A * ℙ), htr]
  calc spectralNorm (Aᵀ - deimProj Q_k P * Aᵀ)
      ≤ spectralNorm ((1 - Q_k * Q_kᵀ) * Aᵀ) * spectralNorm (Pᵀ * Q_k)⁻¹ :=
        spectralNorm_sub_deimProj_mul_le hk1 hkn Aᵀ hQ hp hInvT
    _ = spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * P)⁻¹ := by
        rw [← spectralNorm_transpose ((1 - Q_k * Q_kᵀ) * Aᵀ), htrQ,
          ← spectralNorm_transpose (Pᵀ * Q_k)⁻¹, htrInv]

/-- **Sharp right DEIM residual spectral lower bound**:
`(A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) * spectralNorm (Q_kᵀ * P)⁻¹ ≤
spectralNorm (A - A * ℙ)`. -/
theorem singularValue_mul_spectralNorm_inv_le_spectralNorm_sub_mul_deimProj {m n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (A : Matrix (Fin m) (Fin n) ℝ)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    (hInv : IsUnit (Q_kᵀ * deimSelectionMatrix p)) :
    let P := deimSelectionMatrix p
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) * spectralNorm (Q_kᵀ * P)⁻¹ ≤
      spectralNorm (A - A * ℙ) := by
  intro P ℙ
  obtain ⟨Q_perp, hQp, _, hsum⟩ := exists_isOrthonormalCols_compl hQ
  have hInvT : IsUnit (Pᵀ * Q_k) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hInv ⊢
    rwa [← det_transpose, transpose_mul, transpose_transpose]
  have hmin : (Q_perpᵀ * Aᵀ)ᵀ.minSingularValue =
      (A * (1 - Q_k * Q_kᵀ)).singularValue (n - k - 1) := by
    have hAQ : A * (1 - Q_k * Q_kᵀ) = (A * Q_perp) * Q_perpᵀ := by
      rw [← eq_sub_of_add_eq' hsum, Matrix.mul_assoc]
    rw [hAQ, hQp.singularValue_mul_transpose_right, minSingularValue_def, Fintype.card_fin]
    simp only [transpose_mul, transpose_transpose]; rfl
  have hcompl : spectralNorm ((1 - deimProj Q_k P) * Q_perp) = spectralNorm (Q_kᵀ * P)⁻¹ := by
    rw [spectralNorm_one_sub_deimProj_mul_compl_eq hk1 hkn hQ hp hInvT hQp hsum,
      ← spectralNorm_transpose (Pᵀ * Q_k)⁻¹, transpose_nonsing_inv, transpose_mul,
      transpose_transpose]
  have htr : (A - A * ℙ)ᵀ = Aᵀ - deimProj Q_k P * Aᵀ := by
    dsimp only [ℙ]
    rw [transpose_sub, transpose_mul, ← transpose_deimProj_eq, transpose_transpose]
  rw [← spectralNorm_transpose (A - A * ℙ), htr, mul_comm, ← hmin, ← hcompl]
  exact spectralNorm_compl_mul_minSingularValue_le_spectralNorm_sub_deimProj
    Aᵀ Q_k hInvT Q_perp hsum

/-- **Right orthogonal-projection CUR reduction**: for `C = A * P` (`P = deimSelectionMatrix p`)
and `ℙ = P * (Q_kᵀ * P)⁻¹ * Q_kᵀ`,
`spectralNorm ((1 - C * C.pinv) * A) ≤ spectralNorm (A - A * ℙ)`. -/
theorem spectralNorm_one_sub_mul_pinv_mul_le_sub_mul_deimProj {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Q_k : Matrix (Fin n) (Fin k) ℝ) (p : Fin k → Fin n) :
    let P := deimSelectionMatrix p
    let C := A * P
    let ℙ := P * (Q_kᵀ * P)⁻¹ * Q_kᵀ
    spectralNorm ((1 - C * C.pinv) * A) ≤ spectralNorm (A - A * ℙ) := by
  intro P C ℙ
  rw [show A * ℙ = C * ((Q_kᵀ * P)⁻¹ * Q_kᵀ) by simp only [C, ℙ, Matrix.mul_assoc]]
  exact spectralNorm_one_sub_mul_pinv_mul_le A C ((Q_kᵀ * P)⁻¹ * Q_kᵀ)

/-- **Left orthogonal-projection CUR reduction**: for `R = Sᵀ * A` (`S = deimSelectionMatrix s`)
and `𝕊 = deimProj U_k S`, `spectralNorm (A * (1 - R.pinv * R)) ≤ spectralNorm (A - 𝕊 * A)`. -/
theorem spectralNorm_mul_one_sub_pinv_mul_le_sub_deimProj_mul {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (U_k : Matrix (Fin m) (Fin k) ℝ) (s : Fin k → Fin m) :
    let S := deimSelectionMatrix s
    let R := Sᵀ * A
    let 𝕊 := deimProj U_k S
    spectralNorm (A * (1 - R.pinv * R)) ≤ spectralNorm (A - 𝕊 * A) := by
  intro S R 𝕊
  rw [show 𝕊 * A = (U_k * (Sᵀ * U_k)⁻¹) * R by simp only [R, 𝕊, deimProj_def, Matrix.mul_assoc]]
  exact spectralNorm_mul_one_sub_pinv_mul_le A R (U_k * (Sᵀ * U_k)⁻¹)

/-- **Combined CUR spectral error bound**: unconditionally for all `A, C, R`,
`spectralNorm (A - C * curMiddleMatrix A C R * R) ≤
spectralNorm ((1 - C * C.pinv) * A) + spectralNorm (A * (1 - R.pinv * R))`. -/
theorem spectralNorm_sub_curMiddleMatrix_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (C : Matrix m k ℝ) (R : Matrix k n ℝ) :
    spectralNorm (A - C * curMiddleMatrix A C R * R) ≤
      spectralNorm ((1 - C * C.pinv) * A) + spectralNorm (A * (1 - R.pinv * R)) := by
  have hdecomp : A - C * curMiddleMatrix A C R * R =
      (1 - C * C.pinv) * A + (C * C.pinv) * (A * (1 - R.pinv * R)) := by
    simp only [curMiddleMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hPs : (C * C.pinv).IsSymm := by
    rw [IsSymm]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_pinv C
  have hPi : (C * C.pinv) * (C * C.pinv) = C * C.pinv := by
    rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  rw [hdecomp]
  refine (spectralNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (spectralNorm_mul_le _ _).trans
    (mul_le_of_le_one_left (spectralNorm_nonneg _)
      (spectralNorm_le_one_of_isSymm_isIdempotent hPs hPi))

/-- **End-to-end Sorensen–Embree DEIM-CUR spectral error bound**: combines the middle-matrix CUR
decomposition, orthogonal-projection reductions, and right/left DEIM spectral bounds. -/
theorem spectralNorm_sub_curMiddleMatrix_deim_le {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (hkn : k < n) (A : Matrix (Fin m) (Fin n) ℝ)
    {U_k : Matrix (Fin m) (Fin k) ℝ} (hU : U_k.IsOrthonormalCols)
    {Q_k : Matrix (Fin n) (Fin k) ℝ} (hQ : Q_k.IsOrthonormalCols)
    {s : Fin k → Fin m} (hs : Function.Injective s)
    {p : Fin k → Fin n} (hp : Function.Injective p)
    (hInvS : IsUnit ((deimSelectionMatrix s)ᵀ * U_k))
    (hInvP : IsUnit (Q_kᵀ * deimSelectionMatrix p)) :
    let C := A * deimSelectionMatrix p
    let R := (deimSelectionMatrix s)ᵀ * A
    spectralNorm (A - C * curMiddleMatrix A C R * R) ≤
      spectralNorm (A * (1 - Q_k * Q_kᵀ)) * spectralNorm (Q_kᵀ * deimSelectionMatrix p)⁻¹ +
        spectralNorm ((1 - U_k * U_kᵀ) * A) * spectralNorm ((deimSelectionMatrix s)ᵀ * U_k)⁻¹ := by
  intro C R
  refine (spectralNorm_sub_curMiddleMatrix_le A C R).trans (add_le_add ?_ ?_)
  · exact (spectralNorm_one_sub_mul_pinv_mul_le_sub_mul_deimProj A Q_k p).trans
      (spectralNorm_sub_mul_deimProj_transpose_le hk1 hkn A hQ hp hInvP)
  · exact (spectralNorm_mul_one_sub_pinv_mul_le_sub_deimProj_mul A U_k s).trans
      (spectralNorm_sub_deimProj_mul_le hk1 hkm A hU hs hInvS)

end DeimCurBounds

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Deterministic DEIM tie-breaking and scaling-invariance witness on `Fin 2`**: on the tied
basis `U = [1, 1]ᵀ`, `deimDetIndices` deterministically selects index `0` both before and after
scaling by `-3`, and `(Eᵀ * U)` is a unit. -/
theorem deimDetIndices_scale_invariance_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let d : Fin 1 → ℝ := fun _ ↦ -3
    LinearIndependent ℝ U.col ∧
      deimDetIndices U = (fun _ ↦ 0) ∧
      deimDetIndices (U * Matrix.diagonal d) = (fun _ ↦ 0) ∧
      IsUnit ((deimSelectionMatrix (deimDetIndices U))ᵀ * U) := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let d : Fin 1 → ℝ := fun _ ↦ -3
  have hU : LinearIndependent ℝ U.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a; fin_cases a; change g 0 = 0
    have h0 := congrFun hg 0
    simpa [U, Fin.sum_univ_one] using h0
  have hp : deimDetIndices U = fun _ ↦ 0 := by
    funext j; rw [Subsingleton.elim j (Fin.last 0)]
    rw [deimDetIndices_def, deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_last]
    refine Fin.le_zero_iff.mp (deimSmallestArgmax_le_of_le _ fun k ↦ ?_)
    fin_cases k <;> simp [deimResidual_def, U]
  have hpd : deimDetIndices (U * Matrix.diagonal d) = fun _ ↦ 0 := by
    rw [deimDetIndices_mul_diagonal hU (fun _ ↦ by norm_num), hp]
  exact ⟨hU, hp, hpd, isUnit_transpose_deimSelectionMatrix_mul_deimDetIndices hU⟩

open scoped Matrix.Norms.Frobenius in
/-- **Exact `Fin 2` CUR middle-matrix optimality witness**: for `A = [[2, 1], [1, 1]]`,
`C = [2, 1]ᵀ`, `R = [2, 1]`, and `M_cur = [1 / 2]` (coming from `(A(0, 0))⁻¹`),
`curMiddleMatrix A C R = [13 / 25]`, and
`‖A - C * curMiddleMatrix A C R * R‖_F^2 = 6 / 25 < 1 / 4 = ‖A - C * M_cur * R‖_F^2`,
strictly beating the submatrix pseudoinverse and verifying the Pythagorean Frobenius splitting. -/
theorem curMiddleMatrix_optimality_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 1
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ A i 0
    let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ A 0 j
    let M_cur : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    curMiddleMatrix A C R = Matrix.of (fun _ _ ↦ (13 / 25 : ℝ)) ∧
      ‖A - C * curMiddleMatrix A C R * R‖ ^ 2 = 6 / 25 ∧
      ‖A - C * M_cur * R‖ ^ 2 = 1 / 4 ∧
      ‖A - C * curMiddleMatrix A C R * R‖ < ‖A - C * M_cur * R‖ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 1
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ A i 0
  let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ A 0 j
  let M_cur : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hC : Function.Injective C.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [C, A, mulVec, dotProduct] at h0; linarith
  have hR : Function.Injective R.vecMul := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [R, A, vecMul, dotProduct] at h0; linarith
  have hCtC_inv : (Cᵀ * C)⁻¹ = Matrix.of fun _ _ ↦ (1 / 5 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [C, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hRRt_inv : (R * Rᵀ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 5 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [R, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hmid : curMiddleMatrix A C R = Matrix.of fun _ _ ↦ (13 / 25 : ℝ) := by
    rw [curMiddleMatrix_eq_gram_inv A hC hR, hCtC_inv, hRRt_inv]
    ext i j; fin_cases i; fin_cases j
    simp [C, R, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hsq_opt : ‖A - C * curMiddleMatrix A C R * R‖ ^ 2 = 6 / 25 := by
    rw [hmid, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [A, C, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsq_cur : ‖A - C * M_cur * R‖ ^ 2 = 1 / 4 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [A, C, R, M_cur, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hlt : ‖A - C * curMiddleMatrix A C R * R‖ < ‖A - C * M_cur * R‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hsq_opt, hsq_cur]; norm_num
  exact ⟨hmid, hsq_opt, hsq_cur, hlt⟩

/-- **Non-vacuity and sharpness witness for the DEIM-CUR spectral error bound on `Fin 2`**: for
`A = diag(3, 1)` and `U_1 = Q_1 = e_0`, deterministic DEIM selects `0`, and both the right DEIM
lower/upper bounds and the combined CUR bound hold with exact values `1 ≤ 1 ≤ 2`. -/
theorem deim_cur_spectral_bound_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let E₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let p : Fin 1 → Fin 2 := deimDetIndices E₀
    let P : Matrix (Fin 2) (Fin 1) ℝ := deimSelectionMatrix p
    let C : Matrix (Fin 2) (Fin 1) ℝ := A * P
    let R : Matrix (Fin 1) (Fin 2) ℝ := Pᵀ * A
    p = (fun _ ↦ 0) ∧
      spectralNorm (A - C * curMiddleMatrix A C R * R) = 1 ∧
      spectralNorm ((1 - C * C.pinv) * A) = 1 ∧
      spectralNorm (A * (1 - R.pinv * R)) = 1 ∧
      spectralNorm (E₀ᵀ * P)⁻¹ = 1 ∧
      (A * (1 - E₀ * E₀ᵀ)).singularValue 0 * spectralNorm (E₀ᵀ * P)⁻¹ = 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let E₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let p : Fin 1 → Fin 2 := deimDetIndices E₀
  let P : Matrix (Fin 2) (Fin 1) ℝ := deimSelectionMatrix p
  let C : Matrix (Fin 2) (Fin 1) ℝ := A * P
  let R : Matrix (Fin 1) (Fin 2) ℝ := Pᵀ * A
  have hp : p = fun _ ↦ 0 := by
    funext j; rw [Subsingleton.elim j (Fin.last 0)]
    dsimp only [p]
    rw [deimDetIndices_def, deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_last]
    refine Fin.le_zero_iff.mp (deimSmallestArgmax_le_of_le _ fun k ↦ ?_)
    fin_cases k <;> simp [deimResidual_def, E₀]
  have hP : P = E₀ := by
    ext i j; fin_cases j; fin_cases i <;> simp [P, E₀, hp, deimSelectionMatrix_apply]
  have hE₀ : E₀.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [E₀, Matrix.mul_apply]
  have hC : Function.Injective C.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [C, hP, E₀, A, mulVec, dotProduct] at h0; linarith
  have hR : Function.Injective R.vecMul := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simp [R, hP, E₀, A, vecMul, dotProduct] at h0; linarith
  have hCtC_inv : (Cᵀ * C)⁻¹ = Matrix.of fun _ _ ↦ (1 / 9 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [C, hP, E₀, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRRt_inv : (R * Rᵀ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 9 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [R, hP, E₀, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hmid : curMiddleMatrix A C R = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) := by
    rw [curMiddleMatrix_eq_gram_inv A hC hR, hCtC_inv, hRRt_inv]
    ext i j; fin_cases i; fin_cases j
    simp [C, R, hP, E₀, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdiag1 : Matrix.diagonal (![0, 1] : Fin 2 → ℝ) = A - C * curMiddleMatrix A C R * R := by
    rw [hmid]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, R, hP, E₀, Matrix.mul_apply]
  have hdiag2 : (1 - C * C.pinv) * A = Matrix.diagonal ![0, 1] := by
    rw [pinv_eq_of_mulVec_injective hC, conjTranspose_eq_transpose_of_trivial, hCtC_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, hP, E₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdiag3 : A * (1 - R.pinv * R) = Matrix.diagonal ![0, 1] := by
    rw [pinv_eq_of_vecMul_injective hR, conjTranspose_eq_transpose_of_trivial, hRRt_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, R, hP, E₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdiag4 : A * (1 - E₀ * E₀ᵀ) = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, E₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_diag : spectralNorm (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)) = 1 := by
    rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · exact le_trans (by norm_num) (norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1)
  have hEtP : (E₀ᵀ * P)⁻¹ = 1 := by
    have h1 : E₀ᵀ * P = 1 := by rw [hP]; exact isOrthonormalCols_iff.mp hE₀
    rw [h1, inv_one]
  have hnorm_one : spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [spectralNorm_eq_l2OpNorm, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    simp
  have hsv0 : (Matrix.diagonal (![0, 1] : Fin 2 → ℝ)).singularValue 0 = 1 := by
    rw [singularValue_zero_eq_spectralNorm, hnorm_diag]
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdiag1, hnorm_diag]
  · rw [hdiag2, hnorm_diag]
  · rw [hdiag3, hnorm_diag]
  · rw [hEtP, hnorm_one]
  · rw [hdiag4, hsv0, hEtP, hnorm_one, mul_one]

end Witnesses

end Matrix
