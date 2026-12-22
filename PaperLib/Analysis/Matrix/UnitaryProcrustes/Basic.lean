module

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Unitary and Left Orthogonal Procrustes Theory

General `[RCLike 𝕜]` Unitary and Left Real Orthogonal Procrustes theory in
`namespace PaperLib.Matrix`, built on `PaperLib.Analysis.Matrix.SchattenNorm`,
`PaperLib.Analysis.Matrix.OrthogonalProcrustes`, `TauCeti.Analysis.Matrix.SingularValues`, and
`TauCeti.Analysis.Matrix.Frobenius`:

1. **Unitary Frobenius expansion**: left-action (`Ω * A - B` with `Ωᴴ * Ω = 1`) and right-action
   (`A - B * Q` with `Q * Qᴴ = 1`) Frobenius norm-squared expansions and trace-cyclicity cross-term
   rearrangement (`PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq`,
   `PaperLib.Matrix.re_trace_conjTranspose_mul_mul_eq`,
   `PaperLib.Matrix.frobenius_sub_mul_unitary_sq_eq`).
2. **General-index unitary SVD**: lifts `Matrix.exists_unitary_mul_diagonal_mul_unitary` to
   arbitrary finite index types `n` (`PaperLib.Matrix.exists_unitary_svd`) and evaluates
   `schattenNorm 1` on any unitary SVD (`PaperLib.Matrix.schattenNorm_one_of_unitary_svd`).
3. **Unitary contraction trace bound & minimizers**: entrywise and real-diagonal bounds for
   unitary matrices (`PaperLib.Matrix.norm_entry_le_one_of_mem_unitaryGroup`,
   `PaperLib.Matrix.re_diag_le_one_of_mem_unitaryGroup`,
   `PaperLib.Matrix.re_diag_eq_one_iff_eq_one_of_mem_unitaryGroup`,
   `PaperLib.Matrix.eq_one_of_forall_diag_eq_one_of_mem_unitaryGroup`), trace upper bounds
   (`PaperLib.Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary`,
   `PaperLib.Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary`), SVD attainment
   and exact equality characterization
   (`PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd`,
   `PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd`), and uniqueness
   when invertible
   (`PaperLib.Matrix.eq_mul_conjTranspose_of_re_trace_eq_schattenNorm_one_of_det_ne_zero`).
4. **Main left unitary & real orthogonal Procrustes theorems**: lower bound, SVD attainment,
   `IsLeast` formulations over `(unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))` and
   `{Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1}`, invertible uniqueness, and real specializations over
   `orthogonalGroup m ℝ` using `Matrix.nuclearNorm`.
5. **Rank-1 column-vector alignment**: rank-1 outer product `PaperLib.Matrix.colOuterProduct`
   (`_def`, `_apply`, `PaperLib.Matrix.colOuterProduct_eq_replicateCol_mul_conjTranspose`), exact
   Schatten-1 formula `PaperLib.Matrix.schattenNorm_one_colOuterProduct`, minimum vector alignment
   distance `PaperLib.Matrix.isLeast_norm_unitary_mulVec_sub`, and exact scaling alignment at
   minimizers (`PaperLib.Matrix.unitary_mulVec_eq_scale_of_norm_sub_eq`,
   `PaperLib.Matrix.unitary_mulVec_eq_scale_of_svd_colOuterProduct`).
6. **Non-vacuity & sharpness witnesses (`Fin 2`)**: unique invertible complex Procrustes witness
   at `diag(1, I)`, non-unique rank-1 complex Procrustes witness, and strict improvement of
   `U(2)` over `O(2)` on complex matrices.

## Main declarations

- **Unitary Frobenius expansion**: `PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_mul_eq`,
  `PaperLib.Matrix.frobenius_sub_mul_unitary_sq_eq`.
- **General-index unitary SVD**: `PaperLib.Matrix.exists_unitary_svd`,
  `PaperLib.Matrix.schattenNorm_one_of_unitary_svd`.
- **Unitary trace bound & minimizers**: `PaperLib.Matrix.norm_entry_le_one_of_mem_unitaryGroup`,
  `PaperLib.Matrix.re_diag_le_one_of_mem_unitaryGroup`,
  `PaperLib.Matrix.re_diag_eq_one_iff_eq_one_of_mem_unitaryGroup`,
  `PaperLib.Matrix.eq_one_of_forall_diag_eq_one_of_mem_unitaryGroup`,
  `PaperLib.Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd`,
  `PaperLib.Matrix.eq_mul_conjTranspose_of_re_trace_eq_schattenNorm_one_of_det_ne_zero`.
- **Left unitary & orthogonal Procrustes**: `PaperLib.Matrix.frobenius_sub_unitary_mul_sq_ge`,
  `PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq_of_svd`,
  `PaperLib.Matrix.two_mul_schattenNorm_one_mul_conjTranspose_le_sq_add_sq`,
  `PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul_sq`,
  `PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul`,
  `PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul_sq_of_mul_conjTranspose`,
  `PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul_of_mul_conjTranspose`,
  `PaperLib.Matrix.eq_mul_conjTranspose_of_frobenius_sub_unitary_mul_sq_eq_of_det_ne_zero`,
  `PaperLib.Matrix.frobenius_sub_orthogonal_mul_sq_eq_of_svd`,
  `PaperLib.Matrix.isLeast_frobenius_sub_orthogonal_mul_sq`,
  `PaperLib.Matrix.isLeast_frobenius_sub_orthogonal_mul`.
- **Rank-1 column-vector alignment**: `PaperLib.Matrix.colOuterProduct`,
  `PaperLib.Matrix.colOuterProduct_def`, `PaperLib.Matrix.colOuterProduct_apply`,
  `PaperLib.Matrix.colOuterProduct_eq_replicateCol_mul_conjTranspose`,
  `PaperLib.Matrix.schattenNorm_one_colOuterProduct`,
  `PaperLib.Matrix.isLeast_norm_unitary_mulVec_sub`,
  `PaperLib.Matrix.unitary_mulVec_eq_scale_of_norm_sub_eq`,
  `PaperLib.Matrix.unitary_mulVec_eq_scale_of_svd_colOuterProduct`.
- **`Fin 2` witnesses**: `PaperLib.Matrix.unitary_procrustes_unique_fin_two`,
  `PaperLib.Matrix.unitary_procrustes_rank_one_nonunique_fin_two`,
  `PaperLib.Matrix.unitary_procrustes_strictly_improves_orthogonal_fin_two`.

## References

* Michael Sorochan Armstrong, *Frequency-domain alignment of heterogeneous, multidimensional
  separations data through complex orthogonal Procrustes analysis*, arXiv:2502.12810 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Unitary Frobenius Expansion -/

section UnitaryFrobeniusExpansion

open scoped Matrix.Norms.Frobenius

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]

/-- **Left-action unitary Frobenius expansion**: for `A, B : Matrix m k 𝕜` and `Ω : Matrix m m 𝕜`
with `Ωᴴ * Ω = 1`, `‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * RCLike.re (Bᴴ * Ω * A).trace`. -/
theorem frobenius_sub_unitary_mul_sq_eq [DecidableEq m] (A B : Matrix m k 𝕜)
    {Ω : Matrix m m 𝕜} (hΩ : Ωᴴ * Ω = 1) :
    ‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * RCLike.re (Bᴴ * Ω * A).trace := by
  have hnorm : ‖Ω * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
      frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ωᴴ Ω A, hΩ, Matrix.one_mul]
  have hinner : ⟪B, Ω * A⟫_𝕜 = (Bᴴ * Ω * A).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_assoc]
  rw [← norm_sub_rev B (Ω * A), norm_sub_sq (𝕜 := 𝕜) B (Ω * A), hnorm, hinner]
  ring

/-- **Cross-term trace rearrangement**:
`RCLike.re (Bᴴ * Ω * A).trace = RCLike.re ((B * Aᴴ)ᴴ * Ω).trace`. -/
theorem re_trace_conjTranspose_mul_mul_eq (A B : Matrix m k 𝕜) (Ω : Matrix m m 𝕜) :
    RCLike.re (Bᴴ * Ω * A).trace = RCLike.re ((B * Aᴴ)ᴴ * Ω).trace := by
  rw [trace_mul_comm (Bᴴ * Ω) A, ← Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **Right-action unitary Frobenius expansion**: for `A, B : Matrix m k 𝕜` and `Q : Matrix k k 𝕜`
with `Q * Qᴴ = 1`, `‖A - B * Q‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * RCLike.re (Aᴴ * B * Q).trace`. -/
theorem frobenius_sub_mul_unitary_sq_eq [DecidableEq k] (A B : Matrix m k 𝕜)
    {Q : Matrix k k 𝕜} (hQ : Q * Qᴴ = 1) :
    ‖A - B * Q‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * RCLike.re (Aᴴ * B * Q).trace := by
  have hnorm : ‖B * Q‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
      frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc Qᴴ,
      trace_mul_comm Qᴴ]
    simp only [Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hinner : ⟪A, B * Q⟫_𝕜 = (Aᴴ * B * Q).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_assoc]
  rw [norm_sub_sq (𝕜 := 𝕜) A (B * Q), hnorm, hinner]
  ring

end UnitaryFrobeniusExpansion

/-! ### 2. General-Index Unitary SVD -/

section GeneralUnitarySVD

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **General-index unitary singular value decomposition**: every square matrix `C : Matrix n n 𝕜`
factors as `C = U * diagonal σ * Vᴴ` with `U, V : unitaryGroup n 𝕜` and `∀ i, 0 ≤ σ i`. -/
theorem exists_unitary_svd (C : Matrix n n 𝕜) :
    ∃ (U V : unitaryGroup n 𝕜) (σ : n → ℝ), (∀ i, 0 ≤ σ i) ∧
      C = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let C' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 := C.submatrix e.symm e.symm
  obtain ⟨U', W', hC'⟩ := exists_unitary_mul_diagonal_mul_unitary C'
  let U : unitaryGroup n 𝕜 :=
    ⟨(U' : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr U'.property⟩
  let W : unitaryGroup n 𝕜 :=
    ⟨(W' : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr W'.property⟩
  let σ : n → ℝ := fun i ↦ C'.toEuclideanLin.singularValues (e i)
  refine ⟨U, star W, σ, fun i ↦ C'.toEuclideanLin.singularValues_nonneg _, ?_⟩
  have hdiag : (diagonal (fun i : Fin (Fintype.card n) ↦
      (C'.toEuclideanLin.singularValues i : 𝕜))).submatrix e e =
      diagonal fun i ↦ (σ i : 𝕜) := by
    ext i j; simp [diagonal, σ, e.injective.eq_iff]
  have hCsub : C'.submatrix e e = C := by ext i j; simp [C']
  have hmul : ((U' : Matrix _ _ 𝕜) *
      diagonal (fun i : Fin (Fintype.card n) ↦ (C'.toEuclideanLin.singularValues i : 𝕜)) *
      (W' : Matrix _ _ 𝕜)).submatrix e e =
      (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (W : Matrix n n 𝕜) := by
    rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, hdiag]
  have hWstar : ((star W : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ = (W : Matrix n n 𝕜) := by
    change ((W : Matrix n n 𝕜)ᴴ)ᴴ = (W : Matrix n n 𝕜)
    exact conjTranspose_conjTranspose _
  rw [hWstar, ← hCsub, ← hmul]
  exact congrArg (fun M ↦ M.submatrix e e) hC'

/-- The Schatten `1`-norm of a square matrix with unitary SVD
`C = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ` (`σ ≥ 0`) equals
`∑ i, σ i`. -/
theorem schattenNorm_one_of_unitary_svd {C : Matrix n n 𝕜} {U V : unitaryGroup n 𝕜} {σ : n → ℝ}
    (hC : C = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    (hσ : ∀ i, 0 ≤ σ i) :
    schattenNorm 1 C = ∑ i, σ i := by
  have hV : ((star V : unitaryGroup n 𝕜) : Matrix n n 𝕜) = (V : Matrix n n 𝕜)ᴴ := rfl
  rw [hC, ← hV, schattenNorm_mul_unitary, schattenNorm_unitary_mul]
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (hσ i)
  rw [schattenNorm_eq_re_trace_rpow 1 D, abs_of_posSemidef hD, CFC.rpow_one (ha := hD.nonneg),
    div_one, Real.rpow_one, trace_diagonal, map_sum]
  simp only [RCLike.ofReal_re]

end GeneralUnitarySVD

/-! ### 3. Unitary Contraction Trace Bound and Minimizers -/

section UnitaryTraceBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma sum_sq_norm_col_of_mem_unitaryGroup {W : Matrix n n 𝕜} (hW : W ∈ unitaryGroup n 𝕜)
    (j : n) : ∑ k : n, ‖W k j‖ ^ 2 = 1 := by
  have hjj := congrFun (congrFun (mem_unitaryGroup_iff'.mp hW) j) j
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
    RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow] at hjj
  have hre := congrArg RCLike.re hjj
  simpa only [map_sum, RCLike.ofReal_re, RCLike.one_re] using hre

/-- Every entry of a unitary matrix has norm at most `1`. -/
theorem norm_entry_le_one_of_mem_unitaryGroup {W : Matrix n n 𝕜} (hW : W ∈ unitaryGroup n 𝕜)
    (i j : n) : ‖W i j‖ ≤ 1 := by
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    rw [← sum_sq_norm_col_of_mem_unitaryGroup hW j]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W k j‖) (Finset.mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

/-- Every diagonal entry of a unitary matrix has real part at most `1`. -/
theorem re_diag_le_one_of_mem_unitaryGroup {W : Matrix n n 𝕜} (hW : W ∈ unitaryGroup n 𝕜)
    (i : n) : RCLike.re (W i i) ≤ 1 :=
  (le_abs_self _).trans
    ((RCLike.abs_re_le_norm _).trans (norm_entry_le_one_of_mem_unitaryGroup hW i i))

/-- A diagonal entry of a unitary matrix has real part `1` if and only if it equals `1`. -/
theorem re_diag_eq_one_iff_eq_one_of_mem_unitaryGroup {W : Matrix n n 𝕜}
    (hW : W ∈ unitaryGroup n 𝕜) (i : n) : RCLike.re (W i i) = 1 ↔ W i i = 1 := by
  refine ⟨fun hre ↦ ?_, fun h ↦ by rw [h, RCLike.one_re]⟩
  have hsq : RCLike.re (W i i) * RCLike.re (W i i) + RCLike.im (W i i) * RCLike.im (W i i) ≤ 1 := by
    rw [← RCLike.norm_sq_eq_def]
    exact (pow_le_one₀ (norm_nonneg _) (norm_entry_le_one_of_mem_unitaryGroup hW i i))
  rw [hre, one_mul] at hsq
  have him : RCLike.im (W i i) = 0 := by nlinarith
  exact RCLike.ext (by simp [hre]) (by simp [him])

/-- A unitary matrix whose diagonal entries all equal `1` is the identity matrix. -/
theorem eq_one_of_forall_diag_eq_one_of_mem_unitaryGroup {W : Matrix n n 𝕜}
    (hW : W ∈ unitaryGroup n 𝕜) (hdiag : ∀ i, W i i = 1) : W = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag i]
  · rw [Matrix.one_apply_ne hij]
    have hsum := sum_sq_norm_col_of_mem_unitaryGroup hW j
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖W k j‖ ^ 2) (Finset.mem_univ j),
      hdiag j, norm_one, one_pow] at hsum
    have hrest : ∑ k ∈ Finset.univ.erase j, ‖W k j‖ ^ 2 = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖W k j‖).mp hrest i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma trace_conjTranspose_mul_of_unitary_svd {M : Matrix n n 𝕜}
    {U V : unitaryGroup n 𝕜} {σ : n → ℝ}
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    (Ω : Matrix n n 𝕜) :
    (Mᴴ * Ω).trace =
      ∑ i : n, (σ i : 𝕜) * ((U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)) i i := by
  have hD : (diagonal (fun i ↦ (σ i : 𝕜)))ᴴ = diagonal fun i ↦ (σ i : 𝕜) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp [RCLike.star_def]
  have hMh : Mᴴ = (V : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U : Matrix n n 𝕜)ᴴ := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  calc (Mᴴ * Ω).trace
      = ((V : Matrix n n 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) *
          ((U : Matrix n n 𝕜)ᴴ * Ω))).trace := by rw [hMh]; simp only [Matrix.mul_assoc]
    _ = (diagonal (fun i ↦ (σ i : 𝕜)) *
          ((U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜))).trace := by
        rw [trace_mul_comm (V : Matrix n n 𝕜), Matrix.mul_assoc]
    _ = ∑ i : n, (σ i : 𝕜) * ((U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)) i i := by
        simp [trace, Matrix.mul_apply, diagonal]

/-- **Unitary contraction trace bound (norm form)**: for any `M : Matrix n n 𝕜` and
`Ω : unitaryGroup n 𝕜`, `‖(Mᴴ * (Ω : Matrix n n 𝕜)).trace‖ ≤ schattenNorm 1 M`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary
    (M : Matrix n n 𝕜) (Ω : unitaryGroup n 𝕜) :
    ‖(Mᴴ * (Ω : Matrix n n 𝕜)).trace‖ ≤ schattenNorm 1 M := by
  obtain ⟨U, V, σ, hσ, hM⟩ := exists_unitary_svd M
  let W : unitaryGroup n 𝕜 := star U * Ω * V
  have hW : (W : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜) * (V : Matrix n n 𝕜) := rfl
  rw [trace_conjTranspose_mul_of_unitary_svd hM (Ω : Matrix n n 𝕜), ← hW,
    schattenNorm_one_of_unitary_svd hM hσ]
  calc ‖∑ i : n, (σ i : 𝕜) * (W : Matrix n n 𝕜) i i‖
      ≤ ∑ i : n, ‖(σ i : 𝕜) * (W : Matrix n n 𝕜) i i‖ := norm_sum_le _ _
    _ = ∑ i : n, σ i * ‖(W : Matrix n n 𝕜) i i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hσ i)]
    _ ≤ ∑ i : n, σ i * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_entry_le_one_of_mem_unitaryGroup W.property i i) (hσ i)
    _ = ∑ i : n, σ i := by simp

/-- **Unitary contraction trace bound (real-part form)**: for any `M : Matrix n n 𝕜` and
`Ω : unitaryGroup n 𝕜`, `RCLike.re (Mᴴ * (Ω : Matrix n n 𝕜)).trace ≤ schattenNorm 1 M`. -/
theorem re_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary
    (M : Matrix n n 𝕜) (Ω : unitaryGroup n 𝕜) :
    RCLike.re (Mᴴ * (Ω : Matrix n n 𝕜)).trace ≤ schattenNorm 1 M :=
  (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans <|
    norm_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary M Ω

/-- **SVD attainment for unitary trace maximization**: given a unitary SVD
`M = U * diagonal σ * Vᴴ` with `σ ≥ 0`, the unitary matrix `U * star V` achieves
`RCLike.re (Mᴴ * ((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜)).trace = schattenNorm 1 M`. -/
theorem re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd {M : Matrix n n 𝕜}
    {U V : unitaryGroup n 𝕜} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ) :
    RCLike.re (Mᴴ * ((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜)).trace =
      schattenNorm 1 M := by
  have hU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hV : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hUV : ((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := rfl
  have hconj : (U : Matrix n n 𝕜)ᴴ * ((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜) *
      (V : Matrix n n 𝕜) = 1 := by
    calc (U : Matrix n n 𝕜)ᴴ * ((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜) *
          (V : Matrix n n 𝕜)
        = ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            ((V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)) := by
          rw [hUV]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, hV, Matrix.one_mul]
  rw [trace_conjTranspose_mul_of_unitary_svd hM _, hconj, schattenNorm_one_of_unitary_svd hM hσ]
  simp only [Matrix.one_apply_eq, mul_one, map_sum, RCLike.ofReal_re]

/-- **SVD characterization of unitary trace maximizers**: given a unitary SVD
`M = U * diagonal σ * Vᴴ` with `σ ≥ 0`, a unitary matrix `Ω : unitaryGroup n 𝕜` maximizes
`RCLike.re (Mᴴ * Ω).trace` if and only if `(Uᴴ * Ω * V) i i = 1` for every `i` with `0 < σ i`. -/
theorem re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd {M : Matrix n n 𝕜}
    {U V : unitaryGroup n 𝕜} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    (Ω : unitaryGroup n 𝕜) :
    RCLike.re (Mᴴ * (Ω : Matrix n n 𝕜)).trace = schattenNorm 1 M ↔
      ∀ i, 0 < σ i → ((U : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) i i = 1 := by
  let W : unitaryGroup n 𝕜 := star U * Ω * V
  have hW : (W : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜) * (V : Matrix n n 𝕜) := rfl
  rw [trace_conjTranspose_mul_of_unitary_svd hM (Ω : Matrix n n 𝕜), ← hW,
    schattenNorm_one_of_unitary_svd hM hσ]
  have hre : RCLike.re (∑ i : n, (σ i : 𝕜) * (W : Matrix n n 𝕜) i i) =
      ∑ i : n, σ i * RCLike.re ((W : Matrix n n 𝕜) i i) := by
    simp only [map_sum, RCLike.re_ofReal_mul]
  rw [hre]
  constructor
  · intro hsum i hi
    have hzero : ∑ j : n, σ j * (1 - RCLike.re ((W : Matrix n n 𝕜) j j)) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_self]
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ σ j * (1 - RCLike.re ((W : Matrix n n 𝕜) j j)) :=
      fun j _ ↦ mul_nonneg (hσ j) (sub_nonneg.mpr (re_diag_le_one_of_mem_unitaryGroup W.property j))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with h0 | h0
    · exact absurd h0 hi.ne'
    · exact (re_diag_eq_one_iff_eq_one_of_mem_unitaryGroup W.property i).mp (by linarith)
  · intro h1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hσ i) with hi0 | hi
    · simp [← hi0]
    · have hii : (W : Matrix n n 𝕜) i i = 1 := by rw [hW]; exact h1 i hi
      rw [hii, RCLike.one_re, mul_one]

/-- **Uniqueness of the unitary trace maximizer when invertible**: if `M.det ≠ 0` and `M` has
unitary SVD `M = U * diagonal σ * Vᴴ` (`σ ≥ 0`), then any `Ω : unitaryGroup n 𝕜` attaining
`RCLike.re (Mᴴ * Ω).trace = schattenNorm 1 M` satisfies `(Ω : Matrix n n 𝕜) = U * Vᴴ`. -/
theorem eq_mul_conjTranspose_of_re_trace_eq_schattenNorm_one_of_det_ne_zero {M : Matrix n n 𝕜}
    {U V : unitaryGroup n 𝕜} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    (hdet : M.det ≠ 0) {Ω : unitaryGroup n 𝕜}
    (hΩ : RCLike.re (Mᴴ * (Ω : Matrix n n 𝕜)).trace = schattenNorm 1 M) :
    (Ω : Matrix n n 𝕜) = (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := by
  have hpos (i : n) : 0 < σ i := by
    refine lt_of_le_of_ne (hσ i) fun h0 ↦ hdet ?_
    rw [hM, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [← h0]), mul_zero, zero_mul]
  let W : unitaryGroup n 𝕜 := star U * Ω * V
  have hW : (W : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜)ᴴ * (Ω : Matrix n n 𝕜) * (V : Matrix n n 𝕜) := rfl
  have hdiag : ∀ i, (W : Matrix n n 𝕜) i i = 1 := fun i ↦
    (re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd hσ hM Ω).mp hΩ i (hpos i)
  have hW1 : (W : Matrix n n 𝕜) = 1 :=
      eq_one_of_forall_diag_eq_one_of_mem_unitaryGroup W.property hdiag
  have hUUh : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hVVh : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  calc (Ω : Matrix n n 𝕜)
      = ((U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ) * (Ω : Matrix n n 𝕜) *
          ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) := by
        rw [hUUh, hVVh, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix n n 𝕜) * (W : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := by
        rw [hW]; simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := by rw [hW1, Matrix.mul_one]

end UnitaryTraceBound

/-! ### 4. Main Left Unitary and Real Orthogonal Procrustes Theorems -/

section UnitaryProcrustes

open scoped Matrix.Norms.Frobenius

section ComplexOrReal

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k]

/-- **Left unitary Procrustes lower bound**: for any `A, B : Matrix m k 𝕜` and
`Ω : unitaryGroup m 𝕜`, `‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ) ≤ ‖Ω * A - B‖ ^ 2`. -/
theorem frobenius_sub_unitary_mul_sq_ge (A B : Matrix m k 𝕜) (Ω : unitaryGroup m 𝕜) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ) ≤ ‖(Ω : Matrix m m 𝕜) * A - B‖ ^ 2 := by
  have hΩ : (Ω : Matrix m m 𝕜)ᴴ * (Ω : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Ω.property
  rw [frobenius_sub_unitary_mul_sq_eq A B hΩ, re_trace_conjTranspose_mul_mul_eq]
  linarith [re_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary (B * Aᴴ) Ω]

/-- **SVD attainment for left unitary Procrustes**: given any unitary SVD
`B * Aᴴ = U * diagonal σ * Vᴴ` with `σ ≥ 0`, `Ω := U * star V` achieves
`‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)`. -/
theorem frobenius_sub_unitary_mul_sq_eq_of_svd (A B : Matrix m k 𝕜)
    {U V : unitaryGroup m 𝕜} {σ : m → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : B * Aᴴ = (U : Matrix m m 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix m m 𝕜)ᴴ) :
    ‖((U * star V : unitaryGroup m 𝕜) : Matrix m m 𝕜) * A - B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ) := by
  have hΩ : ((U * star V : unitaryGroup m 𝕜) : Matrix m m 𝕜)ᴴ *
      ((U * star V : unitaryGroup m 𝕜) : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (U * star V).property
  rw [frobenius_sub_unitary_mul_sq_eq A B hΩ, re_trace_conjTranspose_mul_mul_eq,
    re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd hσ hSVD]

/-- **Unitary matrix AM–GM inequality**: `2 * schattenNorm 1 (B * Aᴴ) ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2`. -/
theorem two_mul_schattenNorm_one_mul_conjTranspose_le_sq_add_sq (A B : Matrix m k 𝕜) :
    2 * schattenNorm 1 (B * Aᴴ) ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  obtain ⟨U, V, σ, hσ, hSVD⟩ := exists_unitary_svd (B * Aᴴ)
  have heq := frobenius_sub_unitary_mul_sq_eq_of_svd A B hσ hSVD
  linarith [sq_nonneg ‖((U * star V : unitaryGroup m 𝕜) : Matrix m m 𝕜) * A - B‖]

/-- **Left Unitary Procrustes Theorem (squared form over `unitaryGroup`)**: the minimum of
`‖Ω * A - B‖ ^ 2` over `Ω ∈ (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))` is
`‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)`. -/
theorem isLeast_frobenius_sub_unitary_mul_sq (A B : Matrix m k 𝕜) :
    IsLeast ((fun Ω : Matrix m m 𝕜 ↦ ‖Ω * A - B‖ ^ 2) ''
        (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜)))
      (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, V, σ, hσ, hSVD⟩ := exists_unitary_svd (B * Aᴴ)
    exact ⟨((U * star V : unitaryGroup m 𝕜) : Matrix m m 𝕜), (U * star V).property,
      frobenius_sub_unitary_mul_sq_eq_of_svd A B hσ hSVD⟩
  · rintro _ ⟨Ω, hΩ, rfl⟩
    exact frobenius_sub_unitary_mul_sq_ge A B ⟨Ω, hΩ⟩

/-- **Left Unitary Procrustes Theorem (distance form over `unitaryGroup`)**: the minimum of
`‖Ω * A - B‖` over `Ω ∈ (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))` is
`Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ))`. -/
theorem isLeast_frobenius_sub_unitary_mul (A B : Matrix m k 𝕜) :
    IsLeast ((fun Ω : Matrix m m 𝕜 ↦ ‖Ω * A - B‖) ''
        (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜)))
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, hΩ, hsq⟩ := (isLeast_frobenius_sub_unitary_mul_sq A B).1
    exact ⟨Ω, hΩ, by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]⟩
  · rintro _ ⟨Ω, hΩ, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, frobenius_sub_unitary_mul_sq_ge A B ⟨Ω, hΩ⟩⟩

private lemma coe_unitaryGroup_eq_setOf_mul_conjTranspose :
    (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜)) = {Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1} := by
  ext Ω
  simp [mem_unitaryGroup_iff, star_eq_conjTranspose]

/-- **Left Unitary Procrustes Theorem (squared form over `{Ω | Ω * Ωᴴ = 1}`)**: the minimum of
`‖Ω * A - B‖ ^ 2` over `{Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1}` is
`‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)`. -/
theorem isLeast_frobenius_sub_unitary_mul_sq_of_mul_conjTranspose (A B : Matrix m k 𝕜) :
    IsLeast ((fun Ω : Matrix m m 𝕜 ↦ ‖Ω * A - B‖ ^ 2) '' {Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1})
      (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)) := by
  rw [← coe_unitaryGroup_eq_setOf_mul_conjTranspose]
  exact isLeast_frobenius_sub_unitary_mul_sq A B

/-- **Left Unitary Procrustes Theorem (distance form over `{Ω | Ω * Ωᴴ = 1}`)**: the minimum of
`‖Ω * A - B‖` over `{Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1}` is
`Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ))`. -/
theorem isLeast_frobenius_sub_unitary_mul_of_mul_conjTranspose (A B : Matrix m k 𝕜) :
    IsLeast ((fun Ω : Matrix m m 𝕜 ↦ ‖Ω * A - B‖) '' {Ω : Matrix m m 𝕜 | Ω * Ωᴴ = 1})
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ))) := by
  rw [← coe_unitaryGroup_eq_setOf_mul_conjTranspose]
  exact isLeast_frobenius_sub_unitary_mul A B

/-- **Uniqueness of the left unitary Procrustes minimizer when `B * Aᴴ` is invertible**: if
`(B * Aᴴ).det ≠ 0` and `B * Aᴴ = U * diagonal σ * Vᴴ` (`σ ≥ 0`), then any `Ω : unitaryGroup m 𝕜`
attaining the Procrustes minimum equals `U * Vᴴ`. -/
theorem eq_mul_conjTranspose_of_frobenius_sub_unitary_mul_sq_eq_of_det_ne_zero
    (A B : Matrix m k 𝕜) {U V : unitaryGroup m 𝕜} {σ : m → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : B * Aᴴ = (U : Matrix m m 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix m m 𝕜)ᴴ)
    (hdet : (B * Aᴴ).det ≠ 0) {Ω : unitaryGroup m 𝕜}
    (hmin : ‖(Ω : Matrix m m 𝕜) * A - B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ)) :
    (Ω : Matrix m m 𝕜) = (U : Matrix m m 𝕜) * (V : Matrix m m 𝕜)ᴴ := by
  have hΩ : (Ω : Matrix m m 𝕜)ᴴ * (Ω : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Ω.property
  rw [frobenius_sub_unitary_mul_sq_eq A B hΩ, re_trace_conjTranspose_mul_mul_eq] at hmin
  exact eq_mul_conjTranspose_of_re_trace_eq_schattenNorm_one_of_det_ne_zero hσ hSVD hdet
    (by linarith)

end ComplexOrReal

section RealOrthogonal

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]

private lemma coe_orthogonalGroup_eq_coe_unitaryGroup :
    (orthogonalGroup m ℝ : Set (Matrix m m ℝ)) = (unitaryGroup m ℝ : Set (Matrix m m ℝ)) := by
  ext Ω
  simp only [SetLike.mem_coe, mem_orthogonalGroup_iff]

/-- **SVD attainment for left real orthogonal Procrustes**: given an orthogonal SVD
`B * Aᵀ = U * diagonal σ * Vᵀ` with `U, V : orthogonalGroup m ℝ` and `σ ≥ 0`, `U * star V`
achieves `‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ)`. -/
theorem frobenius_sub_orthogonal_mul_sq_eq_of_svd (A B : Matrix m k ℝ)
    {U V : orthogonalGroup m ℝ} {σ : m → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : B * Aᵀ = (U : Matrix m m ℝ) * diagonal σ * (V : Matrix m m ℝ)ᵀ) :
    ‖((U * star V : orthogonalGroup m ℝ) : Matrix m m ℝ) * A - B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ) := by
  let U' : unitaryGroup m ℝ := ⟨U, mem_unitaryGroup_iff.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff _ _).mp U.property⟩
  let V' : unitaryGroup m ℝ := ⟨V, mem_unitaryGroup_iff.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff _ _).mp V.property⟩
  have hSVD' : B * Aᴴ = (U' : Matrix m m ℝ) * diagonal (fun i ↦ (σ i : ℝ)) *
      (V' : Matrix m m ℝ)ᴴ := by
    simpa only [U', V', conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using hSVD
  have hcoe : ((U * star V : orthogonalGroup m ℝ) : Matrix m m ℝ) =
      ((U' * star V' : unitaryGroup m ℝ) : Matrix m m ℝ) := by
    change (U : Matrix m m ℝ) * star (V : Matrix m m ℝ) =
      (U' : Matrix m m ℝ) * star (V' : Matrix m m ℝ)
    rfl
  rw [hcoe, nuclearNorm_eq_schattenNorm_one, ← conjTranspose_eq_transpose_of_trivial A]
  exact frobenius_sub_unitary_mul_sq_eq_of_svd A B hσ hSVD'

/-- **Left Real Orthogonal Procrustes Theorem (squared form)**: the minimum of
`‖Ω * A - B‖ ^ 2` over `Ω ∈ (orthogonalGroup m ℝ : Set (Matrix m m ℝ))` is
`‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ)`. -/
theorem isLeast_frobenius_sub_orthogonal_mul_sq (A B : Matrix m k ℝ) :
    IsLeast ((fun Ω : Matrix m m ℝ ↦ ‖Ω * A - B‖ ^ 2) ''
        (orthogonalGroup m ℝ : Set (Matrix m m ℝ)))
      (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ)) := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup, nuclearNorm_eq_schattenNorm_one,
    ← conjTranspose_eq_transpose_of_trivial A]
  exact isLeast_frobenius_sub_unitary_mul_sq A B

/-- **Left Real Orthogonal Procrustes Theorem (distance form)**: the minimum of
`‖Ω * A - B‖` over `Ω ∈ (orthogonalGroup m ℝ : Set (Matrix m m ℝ))` is
`Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ))`. -/
theorem isLeast_frobenius_sub_orthogonal_mul (A B : Matrix m k ℝ) :
    IsLeast ((fun Ω : Matrix m m ℝ ↦ ‖Ω * A - B‖) ''
        (orthogonalGroup m ℝ : Set (Matrix m m ℝ)))
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * nuclearNorm (B * Aᵀ))) := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup, nuclearNorm_eq_schattenNorm_one,
    ← conjTranspose_eq_transpose_of_trivial A]
  exact isLeast_frobenius_sub_unitary_mul A B

end RealOrthogonal

end UnitaryProcrustes

/-! ### 5. Rank-1 Column-Vector Alignment -/

section RankOneAlignment

/-- Rank-1 outer product `b aᴴ` of two column vectors `b : m → 𝕜` and `a : n → 𝕜`:
`(colOuterProduct b a) i j = b i * star (a j)`. -/
@[expose]
def colOuterProduct {𝕜 m n : Type*} [Mul 𝕜] [Star 𝕜] (b : m → 𝕜) (a : n → 𝕜) :
    Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ b i * star (a j)

/-- Definitional expansion of `PaperLib.Matrix.colOuterProduct`. -/
theorem colOuterProduct_def {𝕜 m n : Type*} [Mul 𝕜] [Star 𝕜] (b : m → 𝕜) (a : n → 𝕜) :
    colOuterProduct b a = Matrix.of fun i j ↦ b i * star (a j) := rfl

@[simp, grind =]
theorem colOuterProduct_apply {𝕜 m n : Type*} [Mul 𝕜] [Star 𝕜] (b : m → 𝕜) (a : n → 𝕜)
    (i : m) (j : n) : colOuterProduct b a i j = b i * star (a j) := rfl

/-- Representation of `colOuterProduct b a` as `replicateCol (Fin 1) b * (replicateCol (Fin 1) a)ᴴ`.
-/
theorem colOuterProduct_eq_replicateCol_mul_conjTranspose {𝕜 m n : Type*}
    [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜] (b : m → 𝕜) (a : n → 𝕜) :
    colOuterProduct b a = replicateCol (Fin 1) b * (replicateCol (Fin 1) a)ᴴ := by
  ext i j
  simp [Matrix.mul_apply]

section RankOneNormAndAlignment

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_replicateCol_fin_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (v : m → 𝕜) :
    ‖replicateCol (Fin 1) v‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, EuclideanSpace.norm_sq_eq]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, replicateCol_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  simp

private lemma replicateCol_fin_one_mulVec_sub {𝕜 m : Type*} [NonUnitalNonAssocRing 𝕜]
    [Fintype m] (Ω : Matrix m m 𝕜) (a b : m → 𝕜) :
    Ω * replicateCol (Fin 1) a - replicateCol (Fin 1) b =
      replicateCol (Fin 1) (Ω *ᵥ a - b) := by
  ext i j
  simp [Matrix.mul_apply, mulVec, dotProduct]

/-- **Schatten-1 norm of a rank-1 outer product**:
`schattenNorm 1 (colOuterProduct b a) = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖`. -/
theorem schattenNorm_one_colOuterProduct {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (b : m → 𝕜) (a : n → 𝕜) :
    schattenNorm 1 (colOuterProduct b a) = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  by_cases ha : a = 0
  · have hzero : colOuterProduct b a = 0 := by ext i j; simp [ha]
    have hna : ‖WithLp.toLp 2 a‖ = 0 := by
      rw [ha]; simp [WithLp.toLp_zero]
    rw [hzero, schattenNorm_zero zero_lt_one, hna, zero_mul]
  · by_cases hb : b = 0
    · have hzero : colOuterProduct b a = 0 := by ext i j; simp [hb]
      have hnb : ‖WithLp.toLp 2 b‖ = 0 := by
        rw [hb]; simp [WithLp.toLp_zero]
      rw [hzero, schattenNorm_zero zero_lt_one, hnb, mul_zero]
    · have hn : Nonempty n := not_isEmpty_iff.mp fun _ ↦ ha (Subsingleton.elim a 0)
      have hcard : 0 < Fintype.card n := Fintype.card_pos
      let M := colOuterProduct b a
      let T := M.toEuclideanLin
      have hrange : T.range ≤ Submodule.span 𝕜 {WithLp.toLp 2 b} := by
        rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨∑ j : n, star (a j) * x j, ?_⟩
        ext i
        simp [T, M, toEuclideanLin, mulVec, dotProduct, mul_left_comm, ← Finset.mul_sum, mul_comm]
      have hfin : Module.finrank 𝕜 T.range ≤ 1 :=
        (Submodule.finrank_mono hrange).trans ((finrank_span_le_card _).trans (by simp))
      have htail : ∀ i : Fin (Fintype.card n), i ≠ ⟨0, hcard⟩ → T.singularValues i = 0 := by
        intro i hi
        refine T.singularValues_eq_zero_iff_le_finrank_range.mpr ?_
        have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
        exact hfin.trans hpos
      have h1 : schattenNorm 1 M = T.singularValues 0 := by
        rw [schattenNorm_one, Finset.sum_eq_single ⟨0, hcard⟩]
        · intro i _ hi; exact htail i hi
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : schattenNorm 2 M ^ 2 = T.singularValues 0 ^ 2 := by
        rw [schattenNorm_two_sq, Finset.sum_eq_single ⟨0, hcard⟩]
        · intro i _ hi; rw [htail i hi, zero_pow two_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgram : RCLike.re (Mᴴ * M).trace =
          (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 a),
          EuclideanSpace.norm_sq_eq (WithLp.toLp 2 b)]
        have htr : (Mᴴ * M).trace =
            (∑ j : n, ((‖a j‖ ^ 2 : ℝ) : 𝕜)) * (∑ i : m, ((‖b i‖ ^ 2 : ℝ) : 𝕜)) := by
          simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, M,
            colOuterProduct_apply, star_mul', star_star]
          calc ∑ i : n, ∑ j : m, star (b j) * a i * (b j * star (a i))
              = ∑ i : n, (a i * star (a i)) * ∑ j : m, star (b j) * b j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ i : n, ((‖a i‖ ^ 2 : ℝ) : 𝕜)) * (∑ j : m, ((‖b j‖ ^ 2 : ℝ) : 𝕜)) := by
                rw [← Finset.sum_mul]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
                · rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
                · rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        rw [htr, ← RCLike.ofReal_sum, ← RCLike.ofReal_sum, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hsq : T.singularValues 0 ^ 2 = (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) ^ 2 := by
        rw [← h2, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hgram]
      rw [h1]
      exact (sq_eq_sq₀ (T.singularValues_nonneg 0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- **Rank-1 unitary Procrustes theorem (column-vector alignment)**: the minimum of
`‖WithLp.toLp 2 (Ω *ᵥ a - b)‖` over `Ω ∈ (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))` equals
`|‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖|`. -/
theorem isLeast_norm_unitary_mulVec_sub {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (a b : m → 𝕜) :
    IsLeast ((fun Ω : Matrix m m 𝕜 ↦ ‖WithLp.toLp 2 (Ω *ᵥ a - b)‖) ''
        (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜)))
      |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| := by
  have hnorm_eq (Ω : Matrix m m 𝕜) :
      ‖WithLp.toLp 2 (Ω *ᵥ a - b)‖ =
        ‖Ω * replicateCol (Fin 1) a - replicateCol (Fin 1) b‖ := by
    rw [replicateCol_fin_one_mulVec_sub, frobenius_norm_replicateCol_fin_one]
  have himg : ((fun Ω : Matrix m m 𝕜 ↦ ‖WithLp.toLp 2 (Ω *ᵥ a - b)‖) ''
        (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))) =
      ((fun Ω : Matrix m m 𝕜 ↦ ‖Ω * replicateCol (Fin 1) a - replicateCol (Fin 1) b‖) ''
        (unitaryGroup m 𝕜 : Set (Matrix m m 𝕜))) := by
    ext t
    simp only [Set.mem_image, hnorm_eq]
  have hmin : Real.sqrt (‖replicateCol (Fin 1) a‖ ^ 2 + ‖replicateCol (Fin 1) b‖ ^ 2 -
        2 * schattenNorm 1 (replicateCol (Fin 1) b * (replicateCol (Fin 1) a)ᴴ)) =
      |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| := by
    rw [frobenius_norm_replicateCol_fin_one, frobenius_norm_replicateCol_fin_one,
      ← colOuterProduct_eq_replicateCol_mul_conjTranspose, schattenNorm_one_colOuterProduct,
      show ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 -
          2 * (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) =
          (‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖) ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  rw [himg, ← hmin]
  exact isLeast_frobenius_sub_unitary_mul (replicateCol (Fin 1) a) (replicateCol (Fin 1) b)

open scoped Matrix.Norms.Frobenius in
private lemma norm_toLp_mulVec_of_mem_unitaryGroup {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] (Ω : unitaryGroup m 𝕜) (a : m → 𝕜) :
    ‖WithLp.toLp 2 ((Ω : Matrix m m 𝕜) *ᵥ a)‖ = ‖WithLp.toLp 2 a‖ := by
  have hΩ : (Ω : Matrix m m 𝕜)ᴴ * (Ω : Matrix m m 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Ω.property
  rw [← frobenius_norm_replicateCol_fin_one, ← frobenius_norm_replicateCol_fin_one,
    replicateCol_mulVec]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Ω : Matrix m m 𝕜)ᴴ (Ω : Matrix m m 𝕜), hΩ, Matrix.one_mul]

/-- **Vector scaling alignment at any Procrustes minimizer**: if `b ≠ 0` and `Ω : unitaryGroup m 𝕜`
attains `‖WithLp.toLp 2 ((Ω : Matrix m m 𝕜) *ᵥ a - b)‖ = |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖|`,
then `(Ω : Matrix m m 𝕜) *ᵥ a = ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : 𝕜) • b`. -/
theorem unitary_mulVec_eq_scale_of_norm_sub_eq {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {a b : m → 𝕜} (hb : b ≠ 0) {Ω : unitaryGroup m 𝕜}
    (hmin : ‖WithLp.toLp 2 ((Ω : Matrix m m 𝕜) *ᵥ a - b)‖ =
      |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖|) :
    (Ω : Matrix m m 𝕜) *ᵥ a = ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : 𝕜) • b := by
  let x : EuclideanSpace 𝕜 m := WithLp.toLp 2 ((Ω : Matrix m m 𝕜) *ᵥ a)
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 b
  have hx_norm : ‖x‖ = ‖WithLp.toLp 2 a‖ := norm_toLp_mulVec_of_mem_unitaryGroup Ω a
  have hxy_sub : x - y = WithLp.toLp 2 ((Ω : Matrix m m 𝕜) *ᵥ a - b) := rfl
  have hsq_sub : ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 := by
    rw [hxy_sub, hmin, hx_norm, sq_abs]
  have hre_inner : RCLike.re ⟪x, y⟫_𝕜 = ‖x‖ * ‖y‖ := by
    have hexp := norm_sub_sq (𝕜 := 𝕜) x y
    rw [hsq_sub] at hexp
    linarith
  have hcol_sq : ‖((‖y‖ : ℝ) : 𝕜) • x - ((‖x‖ : ℝ) : 𝕜) • y‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜) (((‖y‖ : ℝ) : 𝕜) • x) (((‖x‖ : ℝ) : 𝕜) • y), norm_smul, norm_smul,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hre_inner]
    ring
  have hcol : ((‖y‖ : ℝ) : 𝕜) • x = ((‖x‖ : ℝ) : 𝕜) • y :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcol_sq))
  have hy_ne : ‖y‖ ≠ 0 := by
    intro hy0
    apply hb
    exact funext fun i ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hy0)) i
  have hres : x = ((‖x‖ / ‖y‖ : ℝ) : 𝕜) • y := by
    rw [div_eq_mul_inv, RCLike.ofReal_mul, mul_comm, mul_smul, ← hcol, smul_smul,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hy_ne, RCLike.ofReal_one, one_smul]
  rw [hx_norm] at hres
  exact funext fun i ↦ congrFun (congrArg WithLp.ofLp hres) i

open scoped Matrix.Norms.Frobenius in
/-- **Vector scaling alignment from any SVD of `colOuterProduct b a`**: if `b ≠ 0` and
`colOuterProduct b a = U * diagonal σ * Vᴴ` (`σ ≥ 0`) is any unitary SVD, then
`((U : Matrix m m 𝕜) * (V : Matrix m m 𝕜)ᴴ) *ᵥ a =
  ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : 𝕜) • b`. -/
theorem unitary_mulVec_eq_scale_of_svd_colOuterProduct {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {a b : m → 𝕜} (hb : b ≠ 0)
    {U V : unitaryGroup m 𝕜} {σ : m → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : colOuterProduct b a =
      (U : Matrix m m 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix m m 𝕜)ᴴ) :
    ((U : Matrix m m 𝕜) * (V : Matrix m m 𝕜)ᴴ) *ᵥ a =
      ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : 𝕜) • b := by
  let Ω : unitaryGroup m 𝕜 := U * star V
  have hΩ_coe : (Ω : Matrix m m 𝕜) = (U : Matrix m m 𝕜) * (V : Matrix m m 𝕜)ᴴ := rfl
  rw [← hΩ_coe]
  refine unitary_mulVec_eq_scale_of_norm_sub_eq hb (Ω := Ω) ?_
  have hsq : ‖(Ω : Matrix m m 𝕜) * replicateCol (Fin 1) a - replicateCol (Fin 1) b‖ ^ 2 =
      (‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖) ^ 2 := by
    have hSVD' : replicateCol (Fin 1) b * (replicateCol (Fin 1) a)ᴴ =
        (U : Matrix m m 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix m m 𝕜)ᴴ := by
      rw [← colOuterProduct_eq_replicateCol_mul_conjTranspose, hSVD]
    rw [frobenius_sub_unitary_mul_sq_eq_of_svd (replicateCol (Fin 1) a)
      (replicateCol (Fin 1) b) hσ hSVD', frobenius_norm_replicateCol_fin_one,
      frobenius_norm_replicateCol_fin_one, ← colOuterProduct_eq_replicateCol_mul_conjTranspose,
      schattenNorm_one_colOuterProduct]
    ring
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [← frobenius_norm_replicateCol_fin_one, ← replicateCol_fin_one_mulVec_sub, sq_abs]
  exact hsq

end RankOneNormAndAlignment

end RankOneAlignment

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

open scoped Matrix.Norms.Frobenius

/-- **Unique invertible complex `Fin 2` Procrustes witness**: for `A = 1` and
`B = diagonal ![2, 3 * I]` on `Fin 2`, `diag(1, I)` is the unique unitary Procrustes minimizer,
attaining squared Frobenius error `5`. -/
theorem unitary_procrustes_unique_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 3 * Complex.I]
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
    Ω₀ ∈ unitaryGroup (Fin 2) ℂ ∧
      ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ) = 5 ∧
      ∀ Ω : unitaryGroup (Fin 2) ℂ,
        ‖(Ω : Matrix (Fin 2) (Fin 2) ℂ) * A - B‖ ^ 2 = 5 ↔
          (Ω : Matrix (Fin 2) (Fin 2) ℂ) = Ω₀ := by
  intro A B Ω₀
  have hΩ₀_mem : Ω₀ ∈ unitaryGroup (Fin 2) ℂ := by
    change diagonal ![1, Complex.I] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i; fin_cases i
    · simp
    · simp [Unitary.mem_iff]
  let U : unitaryGroup (Fin 2) ℂ := ⟨Ω₀, hΩ₀_mem⟩
  let V : unitaryGroup (Fin 2) ℂ := 1
  let σ : Fin 2 → ℝ := ![2, 3]
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hSVD : B * Aᴴ = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [show Aᴴ = 1 by simp [A], Matrix.mul_one,
      show (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 by simp [V], Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, U, Ω₀, σ, diagonal, Matrix.mul_apply, mul_comm]
  have hA_sq : ‖A‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [A, trace]
  have hB_sq : ‖B‖ ^ 2 = 13 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp only [B, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.star_def]
  have hS_eq : schattenNorm 1 (B * Aᴴ) = 5 := by
    rw [schattenNorm_one_of_unitary_svd hSVD hσ, Fin.sum_univ_two]
    change (2 : ℝ) + 3 = 5
    norm_num
  have hopt : ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * schattenNorm 1 (B * Aᴴ) = 5 := by linarith
  have hdet : (B * Aᴴ).det ≠ 0 := by
    rw [show Aᴴ = 1 by simp [A], Matrix.mul_one]
    simp only [B, det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.I_ne_zero]
  refine ⟨hΩ₀_mem, hopt, fun Ω ↦ ⟨fun hmin ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hmul := eq_mul_conjTranspose_of_frobenius_sub_unitary_mul_sq_eq_of_det_ne_zero
      A B hσ hSVD hdet (by linarith)
    simpa [U, V] using hmul
  · have heq' := frobenius_sub_unitary_mul_sq_eq_of_svd A B hσ hSVD
    have hcoe : ((U * star V : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Ω₀ := by
      change (U : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Ω₀
      simp [U, V]
    rw [heq]
    rw [hcoe] at heq'
    linarith

/-- **Non-unique rank-1 complex `Fin 2` Procrustes witness**: for `a = ![1, 0]` and
`b = ![2 * I, 0]`, two distinct unitary matrices `diag(I, 1)` and `diag(I, -1)` both achieve the
Procrustes minimum `1` and align `a` to `(1 / 2) • b`. -/
theorem unitary_procrustes_rank_one_nonunique_fin_two :
    let a : Fin 2 → ℂ := ![1, 0]
    let b : Fin 2 → ℂ := ![2 * Complex.I, 0]
    let Ω₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 1]
    let Ω₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, -1]
    Ω₁ ∈ unitaryGroup (Fin 2) ℂ ∧ Ω₂ ∈ unitaryGroup (Fin 2) ℂ ∧ Ω₁ ≠ Ω₂ ∧
      ‖WithLp.toLp 2 (Ω₁ *ᵥ a - b)‖ = |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| ∧
      ‖WithLp.toLp 2 (Ω₂ *ᵥ a - b)‖ = |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| ∧
      |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| = 1 ∧
      Ω₁ *ᵥ a = ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : ℂ) • b ∧
      Ω₂ *ᵥ a = ((‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 b‖ : ℝ) : ℂ) • b := by
  intro a b Ω₁ Ω₂
  have hmem (c : ℂ) (hc : c = 1 ∨ c = -1) :
      diagonal ![Complex.I, c] ∈ unitaryGroup (Fin 2) ℂ := by
    change diagonal ![Complex.I, c] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i; fin_cases i
    · simp [Unitary.mem_iff]
    · rcases hc with rfl | rfl <;> simp [Unitary.mem_iff]
  have h1 : Ω₁ ∈ unitaryGroup (Fin 2) ℂ := hmem 1 (Or.inl rfl)
  have h2 : Ω₂ ∈ unitaryGroup (Fin 2) ℂ := hmem (-1) (Or.inr rfl)
  have hne : Ω₁ ≠ Ω₂ := by
    intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp [Ω₁, Ω₂] at h11
    norm_num at h11
  have hna : ‖WithLp.toLp 2 a‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [a]
  have hnb : ‖WithLp.toLp 2 b‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [b]
  have hmin1 : ‖WithLp.toLp 2 (Ω₁ *ᵥ a - b)‖ = |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| := by
    have hdiff : Ω₁ *ᵥ a - b = ![-Complex.I, 0] := by
      ext i; fin_cases i <;> simp [Ω₁, a, b, mulVec, dotProduct]; ring
    rw [hna, hnb, hdiff]
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, norm_neg, Complex.norm_I,
      one_pow, Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sq_abs]
    norm_num
  have hmin2 : ‖WithLp.toLp 2 (Ω₂ *ᵥ a - b)‖ = |‖WithLp.toLp 2 a‖ - ‖WithLp.toLp 2 b‖| := by
    have hdiff : Ω₂ *ᵥ a - b = ![-Complex.I, 0] := by
      ext i; fin_cases i <;> simp [Ω₂, a, b, mulVec, dotProduct]; ring
    rw [hna, hnb, hdiff]
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, norm_neg, Complex.norm_I,
      one_pow, Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sq_abs]
    norm_num
  have hb0 : b ≠ 0 := by
    intro hb0
    have := congrFun hb0 0
    simp [b] at this
  refine ⟨h1, h2, hne, hmin1, hmin2, by rw [hna, hnb]; norm_num,
    unitary_mulVec_eq_scale_of_norm_sub_eq hb0 (Ω := ⟨Ω₁, h1⟩) hmin1,
    unitary_mulVec_eq_scale_of_norm_sub_eq hb0 (Ω := ⟨Ω₂, h2⟩) hmin2⟩

/-- **Strict unitary-over-orthogonal improvement witness on `Fin 2`**: for `A = 1` and
`B = I • 1` in `Matrix (Fin 2) (Fin 2) ℂ`, `U(2)` attains distance `0` (at `Ω = I • 1`), whereas
every real orthogonal matrix `Q : orthogonalGroup (Fin 2) ℝ` embedded entrywise into `ℂ` has
squared Frobenius distance `4`. -/
theorem unitary_procrustes_strictly_improves_orthogonal_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ∃ Ω : unitaryGroup (Fin 2) ℂ,
      ‖(Ω : Matrix (Fin 2) (Fin 2) ℂ) * A - B‖ ^ 2 = 0 ∧
      ∀ Q : orthogonalGroup (Fin 2) ℝ,
        ‖(Q : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal * A - B‖ ^ 2 = 4 := by
  intro A B
  have hI_mem : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
      smul_mul_smul_comm, Matrix.mul_one]
    simp
  refine ⟨⟨Complex.I • 1, hI_mem⟩, by simp [A, B], fun Q ↦ ?_⟩
  have hQr : (Q : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff' _ _).mp Q.property
  have hQc : ((Q : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)ᴴ *
      ((Q : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hQr i) j)
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, apply_ite Complex.ofReal]
      using hij
  rw [frobenius_sub_unitary_mul_sq_eq A B hQc]
  have hA2 : ‖A‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [A, trace]
  have hB2 : ‖B‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [B, trace]
  have htr : RCLike.re (Bᴴ * (Q : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal * A).trace = 0 := by
    simp [A, B, trace]
  rw [hA2, hB2, htr]
  norm_num

end FinTwoWitnesses

end PaperLib.Matrix

end
