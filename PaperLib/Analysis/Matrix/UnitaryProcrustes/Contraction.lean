module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic

/-!
# Contraction Trace Duality, Polar Factors, and Block-PSD Factorizations

General `[RCLike 𝕜]` contraction operator-norm geometry, trace-duality extension of unitary
Procrustes theory to the full operator-norm unit ball `{Ω | ‖Ω‖ ≤ 1}`, polar decomposition
identities, rectangular block-PSD contraction factorizations, and `Fin 2` non-vacuity and
sharpness witnesses in `namespace PaperLib.Matrix`:

1. **Contraction unit-ball algebra & entry rigidity**: unitarity implies `‖U‖ ≤ 1`
   (`PaperLib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup`), two-sided unitary invariance of the
   contraction unit ball
   (`PaperLib.Matrix.l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff`,
   `PaperLib.Matrix.l2_opNorm_unitary_conjTranspose_mul_le_one`,
   `PaperLib.Matrix.l2_opNorm_mul_unitary_le_one`), column norm bounds
   (`PaperLib.Matrix.sum_sq_norm_col_le_one_of_l2_opNorm_le_one`), entrywise and diagonal bounds
   (`PaperLib.Matrix.norm_entry_le_one_of_l2_opNorm_le_one`,
   `PaperLib.Matrix.re_diag_le_one_of_l2_opNorm_le_one`), and diagonal rigidity forcing `W = 1`
   (`PaperLib.Matrix.re_diag_eq_one_iff_eq_one_of_l2_opNorm_le_one`,
   `PaperLib.Matrix.eq_one_of_forall_diag_eq_one_of_l2_opNorm_le_one`).
2. **Contraction trace duality & polar decomposition**: Schatten-1 trace duality bounds on the
   contraction ball
   (`PaperLib.Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
   `PaperLib.Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
   `PaperLib.Matrix.norm_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
   `PaperLib.Matrix.re_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one`), `IsGreatest`
   variational characterizations of `schattenNorm 1 M`
   (`PaperLib.Matrix.isGreatest_re_trace_conjTranspose_mul_contractions`,
   `PaperLib.Matrix.isGreatest_re_trace_mul_contractions`), SVD equality and invertible contraction
   uniqueness
   (`PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd_of_l2_opNorm_le_one`,
   `eq_mul_conjTranspose_of_re_trace_conjTranspose_mul_eq_schattenNorm_one_of_det_ne_zero`),
   polar factor existence (`PaperLib.Matrix.exists_unitary_polar_factor`), and invertible polar
   factor characterization and uniqueness
   (`PaperLib.Matrix.eq_conjTranspose_polar_of_re_trace_mul_eq_schattenNorm_one_of_det_ne_zero`,
   `PaperLib.Matrix.unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero`,
   `PaperLib.Matrix.unitary_polar_factor_unique_of_det_ne_zero`).
3. **Rectangular block-PSD contraction factorization**: general `[RCLike 𝕜]` Cholesky-factor
   contraction extraction via `Matrix.hermitianPseudoInverse`
   (`PaperLib.Matrix.exists_l2_opNorm_le_one_of_posSemidef_fromBlocks_conjTranspose_mul_self`) and
   the square-root contraction equivalence for partitioned PSD matrices
   (`PaperLib.Matrix.posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one`).
4. **Non-vacuity & sharpness witnesses (`Fin 2`)**: invertible complex polar maximizer uniqueness
   (`PaperLib.Matrix.contraction_trace_maximizer_unique_fin_two`), rank-1 non-unitary contraction
   maximizer separation (`PaperLib.Matrix.rank_one_contraction_trace_maximizer_nonunique_fin_two`),
   and a private singular-pivot complex block-PSD contraction non-vacuity check.

## Main declarations

- **Contraction ball & rigidity**: `PaperLib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup`,
  `PaperLib.Matrix.l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff`,
  `PaperLib.Matrix.l2_opNorm_unitary_conjTranspose_mul_le_one`,
  `PaperLib.Matrix.l2_opNorm_mul_unitary_le_one`,
  `PaperLib.Matrix.sum_sq_norm_col_le_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.norm_entry_le_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.re_diag_le_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.re_diag_eq_one_iff_eq_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.eq_one_of_forall_diag_eq_one_of_l2_opNorm_le_one`.
- **Trace duality & polar factors**:
  `PaperLib.Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.norm_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.re_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one`,
  `PaperLib.Matrix.isGreatest_re_trace_conjTranspose_mul_contractions`,
  `PaperLib.Matrix.isGreatest_re_trace_mul_contractions`,
  `PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd_of_l2_opNorm_le_one`,
  `eq_mul_conjTranspose_of_re_trace_conjTranspose_mul_eq_schattenNorm_one_of_det_ne_zero`,
  `PaperLib.Matrix.exists_unitary_polar_factor`,
  `PaperLib.Matrix.eq_conjTranspose_polar_of_re_trace_mul_eq_schattenNorm_one_of_det_ne_zero`,
  `PaperLib.Matrix.unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero`,
  `PaperLib.Matrix.unitary_polar_factor_unique_of_det_ne_zero`.
- **Block-PSD contraction factorization**:
  `PaperLib.Matrix.exists_l2_opNorm_le_one_of_posSemidef_fromBlocks_conjTranspose_mul_self`,
  `PaperLib.Matrix.posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one`.
- **`Fin 2` witnesses**: `PaperLib.Matrix.contraction_trace_maximizer_unique_fin_two`,
  `PaperLib.Matrix.rank_one_contraction_trace_maximizer_nonunique_fin_two`.

## References

* A. Afham, Richard Kueng, Chris Ferrie, *Quantum mean states are nicer than you think: fast
  algorithms to compute states maximizing average fidelity*, arXiv:2206.08183 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Contraction Unit-Ball Algebra and Entry Rigidity -/

section ContractionBall

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Every unitary matrix has Euclidean `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_unitaryGroup [DecidableEq n] {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) : ‖U‖ ≤ 1 := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  have hUh : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  rw [hUh, sub_self]
  exact PosSemidef.zero

/-- **Two-sided unitary invariance of the contraction ball**: for `Ω : Matrix m n 𝕜` and unitary
matrices `U : unitaryGroup m 𝕜`, `V : unitaryGroup n 𝕜`, `‖Uᴴ * Ω * V‖ ≤ 1 ↔ ‖Ω‖ ≤ 1`. -/
theorem l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff
    [DecidableEq m] [DecidableEq n]
    (Ω : Matrix m n 𝕜) (U : unitaryGroup m 𝕜) (V : unitaryGroup n 𝕜) :
    ‖(U : Matrix m m 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)‖ ≤ 1 ↔ ‖Ω‖ ≤ 1 := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    ← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  have hUUh : (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hVhV : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hVVh : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  have hcong : 1 - ((U : Matrix m m 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜))ᴴ *
      ((U : Matrix m m 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)) =
      (V : Matrix n n 𝕜)ᴴ * (1 - Ωᴴ * Ω) * (V : Matrix n n 𝕜) := by
    calc 1 - ((U : Matrix m m 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜))ᴴ *
          ((U : Matrix m m 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜))
        = (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) -
            (V : Matrix n n 𝕜)ᴴ * (Ωᴴ * ((U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ) * Ω) *
              (V : Matrix n n 𝕜) := by
          rw [hVhV, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜)ᴴ * (1 - Ωᴴ * Ω) * (V : Matrix n n 𝕜) := by
          rw [hUUh, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hcong]
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjTranspose_mul_mul_same (V : Matrix n n 𝕜)⟩
  have h' := h.mul_mul_conjTranspose_same (V : Matrix n n 𝕜)
  have hback : (V : Matrix n n 𝕜) * ((V : Matrix n n 𝕜)ᴴ * (1 - Ωᴴ * Ω) * (V : Matrix n n 𝕜)) *
      (V : Matrix n n 𝕜)ᴴ = 1 - Ωᴴ * Ω := by
    calc (V : Matrix n n 𝕜) * ((V : Matrix n n 𝕜)ᴴ * (1 - Ωᴴ * Ω) * (V : Matrix n n 𝕜)) *
          (V : Matrix n n 𝕜)ᴴ
        = ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) * (1 - Ωᴴ * Ω) *
            ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 - Ωᴴ * Ω := by rw [hVVh, Matrix.one_mul, Matrix.mul_one]
  rwa [hback] at h'

/-- Left multiplication by the conjugate transpose of a unitary matrix preserves contractions. -/
theorem l2_opNorm_unitary_conjTranspose_mul_le_one [DecidableEq m] [DecidableEq n]
    {Ω : Matrix m n 𝕜} (hΩ : ‖Ω‖ ≤ 1) (U : unitaryGroup m 𝕜) :
    ‖(U : Matrix m m 𝕜)ᴴ * Ω‖ ≤ 1 := by
  have h := (l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff Ω U
    (1 : unitaryGroup n 𝕜)).mpr hΩ
  simpa using h

/-- Right multiplication by a unitary matrix preserves contractions. -/
theorem l2_opNorm_mul_unitary_le_one [DecidableEq n]
    {Ω : Matrix m n 𝕜} (hΩ : ‖Ω‖ ≤ 1) (V : unitaryGroup n 𝕜) :
    ‖Ω * (V : Matrix n n 𝕜)‖ ≤ 1 := by
  classical
  have h := (l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff Ω
    (1 : unitaryGroup m 𝕜) V).mpr hΩ
  simpa using h

/-- Every column of an `ℓ²` contraction `W : Matrix m n 𝕜` (`‖W‖ ≤ 1`) has squared Euclidean norm
at most `1`. -/
theorem sum_sq_norm_col_le_one_of_l2_opNorm_le_one [DecidableEq n] {W : Matrix m n 𝕜}
    (hW : ‖W‖ ≤ 1) (j : n) : ∑ i : m, ‖W i j‖ ^ 2 ≤ 1 := by
  let e : EuclideanSpace 𝕜 n := PiLp.single 2 j (1 : 𝕜)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hle : ‖(EuclideanSpace.equiv m 𝕜).symm (W *ᵥ e)‖ ≤ 1 := by
    simpa [he] using (W.l2_opNorm_mulVec e).trans (mul_le_of_le_one_left (norm_nonneg e) hW)
  have hsq : ‖(EuclideanSpace.equiv m 𝕜).symm (W *ᵥ e)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((EuclideanSpace.equiv m 𝕜).symm (W *ᵥ e))]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [e, PiLp.ofLp_single, Matrix.mulVec_single] using hsq

/-- Every entry of an `ℓ²` contraction `W : Matrix m n 𝕜` (`‖W‖ ≤ 1`) has norm at most `1`. -/
theorem norm_entry_le_one_of_l2_opNorm_le_one [DecidableEq n] {W : Matrix m n 𝕜}
    (hW : ‖W‖ ≤ 1) (i : m) (j : n) : ‖W i j‖ ≤ 1 := by
  have hsq : ‖W i j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W k j‖) (Finset.mem_univ i)).trans
      (sum_sq_norm_col_le_one_of_l2_opNorm_le_one hW j)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

/-- Every diagonal entry of a square contraction `W : Matrix n n 𝕜` (`‖W‖ ≤ 1`) has real part at
most `1`. -/
theorem re_diag_le_one_of_l2_opNorm_le_one [DecidableEq n] {W : Matrix n n 𝕜}
    (hW : ‖W‖ ≤ 1) (i : n) : RCLike.re (W i i) ≤ 1 :=
  (le_abs_self _).trans
    ((RCLike.abs_re_le_norm _).trans (norm_entry_le_one_of_l2_opNorm_le_one hW i i))

/-- A diagonal entry of a square contraction `W : Matrix n n 𝕜` (`‖W‖ ≤ 1`) has real part `1` if
and only if it equals `1`. -/
theorem re_diag_eq_one_iff_eq_one_of_l2_opNorm_le_one [DecidableEq n] {W : Matrix n n 𝕜}
    (hW : ‖W‖ ≤ 1) (i : n) : RCLike.re (W i i) = 1 ↔ W i i = 1 := by
  refine ⟨fun hre ↦ ?_, fun h ↦ by rw [h, RCLike.one_re]⟩
  have hsq : RCLike.re (W i i) * RCLike.re (W i i) + RCLike.im (W i i) * RCLike.im (W i i) ≤ 1 := by
    rw [← RCLike.norm_sq_eq_def]
    exact pow_le_one₀ (norm_nonneg _) (norm_entry_le_one_of_l2_opNorm_le_one hW i i)
  rw [hre, one_mul] at hsq
  have him : RCLike.im (W i i) = 0 := by nlinarith
  exact RCLike.ext (by simp [hre]) (by simp [him])

/-- A square contraction `W : Matrix n n 𝕜` (`‖W‖ ≤ 1`) whose diagonal entries all equal `1` is
the identity matrix `1`. -/
theorem eq_one_of_forall_diag_eq_one_of_l2_opNorm_le_one [DecidableEq n] {W : Matrix n n 𝕜}
    (hW : ‖W‖ ≤ 1) (hdiag : ∀ i, W i i = 1) : W = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag i]
  · rw [Matrix.one_apply_ne hij]
    have hsum := sum_sq_norm_col_le_one_of_l2_opNorm_le_one hW j
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ ‖W k j‖ ^ 2) (Finset.mem_univ j),
      hdiag j, norm_one, one_pow] at hsum
    have hrest : ∑ k ∈ Finset.univ.erase j, ‖W k j‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖W k j‖)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ‖W k j‖).mp hrest i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

end ContractionBall

/-! ### 2. Contraction Trace Duality and Polar Decomposition -/

section ContractionTraceDuality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma trace_conjTranspose_mul_of_svd {M : Matrix n n 𝕜} {U V : unitaryGroup n 𝕜}
    {σ : n → ℝ}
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

private lemma re_trace_abs_eq_schattenNorm_one (M : Matrix n n 𝕜) :
    RCLike.re (CFC.abs M).trace = schattenNorm 1 M := by
  rw [schattenNorm_eq_re_trace_rpow 1 M, CFC.rpow_one (ha := CFC.abs_nonneg M), div_one,
    Real.rpow_one]

/-- **Contraction trace duality bound (norm, `Mᴴ * Ω` form)**: for any `M Ω : Matrix n n 𝕜` with
`‖Ω‖ ≤ 1`, `‖(Mᴴ * Ω).trace‖ ≤ schattenNorm 1 M`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one
    (M : Matrix n n 𝕜) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1) :
    ‖(Mᴴ * Ω).trace‖ ≤ schattenNorm 1 M := by
  obtain ⟨U, V, σ, hσ, hM⟩ := exists_unitary_svd M
  let W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)
  have hW : ‖W‖ ≤ 1 :=
    (l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff Ω U V).mpr hΩ
  rw [trace_conjTranspose_mul_of_svd hM Ω, schattenNorm_one_of_unitary_svd hM hσ]
  calc ‖∑ i : n, (σ i : 𝕜) * W i i‖
      ≤ ∑ i : n, ‖(σ i : 𝕜) * W i i‖ := norm_sum_le _ _
    _ = ∑ i : n, σ i * ‖W i i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hσ i)]
    _ ≤ ∑ i : n, σ i * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_entry_le_one_of_l2_opNorm_le_one hW i i) (hσ i)
    _ = ∑ i : n, σ i := by simp

/-- **Contraction trace duality bound (real part, `Mᴴ * Ω` form)**: for any `M Ω : Matrix n n 𝕜`
with `‖Ω‖ ≤ 1`, `RCLike.re (Mᴴ * Ω).trace ≤ schattenNorm 1 M`. -/
theorem re_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one
    (M : Matrix n n 𝕜) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1) :
    RCLike.re (Mᴴ * Ω).trace ≤ schattenNorm 1 M :=
  (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans <|
    norm_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one M hΩ

/-- **Contraction trace duality bound (norm, `Ω * M` form)**: for any `M Ω : Matrix n n 𝕜` with
`‖Ω‖ ≤ 1`, `‖(Ω * M).trace‖ ≤ schattenNorm 1 M`. -/
theorem norm_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one
    (M : Matrix n n 𝕜) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1) :
    ‖(Ω * M).trace‖ ≤ schattenNorm 1 M := by
  have htr : (Ω * M).trace = ((Mᴴ)ᴴ * Ω).trace := by
    rw [trace_mul_comm Ω M, conjTranspose_conjTranspose]
  rw [htr, ← schattenNorm_conjTranspose zero_lt_one M]
  exact norm_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one Mᴴ hΩ

/-- **Contraction trace duality bound (real part, `Ω * M` form)**: for any `M Ω : Matrix n n 𝕜`
with `‖Ω‖ ≤ 1`, `RCLike.re (Ω * M).trace ≤ schattenNorm 1 M`. -/
theorem re_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one
    (M : Matrix n n 𝕜) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1) :
    RCLike.re (Ω * M).trace ≤ schattenNorm 1 M :=
  (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans <|
    norm_trace_mul_le_schattenNorm_one_of_l2_opNorm_le_one M hΩ

/-- **Variational Schatten-1 trace duality (`Mᴴ * Ω` form)**: the maximum of
`Ω ↦ RCLike.re (Mᴴ * Ω).trace` over the contraction ball `{Ω : Matrix n n 𝕜 | ‖Ω‖ ≤ 1}` is
`schattenNorm 1 M`. -/
theorem isGreatest_re_trace_conjTranspose_mul_contractions (M : Matrix n n 𝕜) :
    IsGreatest ((fun Ω : Matrix n n 𝕜 ↦ RCLike.re (Mᴴ * Ω).trace) ''
      {Ω : Matrix n n 𝕜 | ‖Ω‖ ≤ 1}) (schattenNorm 1 M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, V, σ, hσ, hM⟩ := exists_unitary_svd M
    exact ⟨((U * star V : unitaryGroup n 𝕜) : Matrix n n 𝕜),
      l2_opNorm_le_one_of_mem_unitaryGroup (U * star V).property,
      re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd hσ hM⟩
  · rintro _ ⟨Ω, hΩ, rfl⟩
    exact re_trace_conjTranspose_mul_le_schattenNorm_one_of_l2_opNorm_le_one M hΩ

/-- **Variational Schatten-1 trace duality (`Ω * M` form)**: the maximum of
`Ω ↦ RCLike.re (Ω * M).trace` over the contraction ball `{Ω : Matrix n n 𝕜 | ‖Ω‖ ≤ 1}` is
`schattenNorm 1 M`. -/
theorem isGreatest_re_trace_mul_contractions (M : Matrix n n 𝕜) :
    IsGreatest ((fun Ω : Matrix n n 𝕜 ↦ RCLike.re (Ω * M).trace) ''
      {Ω : Matrix n n 𝕜 | ‖Ω‖ ≤ 1}) (schattenNorm 1 M) := by
  have heq : (fun Ω : Matrix n n 𝕜 ↦ RCLike.re (Ω * M).trace) =
      fun Ω : Matrix n n 𝕜 ↦ RCLike.re ((Mᴴ)ᴴ * Ω).trace := by
    funext Ω
    rw [trace_mul_comm Ω M, conjTranspose_conjTranspose]
  rw [heq, ← schattenNorm_conjTranspose zero_lt_one M]
  exact isGreatest_re_trace_conjTranspose_mul_contractions Mᴴ

/-- **SVD characterization of contraction trace maximizers**: given a unitary SVD
`M = U * diagonal σ * Vᴴ` (`σ ≥ 0`), a contraction `Ω` (`‖Ω‖ ≤ 1`) attains
`RCLike.re (Mᴴ * Ω).trace = schattenNorm 1 M` if and only if `(Uᴴ * Ω * V) i i = 1` for every
`i` with `0 < σ i`. -/
theorem re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd_of_l2_opNorm_le_one
    {M : Matrix n n 𝕜} {U V : unitaryGroup n 𝕜} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1) :
    RCLike.re (Mᴴ * Ω).trace = schattenNorm 1 M ↔
      ∀ i, 0 < σ i → ((U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)) i i = 1 := by
  let W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)
  have hW : ‖W‖ ≤ 1 :=
    (l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff Ω U V).mpr hΩ
  rw [trace_conjTranspose_mul_of_svd hM Ω, schattenNorm_one_of_unitary_svd hM hσ]
  have hre : RCLike.re (∑ i : n, (σ i : 𝕜) * W i i) = ∑ i : n, σ i * RCLike.re (W i i) := by
    simp only [map_sum, RCLike.re_ofReal_mul]
  rw [hre]
  constructor
  · intro hsum i hi
    have hzero : ∑ j : n, σ j * (1 - RCLike.re (W j j)) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, sub_self]
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ σ j * (1 - RCLike.re (W j j)) :=
      fun j _ ↦ mul_nonneg (hσ j) (sub_nonneg.mpr (re_diag_le_one_of_l2_opNorm_le_one hW j))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with h0 | h0
    · exact absurd h0 hi.ne'
    · exact (re_diag_eq_one_iff_eq_one_of_l2_opNorm_le_one hW i).mp (by linarith)
  · intro h1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hσ i) with hi0 | hi
    · simp [← hi0]
    · have hii : W i i = 1 := h1 i hi
      rw [hii, RCLike.one_re, mul_one]

/-- **Uniqueness of the contraction trace maximizer when invertible**: if `M.det ≠ 0` and
`M = U * diagonal σ * Vᴴ` (`σ ≥ 0`), then any contraction `Ω : Matrix n n 𝕜` (`‖Ω‖ ≤ 1`)
attaining `RCLike.re (Mᴴ * Ω).trace = schattenNorm 1 M` satisfies `Ω = U * Vᴴ`. -/
theorem eq_mul_conjTranspose_of_re_trace_conjTranspose_mul_eq_schattenNorm_one_of_det_ne_zero
    {M : Matrix n n 𝕜} {U V : unitaryGroup n 𝕜} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (V : Matrix n n 𝕜)ᴴ)
    (hdet : M.det ≠ 0) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1)
    (hmax : RCLike.re (Mᴴ * Ω).trace = schattenNorm 1 M) :
    Ω = (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := by
  have hpos (i : n) : 0 < σ i := by
    refine lt_of_le_of_ne (hσ i) fun h0 ↦ hdet ?_
    rw [hM, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [← h0]), mul_zero, zero_mul]
  let W : Matrix n n 𝕜 := (U : Matrix n n 𝕜)ᴴ * Ω * (V : Matrix n n 𝕜)
  have hW : ‖W‖ ≤ 1 :=
    (l2_opNorm_unitary_conjTranspose_mul_mul_unitary_le_one_iff Ω U V).mpr hΩ
  have hdiag : ∀ i, W i i = 1 := fun i ↦
    (re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd_of_l2_opNorm_le_one hσ hM hΩ).mp
      hmax i (hpos i)
  have hW1 : W = 1 := eq_one_of_forall_diag_eq_one_of_l2_opNorm_le_one hW hdiag
  have hUUh : (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.property
  have hVVh : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  calc Ω
      = ((U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ) * Ω *
          ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) := by
        rw [hUUh, hVVh, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix n n 𝕜) * W * (V : Matrix n n 𝕜)ᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ := by rw [hW1, Matrix.mul_one]

/-- **Unitary polar decomposition**: every square matrix `M : Matrix n n 𝕜` admits a unitary
polar factor `V : unitaryGroup n 𝕜` satisfying `M = V * CFC.abs M`, `M = CFC.abs Mᴴ * V`,
`Vᴴ * M = CFC.abs M`, and `RCLike.re (Vᴴ * M).trace = schattenNorm 1 M`. -/
theorem exists_unitary_polar_factor (M : Matrix n n 𝕜) :
    ∃ V : unitaryGroup n 𝕜,
      M = (V : Matrix n n 𝕜) * CFC.abs M ∧
        M = CFC.abs Mᴴ * (V : Matrix n n 𝕜) ∧
        (V : Matrix n n 𝕜)ᴴ * M = CFC.abs M ∧
        RCLike.re ((V : Matrix n n 𝕜)ᴴ * M).trace = schattenNorm 1 M := by
  obtain ⟨U, W, σ, hσ, hM⟩ := exists_unitary_svd M
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hD_psd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (hσ i)
  have hDh : Dᴴ = D := hD_psd.isHermitian.eq
  have hUhU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hWhW : (W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp W.property
  let P : Matrix n n 𝕜 := (W : Matrix n n 𝕜) * D * (W : Matrix n n 𝕜)ᴴ
  let Q : Matrix n n 𝕜 := (U : Matrix n n 𝕜) * D * (U : Matrix n n 𝕜)ᴴ
  have hP_psd : P.PosSemidef := hD_psd.mul_mul_conjTranspose_same (W : Matrix n n 𝕜)
  have hQ_psd : Q.PosSemidef := hD_psd.mul_mul_conjTranspose_same (U : Matrix n n 𝕜)
  have hPP : P * P = Mᴴ * M := by
    calc P * P = (W : Matrix n n 𝕜) * D * ((W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜)) * D *
          (W : Matrix n n 𝕜)ᴴ := by simp only [P, Matrix.mul_assoc]
      _ = (W : Matrix n n 𝕜) * D * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) * D *
          (W : Matrix n n 𝕜)ᴴ := by rw [hWhW, hUhU]
      _ = Mᴴ * M := by
          rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDh]
          simp only [D, Matrix.mul_assoc]
  have hQQ : Q * Q = M * Mᴴ := by
    calc Q * Q = (U : Matrix n n 𝕜) * D * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) * D *
          (U : Matrix n n 𝕜)ᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = (U : Matrix n n 𝕜) * D * ((W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜)) * D *
          (U : Matrix n n 𝕜)ᴴ := by rw [hUhU, hWhW]
      _ = M * Mᴴ := by
          rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDh]
          simp only [D, Matrix.mul_assoc]
  have hAbsM : CFC.abs M = P :=
    (CFC.mul_self_eq_mul_self_iff (CFC.abs M) P (CFC.abs_nonneg M) hP_psd.nonneg).mp
      (by rw [Matrix.abs_mul_self, hPP])
  have hAbsMh : CFC.abs Mᴴ = Q :=
    (CFC.mul_self_eq_mul_self_iff (CFC.abs Mᴴ) Q (CFC.abs_nonneg Mᴴ) hQ_psd.nonneg).mp
      (by rw [Matrix.abs_mul_self, conjTranspose_conjTranspose, hQQ])
  let V : unitaryGroup n 𝕜 := U * star W
  have hV_coe : (V : Matrix n n 𝕜) = (U : Matrix n n 𝕜) * (W : Matrix n n 𝕜)ᴴ := rfl
  have hVh_coe : (V : Matrix n n 𝕜)ᴴ = (W : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ := by
    rw [hV_coe, conjTranspose_mul, conjTranspose_conjTranspose]
  have hV_left : (V : Matrix n n 𝕜) * CFC.abs M = M := by
    calc (V : Matrix n n 𝕜) * CFC.abs M
        = (U : Matrix n n 𝕜) * ((W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜)) * D *
            (W : Matrix n n 𝕜)ᴴ := by
          rw [hV_coe, hAbsM]; simp only [P, Matrix.mul_assoc]
      _ = M := by rw [hWhW, Matrix.mul_one, hM]
  have hV_right : CFC.abs Mᴴ * (V : Matrix n n 𝕜) = M := by
    calc CFC.abs Mᴴ * (V : Matrix n n 𝕜)
        = (U : Matrix n n 𝕜) * D * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
            (W : Matrix n n 𝕜)ᴴ := by
          rw [hV_coe, hAbsMh]; simp only [Q, Matrix.mul_assoc]
      _ = M := by rw [hUhU, Matrix.mul_one, hM]
  have hVhM : (V : Matrix n n 𝕜)ᴴ * M = CFC.abs M := by
    calc (V : Matrix n n 𝕜)ᴴ * M
        = (W : Matrix n n 𝕜) * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) * D *
            (W : Matrix n n 𝕜)ᴴ := by
          rw [hVh_coe, hM]; simp only [D, Matrix.mul_assoc]
      _ = CFC.abs M := by rw [hUhU, Matrix.mul_one, hAbsM]
  refine ⟨V, hV_left.symm, hV_right.symm, hVhM, ?_⟩
  rw [hVhM, re_trace_abs_eq_schattenNorm_one]

/-- **Invertible polar-factor characterization of contraction trace maximizers**: if `M.det ≠ 0`,
`V : unitaryGroup n 𝕜` is a polar factor `M = V * CFC.abs M`, and `Ω : Matrix n n 𝕜` is a
contraction (`‖Ω‖ ≤ 1`) attaining `RCLike.re (Ω * M).trace = schattenNorm 1 M`, then
`Ω = Vᴴ`, `Ω * M = CFC.abs M`, `Mᴴ * Ωᴴ = CFC.abs M`, and `Ω = CFC.abs M * M⁻¹`. -/
theorem eq_conjTranspose_polar_of_re_trace_mul_eq_schattenNorm_one_of_det_ne_zero
    {M : Matrix n n 𝕜} (hdet : M.det ≠ 0) (V : unitaryGroup n 𝕜)
    (hM : M = (V : Matrix n n 𝕜) * CFC.abs M) {Ω : Matrix n n 𝕜} (hΩ : ‖Ω‖ ≤ 1)
    (hmax : RCLike.re (Ω * M).trace = schattenNorm 1 M) :
    Ω = (V : Matrix n n 𝕜)ᴴ ∧ Ω * M = CFC.abs M ∧ Mᴴ * Ωᴴ = CFC.abs M ∧
      Ω = CFC.abs M * M⁻¹ := by
  have hdet_abs : (CFC.abs M).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hM, det_mul, h0, mul_zero]
  have hschatten : schattenNorm 1 M = schattenNorm 1 (CFC.abs M) := by
    nth_rw 1 [hM]
    rw [schattenNorm_unitary_mul]
  obtain ⟨W₁, W₂, σ, hσ, hAbs⟩ := exists_unitary_svd (CFC.abs M)
  have h1_norm : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 :=
    l2_opNorm_le_one_of_mem_unitaryGroup (1 : unitaryGroup n 𝕜).property
  have h1_tr : RCLike.re ((CFC.abs M)ᴴ * 1).trace = schattenNorm 1 (CFC.abs M) := by
    rw [Matrix.mul_one, (isHermitian_abs M).eq, re_trace_abs_eq_schattenNorm_one, hschatten]
  have hW12 : (1 : Matrix n n 𝕜) = (W₁ : Matrix n n 𝕜) * (W₂ : Matrix n n 𝕜)ᴴ :=
    eq_mul_conjTranspose_of_re_trace_conjTranspose_mul_eq_schattenNorm_one_of_det_ne_zero
      hσ hAbs hdet_abs h1_norm h1_tr
  have hΩV_norm : ‖Ω * (V : Matrix n n 𝕜)‖ ≤ 1 := l2_opNorm_mul_unitary_le_one hΩ V
  have hΩV_tr :
      RCLike.re ((CFC.abs M)ᴴ * (Ω * (V : Matrix n n 𝕜))).trace = schattenNorm 1 (CFC.abs M) := by
    have htr : ((CFC.abs M)ᴴ * (Ω * (V : Matrix n n 𝕜))).trace = (Ω * M).trace := by
      calc ((CFC.abs M)ᴴ * (Ω * (V : Matrix n n 𝕜))).trace
          = (CFC.abs M * (Ω * (V : Matrix n n 𝕜))).trace := by rw [(isHermitian_abs M).eq]
        _ = (Ω * (V : Matrix n n 𝕜) * CFC.abs M).trace := by
            rw [trace_mul_comm (CFC.abs M) (Ω * (V : Matrix n n 𝕜)), Matrix.mul_assoc]
        _ = (Ω * M).trace := by rw [Matrix.mul_assoc Ω (V : Matrix n n 𝕜), ← hM]
    rw [htr, hmax, hschatten]
  have hΩV_eq : Ω * (V : Matrix n n 𝕜) = (W₁ : Matrix n n 𝕜) * (W₂ : Matrix n n 𝕜)ᴴ :=
    eq_mul_conjTranspose_of_re_trace_conjTranspose_mul_eq_schattenNorm_one_of_det_ne_zero
      hσ hAbs hdet_abs hΩV_norm hΩV_tr
  have hΩV_one : Ω * (V : Matrix n n 𝕜) = 1 := hΩV_eq.trans hW12.symm
  have hVVh : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.property
  have hVhV : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
  have hΩ_eq : Ω = (V : Matrix n n 𝕜)ᴴ := by
    calc Ω = Ω * ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ) := by rw [hVVh, Matrix.mul_one]
      _ = (Ω * (V : Matrix n n 𝕜)) * (V : Matrix n n 𝕜)ᴴ := by rw [Matrix.mul_assoc]
      _ = (V : Matrix n n 𝕜)ᴴ := by rw [hΩV_one, Matrix.one_mul]
  have hΩM : Ω * M = CFC.abs M := by
    calc Ω * M = (V : Matrix n n 𝕜)ᴴ * ((V : Matrix n n 𝕜) * CFC.abs M) := by rw [hΩ_eq, ← hM]
      _ = ((V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)) * CFC.abs M := by rw [Matrix.mul_assoc]
      _ = CFC.abs M := by rw [hVhV, Matrix.one_mul]
  have hMhΩh : Mᴴ * Ωᴴ = CFC.abs M := by
    calc Mᴴ * Ωᴴ = (Ω * M)ᴴ := by rw [conjTranspose_mul]
      _ = (CFC.abs M)ᴴ := by rw [hΩM]
      _ = CFC.abs M := (isHermitian_abs M).eq
  have hΩinv : Ω = CFC.abs M * M⁻¹ := by
    calc Ω = Ω * (M * M⁻¹) := by
          rw [mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
      _ = (Ω * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = CFC.abs M * M⁻¹ := by rw [hΩM]
  exact ⟨hΩ_eq, hΩM, hMhΩh, hΩinv⟩

/-- For an invertible matrix `M : Matrix n n 𝕜` (`M.det ≠ 0`), any unitary polar factor
`V : unitaryGroup n 𝕜` with `M = V * CFC.abs M` satisfies `(V : Matrix n n 𝕜) = M * (CFC.abs M)⁻¹`.
-/
theorem unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero {M : Matrix n n 𝕜}
    (hdet : M.det ≠ 0) {V : unitaryGroup n 𝕜} (hM : M = (V : Matrix n n 𝕜) * CFC.abs M) :
    (V : Matrix n n 𝕜) = M * (CFC.abs M)⁻¹ := by
  have hdet_abs : (CFC.abs M).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hM, det_mul, h0, mul_zero]
  calc (V : Matrix n n 𝕜)
      = (V : Matrix n n 𝕜) * (CFC.abs M * (CFC.abs M)⁻¹) := by
        rw [mul_nonsing_inv (CFC.abs M) (isUnit_iff_ne_zero.mpr hdet_abs), Matrix.mul_one]
    _ = ((V : Matrix n n 𝕜) * CFC.abs M) * (CFC.abs M)⁻¹ := by rw [Matrix.mul_assoc]
    _ = M * (CFC.abs M)⁻¹ := by rw [← hM]

/-- **Uniqueness of the unitary polar factor when invertible**: if `M.det ≠ 0` and
`M = V₁ * CFC.abs M = V₂ * CFC.abs M`, then `V₁ = V₂`. -/
theorem unitary_polar_factor_unique_of_det_ne_zero {M : Matrix n n 𝕜} (hdet : M.det ≠ 0)
    {V₁ V₂ : unitaryGroup n 𝕜} (h₁ : M = (V₁ : Matrix n n 𝕜) * CFC.abs M)
    (h₂ : M = (V₂ : Matrix n n 𝕜) * CFC.abs M) : V₁ = V₂ := by
  ext i j
  have heq : (V₁ : Matrix n n 𝕜) = (V₂ : Matrix n n 𝕜) :=
    (unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero hdet h₁).trans
      (unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero hdet h₂).symm
  exact congrFun (congrFun heq i) j

end ContractionTraceDuality

/-! ### 3. Rectangular Block-PSD Contraction Factorization -/

section BlockContraction

/-- **Rectangular block-PSD contraction factorization**: if `L : Matrix m n 𝕜`, `M : Matrix p q 𝕜`,
and `C : Matrix m p 𝕜` satisfy `(fromBlocks (L * Lᴴ) C Cᴴ (M * Mᴴ)).PosSemidef`, then there exists
an `ℓ²` contraction `P : Matrix n q 𝕜` (`‖P‖ ≤ 1`) such that `C = L * P * Mᴴ`. -/
theorem exists_l2_opNorm_le_one_of_posSemidef_fromBlocks_conjTranspose_mul_self
    {𝕜 m n p q : Type*} [RCLike 𝕜] [Finite m] [Fintype n] [Finite p] [Fintype q]
    [DecidableEq q] (L : Matrix m n 𝕜) (M : Matrix p q 𝕜) {C : Matrix m p 𝕜}
    (h : (fromBlocks (L * Lᴴ) C Cᴴ (M * Mᴴ)).PosSemidef) :
    ∃ P : Matrix n q 𝕜, ‖P‖ ≤ 1 ∧ C = L * P * Mᴴ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite p
  classical
  set A : Matrix m m 𝕜 := L * Lᴴ
  set B : Matrix p p 𝕜 := M * Mᴴ
  set Ai : Matrix m m 𝕜 := A.hermitianPseudoInverse
  set Bi : Matrix p p 𝕜 := B.hermitianPseudoInverse
  have hAih : Aiᴴ = Ai := (isHermitian_hermitianPseudoInverse A).eq
  have hBih : Biᴴ = Bi := (isHermitian_hermitianPseudoInverse B).eq
  have hpenA : Ai * A * Ai = Ai := hermitianPseudoInverse_mul_self_mul A
  have hpenB : Bi * B * Bi = Bi := hermitianPseudoInverse_mul_self_mul B
  have h11 := posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁.mp h
  have h22 := posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂.mp h
  have hAC : A * Ai * C = C := by
    simpa only [hermitianRangeProj_def, Ai] using hermitianRangeProj_mul_eq_self_iff.mpr h11.2.1
  have hCB : C * Bi * B = C := by
    have hproj : C * B.hermitianRangeProj = C := mul_hermitianRangeProj_eq_self_iff.mpr h22.2.1
    simpa only [hermitianRangeProj_def, (commute_hermitianPseudoInverse B).eq, Matrix.mul_assoc]
      using hproj
  have hschur : (B - Cᴴ * Ai * C).PosSemidef := h11.2.2
  let P : Matrix n q 𝕜 := Lᴴ * Ai * C * Bi * M
  refine ⟨P, ?_, ?_⟩
  · rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    set Q : Matrix q q 𝕜 := Mᴴ * Bi * M
    have hQh : Qᴴ = Q := by
      simp [Q, conjTranspose_mul, hBih, Matrix.mul_assoc]
    have hQq : Q * Q = Q := by
      calc Q * Q = Mᴴ * (Bi * B * Bi) * M := by simp only [Q, B, Matrix.mul_assoc]
        _ = Q := by rw [hpenB]
    have hproj : (1 - Q).PosSemidef := by
      have heq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
        rw [conjTranspose_sub, conjTranspose_one, hQh, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hQq]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
      rw [← heq]
      exact posSemidef_conjTranspose_mul_self (1 - Q)
    have hPhP : Pᴴ * P = Mᴴ * Bi * Cᴴ * Ai * C * Bi * M := by
      have hPh : Pᴴ = Mᴴ * Bi * Cᴴ * Ai * L := by
        simp [P, conjTranspose_mul, hAih, hBih, Matrix.mul_assoc]
      calc Pᴴ * P = Mᴴ * Bi * Cᴴ * (Ai * A * Ai) * C * Bi * M := by
            rw [hPh]
            simp only [P, A, Matrix.mul_assoc]
        _ = Mᴴ * Bi * Cᴴ * Ai * C * Bi * M := by rw [hpenA]
    have hconj : (Q - Pᴴ * P).PosSemidef := by
      have hQ_eq : (Mᴴ * Bi) * B * (Bi * M) = Q := by
        calc (Mᴴ * Bi) * B * (Bi * M) = Mᴴ * (Bi * B * Bi) * M := by
              simp only [Matrix.mul_assoc]
          _ = Q := by rw [hpenB]
      have heq : (Mᴴ * Bi) * (B - Cᴴ * Ai * C) * (Mᴴ * Bi)ᴴ = Q - Pᴴ * P := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hBih, Matrix.mul_sub, Matrix.sub_mul,
          hPhP, hQ_eq]
        simp only [Matrix.mul_assoc]
      rw [← heq]
      exact hschur.mul_mul_conjTranspose_same (Mᴴ * Bi)
    rw [show (1 : Matrix q q 𝕜) - Pᴴ * P = (1 - Q) + (Q - Pᴴ * P) by abel]
    exact hproj.add hconj
  · calc C = (A * Ai * C) * (Bi * B) := by rw [hAC]; simpa only [Matrix.mul_assoc] using hCB.symm
      _ = L * P * Mᴴ := by simp only [A, B, P, Matrix.mul_assoc]

section BlockSqrt

attribute [local instance] Classical.decEq

/-- **Block-PSD square-root contraction equivalence**: for `P : Matrix m m 𝕜`, `Q : Matrix n n 𝕜`,
and `X : Matrix m n 𝕜`, `(fromBlocks P X Xᴴ Q).PosSemidef` holds if and only if `P.PosSemidef`,
`Q.PosSemidef`, and `X = CFC.sqrt P * U * CFC.sqrt Q` for some contraction `U : Matrix m n 𝕜`
(`‖U‖ ≤ 1`). -/
theorem posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m m 𝕜) (Q : Matrix n n 𝕜) (X : Matrix m n 𝕜) :
    (fromBlocks P X Xᴴ Q).PosSemidef ↔
      P.PosSemidef ∧ Q.PosSemidef ∧
        ∃ U : Matrix m n 𝕜, ‖U‖ ≤ 1 ∧ X = CFC.sqrt P * U * CFC.sqrt Q := by
  classical
  constructor
  · intro h
    have hP : P.PosSemidef := by
      convert h.submatrix Sum.inl using 1
      ext i j; simp
    have hQ : Q.PosSemidef := by
      convert h.submatrix Sum.inr using 1
      ext i j; simp
    have hP_sqrt_h : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
    have hQ_sqrt_h : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq
    have hP_sq : CFC.sqrt P * (CFC.sqrt P)ᴴ = P := by
      rw [hP_sqrt_h, CFC.sqrt_mul_sqrt_self P hP.nonneg]
    have hQ_sq : CFC.sqrt Q * (CFC.sqrt Q)ᴴ = Q := by
      rw [hQ_sqrt_h, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    have h' : (fromBlocks (CFC.sqrt P * (CFC.sqrt P)ᴴ) X Xᴴ
        (CFC.sqrt Q * (CFC.sqrt Q)ᴴ)).PosSemidef := by
      rwa [hP_sq, hQ_sq]
    obtain ⟨U, hU, hX⟩ :=
      exists_l2_opNorm_le_one_of_posSemidef_fromBlocks_conjTranspose_mul_self
        (CFC.sqrt P) (CFC.sqrt Q) h'
    exact ⟨hP, hQ, U, hU, by simpa only [hQ_sqrt_h] using hX⟩
  · rintro ⟨hP, hQ, U, hU, rfl⟩
    have hblk : (fromBlocks (1 : Matrix m m 𝕜) U Uᴴ (1 : Matrix n n 𝕜)).PosSemidef :=
      (posSemidef_fromBlocks_one_conjTranspose_iff_l2_opNorm_le_one U).mpr hU
    let S : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q)
    have hP_sqrt_h : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
    have hQ_sqrt_h : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq
    have hS_conj : S * fromBlocks (1 : Matrix m m 𝕜) U Uᴴ (1 : Matrix n n 𝕜) * Sᴴ =
        fromBlocks P (CFC.sqrt P * U * CFC.sqrt Q) (CFC.sqrt P * U * CFC.sqrt Q)ᴴ Q := by
      simp only [S, fromBlocks_conjTranspose, conjTranspose_zero, hP_sqrt_h, hQ_sqrt_h,
        fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, CFC.sqrt_mul_sqrt_self P hP.nonneg,
        CFC.sqrt_mul_sqrt_self Q hQ.nonneg, conjTranspose_mul, Matrix.mul_assoc]
    rw [← hS_conj]
    exact hblk.mul_mul_conjTranspose_same S

end BlockSqrt

end BlockContraction

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

open scoped Matrix.Norms.Frobenius in
private lemma l2_opNorm_le_frobenius_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ) :
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm U ≤ ‖U‖ :=
  l2_opNorm_le_frobeniusNorm U

/-- **Invertible complex polar-maximizer uniqueness witness on `Fin 2`**: for
`M = diagonal ![2, 3 * I]` and `V = diagonal ![1, I] ∈ unitaryGroup (Fin 2) ℂ`, `M.det ≠ 0`,
`M = V * CFC.abs M` with `CFC.abs M = diagonal ![2, 3]`, `schattenNorm 1 M = 5`, and every
contraction `Ω : Matrix (Fin 2) (Fin 2) ℂ` (`‖Ω‖ ≤ 1`) attains `RCLike.re (Ω * M).trace = 5` if
and only if `Ω = Vᴴ = CFC.abs M * M⁻¹`. -/
theorem contraction_trace_maximizer_unique_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 3 * Complex.I]
    let V₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
    V₀ ∈ unitaryGroup (Fin 2) ℂ ∧ M.det ≠ 0 ∧
      CFC.abs M = diagonal ![2, 3] ∧ M = V₀ * CFC.abs M ∧
      schattenNorm 1 M = 5 ∧ V₀ = M * (CFC.abs M)⁻¹ ∧
      ∀ Ω : Matrix (Fin 2) (Fin 2) ℂ, ‖Ω‖ ≤ 1 →
        (RCLike.re (Ω * M).trace = 5 ↔ Ω = V₀ᴴ ∧ Ω = CFC.abs M * M⁻¹) := by
  intro M V₀
  have hV₀_mem : V₀ ∈ unitaryGroup (Fin 2) ℂ := by
    change diagonal ![1, Complex.I] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i; fin_cases i
    · simp
    · simp [Unitary.mem_iff]
  let V : unitaryGroup (Fin 2) ℂ := ⟨V₀, hV₀_mem⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 3]
  have hA_psd : A.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hAA : A * A = Mᴴ * M := by
    dsimp only [A, M]
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · simp
    · simp; ring_nf; norm_num [Complex.I_sq]
  have hAbs : CFC.abs M = A :=
    (CFC.mul_self_eq_mul_self_iff (CFC.abs M) A (CFC.abs_nonneg M) hA_psd.nonneg).mp
      (by rw [Matrix.abs_mul_self, hAA])
  have hM_eq : M = (V : Matrix (Fin 2) (Fin 2) ℂ) * CFC.abs M := by
    rw [hAbs]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, V, V₀, A, diagonal, Matrix.mul_apply]; ring
  have hdet : M.det ≠ 0 := by
    simp only [M, det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.I_ne_zero]
  have hS : schattenNorm 1 M = 5 := by
    rw [← re_trace_abs_eq_schattenNorm_one, hAbs]
    simp [A, trace, Fin.sum_univ_two]
    norm_num
  have hV_inv := unitary_polar_factor_eq_mul_abs_inv_of_det_ne_zero hdet hM_eq
  refine ⟨hV₀_mem, hdet, hAbs, hM_eq, hS, hV_inv, fun Ω hΩ ↦ ⟨fun htr ↦ ?_, ?_⟩⟩
  · have hres := eq_conjTranspose_polar_of_re_trace_mul_eq_schattenNorm_one_of_det_ne_zero
      hdet V hM_eq hΩ (htr.trans hS.symm)
    exact ⟨hres.1, hres.2.2.2⟩
  · rintro ⟨rfl, -⟩
    have hVhV : (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.property
    have hV₀_coe : V₀ = (V : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hV₀_coe, hM_eq, ← Matrix.mul_assoc, hVhV, Matrix.one_mul,
      re_trace_abs_eq_schattenNorm_one, hS]

/-- **Rank-1 singular contraction maximizer separation witness on `Fin 2`**: for
`M = diagonal ![2 * I, 0]`, `schattenNorm 1 M = 2`, the non-unitary contraction
`Ω₁ = diagonal ![I, 1 / 2]` (`‖Ω₁‖ ≤ 1`, `Ω₁ ∉ unitaryGroup (Fin 2) ℂ`, `‖Ω₁ 1 1‖ < 1`) and the
unitary matrix `Ω₂ = diagonal ![I, 1] ∈ unitaryGroup (Fin 2) ℂ` are distinct maximizers of
`RCLike.re (Mᴴ * Ω).trace`; additionally, at `M = 0`, the strict contraction `0` (`‖0‖ < 1`)
attains the trace bound. -/
theorem rank_one_contraction_trace_maximizer_nonunique_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, 0]
    let Ω₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, (1 / 2 : ℂ)]
    let Ω₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 1]
    M.det = 0 ∧ schattenNorm 1 M = 2 ∧
      ‖Ω₁‖ ≤ 1 ∧ Ω₁ ∉ unitaryGroup (Fin 2) ℂ ∧ ‖Ω₁ 1 1‖ < 1 ∧
      Ω₂ ∈ unitaryGroup (Fin 2) ℂ ∧ Ω₁ ≠ Ω₂ ∧
      RCLike.re (Mᴴ * Ω₁).trace = schattenNorm 1 M ∧
      RCLike.re (Mᴴ * Ω₂).trace = schattenNorm 1 M ∧
      (‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ < 1 ∧
        RCLike.re ((0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 0).trace =
          schattenNorm 1 (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro M Ω₁ Ω₂
  let U : unitaryGroup (Fin 2) ℂ := ⟨Ω₂, by
    change diagonal ![Complex.I, 1] ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)
    rw [diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i; fin_cases i
    · simp [Unitary.mem_iff]
    · simp⟩
  let σ : Fin 2 → ℝ := ![2, 0]
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hSVD : M = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      diagonal (fun i ↦ (σ i : ℂ)) * (1 : unitaryGroup (Fin 2) ℂ)ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, U, Ω₂, σ, diagonal, Matrix.mul_apply]; ring
  have hS : schattenNorm 1 M = 2 := by
    rw [schattenNorm_one_of_unitary_svd hSVD hσ, Fin.sum_univ_two]
    change (2 : ℝ) + 0 = 2
    norm_num
  have hΩ₁_norm : ‖Ω₁‖ ≤ 1 := by
    rw [show Ω₁ = diagonal ![Complex.I, (1 / 2 : ℂ)] from rfl, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hΩ₁_not : Ω₁ ∉ unitaryGroup (Fin 2) ℂ := by
    intro hmem
    have h11 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hmem) 1) 1
    simp [Ω₁, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h11
    norm_num at h11
  have hΩ₁_11 : ‖Ω₁ 1 1‖ < 1 := by simp [Ω₁]; norm_num
  have hne : Ω₁ ≠ Ω₂ := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [Ω₁, Ω₂] at h11
  have htr₁ : RCLike.re (Mᴴ * Ω₁).trace = schattenNorm 1 M := by
    rw [hS]
    simp [M, Ω₁, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal,
      Fin.sum_univ_two, Complex.conj_I]
  have htr₂ : RCLike.re (Mᴴ * Ω₂).trace = schattenNorm 1 M := by
    rw [hS]
    simp [M, Ω₂, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal,
      Fin.sum_univ_two, Complex.conj_I]
  refine ⟨by simp [M, det_diagonal], hS, hΩ₁_norm, hΩ₁_not, hΩ₁_11, U.property, hne, htr₁, htr₂,
    by simp⟩

/-- **Singular-pivot complex block-PSD contraction witness on `Fin 2`**: for
`P = diagonal ![1, 0]` (`P.det = 0`), `Q = diagonal ![4, 9]`, and
`X = Matrix.of ![![1, (3 / 2) * I], ![0, 0]]`, we have `(fromBlocks P X Xᴴ Q).PosSemidef` via the
strict contraction `U = Matrix.of ![![1 / 2, (1 / 2) * I], ![0, 0]]` (`‖U‖ < 1`), whereas
perturbing the zero row to `X' = Matrix.of ![![1, (3 / 2) * I], ![1, 0]]` breaks positive
semidefiniteness. -/
private theorem block_posSemidef_contraction_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![4, 9]
    let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 2, (1 / 2) * Complex.I], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (3 / 2) * Complex.I], ![0, 0]]
    let X' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, (3 / 2) * Complex.I], ![1, 0]]
    P.PosSemidef ∧ Q.PosSemidef ∧ P.det = 0 ∧ X ≠ 0 ∧
      ‖U‖ < 1 ∧ X = CFC.sqrt P * U * CFC.sqrt Q ∧
      (fromBlocks P X Xᴴ Q).PosSemidef ∧ ¬ (fromBlocks P X' X'ᴴ Q).PosSemidef := by
  intro P Q U X X'
  have hP : P.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  have hQ : Q.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hP_sq : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, diagonal, Matrix.mul_apply]
  have hsqrtP : CFC.sqrt P = P :=
    CFC.sqrt_unique hP_sq hP.nonneg
  let R : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 3]
  have hR_psd : R.PosSemidef := by
    refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hR_sq : R * R = Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Q, diagonal, Matrix.mul_apply] <;> norm_num
  have hsqrtQ : CFC.sqrt Q = R :=
    CFC.sqrt_unique hR_sq hR_psd.nonneg
  have hU_lt : ‖U‖ < 1 := by
    open scoped Matrix.Norms.Frobenius in
    have hF_sq : ‖U‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
      simp [U, trace, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
      norm_num
    have hF_lt : ‖U‖ < 1 := by
      nlinarith [norm_nonneg U]
    exact (l2_opNorm_le_frobenius_fin_two U).trans_lt hF_lt
  have hX_eq : X = CFC.sqrt P * U * CFC.sqrt Q := by
    rw [hsqrtP, hsqrtQ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, P, U, R, diagonal, Matrix.mul_apply]; ring_nf
  have hX_ne : X ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X] at h00
  have hpsd : (fromBlocks P X Xᴴ Q).PosSemidef :=
    (posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one P Q X).mpr
      ⟨hP, hQ, U, hU_lt.le, hX_eq⟩
  have hnot : ¬ (fromBlocks P X' X'ᴴ Q).PosSemidef := by
    intro hbad
    obtain ⟨_, _, U', _, hX'⟩ :=
      (posSemidef_fromBlocks_iff_exists_l2_opNorm_le_one P Q X').mp hbad
    have h10 := congrFun (congrFun hX' 1) 0
    rw [hsqrtP, hsqrtQ] at h10
    simp [X', P, R, Matrix.mul_apply, diagonal] at h10
  refine ⟨hP, hQ, by simp [P, det_diagonal], hX_ne, hU_lt, hX_eq, hpsd, hnot⟩

end FinTwoWitnesses

end PaperLib.Matrix

end
