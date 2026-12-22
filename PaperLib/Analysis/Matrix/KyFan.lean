module

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.KyFan

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ky Fan Maximum Principle for Real Symmetric Matrices

Ky Fan's variational maximum principle for the sum of the $k$ largest eigenvalues of a real
symmetric (`Matrix.IsHermitian`) matrix over `Matrix.stiefelMatrixSet`, together with the full
equality characterization via invariant column subspaces (`Matrix.colSubmodule`) and eigenvalue
matching, the rank-one Rayleigh quotient specialization, and explicit three-dimensional
attainment, strict inequality, and non-invariance witnesses.

## Main declarations

* Column subspace and symmetric compression: `Matrix.colSubmodule`, `Matrix.colSubmodule_def`,
  `Matrix.colSubmodule_eq_range_toEuclideanLin`, `Matrix.colSubmodule_eq_span`,
  `Matrix.mem_colSubmodule_iff`, `Matrix.mem_colSubmodule_iff_toEuclideanLin`,
  `Matrix.col_mem_colSubmodule`, `Matrix.IsHermitian.transpose_mul_mul`.
* Ky Fan maximum principle: `Matrix.IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀`,
  `Matrix.IsHermitian.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.trace_transpose_mul_eq_sum_eigenvalues₀_iff`,
  `Matrix.IsHermitian.mul_eq_mul_transpose_mul_of_trace_eq`.
* Rank-one specialization: `Matrix.IsHermitian.dotProduct_mulVec_le_eigenvalues₀_zero`,
  `Matrix.IsHermitian.dotProduct_mulVec_eq_eigenvalues₀_zero_iff`.
* Three-dimensional witnesses: `Matrix.kyFan_finThree_attainment_witness`,
  `Matrix.kyFan_finThree_invariant_strict_witness`,
  `Matrix.kyFan_finThree_tilted_noninvariant_witness`.

## References

* Hitesh Kumar, Bojan Mohar, Seyed Ahmad Mojallal, Shivaramakrishna Pragada, *Stability of
  maximal relative projection constants*, arXiv:2609.03200 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Column subspace and symmetric compression -/

section ColSubmodule

/-- The column subspace of `U : Matrix ι κ ℝ` in `EuclideanSpace ℝ ι`, defined as the range of
the Euclidean linear map induced by `U`. -/
def colSubmodule {ι κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  LinearMap.range ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
    U.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap)

/-- Definitional expansion of `Matrix.colSubmodule`. -/
theorem colSubmodule_def {ι κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ) :
    colSubmodule U = LinearMap.range ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
      U.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap) := rfl

/-- With `[DecidableEq κ]`, `Matrix.colSubmodule U` equals `LinearMap.range U.toEuclideanLin`. -/
theorem colSubmodule_eq_range_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℝ) :
    colSubmodule U = LinearMap.range U.toEuclideanLin := rfl

/-- Membership criterion for `Matrix.colSubmodule`. -/
@[simp, grind =]
theorem mem_colSubmodule_iff {ι κ : Type*} [Fintype κ] {U : Matrix ι κ ℝ}
    {v : EuclideanSpace ℝ ι} :
    v ∈ colSubmodule U ↔ ∃ c : κ → ℝ, WithLp.toLp 2 (U *ᵥ c) = v := by
  rw [colSubmodule_def, LinearMap.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.ofLp, hc⟩, fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, hc⟩⟩

/-- Membership criterion for `Matrix.colSubmodule` in terms of `Matrix.toEuclideanLin`. -/
theorem mem_colSubmodule_iff_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix ι κ ℝ} {v : EuclideanSpace ℝ ι} :
    v ∈ colSubmodule U ↔ ∃ c : EuclideanSpace ℝ κ, U.toEuclideanLin c = v := by
  rw [colSubmodule_eq_range_toEuclideanLin, LinearMap.mem_range]

/-- `Matrix.colSubmodule U` equals the span of the columns of `U` in `EuclideanSpace ℝ ι`. -/
theorem colSubmodule_eq_span {ι κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ) :
    colSubmodule U = Submodule.span ℝ (Set.range fun j : κ ↦ WithLp.toLp 2 (U.col j)) := by
  rw [colSubmodule_def, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range (WithLp.linearEquiv 2 ℝ (κ → ℝ)), Submodule.map_top,
    Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  rfl

/-- Every column of `U` belongs to `Matrix.colSubmodule U`. -/
theorem col_mem_colSubmodule {ι κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ) (j : κ) :
    WithLp.toLp 2 (U.col j) ∈ colSubmodule U := by
  rw [colSubmodule_eq_span]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Congruence by `U` preserves symmetry of a real square matrix `M`. -/
theorem IsHermitian.transpose_mul_mul {ι κ : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (U : Matrix ι κ ℝ) : (Uᵀ * M * U).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul U hM

end ColSubmodule

/-! ### 2. Private helpers for orthonormal columns and trace–eigenvalue expansions -/

section Helpers

private lemma orthonormal_cols_of_mem_stiefel {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {U : Matrix ι κ ℝ} (hU : U ∈ stiefelMatrixSet ι κ) :
    Orthonormal ℝ (fun j : κ ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ ι)) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [PiLp.inner_apply]
  have hgram := congr_fun (congr_fun
    (isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)) j₁) j₂
  simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using hgram

private lemma trace_transpose_mul_mul_eq_sum_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) :
    (Uᵀ * M * U).trace =
      ∑ j : κ, ⟪WithLp.toLp 2 (U.col j), M.toEuclideanLin (WithLp.toLp 2 (U.col j))⟫_ℝ := by
  change (Uᵀ * M * U).trace =
    ∑ j : κ, ⟪(WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ ι),
      (WithLp.toLp 2 (M *ᵥ U.col j) : EuclideanSpace ℝ ι)⟫_ℝ
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ b : ι, (∑ a : ι, U a j * M a b) * U b j =
    ∑ a : ι, (M *ᵥ U.col j) a * U.col j a
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_mul_toLp_col_eq {ι κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ) (c : κ → ℝ) :
    ∑ j : κ, c j • (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ ι) = WithLp.toLp 2 (U *ᵥ c) := by
  ext a
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma trace_eq_sum_eigenvalues₀ {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℝ} (hH : H.IsHermitian) :
    H.trace = ∑ i : Fin (Fintype.card κ), hH.eigenvalues₀ i := by
  rw [hH.trace_eq_sum_eigenvalues]
  exact hH.sum_comp_eigenvalues id

private lemma mul_eq_mul_transpose_mul_of_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Matrix ι κ ℝ}
    (hU : U ∈ stiefelMatrixSet ι κ)
    (hinv : ∀ v ∈ colSubmodule U, M.toEuclideanLin v ∈ colSubmodule U) :
    M * U = U * (Uᵀ * M * U) := by
  have hgram : Uᵀ * U = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  ext i j
  have hmem : M.toEuclideanLin (WithLp.toLp 2 (U.col j)) ∈ colSubmodule U :=
    hinv _ (col_mem_colSubmodule U j)
  obtain ⟨c, hc⟩ := mem_colSubmodule_iff.mp hmem
  have hUc : U *ᵥ c = M *ᵥ U.col j := by
    have hc' := congrArg WithLp.ofLp hc
    simpa [Matrix.toLpLin_apply] using hc'
  have hc_eq : c = (Uᵀ * M * U).col j := by
    calc c = (Uᵀ * U) *ᵥ c := by rw [hgram, Matrix.one_mulVec]
      _ = Uᵀ *ᵥ (U *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = Uᵀ *ᵥ (M *ᵥ U.col j) := by rw [hUc]
      _ = (Uᵀ * M * U).col j := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcol := congr_fun hUc i
  rw [hc_eq] at hcol
  calc (M * U) i j = (M *ᵥ U.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = (U *ᵥ (Uᵀ * M * U).col j) i := hcol.symm
    _ = (U * (Uᵀ * M * U)) i j := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma sum_filter_lt_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), f j =
      ∑ i : Fin k, f (Fin.castLE hk i) := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma trace_gap_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) (hkpos : 0 < k)
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k)) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr hM
    let v := hT.eigenvectorBasis finrank_euclideanSpace
    let u : Fin k → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (U.col i)
    let c : Fin (Fintype.card ι) → ℝ := fun j ↦ ∑ i : Fin k, ⟪v j, u i⟫_ℝ ^ 2
    let lam0 : ℝ := hM.eigenvalues₀ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩
    (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) - (Uᵀ * M * U).trace =
      ∑ i : Fin k, (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          (lam0 - hM.eigenvalues₀ j) * c j := by
  intro hT v u c lam0
  have hu : Orthonormal ℝ u := orthonormal_cols_of_mem_stiefel hU
  have htr : (Uᵀ * M * U).trace = ∑ j : Fin (Fintype.card ι), hM.eigenvalues₀ j * c j := by
    rw [trace_transpose_mul_mul_eq_sum_inner]
    have hdiag : ∀ i : Fin k, ⟪u i, M.toEuclideanLin (u i)⟫_ℝ =
        ∑ j : Fin (Fintype.card ι), hM.eigenvalues₀ j * ⟪v j, u i⟫_ℝ ^ 2 := fun i ↦ by
      rw [real_inner_comm]
      have h := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace (u i)
      simpa only [RCLike.re_to_real, IsHermitian.eigenvalues₀, OrthonormalBasis.repr_apply_apply,
        Real.norm_eq_abs, sq_abs] using h
    change ∑ i : Fin k, ⟪u i, M.toEuclideanLin (u i)⟫_ℝ = _
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have hcmass : ∑ j : Fin (Fintype.card ι), c j = k := by
    rw [show (∑ j : Fin (Fintype.card ι), c j) =
        ∑ i : Fin k, ∑ j : Fin (Fintype.card ι), ⟪v j, u i⟫_ℝ ^ 2 from Finset.sum_comm]
    have hparse : ∀ i : Fin k, ∑ j : Fin (Fintype.card ι), ⟪v j, u i⟫_ℝ ^ 2 = 1 := fun i ↦ by
      have hp := v.sum_sq_norm_inner_right (u i)
      simpa only [Real.norm_eq_abs, sq_abs, hu.1 i, one_pow] using hp
    simp [hparse]
  have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ ¬ (j : ℕ) < k) =
      Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)) := by
    ext j; simp [not_lt]
  have hsplit_main : ∑ j : Fin (Fintype.card ι), hM.eigenvalues₀ j * c j =
      (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) * c (Fin.castLE hk i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          hM.eigenvalues₀ j * c j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k),
      sum_filter_lt_eq_sum_fin hk (fun j ↦ hM.eigenvalues₀ j * c j), hfilt]
  have hsplit_mass : ∑ j : Fin (Fintype.card ι), c j =
      (∑ i : Fin k, c (Fin.castLE hk i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)), c j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k),
      sum_filter_lt_eq_sum_fin hk c, hfilt]
  have hdiff_mass : ∑ i : Fin k, (1 - c (Fin.castLE hk i)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)), c j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_one]
    linarith [hcmass, hsplit_mass]
  have hrhs1 : ∑ i : Fin k, (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) *
      (1 - c (Fin.castLE hk i)) =
      (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) -
        (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) * c (Fin.castLE hk i)) -
        lam0 * ∑ i : Fin k, (1 - c (Fin.castLE hk i)) := by
    simp_rw [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hrhs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
      (lam0 - hM.eigenvalues₀ j) * c j =
      lam0 * (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)), c j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          hM.eigenvalues₀ j * c j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htr, hsplit_main, hrhs1, hrhs2, hdiff_mass]
  ring

end Helpers

/-! ### 3. Ky Fan maximum principle (`thm:matrix-ky-fan`) -/

section KyFanPrincipal

/-- **Ky Fan maximum principle (upper bound)**: for a real symmetric matrix `M : Matrix ι ι ℝ`,
`k ≤ Fintype.card ι`, and any `U ∈ stiefelMatrixSet ι (Fin k)`, the compressed trace
`(Uᵀ * M * U).trace` is at most the sum of the `k` largest eigenvalues of `M`. -/
theorem IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {U : Matrix ι (Fin k) ℝ}
    (hU : U ∈ stiefelMatrixSet ι (Fin k)) :
    (Uᵀ * M * U).trace ≤ ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  have hle := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
    (orthonormal_cols_of_mem_stiefel hU)
  have hlhs : (Uᵀ * M * U).trace =
      ∑ i : Fin k, RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 (U.col i)),
        WithLp.toLp 2 (U.col i)⟫_ℝ := by
    rw [trace_transpose_mul_mul_eq_sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.re_to_real, real_inner_comm]
  have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      (j : ℕ) < Fintype.card (Fin k)), hT.eigenvalues finrank_euclideanSpace j =
      ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
    have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
    simp_rw [hcard]
    exact sum_filter_lt_eq_sum_fin hk (hT.eigenvalues finrank_euclideanSpace)
  rw [hlhs, ← hrhs]
  exact hle

/-- **Ky Fan maximum principle (attainment)**: for a real symmetric matrix `M : Matrix ι ι ℝ` and
`k ≤ Fintype.card ι`, there exists `U ∈ stiefelMatrixSet ι (Fin k)` attaining the Ky Fan bound
`(Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)`. -/
theorem IsHermitian.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ U ∈ stiefelMatrixSet ι (Fin k),
      (Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let U : Matrix ι (Fin k) ℝ := Matrix.of fun a i ↦ (v (Fin.castLE hk i)).ofLp a
  have hU : U ∈ stiefelMatrixSet ι (Fin k) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i₁ i₂
    have h := (orthonormal_iff_ite.mp v.orthonormal) (Fin.castLE hk i₁) (Fin.castLE hk i₂)
    rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, RCLike.inner_apply, mul_comm,
      (Fin.castLE_injective hk).eq_iff] using h
  refine ⟨U, hU, ?_⟩
  rw [trace_transpose_mul_mul_eq_sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : WithLp.toLp 2 (U.col i) = v (Fin.castLE hk i) := by ext a; rfl
  rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hk i),
    real_inner_smul_right, real_inner_self_eq_norm_sq, v.orthonormal.1 (Fin.castLE hk i),
    one_pow, mul_one]
  rfl

private lemma colSubmodule_invariant_of_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (htrace : (Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    ∀ v ∈ colSubmodule U, M.toEuclideanLin v ∈ colSubmodule U := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · intro v hv
    obtain ⟨c, rfl⟩ := mem_colSubmodule_iff.mp hv
    have hc0 : c = 0 := funext fun i ↦ i.elim0
    rw [hc0, Matrix.mulVec_zero]
    change M.toEuclideanLin 0 ∈ colSubmodule U
    rw [map_zero]
    exact (colSubmodule U).zero_mem
  · have hT := isSymmetric_toEuclideanLin_iff.mpr hM
    let v := hT.eigenvectorBasis finrank_euclideanSpace
    let u : Fin k → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (U.col i)
    let c : Fin (Fintype.card ι) → ℝ := fun j ↦ ∑ i : Fin k, ⟪v j, u i⟫_ℝ ^ 2
    let idx0 : Fin (Fintype.card ι) :=
      ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩
    let lam0 : ℝ := hM.eigenvalues₀ idx0
    have hu : Orthonormal ℝ u := orthonormal_cols_of_mem_stiefel hU
    have hc0 : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hc1 : ∀ j, c j ≤ 1 := fun j ↦ by
      have hb := hu.sum_inner_products_le (s := Finset.univ) (v j)
      simp_rw [norm_inner_symm _ (v j)] at hb
      simpa only [c, Real.norm_eq_abs, sq_abs, v.orthonormal.1 j, one_pow] using hb
    have hgap : 0 =
        ∑ i : Fin k, (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
            (lam0 - hM.eigenvalues₀ j) * c j := by
      have h := trace_gap_identity hM hk hkpos hU
      dsimp only at h
      rw [htrace, sub_self] at h
      exact h
    have hnn1 : ∀ i : Fin k,
        0 ≤ (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) :=
      fun i ↦ mul_nonneg
        (sub_nonneg.mpr (hM.eigenvalues₀_antitone (by
          change (i : ℕ) ≤ k - 1; have := i.isLt; omega)))
        (sub_nonneg.mpr (hc1 (Fin.castLE hk i)))
    have hnn2 : ∀ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
        0 ≤ (lam0 - hM.eigenvalues₀ j) * c j := fun j hj ↦
      mul_nonneg (sub_nonneg.mpr (hM.eigenvalues₀_antitone (by
        change k - 1 ≤ (j : ℕ); have := (Finset.mem_filter.mp hj).2; omega))) (hc0 j)
    have hsum1 : ∑ i : Fin k,
        (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg hnn2]) (Finset.sum_nonneg fun i _ ↦ hnn1 i)
    have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
        (lam0 - hM.eigenvalues₀ j) * c j = 0 :=
      le_antisymm (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hnn1 i])
        (Finset.sum_nonneg hnn2)
    have hv_mem : ∀ j : Fin (Fintype.card ι), lam0 < hM.eigenvalues₀ j →
        v j ∈ colSubmodule U := fun j hj ↦ by
      have hjlt : (j : ℕ) < k := by
        by_contra hnot
        have hjge : idx0 ≤ j := by change k - 1 ≤ (j : ℕ); omega
        linarith [hM.eigenvalues₀_antitone hjge]
      let i : Fin k := ⟨j.val, hjlt⟩
      have hij : Fin.castLE hk i = j := Fin.ext rfl
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn1 a).mp hsum1 i
        (Finset.mem_univ i)
      rw [hij] at hterm
      have hcj : c j = 1 := by
        rcases mul_eq_zero.mp hterm with hlam | hc_eq <;> linarith
      let p : EuclideanSpace ℝ ι := ∑ a : Fin k, ⟪v j, u a⟫_ℝ • u a
      have hp_mem : p ∈ colSubmodule U :=
        Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (col_mem_colSubmodule U a)
      have hp_inner : ⟪v j, p⟫_ℝ = c j := by
        simp only [p, inner_sum, inner_smul_right, c, sq]
      have hp_sq : ‖p‖ ^ 2 = c j := by
        rw [← real_inner_self_eq_norm_sq, hu.inner_sum]
        simp [c, sq]
      have hvp_norm : ‖v j - p‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, v.orthonormal.1 j, one_pow, hp_inner, hp_sq, hcj]
        ring
      have hvp : v j = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvp_norm))
      rwa [hvp]
    have hv_orth : ∀ j : Fin (Fintype.card ι), hM.eigenvalues₀ j < lam0 →
        ∀ x ∈ colSubmodule U, ⟪v j, x⟫_ℝ = 0 := fun j hj x hx ↦ by
      have hjge : k ≤ (j : ℕ) := by
        by_contra hnot
        have hjle : j ≤ idx0 := by change (j : ℕ) ≤ k - 1; omega
        linarith [hM.eigenvalues₀_antitone hjle]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hsum2 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjge⟩)
      have hcj : c j = 0 := by
        rcases mul_eq_zero.mp hterm with hlam | hc_eq <;> linarith
      have hinner_u : ∀ a : Fin k, ⟪v j, u a⟫_ℝ = 0 := fun a ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          sq_nonneg ⟪v j, u b⟫_ℝ).mp hcj a (Finset.mem_univ a))
      obtain ⟨a, rfl⟩ := mem_colSubmodule_iff.mp hx
      rw [← sum_mul_toLp_col_eq, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, hinner_u i, mul_zero]
    intro x hx
    let s_gt := Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ lam0 < hM.eigenvalues₀ j)
    let s_eq := Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ hM.eigenvalues₀ j = lam0)
    have hx_repr : x =
        (∑ j ∈ s_gt, ⟪v j, x⟫_ℝ • v j) + (∑ j ∈ s_eq, ⟪v j, x⟫_ℝ • v j) := by
      have hdisj : Disjoint s_gt s_eq := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by linarith
      rw [← Finset.sum_union hdisj]
      conv_lhs => rw [← v.sum_repr' x]
      refine (Finset.sum_subset (Finset.subset_univ (s_gt ∪ s_eq)) fun j _ hjnot ↦ ?_).symm
      have hjlt : hM.eigenvalues₀ j < lam0 := by
        simp only [s_gt, s_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hjnot
        exact lt_of_le_of_ne (not_lt.mp hjnot.1) hjnot.2
      rw [hv_orth j hjlt x hx, zero_smul]
    let x_gt : EuclideanSpace ℝ ι := ∑ j ∈ s_gt, ⟪v j, x⟫_ℝ • v j
    let y : EuclideanSpace ℝ ι := ∑ j ∈ s_eq, ⟪v j, x⟫_ℝ • v j
    have hx_gt_mem : x_gt ∈ colSubmodule U :=
      Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (hv_mem j (Finset.mem_filter.mp hj).2)
    have hy_mem : y ∈ colSubmodule U := by
      have hy_eq : y = x - x_gt := eq_sub_of_add_eq' hx_repr.symm
      rw [hy_eq]
      exact (colSubmodule U).sub_mem hx hx_gt_mem
    have hMx : M.toEuclideanLin x =
        (∑ j ∈ s_gt, (⟪v j, x⟫_ℝ * hM.eigenvalues₀ j) • v j) + lam0 • y := by
      conv_lhs => rw [hx_repr]
      rw [map_add, map_sum, map_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace j, smul_smul]
        rfl
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjeq : hT.eigenvalues finrank_euclideanSpace j = lam0 :=
          (Finset.mem_filter.mp hj).2
        rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace j, smul_smul, hjeq,
          mul_comm, ← smul_smul]
        rfl
    rw [hMx]
    refine (colSubmodule U).add_mem ?_ ((colSubmodule U).smul_mem _ hy_mem)
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (hv_mem j (Finset.mem_filter.mp hj).2)

private lemma eigenvalues₀_eq_of_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) ℝ} (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (htrace : (Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    ∀ i : Fin k,
      (hM.transpose_mul_mul U).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) =
        hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hH := hM.transpose_mul_mul U
  have hgram : Uᴴ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)
  have hle_eig : ∀ j : Fin (Fintype.card (Fin k)),
      hH.eigenvalues₀ j ≤ hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) := fun j ↦
    LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
      (isSymmetric_toEuclideanLin_iff.mpr hM)
      (isSymmetric_toEuclideanLin_iff.mpr hH)
      finrank_euclideanSpace finrank_euclideanSpace (toEuclideanLinearIsometry hgram)
      (fun x ↦ by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (inner_toEuclideanLin_toEuclideanLinearIsometry hgram M x).symm)
      (by simpa using hk) j
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).toEquiv
  have hsum_top : ∑ j : Fin (Fintype.card (Fin k)),
      hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) =
      ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg hM.eigenvalues₀ (Fin.ext rfl)
  have hsum_diff : ∑ j : Fin (Fintype.card (Fin k)),
      (hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) - hH.eigenvalues₀ j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_top, ← trace_eq_sum_eigenvalues₀ hH, htrace, sub_self]
  intro i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle_eig j)).mp
    hsum_diff (Fin.cast (Fintype.card_fin k).symm i) (Finset.mem_univ _)
  exact (sub_eq_zero.mp hterm).symm.trans (congrArg hM.eigenvalues₀ (Fin.ext rfl))

/-- **Ky Fan maximum principle (equality characterization)**: for `M.IsHermitian` and
`U ∈ stiefelMatrixSet ι (Fin k)`, equality
`(Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)` holds if and only if
`colSubmodule U` is `M.toEuclideanLin`-invariant and the sorted eigenvalues of `Uᵀ * M * U` agree
with the top `k` sorted eigenvalues of `M`. -/
theorem IsHermitian.trace_transpose_mul_eq_sum_eigenvalues₀_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {U : Matrix ι (Fin k) ℝ}
    (hU : U ∈ stiefelMatrixSet ι (Fin k)) :
    (Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) ↔
      (∀ v ∈ colSubmodule U, M.toEuclideanLin v ∈ colSubmodule U) ∧
        (∀ i : Fin k,
          (hM.transpose_mul_mul U).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) =
            hM.eigenvalues₀ (Fin.castLE hk i)) := by
  refine ⟨fun htrace ↦
      ⟨colSubmodule_invariant_of_trace_eq hM hk hU htrace,
        eigenvalues₀_eq_of_trace_eq hM hk hU htrace⟩,
    fun ⟨_hinv, heig⟩ ↦ ?_⟩
  rw [trace_eq_sum_eigenvalues₀ (hM.transpose_mul_mul U)]
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).toEquiv
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [e] using heig i

/-- **Invariance at equality**: whenever `U ∈ stiefelMatrixSet ι (Fin k)` attains the Ky Fan
maximum `(Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)`, the frame `U`
satisfies `M * U = U * (Uᵀ * M * U)`. -/
theorem IsHermitian.mul_eq_mul_transpose_mul_of_trace_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {U : Matrix ι (Fin k) ℝ}
    (hU : U ∈ stiefelMatrixSet ι (Fin k))
    (htrace : (Uᵀ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    M * U = U * (Uᵀ * M * U) :=
  mul_eq_mul_transpose_mul_of_invariant M hU
    ((hM.trace_transpose_mul_eq_sum_eigenvalues₀_iff hk hU).mp htrace).1

end KyFanPrincipal

/-! ### 4. Rank-one specialization (`cor:matrix-ky-fan-one`) -/

section RankOne

private lemma singleCol_mem_stiefel_and_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
    (Matrix.of fun i (_ : Fin 1) ↦ w i) ∈ stiefelMatrixSet ι (Fin 1) ∧
      ((Matrix.of fun i (_ : Fin 1) ↦ w i)ᵀ * M *
        Matrix.of fun i (_ : Fin 1) ↦ w i).trace = w ⬝ᵥ (M *ᵥ w) := by
  refine ⟨?_, ?_⟩
  · rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simpa [Matrix.mul_apply, dotProduct] using hw
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Rank-one Ky Fan bound**: for a real symmetric matrix `M : Matrix ι ι ℝ` on a nonempty index
type `ι` and any unit vector `w : ι → ℝ` (`w ⬝ᵥ w = 1`), the Rayleigh quotient `w ⬝ᵥ (M *ᵥ w)`
is at most the largest eigenvalue `hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem IsHermitian.dotProduct_mulVec_le_eigenvalues₀_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ (M *ᵥ w) ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨hU, htr⟩ := singleCol_mem_stiefel_and_trace M hw
  have hk : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt Fintype.card_pos
  have hle := hM.trace_transpose_mul_le_sum_eigenvalues₀ hk hU
  rw [htr, Fin.sum_univ_one] at hle
  exact hle.trans_eq (congrArg hM.eigenvalues₀ (Fin.ext rfl))

/-- **Rank-one Ky Fan equality characterization**: for a real symmetric matrix `M : Matrix ι ι ℝ`
on a nonempty index type `ι` and any unit vector `w : ι → ℝ` (`w ⬝ᵥ w = 1`),
`w ⬝ᵥ (M *ᵥ w) = λ_max(M)` if and only if `M *ᵥ w = λ_max(M) • w`. -/
theorem IsHermitian.dotProduct_mulVec_eq_eigenvalues₀_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ (M *ᵥ w) = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      M *ᵥ w = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • w := by
  refine ⟨fun hEq ↦ ?_, fun hEig ↦ ?_⟩
  · let U : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ w i
    obtain ⟨hU, htr⟩ := singleCol_mem_stiefel_and_trace M hw
    have hk : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt Fintype.card_pos
    have htrace_eq : (Uᵀ * M * U).trace = ∑ i : Fin 1, hM.eigenvalues₀ (Fin.castLE hk i) := by
      rw [htr, Fin.sum_univ_one]
      exact hEq.trans (congrArg hM.eigenvalues₀ (Fin.ext rfl))
    have hMU := hM.mul_eq_mul_transpose_mul_of_trace_eq hk hU htrace_eq
    ext i
    have hi := congr_fun (congr_fun hMU i) 0
    have h00 : (Uᵀ * M * U) 0 0 = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      have htr0 : (Uᵀ * M * U).trace = (Uᵀ * M * U) 0 0 := by simp [Matrix.trace]
      exact htr0.symm.trans (htr.trans hEq)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, h00] at hi
    simpa [U, Matrix.mulVec, dotProduct, mul_comm] using hi
  · rw [hEig, dotProduct_smul, hw, smul_eq_mul, mul_one]

end RankOne

/-! ### 5. Three-dimensional witnesses (`prop:matrix-ky-fan-witnesses`) -/

section Witnesses

private lemma eigenvalues₀_diagonal_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (i : Fin (Fintype.card (Fin r))) :
    (isHermitian_diagonal d).eigenvalues₀ i = d (Fin.cast (Fintype.card_fin r) i) := by
  let D : Matrix (Fin r) (Fin r) ℝ := diagonal d
  have hD : D.IsHermitian := isHermitian_diagonal d
  let w := (EuclideanSpace.basisFun (Fin r) ℝ).reindex (finCongr (Fintype.card_fin r)).symm
  let μ : Fin (Fintype.card (Fin r)) → ℝ := fun a ↦ d (Fin.cast (Fintype.card_fin r) a)
  have hμ : Antitone μ := fun a b hab ↦ hd (Fin.le_def.mpr hab)
  have hw : ∀ a, D.toEuclideanLin (w a) = μ a • w a := fun a ↦ by
    have hs : w a = EuclideanSpace.single (Fin.cast (Fintype.card_fin r) a) (1 : ℝ) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]
    ext b
    simp [D, toLpLin_apply, μ]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace w.toBasis hμ
    (fun a ↦ by
      simpa only [OrthonormalBasis.coe_toBasis, RCLike.ofReal_real_eq_id, id_eq] using hw a)
  exact congrFun heq i

private lemma diag_five_two_one_top_two_sum :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
    ∃ hM : M.IsHermitian,
      ∑ i : Fin 2, hM.eigenvalues₀ (Fin.castLE (by simp) i) = 7 := by
  have hanti : Antitone ![(5 : ℝ), 2, 1] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hM : (diagonal ![(5 : ℝ), 2, 1]).IsHermitian := isHermitian_diagonal _
  refine ⟨hM, ?_⟩
  rw [Fin.sum_univ_two]
  have hk : 2 ≤ Fintype.card (Fin 3) := by simp
  have h0 := eigenvalues₀_diagonal_antitone hanti (Fin.castLE hk (0 : Fin 2))
  have h1 := eigenvalues₀_diagonal_antitone hanti (Fin.castLE hk (1 : Fin 2))
  have hc0 : hM.eigenvalues₀ (Fin.castLE (by simp) (0 : Fin 2)) = 5 := by
    simpa [Fin.cast_castLE] using h0
  have hc1 : hM.eigenvalues₀ (Fin.castLE (by simp) (1 : Fin 2)) = 2 := by
    simpa [Fin.cast_castLE] using h1
  rw [hc0, hc1]
  norm_num

/-- Concrete `Fin 3` attainment witness: for `M = diagonal ![(5 : ℝ), 2, 1]` and
`U₀ = [e₀, e₁]`, one has `U₀ ∈ stiefelMatrixSet (Fin 3) (Fin 2)` and
`(U₀ᵀ * M * U₀).trace = 7 = ∑ i : Fin 2, hM.eigenvalues₀ (Fin.castLE _ i)`. -/
theorem kyFan_finThree_attainment_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
    let U₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    ∃ hM : M.IsHermitian,
      U₀ ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      (U₀ᵀ * M * U₀).trace = 7 ∧
      ∑ i : Fin 2, hM.eigenvalues₀ (Fin.castLE (by simp) i) = 7 := by
  dsimp only
  obtain ⟨hM, htop⟩ := diag_five_two_one_top_two_sum
  let U₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have hU₀ : U₀ ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_three]
  have htr : (U₀ᵀ * diagonal ![(5 : ℝ), 2, 1] * U₀).trace = 7 := by
    simp [U₀, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  exact ⟨hM, hU₀, htr, htop⟩

/-- Concrete `Fin 3` invariant-subspace strict inequality witness: for
`M = diagonal ![(5 : ℝ), 2, 1]` and `U₁ = [e₀, e₂]`, `U₁ ∈ stiefelMatrixSet (Fin 3) (Fin 2)` and
`colSubmodule U₁` is `M.toEuclideanLin`-invariant, yet `(U₁ᵀ * M * U₁).trace = 6 < 7`. -/
theorem kyFan_finThree_invariant_strict_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
    let U₁ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 2 then 1 else 0)
    ∃ hM : M.IsHermitian,
      U₁ ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      (∀ v ∈ colSubmodule U₁, M.toEuclideanLin v ∈ colSubmodule U₁) ∧
      (U₁ᵀ * M * U₁).trace = 6 ∧
      (U₁ᵀ * M * U₁).trace < ∑ i : Fin 2, hM.eigenvalues₀ (Fin.castLE (by simp) i) := by
  dsimp only
  obtain ⟨hM, htop⟩ := diag_five_two_one_top_two_sum
  let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
  let U₁ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 2 then 1 else 0)
  have hU₁ : U₁ ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U₁, Matrix.mul_apply, Function.swap]
  have hinv : ∀ v ∈ colSubmodule U₁, M.toEuclideanLin v ∈ colSubmodule U₁ := by
    intro v hv
    obtain ⟨c, rfl⟩ := mem_colSubmodule_iff.mp hv
    rw [mem_colSubmodule_iff]
    refine ⟨![5 * c 0, c 1], ?_⟩
    ext i
    fin_cases i <;>
      simp [M, U₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htr : (U₁ᵀ * M * U₁).trace = 6 := by
    simp [M, U₁, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hM, hU₁, hinv, htr, by linarith⟩

/-- Concrete `Fin 3` tilted non-invariant witness: for `M = diagonal ![(5 : ℝ), 2, 1]` and
`U₂ = [e₀, (√2)⁻¹ (e₁ + e₂)]`, `U₂ ∈ stiefelMatrixSet (Fin 3) (Fin 2)`,
`(U₂ᵀ * M * U₂).trace = 13 / 2 < 7`, and `M * U₂ ≠ U₂ * (U₂ᵀ * M * U₂)`. -/
theorem kyFan_finThree_tilted_noninvariant_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
    let U₂ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 0 else (Real.sqrt 2)⁻¹)
    ∃ hM : M.IsHermitian,
      U₂ ∈ stiefelMatrixSet (Fin 3) (Fin 2) ∧
      (U₂ᵀ * M * U₂).trace = 13 / 2 ∧
      (U₂ᵀ * M * U₂).trace < ∑ i : Fin 2, hM.eigenvalues₀ (Fin.castLE (by simp) i) ∧
      M * U₂ ≠ U₂ * (U₂ᵀ * M * U₂) := by
  dsimp only
  obtain ⟨hM, htop⟩ := diag_five_two_one_top_two_sum
  let M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(5 : ℝ), 2, 1]
  let U₂ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then 0 else (Real.sqrt 2)⁻¹)
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← inv_mul_eq_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hU₂ : U₂ ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U₂, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    linarith [hsq]
  have htr : (U₂ᵀ * M * U₂).trace = 13 / 2 := by
    simp only [M, U₂, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diagonal_apply]
    norm_num
    nlinarith [hsq]
  have hne : M * U₂ ≠ U₂ * (U₂ᵀ * M * U₂) := by
    intro heq
    have h11 := congr_fun (congr_fun heq 1) 1
    simp only [M, U₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h11
    norm_num at h11
    have hs : (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
        3 / 2 := by nlinarith [hsq]
    rw [hs] at h11
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    nlinarith
  exact ⟨hM, hU₂, htr, by linarith, hne⟩

end Witnesses

end Matrix
