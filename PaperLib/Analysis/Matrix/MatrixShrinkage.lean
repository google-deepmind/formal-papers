module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.VonNeumannTrace
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Singular Value Thresholding, Proximal Optimality, and Firm Non-Expansiveness

Intrinsic, basis-free theory of the matrix singular value thresholding (shrinkage) operator
`Matrix.singularValueThreshold` on real finite matrices `Matrix m n ℝ`, together with its
coordinatewise vector counterpart `Matrix.nonnegVecShrinkage`, its exact nuclear-norm proximal
optimality characterization, and its firm non-expansiveness and zero-shrinkage rigidity.

## Main declarations

- **Nonnegative vector shrinkage**: `Matrix.nonnegVecShrinkage` (`_def`, `_apply`, `_nonneg`,
  `_zero_left`, `_zero_right`, `_eq_softThreshold`, `_of_le`, `_of_ge`, `_le`, `_eq_zero_iff`,
  `_pos_iff`, `sub_nonnegVecShrinkage_eq_min`, `sub_nonnegVecShrinkage_nonneg`,
  `sub_nonnegVecShrinkage_le`, `antitone_nonnegVecShrinkage`, `antitone_sub_nonnegVecShrinkage`,
  `nonnegVecShrinkage_antitone_threshold`, `mul_sub_nonnegVecShrinkage_eq`).
- **Intrinsic singular value thresholding**: `Matrix.singularValueThreshold` (`_def`,
  `_zero_right`, `_eq_of_svd`, `_eq_self_of_nonpos`, `_zero_left`, `_neg`, `_transpose`,
  `_mul_left_of_transpose_mul_self`, `_mul_transpose_of_transpose_mul_self`,
  `CompactSVD.IsCompactSVD.singularValueThreshold_eq`, `_diagonal_of_nonneg`, `_diagonal`,
  `sub_singularValueThreshold_eq_of_svd`, `nuclearNorm_singularValueThreshold_eq_of_svd`,
  `nuclearNorm_singularValueThreshold_le`, `rank_singularValueThreshold_le`,
  `rank_singularValueThreshold_eq_of_svd`,
  `CompactSVD.IsCompactSVD.rank_singularValueThreshold_eq`,
  `l2_opNorm_sub_singularValueThreshold_le`, `singularValueThreshold_of_l2_opNorm_le`,
  `singularValueThreshold_eq_zero_iff`, `trace_transpose_sub_singularValueThreshold_mul`,
  `frobeniusBilin_sub_singularValueThreshold_self`).
- **Proximal objective and subdifferential optimality**: `Matrix.nuclearProxObj` (`_def`,
  `_zero_left`, `convexOn_nuclearProxObj`, `strictConvexOn_nuclearProxObj`),
  `Matrix.subgradient_ineq_singularValueThreshold`,
  `Matrix.sub_singularValueThreshold_mem_smul_nuclearNormSubdiff`,
  `Matrix.isNuclearSubgradWitness_zero_of_forall_lt`,
  `Matrix.exists_isNuclearSubgradWitness_split_of_svd`,
  `Matrix.nuclearProxObj_gap_singularValueThreshold`,
  `Matrix.isMin_nuclearProxObj_singularValueThreshold`,
  `Matrix.isMinOn_nuclearProxObj_singularValueThreshold`,
  `Matrix.nuclearProxObj_le_iff_eq_singularValueThreshold`,
  `Matrix.isMin_nuclearProxObj_iff_eq_singularValueThreshold`,
  `Matrix.subgradient_ineq_iff_eq_singularValueThreshold`,
  `Matrix.mem_nuclearNormSubdiff_iff_eq_singularValueThreshold`.
- **Firm non-expansiveness, trace decomposition, and continuity**:
  `Matrix.frobenius_inner_sub_singularValueThreshold_nonneg`,
  `Matrix.sq_frobeniusNorm_sub_eq_singularValueThreshold_add`,
  `Matrix.firmly_nonexpansive_singularValueThreshold`,
  `Matrix.frobenius_norm_singularValueThreshold_sub_le`,
  `Matrix.frobenius_norm_singularValueThreshold_le`,
  `Matrix.lipschitzWith_singularValueThreshold`,
  `Matrix.continuous_singularValueThreshold`,
  `Matrix.frobenius_norm_singularValueThreshold_sub_eq_iff`,
  `Matrix.sq_frobeniusNorm_sub_sub_sq_singularValueThreshold_eq_trace`,
  `Matrix.abs_trace_transpose_mul_residual_svd_le`.
- **Concrete `Fin 2` witnesses**:
  `Matrix.singularValueThreshold_diag_three_half_fin_two`,
  `Matrix.exists_zero_shrinkage_equality_fin_two`,
  `Matrix.exists_strict_contraction_singularValueThreshold_fin_two`.
-/

@[expose] public section

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### Private Helpers -/

section Helpers

private lemma cfc_zero_real {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : f 0 = 0) : cfc f (0 : Matrix n n ℝ) = 0 := by
  have h0 : (0 : Matrix n n ℝ).IsHermitian := isHermitian_zero
  rw [h0.cfc_eq, IsHermitian.cfc]
  have heig : ∀ j : n, f (h0.eigenvalues j) = 0 := fun j ↦ by
    have : Nontrivial (Matrix n n ℝ) := ⟨0, 1, fun h ↦ by simpa using congrFun (congrFun h j) j⟩
    have hzero : h0.eigenvalues j = 0 := by
      simpa [spectrum.zero_eq] using h0.eigenvalues_mem_spectrum_real j
    rw [hzero, hf]
  have hdiag : diagonal (RCLike.ofReal ∘ f ∘ h0.eigenvalues) = (0 : Matrix n n ℝ) := by
    ext i j; simp [diagonal, heig]
  rw [hdiag, map_zero]

private lemma isHermitian_diagonal_real {r : Type*} [DecidableEq r] (d : r → ℝ) :
    (diagonal d).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]

private lemma cfc_diagonal_real {r : Type*} [Fintype r] [DecidableEq r] (d : r → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal d) = diagonal (fun k ↦ f (d k)) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun r ℝ).toBasis.ext fun k ↦ ?_)
  have heig : toEuclideanLin (diagonal d) (EuclideanSpace.basisFun r ℝ k) =
      d k • EuclideanSpace.basisFun r ℝ k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_real d).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma cfc_conj_isometry_real {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {V : Matrix n r ℝ} {D : Matrix r r ℝ}
    (hV : Vᵀ * V = 1) (hD : D.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * D * Vᵀ) = V * cfc f D * Vᵀ := by
  have hM : (V * D * Vᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_mul_mul_conjTranspose V hD
  have hV_inter : (V * D * Vᵀ) * V = V * D := by
    rw [Matrix.mul_assoc V D Vᵀ, Matrix.mul_assoc V (D * Vᵀ) V, Matrix.mul_assoc D Vᵀ V, hV,
      Matrix.mul_one]
  have hcomp_inter : (V * D * Vᵀ) * (1 - V * Vᵀ) = (1 - V * Vᵀ) * (0 : Matrix n n ℝ) := by
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (V * D * Vᵀ) V Vᵀ,
      hV_inter, sub_self]
  have h1 : cfc f (V * D * Vᵀ) * V = V * cfc f D := hM.cfc_mul_eq_mul_cfc hD hV_inter f
  have h2 : cfc f (V * D * Vᵀ) * (1 - V * Vᵀ) = 0 := by
    rw [hM.cfc_mul_eq_mul_cfc isHermitian_zero hcomp_inter f, cfc_zero_real hf0, Matrix.mul_zero]
  calc cfc f (V * D * Vᵀ)
      = cfc f (V * D * Vᵀ) * (V * Vᵀ) + cfc f (V * D * Vᵀ) * (1 - V * Vᵀ) := by
          rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = V * cfc f D * Vᵀ := by rw [h2, add_zero, ← Matrix.mul_assoc, h1]

private lemma gram_eq_of_svd_real {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Y : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hY : Y = U * diagonal σ * Vᵀ) :
    Yᵀ * Y = V * diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
  rw [hY, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
  calc V * (diagonal σ * Uᵀ) * (U * diagonal σ * Vᵀ)
      = V * diagonal σ * (Uᵀ * U) * diagonal σ * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (diagonal σ * diagonal σ) * Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
          rw [diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij]

private lemma toEuclideanLin_mul_apply_real {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

private lemma norm_toEuclideanLin_of_orthonormal {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {U : Matrix p q ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ q) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p ℝ) x
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
    show (1 : Matrix p p ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    show (1 : Matrix q q ℝ).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma norm_col_eq_one_real {p r : Type*} [Fintype p] [DecidableEq r]
    {Q : Matrix p r ℝ} (hQ : Qᵀ * Q = 1) (k : r) :
    ‖WithLp.toLp 2 (fun i : p ↦ Q i k)‖ = 1 := by
  have hkk := congrFun (congrFun hQ k) k
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at hkk
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, one_pow]
    exact (Finset.sum_congr rfl fun _ _ ↦ sq _).trans hkk)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_mul_diagonal_mul_transpose_le {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {d : r → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, |d k| ≤ C) :
    ‖U * diagonal d * Vᵀ‖ ≤ C := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  change ‖(U * diagonal d * Vᵀ).toEuclideanLin x‖ ≤ C * ‖x‖
  rw [toEuclideanLin_mul_apply_real, toEuclideanLin_mul_apply_real,
    norm_toEuclideanLin_of_orthonormal hU]
  have hV_le : ‖V‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    change ‖V.toEuclideanLin y‖ ≤ 1 * ‖y‖
    rw [one_mul, norm_toEuclideanLin_of_orthonormal hV]
  have hVt_le : ‖Vᵀ‖ ≤ 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose V).trans_le hV_le
  have hVtx : ‖Vᵀ.toEuclideanLin x‖ ≤ ‖x‖ :=
    (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Vᵀ).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) hVt_le)
  have hdiag : ‖(diagonal d).toEuclideanLin (Vᵀ.toEuclideanLin x)‖ ≤
      C * ‖Vᵀ.toEuclideanLin x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcoord : ((diagonal d).toEuclideanLin (Vᵀ.toEuclideanLin x)).ofLp k =
        d k * (Vᵀ.toEuclideanLin x).ofLp k := by
      change (diagonal d *ᵥ (Vᵀ.toEuclideanLin x).ofLp) k = _
      exact mulVec_diagonal d _ k
    rw [hcoord, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hd k))
      (sq_nonneg _)
  exact hdiag.trans (mul_le_mul_of_nonneg_left hVtx hC)

open scoped Matrix.Norms.L2Operator in
private lemma le_l2_opNorm_of_svd {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (k : r) :
    |σ k| ≤ ‖U * diagonal σ * Vᵀ‖ := by
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ U i k)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ V j k)
  have hact : (U * diagonal σ * Vᵀ).toEuclideanLin v = σ k • u := by
    ext i
    have hVv : Vᵀ *ᵥ (fun j ↦ V j k) = Pi.single k 1 := by
      ext l
      have hlk : (Vᵀ * V) l k = (1 : Matrix r r ℝ) l k := congrFun (congrFun hV l) k
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at hlk
      simpa only [mulVec, dotProduct, transpose_apply, Pi.single_apply, eq_comm] using hlk
    have hmul : ((U * diagonal σ * Vᵀ) *ᵥ v.ofLp) i = σ k * U i k := by
      change ((U * diagonal σ * Vᵀ) *ᵥ (fun j ↦ V j k)) i = _
      have hassoc : (U * diagonal σ * Vᵀ) *ᵥ (fun j ↦ V j k) =
          U *ᵥ (diagonal σ *ᵥ (Vᵀ *ᵥ (fun j ↦ V j k))) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hassoc, hVv,
        show diagonal σ *ᵥ Pi.single k (1 : ℝ) = σ k • Pi.single k 1 by
          ext l; rw [mulVec_diagonal]; by_cases hlk : l = k <;> simp [hlk],
        mulVec_smul, mulVec_single]
      simp
    simpa only [toEuclideanLin, toLpLin_apply, PiLp.smul_apply, smul_eq_mul, u] using hmul
  have hle := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (U * diagonal σ * Vᵀ)).le_opNorm v
  change ‖(U * diagonal σ * Vᵀ).toEuclideanLin v‖ ≤ ‖U * diagonal σ * Vᵀ‖ * ‖v‖ at hle
  rw [hact, norm_smul, Real.norm_eq_abs, norm_col_eq_one_real hU k, norm_col_eq_one_real hV k,
    mul_one, mul_one] at hle
  exact hle

private lemma rank_mul_left_of_transpose_mul_self {m n r : Type*} [Fintype m] [Finite n]
    [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    (U * A).rank = A.rank :=
  le_antisymm (rank_mul_le_right U A) <| by
    simpa only [← Matrix.mul_assoc, hU, Matrix.one_mul] using rank_mul_le_right Uᵀ (U * A)

private lemma rank_mul_diagonal_mul_transpose {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (d : r → ℝ) :
    (U * diagonal d * Vᵀ).rank = (Finset.univ.filter fun k : r ↦ d k ≠ 0).card := by
  classical
  have h1 : (U * diagonal d * Vᵀ).rank = (U * diagonal d).rank := by
    rw [← rank_transpose (U * diagonal d * Vᵀ), transpose_mul, transpose_transpose,
      rank_mul_left_of_transpose_mul_self hV, rank_transpose]
  rw [h1, rank_mul_left_of_transpose_mul_self hU, rank_diagonal, Fintype.card_subtype]

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_add_eq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * frobeniusBilin m n A B := by
  rw [← frobeniusBilin_self_eq_norm_sq, map_add]
  change frobeniusBilin m n (A + B) A + frobeniusBilin m n (A + B) B = _
  have h1 : frobeniusBilin m n (A + B) A = frobeniusBilin m n A A + frobeniusBilin m n B A := by
    simp only [map_add, LinearMap.add_apply]
  have h2 : frobeniusBilin m n (A + B) B = frobeniusBilin m n A B + frobeniusBilin m n B B := by
    simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, frobeniusBilin_symm B A, frobeniusBilin_self_eq_norm_sq,
    frobeniusBilin_self_eq_norm_sq]
  ring

private lemma submatrix_cols_orth {p : Type*} [Fintype p] {r a : ℕ}
    {Q : Matrix p (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (f : Fin a → Fin r)
    (hf : Function.Injective f) : (Q.submatrix id f)ᵀ * Q.submatrix id f = 1 := by
  ext x y
  have hxy : (Qᵀ * Q) (f x) (f y) = (1 : Matrix (Fin r) (Fin r) ℝ) (f x) (f y) :=
    congrFun (congrFun hQ (f x)) (f y)
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply] at hxy ⊢
  simpa only [hf.eq_iff] using hxy

private lemma submatrix_cols_disj {p : Type*} [Fintype p] {r k : ℕ} (hk : k ≤ r)
    {Q : Matrix p (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    (Q.submatrix id (Fin.castLE hk))ᵀ *
      Q.submatrix id (fun j : Fin (r - k) ↦ ⟨k + j.val, by omega⟩) = 0 := by
  ext x y
  have hne : (Fin.castLE hk x : Fin r) ≠ ⟨k + y.val, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hxy : (Qᵀ * Q) (Fin.castLE hk x) ⟨k + y.val, by omega⟩ =
      (1 : Matrix (Fin r) (Fin r) ℝ) (Fin.castLE hk x) ⟨k + y.val, by omega⟩ :=
    congrFun (congrFun hQ (Fin.castLE hk x)) ⟨k + y.val, by omega⟩
  rw [Matrix.one_apply_ne hne] at hxy
  simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.zero_apply]
    using hxy

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * frobeniusBilin m n A B := by
  have h := sq_frobeniusNorm_add_eq A (-B)
  rw [← sub_eq_add_neg, norm_neg, map_neg] at h
  linarith

end Helpers

/-! ### 1. Nonnegative Vector Shrinkage -/

section NonnegVecShrinkage

variable {ι : Type*}

/-- Coordinatewise nonnegative vector shrinkage (soft thresholding on `[0, ∞)`):
`(nonnegVecShrinkage ν x) i = max (x i - ν) 0`. -/
def nonnegVecShrinkage (ν : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (x i - ν) 0

/-- Definitional expansion of `Matrix.nonnegVecShrinkage`. -/
theorem nonnegVecShrinkage_def (ν : ℝ) (x : ι → ℝ) :
    nonnegVecShrinkage ν x = fun i ↦ max (x i - ν) 0 := rfl

@[simp, grind =]
theorem nonnegVecShrinkage_apply (ν : ℝ) (x : ι → ℝ) (i : ι) :
    nonnegVecShrinkage ν x i = max (x i - ν) 0 := rfl

/-- Nonnegativity of `Matrix.nonnegVecShrinkage`. -/
theorem nonnegVecShrinkage_nonneg (ν : ℝ) (x : ι → ℝ) (i : ι) :
    0 ≤ nonnegVecShrinkage ν x i :=
  le_max_right _ _

/-- At threshold `0`, nonnegative vector shrinkage acts as the identity on nonnegative vectors. -/
theorem nonnegVecShrinkage_zero_left {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    nonnegVecShrinkage 0 x = x :=
  funext fun i ↦ by rw [nonnegVecShrinkage_apply, sub_zero, max_eq_left (hx i)]

/-- For `0 ≤ ν`, nonnegative vector shrinkage fixes the zero vector. -/
theorem nonnegVecShrinkage_zero_right {ν : ℝ} (hν : 0 ≤ ν) :
    nonnegVecShrinkage ν (0 : ι → ℝ) = 0 :=
  funext fun _ ↦ by
    rw [nonnegVecShrinkage_apply, Pi.zero_apply, zero_sub, max_eq_right (by linarith)]

/-- On nonnegative coordinates with `0 ≤ ν`, `nonnegVecShrinkage` agrees with `Real.softThreshold`.
-/
theorem nonnegVecShrinkage_eq_softThreshold {ν : ℝ} {x : ι → ℝ} {i : ι}
    (hν : 0 ≤ ν) (hx : 0 ≤ x i) :
    nonnegVecShrinkage ν x i = Real.softThreshold ν (x i) := by
  rw [nonnegVecShrinkage_apply, Real.softThreshold_def,
    max_eq_right (by linarith : -x i - ν ≤ 0), sub_zero]

/-- Deadzone branch: if `x i ≤ ν`, then `nonnegVecShrinkage ν x i = 0`. -/
theorem nonnegVecShrinkage_of_le {ν : ℝ} {x : ι → ℝ} {i : ι} (h : x i ≤ ν) :
    nonnegVecShrinkage ν x i = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- Active branch: if `ν ≤ x i`, then `nonnegVecShrinkage ν x i = x i - ν`. -/
theorem nonnegVecShrinkage_of_ge {ν : ℝ} {x : ι → ℝ} {i : ι} (h : ν ≤ x i) :
    nonnegVecShrinkage ν x i = x i - ν :=
  max_eq_left (sub_nonneg.mpr h)

/-- Pointwise bound `nonnegVecShrinkage ν x i ≤ x i` for `0 ≤ ν` and `0 ≤ x i`. -/
theorem nonnegVecShrinkage_le {ν : ℝ} (hν : 0 ≤ ν) {x : ι → ℝ} {i : ι} (hx : 0 ≤ x i) :
    nonnegVecShrinkage ν x i ≤ x i :=
  max_le (sub_le_self (x i) hν) hx

/-- Deadzone characterization: `nonnegVecShrinkage ν x i = 0 ↔ x i ≤ ν`. -/
theorem nonnegVecShrinkage_eq_zero_iff (ν : ℝ) (x : ι → ℝ) (i : ι) :
    nonnegVecShrinkage ν x i = 0 ↔ x i ≤ ν := by
  rw [nonnegVecShrinkage_apply, max_eq_right_iff, sub_nonpos]

/-- Strict positivity characterization: `0 < nonnegVecShrinkage ν x i ↔ ν < x i`. -/
theorem nonnegVecShrinkage_pos_iff (ν : ℝ) (x : ι → ℝ) (i : ι) :
    0 < nonnegVecShrinkage ν x i ↔ ν < x i := by
  rw [nonnegVecShrinkage_apply, lt_max_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (lt_irrefl 0)
  · intro h; left; linarith

/-- Residual clamping identity: `x i - nonnegVecShrinkage ν x i = min (x i) ν`. -/
theorem sub_nonnegVecShrinkage_eq_min (ν : ℝ) (x : ι → ℝ) (i : ι) :
    x i - nonnegVecShrinkage ν x i = min (x i) ν := by
  rcases le_total (x i) ν with h | h
  · rw [nonnegVecShrinkage_of_le h, sub_zero, min_eq_left h]
  · rw [nonnegVecShrinkage_of_ge h, sub_sub_cancel, min_eq_right h]

/-- Nonnegativity of the residual coordinate `x i - nonnegVecShrinkage ν x i` for `0 ≤ ν, x i`. -/
theorem sub_nonnegVecShrinkage_nonneg {ν : ℝ} (hν : 0 ≤ ν) {x : ι → ℝ} {i : ι} (hx : 0 ≤ x i) :
    0 ≤ x i - nonnegVecShrinkage ν x i := by
  rw [sub_nonnegVecShrinkage_eq_min]; exact le_min hx hν

/-- Uniform residual upper bound: `x i - nonnegVecShrinkage ν x i ≤ ν`. -/
theorem sub_nonnegVecShrinkage_le (ν : ℝ) (x : ι → ℝ) (i : ι) :
    x i - nonnegVecShrinkage ν x i ≤ ν := by
  rw [sub_nonnegVecShrinkage_eq_min]; exact min_le_right _ _

/-- Coordinatewise shrinkage preserves antitone ordering. -/
theorem antitone_nonnegVecShrinkage [Preorder ι] {x : ι → ℝ} (hx : Antitone x) (ν : ℝ) :
    Antitone (nonnegVecShrinkage ν x) := fun _ _ hab ↦
  max_le_max_right 0 (sub_le_sub_right (hx hab) ν)

/-- The shrinkage residual `i ↦ x i - nonnegVecShrinkage ν x i` preserves antitone ordering. -/
theorem antitone_sub_nonnegVecShrinkage [Preorder ι] {x : ι → ℝ} (hx : Antitone x) (ν : ℝ) :
    Antitone (fun i ↦ x i - nonnegVecShrinkage ν x i) := fun a b hab ↦ by
  dsimp only
  rw [sub_nonnegVecShrinkage_eq_min, sub_nonnegVecShrinkage_eq_min]
  exact min_le_min_right ν (hx hab)

/-- `nonnegVecShrinkage` is antitone in the threshold parameter `ν`. -/
theorem nonnegVecShrinkage_antitone_threshold (x : ι → ℝ) {ν₁ ν₂ : ℝ} (h : ν₁ ≤ ν₂) (i : ι) :
    nonnegVecShrinkage ν₂ x i ≤ nonnegVecShrinkage ν₁ x i :=
  max_le_max_right 0 (sub_le_sub_left h (x i))

/-- Complementary slackness identity:
`(x i - nonnegVecShrinkage ν x i) * nonnegVecShrinkage ν x i = ν * nonnegVecShrinkage ν x i`. -/
theorem mul_sub_nonnegVecShrinkage_eq (ν : ℝ) (x : ι → ℝ) (i : ι) :
    (x i - nonnegVecShrinkage ν x i) * nonnegVecShrinkage ν x i =
      ν * nonnegVecShrinkage ν x i := by
  rcases le_total (x i) ν with h | h
  · rw [nonnegVecShrinkage_of_le h, mul_zero, mul_zero]
  · rw [sub_nonnegVecShrinkage_eq_min, min_eq_right h]

end NonnegVecShrinkage

/-! ### 2. Intrinsic Basis-Free Matrix Singular Value Thresholding -/

section SingularValueThreshold

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The **intrinsic matrix singular value thresholding (shrinkage) operator** `S_ν(Y)`, defined
basis-freely via the Hermitian continuous functional calculus on the Gram matrix `Yᵀ * Y`:
`singularValueThreshold ν Y = Y * cfc (fun s ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / √s else 0)
(Yᵀ * Y)`. For `ν ≥ 0`, it replaces each singular value `σ` of `Y` by `max (σ - ν) 0`; for
`ν ≤ 0`, it equals `Y`. -/
noncomputable def singularValueThreshold (ν : ℝ) (Y : Matrix m n ℝ) : Matrix m n ℝ :=
  Y * cfc (fun s : ℝ ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0) (Yᵀ * Y)

/-- Definitional expansion of `Matrix.singularValueThreshold`. -/
theorem singularValueThreshold_def (ν : ℝ) (Y : Matrix m n ℝ) :
    singularValueThreshold ν Y =
      Y * cfc (fun s : ℝ ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0)
        (Yᵀ * Y) := rfl

@[simp, grind =]
theorem singularValueThreshold_zero_right (ν : ℝ) :
    singularValueThreshold ν (0 : Matrix m n ℝ) = 0 := by
  rw [singularValueThreshold_def, Matrix.zero_mul]

/-- **SVD evaluation theorem (decomposition-independence)**: for any compact orthonormal SVD
`Y = U * diagonal σ * Vᵀ` (`Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ i, 0 ≤ σ i`) and any `ν ≥ 0`,
`singularValueThreshold ν Y = U * diagonal (nonnegVecShrinkage ν σ) * Vᵀ`. -/
theorem singularValueThreshold_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hY : Y = U * diagonal σ * Vᵀ) {ν : ℝ} (hν : 0 ≤ ν) :
    singularValueThreshold ν Y = U * diagonal (nonnegVecShrinkage ν σ) * Vᵀ := by
  let f : ℝ → ℝ := fun s ↦ if (max ν 0) ^ 2 < s then 1 - max ν 0 / Real.sqrt s else 0
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [ite_eq_right (not_lt.mpr (sq_nonneg (max ν 0)))]
  have hcfc : cfc f (Yᵀ * Y) = V * diagonal (fun k ↦ f (σ k ^ 2)) * Vᵀ := by
    rw [gram_eq_of_svd_real hU hY,
      cfc_conj_isometry_real hV (isHermitian_diagonal_real (fun k ↦ σ k ^ 2)) hf0,
      cfc_diagonal_real]
  have hdiag : diagonal σ * diagonal (fun k ↦ f (σ k ^ 2)) =
      diagonal (nonnegVecShrinkage ν σ) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext k
    dsimp only [f]
    rw [max_eq_left hν, Real.sqrt_sq (hσ k), nonnegVecShrinkage_apply]
    by_cases hk : ν < σ k
    · have hsq : ν ^ 2 < σ k ^ 2 := by nlinarith
      rw [ite_eq_left hsq, max_eq_left (sub_nonneg.mpr hk.le)]
      have hpos : σ k ≠ 0 := (lt_of_le_of_lt hν hk).ne'
      field_simp [hpos]
    · have hle : σ k ≤ ν := le_of_not_gt hk
      have hsq : ¬ ν ^ 2 < σ k ^ 2 := not_lt.mpr (pow_le_pow_left₀ (hσ k) hle 2)
      rw [ite_eq_right hsq, mul_zero, max_eq_right (sub_nonpos.mpr hle)]
  rw [singularValueThreshold_def]
  change Y * cfc f (Yᵀ * Y) = _
  rw [hcfc, hY]
  calc U * diagonal σ * Vᵀ * (V * diagonal (fun k ↦ f (σ k ^ 2)) * Vᵀ)
      = U * (diagonal σ * ((Vᵀ * V) * diagonal (fun k ↦ f (σ k ^ 2)))) * Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * diagonal (nonnegVecShrinkage ν σ) * Vᵀ := by rw [hV, Matrix.one_mul, hdiag]

/-- For every nonpositive threshold `ν ≤ 0`, `singularValueThreshold ν` is the identity. -/
theorem singularValueThreshold_eq_self_of_nonpos {ν : ℝ} (hν : ν ≤ 0) (Y : Matrix m n ℝ) :
    singularValueThreshold ν Y = Y := by
  have hmax : max ν 0 = 0 := max_eq_right hν
  have heq : singularValueThreshold ν Y = singularValueThreshold 0 Y := by
    simp only [singularValueThreshold_def, hmax, max_self]
  rw [heq]
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_compactSVD_pos Y
  rw [singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY le_rfl,
    nonnegVecShrinkage_zero_left (fun i ↦ (hσ i).le), ← hY]

@[simp, grind =]
theorem singularValueThreshold_zero_left (Y : Matrix m n ℝ) :
    singularValueThreshold 0 Y = Y :=
  singularValueThreshold_eq_self_of_nonpos le_rfl Y

@[simp, grind =]
theorem singularValueThreshold_neg (ν : ℝ) (Y : Matrix m n ℝ) :
    singularValueThreshold ν (-Y) = -singularValueThreshold ν Y := by
  have hgram : (-Y)ᵀ * (-Y) = Yᵀ * Y := by
    rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [singularValueThreshold_def, singularValueThreshold_def, hgram, Matrix.neg_mul]

/-- Singular value thresholding commutes with matrix transposition. -/
@[simp, grind =]
theorem singularValueThreshold_transpose [DecidableEq m] (ν : ℝ) (Y : Matrix m n ℝ) :
    (singularValueThreshold ν Y)ᵀ = singularValueThreshold ν Yᵀ := by
  rcases le_total ν 0 with hν | hν
  · rw [singularValueThreshold_eq_self_of_nonpos hν Y,
      singularValueThreshold_eq_self_of_nonpos hν Yᵀ]
  · obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_compactSVD_pos Y
    have hYt : Yᵀ = V * diagonal σ * Uᵀ := by
      conv_lhs => rw [hY]
      rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν,
      singularValueThreshold_eq_of_svd hV hU (fun i ↦ (hσ i).le) hYt hν,
      transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Left multiplication by an orthonormal-column matrix (`Qᵀ * Q = 1`) commutes with
`Matrix.singularValueThreshold`. -/
theorem singularValueThreshold_mul_left_of_transpose_mul_self {p : Type*} [Fintype p]
    [DecidableEq m] {Q : Matrix p m ℝ} (hQ : Qᵀ * Q = 1) (ν : ℝ) (Y : Matrix m n ℝ) :
    singularValueThreshold ν (Q * Y) = Q * singularValueThreshold ν Y := by
  have hgram : (Q * Y)ᵀ * (Q * Y) = Yᵀ * Y := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q Y, hQ, Matrix.one_mul]
  rw [singularValueThreshold_def, singularValueThreshold_def, hgram, Matrix.mul_assoc]

/-- Right multiplication by `Wᵀ` (`Wᵀ * W = 1`) commutes with `Matrix.singularValueThreshold`. -/
theorem singularValueThreshold_mul_transpose_of_transpose_mul_self {p : Type*} [Fintype p]
    [DecidableEq p] {W : Matrix p n ℝ} (hW : Wᵀ * W = 1)
    (ν : ℝ) (Y : Matrix m n ℝ) :
    singularValueThreshold ν (Y * Wᵀ) = singularValueThreshold ν Y * Wᵀ := by
  classical
  have h := singularValueThreshold_mul_left_of_transpose_mul_self hW ν Yᵀ
  have ht := congrArg Matrix.transpose h
  simp only [transpose_mul, transpose_transpose, singularValueThreshold_transpose] at ht
  exact ht

/-- `CompactSVD` specialization of `Matrix.singularValueThreshold_eq_of_svd`. -/
theorem CompactSVD.IsCompactSVD.singularValueThreshold_eq {p q r : ℕ} {D : CompactSVD p q r}
    {Y : Matrix (Fin p) (Fin q) ℝ} (h : D.IsCompactSVD Y) {ν : ℝ} (hν : 0 ≤ ν) :
    singularValueThreshold ν Y = D.U * diagonal (nonnegVecShrinkage ν D.s) * D.Vᵀ := by
  rcases (CompactSVD.isCompactSVD_iff D Y).mp h with ⟨hU, hV, hs, hY⟩
  exact singularValueThreshold_eq_of_svd hU hV hs hY hν

/-- Diagonal specialization of `Matrix.singularValueThreshold` for nonnegative diagonal entries. -/
theorem singularValueThreshold_diagonal_of_nonneg {d : n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ν : ℝ} (hν : 0 ≤ ν) :
    singularValueThreshold ν (diagonal d) = diagonal (nonnegVecShrinkage ν d) := by
  have h := singularValueThreshold_eq_of_svd (U := (1 : Matrix n n ℝ)) (V := 1)
    (σ := d) (Y := diagonal d) (by simp) (by simp) hd (by simp) hν
  simpa only [Matrix.one_mul, transpose_one, Matrix.mul_one] using h

/-- Diagonal specialization of `Matrix.singularValueThreshold` for arbitrary real diagonal entries,
matching `Real.softThreshold`. -/
theorem singularValueThreshold_diagonal (d : n → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    singularValueThreshold ν (diagonal d) = diagonal (fun i ↦ Real.softThreshold ν (d i)) := by
  let sgn : n → ℝ := fun i ↦ if d i < 0 then -1 else 1
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hU : (diagonal sgn)ᵀ * diagonal sgn = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [hsgn_sq]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have hY : diagonal d = diagonal sgn * diagonal (fun i ↦ |d i|) * (1 : Matrix n n ℝ)ᵀ := by
    rw [transpose_one, Matrix.mul_one, diagonal_mul_diagonal]
    congr 1; funext i; dsimp [sgn]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h), one_mul]
  rw [singularValueThreshold_eq_of_svd hU (by simp) (fun i ↦ abs_nonneg (d i)) hY hν,
    transpose_one, Matrix.mul_one, diagonal_mul_diagonal]
  congr 1; funext i
  rw [nonnegVecShrinkage_apply]
  dsimp [sgn]; split_ifs with h
  · rw [abs_of_neg h, Real.softThreshold_def,
      max_eq_right (by linarith : d i - ν ≤ 0), zero_sub]; ring
  · have hnn : 0 ≤ d i := not_lt.mp h
    rw [abs_of_nonneg hnn, one_mul, Real.softThreshold_def,
      max_eq_right (by linarith : -d i - ν ≤ 0), sub_zero]

/-- SVD formula for the shrinkage residual `Y - singularValueThreshold ν Y` (`0 ≤ ν`). -/
theorem sub_singularValueThreshold_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hY : Y = U * diagonal σ * Vᵀ) {ν : ℝ} (hν : 0 ≤ ν) :
    Y - singularValueThreshold ν Y = U * diagonal (fun i ↦ min (σ i) ν) * Vᵀ := by
  rw [singularValueThreshold_eq_of_svd hU hV hσ hY hν]
  conv_lhs => rw [hY]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, diagonal_apply_eq]
    exact sub_nonnegVecShrinkage_eq_min ν σ i
  · simp [hij]

/-- Nuclear norm of `singularValueThreshold ν Y` from any compact SVD (`0 ≤ ν`). -/
theorem nuclearNorm_singularValueThreshold_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hY : Y = U * diagonal σ * Vᵀ) {ν : ℝ} (hν : 0 ≤ ν) :
    nuclearNorm (singularValueThreshold ν Y) = ∑ i : r, nonnegVecShrinkage ν σ i := by
  rw [singularValueThreshold_eq_of_svd hU hV hσ hY hν]
  exact nuclearNorm_of_svd hU hV (fun i ↦ nonnegVecShrinkage_nonneg ν σ i)

/-- Singular value thresholding never increases the nuclear norm. -/
theorem nuclearNorm_singularValueThreshold_le (ν : ℝ) (Y : Matrix m n ℝ) :
    nuclearNorm (singularValueThreshold ν Y) ≤ nuclearNorm Y := by
  rcases le_total ν 0 with hν | hν
  · rw [singularValueThreshold_eq_self_of_nonpos hν Y]
  · obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_compactSVD_pos Y
    rw [nuclearNorm_singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν]
    conv_rhs => rw [hY, nuclearNorm_of_svd hU hV (fun i ↦ (hσ i).le)]
    exact Finset.sum_le_sum fun i _ ↦ nonnegVecShrinkage_le hν (hσ i).le

/-- Singular value thresholding never increases matrix rank. -/
theorem rank_singularValueThreshold_le (ν : ℝ) (Y : Matrix m n ℝ) :
    (singularValueThreshold ν Y).rank ≤ Y.rank := by
  rw [singularValueThreshold_def]
  exact rank_mul_le_left Y _

/-- Exact rank of `singularValueThreshold ν Y` from any compact SVD (`0 ≤ ν`): the count of
singular values strictly exceeding `ν`. -/
theorem rank_singularValueThreshold_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hY : Y = U * diagonal σ * Vᵀ) {ν : ℝ} (hν : 0 ≤ ν) :
    (singularValueThreshold ν Y).rank = (Finset.univ.filter fun i : r ↦ ν < σ i).card := by
  rw [singularValueThreshold_eq_of_svd hU hV hσ hY hν, rank_mul_diagonal_mul_transpose hU hV]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    nonnegVecShrinkage_eq_zero_iff, not_le]

/-- `CompactSVD` rank formula for `Matrix.singularValueThreshold`. -/
theorem CompactSVD.IsCompactSVD.rank_singularValueThreshold_eq {p q r : ℕ}
    {D : CompactSVD p q r} {Y : Matrix (Fin p) (Fin q) ℝ} (h : D.IsCompactSVD Y)
    {ν : ℝ} (hν : 0 ≤ ν) :
    (singularValueThreshold ν Y).rank = (Finset.univ.filter fun i : Fin r ↦ ν < D.s i).card := by
  rcases (CompactSVD.isCompactSVD_iff D Y).mp h with ⟨hU, hV, hs, hY⟩
  exact rank_singularValueThreshold_eq_of_svd hU hV hs hY hν

/-- Trace pairing between the shrinkage residual `Y - S_ν(Y)` and `S_ν(Y)` equals
`ν * nuclearNorm (S_ν(Y))` for all `0 ≤ ν`. -/
theorem trace_transpose_sub_singularValueThreshold_mul {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    ((Y - singularValueThreshold ν Y)ᵀ * singularValueThreshold ν Y).trace =
      ν * nuclearNorm (singularValueThreshold ν Y) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_compactSVD_pos Y
  have hS := singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν
  have hR := sub_singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν
  have hnn := nuclearNorm_singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν
  rw [hnn, hR, hS, trace_transpose_mul_eq_of_simultaneous_svd hU hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_nonnegVecShrinkage_eq_min, mul_sub_nonnegVecShrinkage_eq]

/-- Frobenius inner-product form of the residual–output alignment identity (`0 ≤ ν`). -/
theorem frobeniusBilin_sub_singularValueThreshold_self {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    frobeniusBilin m n (Y - singularValueThreshold ν Y) (singularValueThreshold ν Y) =
      ν * nuclearNorm (singularValueThreshold ν Y) := by
  rw [frobeniusBilin_eq_trace_transpose_mul]
  exact trace_transpose_sub_singularValueThreshold_mul hν Y

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm residual bound: for `0 ≤ ν`, `‖Y - singularValueThreshold ν Y‖₂ ≤ ν`. -/
theorem l2_opNorm_sub_singularValueThreshold_le {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    ‖Y - singularValueThreshold ν Y‖ ≤ ν := by
  obtain ⟨U, V, σ, hU, hV, hσ, hY⟩ := exists_compactSVD_pos Y
  rw [sub_singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hY hν]
  refine l2_opNorm_mul_diagonal_mul_transpose_le hU hV hν fun k ↦ ?_
  rw [abs_of_nonneg (le_min (hσ k).le hν)]
  exact min_le_right _ _

open scoped Matrix.Norms.L2Operator in
/-- Deadzone vanishing: if `0 ≤ ν` and `‖Y‖₂ ≤ ν`, then `singularValueThreshold ν Y = 0`. -/
theorem singularValueThreshold_of_l2_opNorm_le {ν : ℝ} (hν : 0 ≤ ν) {Y : Matrix m n ℝ}
    (hY : ‖Y‖ ≤ ν) : singularValueThreshold ν Y = 0 := by
  obtain ⟨U, V, σ, hU, hV, hσ, hYeq⟩ := exists_compactSVD_pos Y
  rw [singularValueThreshold_eq_of_svd hU hV (fun i ↦ (hσ i).le) hYeq hν]
  have hzero : nonnegVecShrinkage ν σ = 0 := funext fun k ↦ by
    have hk : σ k ≤ ‖Y‖ := by
      have := le_l2_opNorm_of_svd hU hV k (σ := σ)
      rwa [← hYeq, abs_of_pos (hσ k)] at this
    exact nonnegVecShrinkage_of_le (hk.trans hY)
  rw [hzero]
  simp

open scoped Matrix.Norms.L2Operator in
/-- Exact deadzone characterization: for `0 ≤ ν`, `singularValueThreshold ν Y = 0 ↔ ‖Y‖₂ ≤ ν`. -/
theorem singularValueThreshold_eq_zero_iff {ν : ℝ} (hν : 0 ≤ ν) {Y : Matrix m n ℝ} :
    singularValueThreshold ν Y = 0 ↔ ‖Y‖ ≤ ν :=
  ⟨fun h0 ↦ by
    have hle := l2_opNorm_sub_singularValueThreshold_le hν Y
    rwa [h0, sub_zero] at hle,
   singularValueThreshold_of_l2_opNorm_le hν⟩

end SingularValueThreshold

/-! ### 3. Nuclear-Norm Proximal Objective and Subdifferential Optimality -/

section ProximalOptimality

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- The nuclear-norm proximal objective
`nuclearProxObj ν Y X = ν * nuclearNorm X + (1 / 2) * ‖X - Y‖_F ^ 2`. -/
noncomputable def nuclearProxObj (ν : ℝ) (Y X : Matrix m n ℝ) : ℝ :=
  ν * nuclearNorm X + (1 / 2) * ‖X - Y‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `Matrix.nuclearProxObj`. -/
theorem nuclearProxObj_def (ν : ℝ) (Y X : Matrix m n ℝ) :
    nuclearProxObj ν Y X = ν * nuclearNorm X + (1 / 2) * ‖X - Y‖ ^ 2 := rfl

open scoped Matrix.Norms.Frobenius in
@[simp, grind =]
theorem nuclearProxObj_zero_left (Y X : Matrix m n ℝ) :
    nuclearProxObj 0 Y X = (1 / 2) * ‖X - Y‖ ^ 2 := by
  rw [nuclearProxObj_def, zero_mul, zero_add]

open scoped Matrix.Norms.Frobenius in
private lemma sq_frobeniusNorm_convex_combo {p q : Type*} [Fintype p] [Fintype q]
    (Y X₁ X₂ : Matrix p q ℝ) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • X₁ + b • X₂) - Y‖ ^ 2 + a * b * ‖X₁ - X₂‖ ^ 2 =
      a * ‖X₁ - Y‖ ^ 2 + b * ‖X₂ - Y‖ ^ 2 := by
  have hdecomp : (a • X₁ + b • X₂) - Y = a • (X₁ - Y) + b • (X₂ - Y) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc a * X₁ i j + b * X₂ i j - Y i j
        = a * X₁ i j + b * X₂ i j - (a + b) * Y i j := by rw [hab, one_mul]
      _ = a * (X₁ i j - Y i j) + b * (X₂ i j - Y i j) := by ring
  have hdiff : X₁ - X₂ = (X₁ - Y) - (X₂ - Y) := by abel
  have h1 := sq_frobeniusNorm_add_eq (a • (X₁ - Y)) (b • (X₂ - Y))
  have h2 := sq_frobeniusNorm_sub_eq (X₁ - Y) (X₂ - Y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  rw [hdecomp, hdiff, h1, h2]
  have hab2 : a ^ 2 + a * b = a := by linear_combination a * hab
  have hba2 : b ^ 2 + a * b = b := by linear_combination b * hab
  linear_combination ‖X₁ - Y‖ ^ 2 * hab2 + ‖X₂ - Y‖ ^ 2 * hba2

open scoped Matrix.Norms.Frobenius in
/-- Strong convexity of `nuclearProxObj ν Y` for `0 ≤ ν`: for `a, b ≥ 0` with `a + b = 1`,
`nuclearProxObj ν Y (a • X₁ + b • X₂) + (a * b / 2) * ‖X₁ - X₂‖_F^2 ≤
a * nuclearProxObj ν Y X₁ + b * nuclearProxObj ν Y X₂`. -/
theorem nuclearProxObj_strong_convex {ν : ℝ} (hν : 0 ≤ ν) (Y X₁ X₂ : Matrix m n ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    nuclearProxObj ν Y (a • X₁ + b • X₂) + (a * b / 2) * ‖X₁ - X₂‖ ^ 2 ≤
      a * nuclearProxObj ν Y X₁ + b * nuclearProxObj ν Y X₂ := by
  have hnn : nuclearNorm (a • X₁ + b • X₂) ≤ a * nuclearNorm X₁ + b * nuclearNorm X₂ :=
    convexOn_nuclearNorm.2 (Set.mem_univ X₁) (Set.mem_univ X₂) ha hb hab
  have hsq := sq_frobeniusNorm_convex_combo Y X₁ X₂ hab
  simp only [nuclearProxObj_def]
  have hmul : ν * nuclearNorm (a • X₁ + b • X₂) ≤ ν * (a * nuclearNorm X₁ + b * nuclearNorm X₂) :=
    mul_le_mul_of_nonneg_left hnn hν
  linarith

/-- For `0 ≤ ν`, `nuclearProxObj ν Y` is convex on `Matrix m n ℝ`. -/
theorem convexOn_nuclearProxObj {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    ConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) (nuclearProxObj ν Y) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨convex_univ, fun X₁ _ X₂ _ a b ha hb hab ↦ ?_⟩
  have hsc := nuclearProxObj_strong_convex hν Y X₁ X₂ ha hb hab
  have hpen : 0 ≤ (a * b / 2) * ‖X₁ - X₂‖ ^ 2 := by positivity
  simpa only [smul_eq_mul] using show nuclearProxObj ν Y (a • X₁ + b • X₂) ≤
    a * nuclearProxObj ν Y X₁ + b * nuclearProxObj ν Y X₂ by linarith

/-- For `0 ≤ ν`, `nuclearProxObj ν Y` is strictly convex on `Matrix m n ℝ`. -/
theorem strictConvexOn_nuclearProxObj {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    StrictConvexOn ℝ (Set.univ : Set (Matrix m n ℝ)) (nuclearProxObj ν Y) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨convex_univ, fun X₁ _ X₂ _ hne a b ha hb hab ↦ ?_⟩
  have hsc := nuclearProxObj_strong_convex hν Y X₁ X₂ ha.le hb.le hab
  have hnorm_pos : 0 < ‖X₁ - X₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpen : 0 < (a * b / 2) * ‖X₁ - X₂‖ ^ 2 := by positivity
  simpa only [smul_eq_mul] using show nuclearProxObj ν Y (a • X₁ + b • X₂) <
    a * nuclearProxObj ν Y X₁ + b * nuclearProxObj ν Y X₂ by linarith

/-- **Variational subgradient inequality** (valid for ALL `0 ≤ ν`, including `ν = 0`):
`ν * nuclearNorm (S_ν(Y)) + ⟨Y - S_ν(Y), Z - S_ν(Y)⟩_F ≤ ν * nuclearNorm Z`. -/
theorem subgradient_ineq_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν) (Y Z : Matrix m n ℝ) :
    ν * nuclearNorm (singularValueThreshold ν Y) +
        frobeniusBilin m n (Y - singularValueThreshold ν Y) (Z - singularValueThreshold ν Y) ≤
      ν * nuclearNorm Z := by
  set S := singularValueThreshold ν Y
  have hlin : frobeniusBilin m n (Y - S) (Z - S) =
      ((Y - S)ᵀ * Z).trace - ((Y - S)ᵀ * S).trace := by
    rw [frobeniusBilin_eq_trace_transpose_mul, Matrix.mul_sub, trace_sub]
  rw [hlin, trace_transpose_sub_singularValueThreshold_mul hν Y]
  open scoped Matrix.Norms.L2Operator in
  have hdual : ((Y - S)ᵀ * Z).trace ≤ ν * nuclearNorm Z :=
    (le_abs_self _).trans <| (abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (Y - S) Z).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_sub_singularValueThreshold_le hν Y)
        (nuclearNorm_nonneg Z))
  linarith

/-- **Subdifferential inclusion**: for `0 < ν`,
`(ν⁻¹ : ℝ) • (Y - singularValueThreshold ν Y) ∈ nuclearNormSubdiff (singularValueThreshold ν Y)`.
-/
theorem sub_singularValueThreshold_mem_smul_nuclearNormSubdiff {ν : ℝ} (hν : 0 < ν)
    (Y : Matrix m n ℝ) :
    (ν⁻¹ : ℝ) • (Y - singularValueThreshold ν Y) ∈
      nuclearNormSubdiff (singularValueThreshold ν Y) := by
  rw [mem_nuclearNormSubdiff_iff]
  intro Z
  have hineq := subgradient_ineq_singularValueThreshold hν.le Y Z
  rw [frobeniusBilin_eq_trace_transpose_mul] at hineq
  have htr : (((ν⁻¹ : ℝ) • (Y - singularValueThreshold ν Y))ᵀ *
      (Z - singularValueThreshold ν Y)).trace =
      ν⁻¹ * ((Y - singularValueThreshold ν Y)ᵀ * (Z - singularValueThreshold ν Y)).trace := by
    rw [transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [htr]
  have hscaled := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hν.le)
  have hν_ne : ν ≠ 0 := hν.ne'
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hν_ne, one_mul, ← mul_assoc,
    inv_mul_cancel₀ hν_ne, one_mul] at hscaled
  exact hscaled

/-- **Explicit Case 1 subgradient witness**: when every singular value of `Y = U * diagonal σ * Vᵀ`
strictly exceeds `ν > 0`, the zero matrix `W = 0` witnesses
`ν⁻¹ • (Y - singularValueThreshold ν Y) = U * Vᵀ + 0 ∈ nuclearNormSubdiff (S_ν(Y))`. -/
theorem isNuclearSubgradWitness_zero_of_forall_lt {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hY : Y = U * diagonal σ * Vᵀ)
    {ν : ℝ} (hν : 0 < ν) (hgt : ∀ i : r, ν < σ i) :
    singularValueThreshold ν Y = U * diagonal (fun i ↦ σ i - ν) * Vᵀ ∧
      (ν⁻¹ : ℝ) • (Y - singularValueThreshold ν Y) = U * Vᵀ + 0 ∧
      IsNuclearSubgradWitness U V (0 : Matrix m n ℝ) := by
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ (hν.trans (hgt i)).le
  have hS : singularValueThreshold ν Y = U * diagonal (fun i ↦ σ i - ν) * Vᵀ := by
    rw [singularValueThreshold_eq_of_svd hU hV hσ hY hν.le]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact nonnegVecShrinkage_of_ge (hgt i).le
    · simp [hij]
  refine ⟨hS, ?_, ?_⟩
  · have hR : Y - singularValueThreshold ν Y = ν • (U * Vᵀ) := by
      rw [sub_singularValueThreshold_eq_of_svd hU hV hσ hY hν.le]
      have hmin : (fun i ↦ min (σ i) ν) = fun _ ↦ ν := funext fun i ↦ min_eq_right (hgt i).le
      rw [hmin, show diagonal (fun _ : r ↦ ν) = ν • (1 : Matrix r r ℝ) by
        ext i j; by_cases hij : i = j <;> simp [hij],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hR, smul_smul, inv_mul_cancel₀ hν.ne', one_smul, add_zero]
  · open scoped Matrix.Norms.L2Operator in
    exact ⟨Matrix.mul_zero _, Matrix.zero_mul _, by simp⟩

/-- **Explicit Case 2 split subgradient witness**: given `Y = U * diagonal σ * Vᵀ` (`Fin r`) and a
cutoff `k ≤ r` separating `ν < σ i` (`i < k`) from `σ i ≤ ν` (`k ≤ i`), the leading `k` singular
vectors `(U₁, V₁)` give a strictly positive compact SVD of `singularValueThreshold ν Y` and the
trailing tail `W = U₂ * diagonal (σ₂ / ν) * V₂ᵀ` is an explicit `IsNuclearSubgradWitness U₁ V₁ W`
satisfying `ν⁻¹ • (Y - singularValueThreshold ν Y) = U₁ * V₁ᵀ + W`. -/
theorem exists_isNuclearSubgradWitness_split_of_svd {r k : ℕ} (hk : k ≤ r)
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ} {Y : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hY : Y = U * diagonal σ * Vᵀ) {ν : ℝ} (hν : 0 < ν)
    (hgt : ∀ i : Fin r, i.val < k → ν < σ i) (hle : ∀ i : Fin r, k ≤ i.val → σ i ≤ ν) :
    let U₁ : Matrix m (Fin k) ℝ := U.submatrix id (Fin.castLE hk)
    let V₁ : Matrix n (Fin k) ℝ := V.submatrix id (Fin.castLE hk)
    let σ₁ : Fin k → ℝ := fun i ↦ σ (Fin.castLE hk i) - ν
    let U₂ : Matrix m (Fin (r - k)) ℝ := U.submatrix id fun j ↦ ⟨k + j.val, by omega⟩
    let V₂ : Matrix n (Fin (r - k)) ℝ := V.submatrix id fun j ↦ ⟨k + j.val, by omega⟩
    let W : Matrix m n ℝ := U₂ * diagonal (fun j ↦ σ ⟨k + j.val, by omega⟩ / ν) * V₂ᵀ
    U₁ᵀ * U₁ = 1 ∧ V₁ᵀ * V₁ = 1 ∧ (∀ i, 0 < σ₁ i) ∧
      singularValueThreshold ν Y = U₁ * diagonal σ₁ * V₁ᵀ ∧
      (ν⁻¹ : ℝ) • (Y - singularValueThreshold ν Y) = U₁ * V₁ᵀ + W ∧
      IsNuclearSubgradWitness U₁ V₁ W := by
  intro U₁ V₁ σ₁ U₂ V₂ W
  have hf2 : Function.Injective (fun j : Fin (r - k) ↦ (⟨k + j.val, by omega⟩ : Fin r)) :=
    fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  have hU₁ : U₁ᵀ * U₁ = 1 := submatrix_cols_orth hU (Fin.castLE hk) (Fin.castLE_injective hk)
  have hV₁ : V₁ᵀ * V₁ = 1 := submatrix_cols_orth hV (Fin.castLE hk) (Fin.castLE_injective hk)
  have hU₂ : U₂ᵀ * U₂ = 1 := submatrix_cols_orth hU _ hf2
  have hV₂ : V₂ᵀ * V₂ = 1 := submatrix_cols_orth hV _ hf2
  have sum_split : ∀ f : Fin r → ℝ,
      ∑ l : Fin r, f l =
        (∑ i : Fin k, f (Fin.castLE hk i)) +
          ∑ j : Fin (r - k), f ⟨k + j.val, by omega⟩ := fun f ↦ by
    let e : Fin k ⊕ Fin (r - k) ≃ Fin r :=
      (finSumFinEquiv (m := k) (n := r - k)).trans (finCongr (Nat.add_sub_cancel' hk))
    rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
  have mul_diag_apply : ∀ {s : ℕ} (A : Matrix m (Fin s) ℝ) (B : Matrix n (Fin s) ℝ)
      (d : Fin s → ℝ) (a : m) (b : n),
      (A * diagonal d * Bᵀ) a b = ∑ l : Fin s, A a l * d l * B b l := fun A B d a b ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_diagonal, transpose_apply]
  refine ⟨hU₁, hV₁, fun i ↦ sub_pos.mpr (hgt _ i.isLt), ?_, ?_, ?_⟩
  · rw [singularValueThreshold_eq_of_svd hU hV hσ hY hν.le]
    ext a b
    rw [mul_diag_apply, mul_diag_apply, sum_split]
    have htail : ∑ j : Fin (r - k),
        U a ⟨k + j.val, by omega⟩ * nonnegVecShrinkage ν σ ⟨k + j.val, by omega⟩ *
          V b ⟨k + j.val, by omega⟩ = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [nonnegVecShrinkage_of_le (hle _ (by dsimp; omega)), mul_zero, zero_mul]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nonnegVecShrinkage_of_ge (hgt _ i.isLt).le]; rfl
  · rw [sub_singularValueThreshold_eq_of_svd hU hV hσ hY hν.le]
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul, mul_diag_apply, sum_split, mul_add, Matrix.add_apply,
      Matrix.mul_apply]
    dsimp only [W]
    rw [mul_diag_apply, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [min_eq_right (hgt _ i.isLt).le, transpose_apply]
      change ν⁻¹ * (U a (Fin.castLE hk i) * ν * V b (Fin.castLE hk i)) =
        U a (Fin.castLE hk i) * V b (Fin.castLE hk i)
      field_simp [hν.ne']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [min_eq_left (hle _ (by dsimp; omega))]
      change ν⁻¹ * (U a ⟨k + j.val, by omega⟩ * σ ⟨k + j.val, by omega⟩ * V b ⟨k +
          j.val, by omega⟩) =
        U a ⟨k + j.val, by omega⟩ * (σ ⟨k + j.val, by omega⟩ / ν) * V b ⟨k + j.val, by omega⟩
      field_simp [hν.ne']
  · open scoped Matrix.Norms.L2Operator in
    refine ⟨?_, ?_, ?_⟩
    · have hU12 : U₁ᵀ * U₂ = 0 := submatrix_cols_disj hk hU
      dsimp only [W]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU12, Matrix.zero_mul, Matrix.zero_mul]
    · have hV12 : V₁ᵀ * V₂ = 0 := submatrix_cols_disj hk hV
      dsimp only [W]
      have hV21 : V₂ᵀ * V₁ = 0 := by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg Matrix.transpose hV12
      rw [Matrix.mul_assoc (U₂ * _) V₂ᵀ V₁, hV21, Matrix.mul_zero]
    · refine l2_opNorm_mul_diagonal_mul_transpose_le hU₂ hV₂ zero_le_one fun j ↦ ?_
      have hj_nn : 0 ≤ σ ⟨k + j.val, by omega⟩ / ν := div_nonneg (hσ _) hν.le
      rw [abs_of_nonneg hj_nn, div_le_one hν]
      exact hle _ (by dsimp; omega)

open scoped Matrix.Norms.Frobenius in
/-- **Strong quadratic growth gap**: for `0 ≤ ν` and every `X : Matrix m n ℝ`,
`nuclearProxObj ν Y (S_ν(Y)) + (1 / 2) * ‖X - S_ν(Y)‖_F ^ 2 ≤ nuclearProxObj ν Y X`. -/
theorem nuclearProxObj_gap_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν) (Y X : Matrix m n ℝ) :
    nuclearProxObj ν Y (singularValueThreshold ν Y) +
        (1 / 2) * ‖X - singularValueThreshold ν Y‖ ^ 2 ≤
      nuclearProxObj ν Y X := by
  set S := singularValueThreshold ν Y
  have hpol : ‖X - Y‖ ^ 2 =
      ‖X - S‖ ^ 2 + ‖S - Y‖ ^ 2 - 2 * frobeniusBilin m n (Y - S) (X - S) := by
    have hadd := sq_frobeniusNorm_add_eq (X - S) (S - Y)
    rw [show (X - S) + (S - Y) = X - Y by abel,
      show S - Y = -(Y - S) by abel, norm_neg, map_neg, frobeniusBilin_symm] at hadd
    have heq : ‖S - Y‖ = ‖Y - S‖ := by rw [← norm_neg (S - Y), neg_sub]
    rw [heq]
    linarith
  have hsub := subgradient_ineq_singularValueThreshold hν Y X
  simp only [nuclearProxObj_def]
  linarith

/-- `singularValueThreshold ν Y` globally minimizes `nuclearProxObj ν Y` for `0 ≤ ν`. -/
theorem isMin_nuclearProxObj_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν) (Y X : Matrix m n ℝ) :
    nuclearProxObj ν Y (singularValueThreshold ν Y) ≤ nuclearProxObj ν Y X := by
  open scoped Matrix.Norms.Frobenius in
  have hgap := nuclearProxObj_gap_singularValueThreshold hν Y X
  linarith [sq_nonneg ‖X - singularValueThreshold ν Y‖]

/-- `IsMinOn` formulation of global proximal optimality for `singularValueThreshold ν Y`. -/
theorem isMinOn_nuclearProxObj_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν) (Y : Matrix m n ℝ) :
    IsMinOn (nuclearProxObj ν Y) Set.univ (singularValueThreshold ν Y) :=
  isMinOn_univ_iff.mpr (isMin_nuclearProxObj_singularValueThreshold hν Y)

/-- Comparison at the proximal minimum: for `0 ≤ ν`, `nuclearProxObj ν Y X₀ ≤ nuclearProxObj ν Y
(S_ν(Y))` holds if and only if `X₀ = S_ν(Y)`. -/
theorem nuclearProxObj_le_iff_eq_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν)
    (Y X₀ : Matrix m n ℝ) :
    nuclearProxObj ν Y X₀ ≤ nuclearProxObj ν Y (singularValueThreshold ν Y) ↔
      X₀ = singularValueThreshold ν Y := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  open scoped Matrix.Norms.Frobenius in
  have hgap := nuclearProxObj_gap_singularValueThreshold hν Y X₀
  have hsq : ‖X₀ - singularValueThreshold ν Y‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- **Unique global proximal optimality**: for `0 ≤ ν`, `X₀` minimizes `nuclearProxObj ν Y` over
`Matrix m n ℝ` if and only if `X₀ = singularValueThreshold ν Y`. -/
theorem isMin_nuclearProxObj_iff_eq_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν)
    (Y X₀ : Matrix m n ℝ) :
    (∀ X : Matrix m n ℝ, nuclearProxObj ν Y X₀ ≤ nuclearProxObj ν Y X) ↔
      X₀ = singularValueThreshold ν Y :=
  ⟨fun hmin ↦ (nuclearProxObj_le_iff_eq_singularValueThreshold hν Y X₀).mp
      (hmin (singularValueThreshold ν Y)),
   fun h ↦ h ▸ isMin_nuclearProxObj_singularValueThreshold hν Y⟩

/-- **First-order variational optimality characterization** (valid for ALL `0 ≤ ν`):
`X₀ = singularValueThreshold ν Y` iff `Y - X₀` satisfies the `ν`-scaled subgradient inequality
at `X₀`. -/
theorem subgradient_ineq_iff_eq_singularValueThreshold {ν : ℝ} (hν : 0 ≤ ν)
    (Y X₀ : Matrix m n ℝ) :
    (∀ Z : Matrix m n ℝ, ν * nuclearNorm X₀ + frobeniusBilin m n (Y - X₀) (Z - X₀) ≤
        ν * nuclearNorm Z) ↔
      X₀ = singularValueThreshold ν Y := by
  refine ⟨fun hsub ↦ (isMin_nuclearProxObj_iff_eq_singularValueThreshold hν Y X₀).mp fun Z ↦ ?_,
    fun h ↦ h ▸ subgradient_ineq_singularValueThreshold hν Y⟩
  open scoped Matrix.Norms.Frobenius in
  have hpol : ‖Z - Y‖ ^ 2 =
      ‖Z - X₀‖ ^ 2 + ‖X₀ - Y‖ ^ 2 - 2 * frobeniusBilin m n (Y - X₀) (Z - X₀) := by
    have hadd := sq_frobeniusNorm_add_eq (Z - X₀) (X₀ - Y)
    rw [show (Z - X₀) + (X₀ - Y) = Z - Y by abel,
      show X₀ - Y = -(Y - X₀) by abel, norm_neg, map_neg, frobeniusBilin_symm] at hadd
    have heq : ‖X₀ - Y‖ = ‖Y - X₀‖ := by rw [← norm_neg (X₀ - Y), neg_sub]
    rw [heq]
    linarith
  have hZ := hsub Z
  simp only [nuclearProxObj_def]
  linarith [sq_nonneg ‖Z - X₀‖]

/-- **Subdifferential optimality characterization** (for `0 < ν`):
`(ν⁻¹ : ℝ) • (Y - X₀) ∈ nuclearNormSubdiff X₀ ↔ X₀ = singularValueThreshold ν Y`. -/
theorem mem_nuclearNormSubdiff_iff_eq_singularValueThreshold {ν : ℝ} (hν : 0 < ν)
    (Y X₀ : Matrix m n ℝ) :
    (ν⁻¹ : ℝ) • (Y - X₀) ∈ nuclearNormSubdiff X₀ ↔ X₀ = singularValueThreshold ν Y := by
  rw [← subgradient_ineq_iff_eq_singularValueThreshold hν.le Y X₀, mem_nuclearNormSubdiff_iff]
  refine forall_congr' fun Z ↦ ?_
  have htr : (((ν⁻¹ : ℝ) • (Y - X₀))ᵀ * (Z - X₀)).trace =
      ν⁻¹ * frobeniusBilin m n (Y - X₀) (Z - X₀) := by
    rw [transpose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      frobeniusBilin_eq_trace_transpose_mul]
  rw [htr]
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_left h hν.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul] at hm
    exact hm
  · intro h
    have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hν.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hν.ne', one_mul] at hm
    exact hm

end ProximalOptimality

/-! ### 4. Firm Non-Expansiveness, Trace Decomposition, and Continuity -/

section NonExpansiveness

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Monotonicity of the shrinkage residual**: for every `ν : ℝ` and all `Y₁, Y₂ : Matrix m n ℝ`,
`0 ≤ ⟨(Y₁ - S_ν(Y₁)) - (Y₂ - S_ν(Y₂)), S_ν(Y₁) - S_ν(Y₂)⟩_F`. -/
theorem frobenius_inner_sub_singularValueThreshold_nonneg (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    0 ≤ frobeniusBilin m n
      ((Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂))
      (singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂) := by
  rcases le_total ν 0 with hν | hν
  · rw [singularValueThreshold_eq_self_of_nonpos hν Y₁,
      singularValueThreshold_eq_self_of_nonpos hν Y₂, sub_self, sub_self, sub_self, map_zero,
      LinearMap.zero_apply]
  · set S₁ := singularValueThreshold ν Y₁
    set S₂ := singularValueThreshold ν Y₂
    have h1 := subgradient_ineq_singularValueThreshold hν Y₁ S₂
    have h2 := subgradient_ineq_singularValueThreshold hν Y₂ S₁
    have hlin : frobeniusBilin m n ((Y₁ - S₁) - (Y₂ - S₂)) (S₁ - S₂) =
        -(frobeniusBilin m n (Y₁ - S₁) (S₂ - S₁) + frobeniusBilin m n (Y₂ - S₂) (S₁ - S₂)) := by
      have hsub1 : frobeniusBilin m n (Y₁ - S₁) (S₂ - S₁) =
          -frobeniusBilin m n (Y₁ - S₁) (S₁ - S₂) := by
        rw [show S₂ - S₁ = -(S₁ - S₂) by abel, map_neg]
      rw [map_sub (frobeniusBilin m n), LinearMap.sub_apply, hsub1]
      ring
    linarith

open scoped Matrix.Norms.Frobenius in
/-- Exact Pythagorean–cross-term decomposition of `‖Y₁ - Y₂‖_F ^ 2`. -/
theorem sq_frobeniusNorm_sub_eq_singularValueThreshold_add (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    ‖Y₁ - Y₂‖ ^ 2 =
      ‖singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂‖ ^ 2 +
        ‖(Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂)‖ ^ 2 +
        2 * frobeniusBilin m n
          ((Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂))
          (singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂) := by
  set S₁ := singularValueThreshold ν Y₁
  set S₂ := singularValueThreshold ν Y₂
  have hdecomp : Y₁ - Y₂ = (S₁ - S₂) + ((Y₁ - S₁) - (Y₂ - S₂)) := by abel
  conv_lhs => rw [hdecomp]
  rw [sq_frobeniusNorm_add_eq, frobeniusBilin_symm (S₁ - S₂)]

open scoped Matrix.Norms.Frobenius in
/-- **Firm non-expansiveness** of matrix singular value thresholding: for every `ν : ℝ` and all
`Y₁, Y₂ : Matrix m n ℝ`,
`‖S_ν(Y₁) - S_ν(Y₂)‖_F ^ 2 + ‖(Y₁ - S_ν(Y₁)) - (Y₂ - S_ν(Y₂))‖_F ^ 2 ≤ ‖Y₁ - Y₂‖_F ^ 2`. -/
theorem firmly_nonexpansive_singularValueThreshold (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    ‖singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂‖ ^ 2 +
        ‖(Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂)‖ ^ 2 ≤
      ‖Y₁ - Y₂‖ ^ 2 := by
  have hid := sq_frobeniusNorm_sub_eq_singularValueThreshold_add ν Y₁ Y₂
  have hcross := frobenius_inner_sub_singularValueThreshold_nonneg ν Y₁ Y₂
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius non-expansiveness**: for every `ν : ℝ` and all `Y₁, Y₂ : Matrix m n ℝ`,
`‖S_ν(Y₁) - S_ν(Y₂)‖_F ≤ ‖Y₁ - Y₂‖_F`. -/
theorem frobenius_norm_singularValueThreshold_sub_le (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    ‖singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂‖ ≤ ‖Y₁ - Y₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hfirm := firmly_nonexpansive_singularValueThreshold ν Y₁ Y₂
  linarith [sq_nonneg ‖(Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂)‖]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm contraction toward the origin: `‖S_ν(Y)‖_F ≤ ‖Y‖_F`. -/
theorem frobenius_norm_singularValueThreshold_le (ν : ℝ) (Y : Matrix m n ℝ) :
    ‖singularValueThreshold ν Y‖ ≤ ‖Y‖ := by
  simpa only [singularValueThreshold_zero_right, sub_zero] using
    frobenius_norm_singularValueThreshold_sub_le ν Y 0

open scoped Matrix.Norms.Frobenius in
/-- For every `ν : ℝ`, `singularValueThreshold ν` is `1`-Lipschitz in the Frobenius norm. -/
theorem lipschitzWith_singularValueThreshold (ν : ℝ) :
    LipschitzWith 1 (singularValueThreshold ν : Matrix m n ℝ → Matrix m n ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro Y₁ Y₂
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    frobenius_norm_singularValueThreshold_sub_le ν Y₁ Y₂

/-- `Matrix.singularValueThreshold ν` is continuous on `Matrix m n ℝ` for every `ν : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_singularValueThreshold (ν : ℝ) :
    Continuous (singularValueThreshold ν : Matrix m n ℝ → Matrix m n ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  exact (lipschitzWith_singularValueThreshold ν).continuous

open scoped Matrix.Norms.Frobenius in
/-- **Zero-shrinkage equality characterization**: for every `ν : ℝ` and all `Y₁, Y₂`,
`‖S_ν(Y₁) - S_ν(Y₂)‖_F = ‖Y₁ - Y₂‖_F ↔ S_ν(Y₁) - S_ν(Y₂) = Y₁ - Y₂`. -/
theorem frobenius_norm_singularValueThreshold_sub_eq_iff (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    ‖singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂‖ = ‖Y₁ - Y₂‖ ↔
      singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂ = Y₁ - Y₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hfirm := firmly_nonexpansive_singularValueThreshold ν Y₁ Y₂
  rw [heq] at hfirm
  have hres0 : ‖(Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hdiff0 : (Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hres0)
  calc singularValueThreshold ν Y₁ - singularValueThreshold ν Y₂
      = (Y₁ - Y₂) - ((Y₁ - singularValueThreshold ν Y₁) - (Y₂ - singularValueThreshold ν Y₂)) := by
          abel
    _ = Y₁ - Y₂ := by rw [hdiff0, sub_zero]

open scoped Matrix.Norms.Frobenius in
/-- **Trace-form Frobenius gap decomposition**:
`‖Y₁ - Y₂‖_F ^ 2 - ‖S₁ - S₂‖_F ^ 2 = ‖Y₁ - S₁‖_F ^ 2 + ‖Y₂ - S₂‖_F ^ 2 -
2 * tr((Y₁ - S₁)ᵀ (Y₂ - S₂)) + 2 * tr((S₁ - S₂)ᵀ ((Y₁ - S₁) - (Y₂ - S₂)))`. -/
theorem sq_frobeniusNorm_sub_sub_sq_singularValueThreshold_eq_trace
    (ν : ℝ) (Y₁ Y₂ : Matrix m n ℝ) :
    let S₁ := singularValueThreshold ν Y₁
    let S₂ := singularValueThreshold ν Y₂
    ‖Y₁ - Y₂‖ ^ 2 - ‖S₁ - S₂‖ ^ 2 =
      ‖Y₁ - S₁‖ ^ 2 + ‖Y₂ - S₂‖ ^ 2 - 2 * ((Y₁ - S₁)ᵀ * (Y₂ - S₂)).trace +
        2 * ((S₁ - S₂)ᵀ * ((Y₁ - S₁) - (Y₂ - S₂))).trace := by
  intro S₁ S₂
  have hid := sq_frobeniusNorm_sub_eq_singularValueThreshold_add ν Y₁ Y₂
  have hsub := sq_frobeniusNorm_sub_eq (Y₁ - S₁) (Y₂ - S₂)
  rw [frobeniusBilin_eq_trace_transpose_mul] at hsub
  rw [frobeniusBilin_symm, frobeniusBilin_eq_trace_transpose_mul] at hid
  linarith

/-- **von Neumann cross-term bound for shrinkage residuals**: given equal-rank ordered SVDs
`Y₁ = U₁ * diagonal σ₁ * V₁ᵀ` and `Y₂ = U₂ * diagonal σ₂ * V₂ᵀ` (`Antitone σ₁`, `Antitone σ₂`),
`|((Y₂ - S_ν(Y₂))ᵀ * S_ν(Y₁)).trace|` is bounded via `VonNeumannTrace` by
`∑ i, (σ₂ i - nonnegVecShrinkage ν σ₂ i) * nonnegVecShrinkage ν σ₁ i ≤
ν * ∑ i, nonnegVecShrinkage ν σ₁ i`. -/
theorem abs_trace_transpose_mul_residual_svd_le {r : ℕ}
    {U₁ : Matrix m (Fin r) ℝ} {V₁ : Matrix n (Fin r) ℝ}
    {U₂ : Matrix m (Fin r) ℝ} {V₂ : Matrix n (Fin r) ℝ}
    {σ₁ σ₂ : Fin r → ℝ} {Y₁ Y₂ : Matrix m n ℝ}
    (hU₁ : U₁ᵀ * U₁ = 1) (hV₁ : V₁ᵀ * V₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (hσ₁_nn : ∀ i, 0 ≤ σ₁ i) (hσ₁ : Antitone σ₁)
    (hσ₂_nn : ∀ i, 0 ≤ σ₂ i) (hσ₂ : Antitone σ₂)
    (hY₁ : Y₁ = U₁ * diagonal σ₁ * V₁ᵀ) (hY₂ : Y₂ = U₂ * diagonal σ₂ * V₂ᵀ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    |((Y₂ - singularValueThreshold ν Y₂)ᵀ * singularValueThreshold ν Y₁).trace| ≤
        ∑ i : Fin r, (σ₂ i - nonnegVecShrinkage ν σ₂ i) * nonnegVecShrinkage ν σ₁ i ∧
      ∑ i : Fin r, (σ₂ i - nonnegVecShrinkage ν σ₂ i) * nonnegVecShrinkage ν σ₁ i ≤
        ν * ∑ i : Fin r, nonnegVecShrinkage ν σ₁ i := by
  have hR₂ : Y₂ - singularValueThreshold ν Y₂ =
      U₂ * diagonal (fun i ↦ σ₂ i - nonnegVecShrinkage ν σ₂ i) * V₂ᵀ := by
    rw [sub_singularValueThreshold_eq_of_svd hU₂ hV₂ hσ₂_nn hY₂ hν]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      exact (sub_nonnegVecShrinkage_eq_min ν σ₂ i).symm
    · simp [hij]
  have hS₁ : singularValueThreshold ν Y₁ =
      U₁ * diagonal (nonnegVecShrinkage ν σ₁) * V₁ᵀ :=
    singularValueThreshold_eq_of_svd hU₁ hV₁ hσ₁_nn hY₁ hν
  refine ⟨?_, ?_⟩
  · rw [hR₂, hS₁]
    exact abs_trace_transpose_mul_svd_le_of_eq hU₂ hV₂ hU₁ hV₁
      (fun i ↦ sub_nonnegVecShrinkage_nonneg hν (hσ₂_nn i))
      (antitone_sub_nonnegVecShrinkage hσ₂ ν)
      (fun i ↦ nonnegVecShrinkage_nonneg ν σ₁ i)
      (antitone_nonnegVecShrinkage hσ₁ ν)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (sub_nonnegVecShrinkage_le ν σ₂ i)
        (nonnegVecShrinkage_nonneg ν σ₁ i)

end NonExpansiveness

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_sq_diagonal_fin_two (a b : ℝ) :
    ‖diagonal ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_apply]
  simp only [Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num; ring

/-- Concrete `Fin 2` witness: applying `singularValueThreshold 1` to `diag(3, 1/2)` yields
`diag(2, 0)`, strictly drops rank from `2` to `1`, strictly decreases the Frobenius norm, strictly
improves the proximal objective over `Y`, and yields a certified subgradient in
`nuclearNormSubdiff`. -/
theorem singularValueThreshold_diag_three_half_fin_two :
    let Y : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, (1 / 2 : ℝ)]
    let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 0]
    singularValueThreshold 1 Y = S ∧
      Y.rank = 2 ∧ S.rank = 1 ∧ ‖S‖ < ‖Y‖ ∧
      nuclearProxObj 1 Y S < nuclearProxObj 1 Y Y ∧
      ((1 : ℝ)⁻¹ : ℝ) • (Y - S) ∈ nuclearNormSubdiff S := by
  intro Y S
  have hd : ∀ i : Fin 2, 0 ≤ (![3, (1 / 2 : ℝ)] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hS : singularValueThreshold 1 Y = S := by
    rw [singularValueThreshold_diagonal_of_nonneg hd zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [nonnegVecShrinkage_apply]
  have hrankY : Y.rank = 2 := by
    rw [rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![3, (1 / 2 : ℝ)] : Fin 2 → ℝ) i ≠ 0) =
        Finset.univ := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; rfl
  have hrankS : S.rank = 1 := by
    rw [rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![(2 : ℝ), 0] : Fin 2 → ℝ) i ≠ 0) =
        {(0 : Fin 2)} := by
      ext i; fin_cases i <;> norm_num
    rw [hfilt]; rfl
  have hnorm : ‖S‖ < ‖Y‖ := by
    have hsq : ‖S‖ ^ 2 < ‖Y‖ ^ 2 := by
      rw [frobeniusNorm_sq_diagonal_fin_two, frobeniusNorm_sq_diagonal_fin_two]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg S) (norm_nonneg Y)).mp hsq
  have hprox : nuclearProxObj 1 Y S < nuclearProxObj 1 Y Y := by
    have hgap := nuclearProxObj_gap_singularValueThreshold (ν := 1) zero_le_one Y Y
    rw [hS] at hgap
    have hdiff : Y - S = diagonal ![(1 : ℝ), (1 / 2 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, S]; norm_num
    have hpos : 0 < ‖Y - S‖ ^ 2 := by
      rw [hdiff, frobeniusNorm_sq_diagonal_fin_two]; norm_num
    linarith
  refine ⟨hS, hrankY, hrankS, hnorm, hprox, ?_⟩
  rw [← hS]
  exact sub_singularValueThreshold_mem_smul_nuclearNormSubdiff zero_lt_one Y

/-- Non-zero zero-shrinkage equality witness on `Fin 2`: for `Y₁ = diag(3, 0)` and
`Y₂ = diag(2, 0)`, `Y₁ ≠ Y₂` and both matrices are strictly shrunken by `singularValueThreshold 1`,
yet `S_1(Y₁) - S_1(Y₂) = Y₁ - Y₂` and `‖S_1(Y₁) - S_1(Y₂)‖_F = ‖Y₁ - Y₂‖_F`. -/
theorem exists_zero_shrinkage_equality_fin_two :
    ∃ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ,
      Y₁ ≠ Y₂ ∧
      singularValueThreshold 1 Y₁ ≠ Y₁ ∧
      singularValueThreshold 1 Y₂ ≠ Y₂ ∧
      singularValueThreshold 1 Y₁ - singularValueThreshold 1 Y₂ = Y₁ - Y₂ ∧
      ‖singularValueThreshold 1 Y₁ - singularValueThreshold 1 Y₂‖ = ‖Y₁ - Y₂‖ := by
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, (0 : ℝ)]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, (0 : ℝ)]
  have hS₁ : singularValueThreshold 1 Y₁ = diagonal ![2, (0 : ℝ)] := by
    rw [singularValueThreshold_diagonal_of_nonneg (fun i ↦ by fin_cases i <;> norm_num) zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [nonnegVecShrinkage_apply]
  have hS₂ : singularValueThreshold 1 Y₂ = diagonal ![1, (0 : ℝ)] := by
    rw [singularValueThreshold_diagonal_of_nonneg (fun i ↦ by fin_cases i <;> norm_num) zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [nonnegVecShrinkage_apply]
  have heq : singularValueThreshold 1 Y₁ - singularValueThreshold 1 Y₂ = Y₁ - Y₂ := by
    rw [hS₁, hS₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, Y₂]; norm_num
  refine ⟨Y₁, Y₂,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [Y₁, Y₂] at h0,
    fun h ↦ by rw [hS₁] at h; have h0 := congrFun (congrFun h 0) 0; norm_num [Y₁] at h0,
    fun h ↦ by rw [hS₂] at h; have h0 := congrFun (congrFun h 0) 0; norm_num [Y₂] at h0,
    heq, by rw [heq]⟩

/-- Strict contraction witness on `Fin 2`: for `Y₁ = diag(2, 1/2)` and `Y₂ = 0`,
`‖S_1(Y₁) - S_1(Y₂)‖_F < ‖Y₁ - Y₂‖_F` and `S_1(Y₁) - S_1(Y₂) ≠ Y₁ - Y₂`. -/
theorem exists_strict_contraction_singularValueThreshold_fin_two :
    ∃ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℝ,
      ‖singularValueThreshold 1 Y₁ - singularValueThreshold 1 Y₂‖ < ‖Y₁ - Y₂‖ ∧
      singularValueThreshold 1 Y₁ - singularValueThreshold 1 Y₂ ≠ Y₁ - Y₂ := by
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, (1 / 2 : ℝ)]
  have hS₁ : singularValueThreshold 1 Y₁ = diagonal ![1, (0 : ℝ)] := by
    rw [singularValueThreshold_diagonal_of_nonneg (fun i ↦ by fin_cases i <;> norm_num) zero_le_one]
    congr 1; funext i; fin_cases i <;> norm_num [nonnegVecShrinkage_apply]
  refine ⟨Y₁, 0, ?_, ?_⟩
  · rw [singularValueThreshold_zero_right, sub_zero, sub_zero, hS₁]
    have hsq : ‖diagonal ![1, (0 : ℝ)]‖ ^ 2 < ‖Y₁‖ ^ 2 := by
      rw [frobeniusNorm_sq_diagonal_fin_two, frobeniusNorm_sq_diagonal_fin_two]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro h
    rw [singularValueThreshold_zero_right, sub_zero, sub_zero, hS₁] at h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [Y₁] at h0

end Witnesses

end Matrix
