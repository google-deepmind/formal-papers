module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Complex and Real Stiefel Polar Decomposition, Trace Duality, and Polar `sin Θ` Bounds

This module develops rectangular orthonormal/unitary polar factorizations, trace duality, and
polar `sin Θ` subspace perturbation inequalities over arbitrary `[RCLike 𝕜]` scalar fields (`ℝ` and
`ℂ`) inside `namespace Matrix`, supporting nonlinear polar decomposition optimization (NPDo) on
Stiefel manifolds:

1. **Unitary-column Stiefel manifold (`Matrix.unitaryColsSet`)**: set of `m × n` matrices with
   orthonormal columns (`Qᴴ * Q = 1`), nonemptiness characterization `|n| ≤ |m|`, closedness,
   squared Frobenius norm `‖Q‖_F^2 = |n|`, and compactness.
2. **Rectangular thin SVD and unitary polar decomposition (`Matrix.IsUnitaryPolarFactor`)**:
   rank-ordered thin SVD for `|k| ≤ |n|` over `[RCLike 𝕜]`, existence and closed-graph limit
   stability of polar decompositions `H = P * Λ` (`P.IsUnitaryCols`, `Λ.PosSemidef`), canonical
   modulus identification `Pᴴ * H = CFC.sqrt (Hᴴ * H)`, and full-column-rank uniqueness
   characterizations `H.rank = |k|`.
3. **Rectangular trace duality**: variational bound `re tr(Xᴴ H) ≤ ‖H‖_1` over `unitaryColsSet`
   with exact equality iff `IsUnitaryPolarFactor H X`.
4. **Polar `sin Θ` subspace inequalities**: Frobenius residual projection bound
   `‖H - X (Xᴴ H)‖_F^2 ≤ ‖sin Θ(U, range X)‖_F^2 * ‖H‖_F^2` and minimum-singular-value
   coercivity `σ_min(H) * ‖sin Θ(U, range X)‖_F^2 ≤ 2 * (‖H‖_1 - re tr(Xᴴ H))` for both
   `U = range P` and `U = range H`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses over `ℂ` and `ℝ`.

## Main declarations

* `Matrix.unitaryColsSet`, `Matrix.unitaryColsSet_def`, `Matrix.mem_unitaryColsSet_iff`,
  `Matrix.unitaryColsSet_nonempty_iff`, `Matrix.isClosed_unitaryColsSet`,
  `Matrix.frobenius_norm_sq_of_mem_unitaryColsSet`, `Matrix.isCompact_unitaryColsSet`.
* `Matrix.exists_thinSVD_unitaryCols_of_card_le`, `Matrix.IsUnitaryPolarFactor`,
  `Matrix.isUnitaryPolarFactor_def`, `Matrix.isUnitaryPolarFactor_iff`,
  `Matrix.IsUnitaryPolarFactor.isUnitaryCols`, `Matrix.IsUnitaryPolarFactor.conjTranspose_mul_eq`,
  `Matrix.IsUnitaryPolarFactor.posSemidef_conjTranspose_mul`,
  `Matrix.IsUnitaryPolarFactor.eq_mul_conjTranspose_mul`, `Matrix.exists_isUnitaryPolarFactor`,
  `Matrix.IsUnitaryPolarFactor.of_tendsto`, `Matrix.subsingleton_isUnitaryPolarFactor_iff_rank_eq`,
  `Matrix.existsUnique_isUnitaryPolarFactor_iff_rank_eq`.
* `Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one`,
  `Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff`,
  `Matrix.IsUnitaryPolarFactor.re_trace_conjTranspose_mul_eq`.
* `Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius`,
  `Matrix.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius`,
  `Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius_range`,
  `Matrix.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius_range`,
  `Matrix.IsUnitaryPolarFactor.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius`,
  `Matrix.IsUnitaryPolarFactor.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius`,
  `Matrix.minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul`,
  `Matrix.IsUnitaryPolarFactor.minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul`.
* `Matrix.exists_mem_unitaryColsSet_fin_two_complex`,
  `Matrix.exists_not_mem_unitaryColsSet_fin_two_complex`,
  `Matrix.unitaryColsSet_empty_fin_one_fin_two_real`,
  `Matrix.existsUnique_isUnitaryPolarFactor_fin_two_complex`,
  `Matrix.not_existsUnique_isUnitaryPolarFactor_rank_one_fin_two_complex`,
  `Matrix.re_trace_conjTranspose_mul_lt_schattenNorm_one_fin_two_complex`,
  `Matrix.polar_sinTheta_tight_witness_fin_two_real`,
  `Matrix.polar_sinTheta_tight_witness_fin_two_complex`.

## References

* Ren-Cang Li, Li Wang, Mei Yang, *An NPDo Approach for Tensor Block-Diagonalization*,
  arXiv:2605.12932 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Stiefel manifold `unitaryColsSet` -/

section UnitaryColsSet

/-- The Stiefel manifold of `m × n` matrices over `𝕜` with unitary (orthonormal) columns,
`{Q : Matrix m n 𝕜 | Qᴴ * Q = 1}`. -/
def unitaryColsSet (𝕜 m n : Type*) [Fintype m] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜] :
    Set (Matrix m n 𝕜) :=
  {Q | Q.IsUnitaryCols}

/-- Definitional expansion of `Matrix.unitaryColsSet`. -/
theorem unitaryColsSet_def (𝕜 m n : Type*) [Fintype m] [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜] :
    unitaryColsSet 𝕜 m n = {Q : Matrix m n 𝕜 | Q.IsUnitaryCols} := rfl

/-- Membership characterization for `Matrix.unitaryColsSet`. -/
@[simp, grind =]
theorem mem_unitaryColsSet_iff {𝕜 m n : Type*} [Fintype m] [DecidableEq n]
    [Semiring 𝕜] [StarRing 𝕜] {Q : Matrix m n 𝕜} :
    Q ∈ unitaryColsSet 𝕜 m n ↔ Q.IsUnitaryCols := Iff.rfl

/-- `Matrix.unitaryColsSet 𝕜 m n` is nonempty if and only if `Fintype.card n ≤ Fintype.card m`. -/
theorem unitaryColsSet_nonempty_iff (𝕜 m n : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    [CommSemiring 𝕜] [StarRing 𝕜] [StrongRankCondition 𝕜] :
    (unitaryColsSet 𝕜 m n).Nonempty ↔ Fintype.card n ≤ Fintype.card m := by
  refine ⟨fun ⟨_, hQ⟩ ↦ hQ.card_le, fun hcard ↦ ?_⟩
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  refine ⟨Matrix.of fun i j ↦ if (em i).val = (en j).val then 1 else 0,
    isUnitaryCols_iff.mpr <| Matrix.ext fun j₁ j₂ ↦ ?_⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h12 : j₁ = j₂
  · subst h12; let i₀ : m := em.symm ⟨(en j₁).val, lt_of_lt_of_le (en j₁).isLt hcard⟩
    simp only [↓reduceIte, conjTranspose_apply, of_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
      have hi : (em i).val ≠ (en j₁).val := fun hv ↦ hne (em.injective (Fin.ext (by simp [i₀, hv])))
      simp [hi]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp [i₀]
  · have hv : (en j₁).val ≠ (en j₂).val := fun hv ↦ h12 (en.injective (Fin.ext hv))
    simp only [h12, ↓reduceIte, conjTranspose_apply, of_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : (em i).val = (en j₁).val <;> simp [hi, hv]

/-- `Matrix.unitaryColsSet 𝕜 m n` is closed in the product topology. -/
theorem isClosed_unitaryColsSet (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Finite n]
    [DecidableEq n] : IsClosed (unitaryColsSet 𝕜 m n) := by
  have : Fintype n := Fintype.ofFinite n
  rw [show unitaryColsSet 𝕜 m n = (fun Q : Matrix m n 𝕜 ↦ Qᴴ * Q) ⁻¹' {1} by ext Q; simp]
  exact isClosed_singleton.preimage (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, every `Q ∈ unitaryColsSet 𝕜 m n` satisfies
`‖Q‖ ^ 2 = Fintype.card n`. -/
theorem frobenius_norm_sq_of_mem_unitaryColsSet {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {Q : Matrix m n 𝕜} (hQ : Q ∈ unitaryColsSet 𝕜 m n) :
    ‖Q‖ ^ 2 = Fintype.card n := by
  have htr : (Qᴴ * Q).trace = (Fintype.card n : 𝕜) := by
    rw [isUnitaryCols_iff.mp (mem_unitaryColsSet_iff.mp hQ), trace_one]
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
    frobenius_inner_eq_trace_conjTranspose_mul, htr, RCLike.ofReal_natCast]

/-- `Matrix.unitaryColsSet 𝕜 m n` is compact over any `[RCLike 𝕜]`. -/
theorem isCompact_unitaryColsSet (𝕜 m n : Type*) [RCLike 𝕜] [Fintype m] [Finite n]
    [DecidableEq n] : IsCompact (unitaryColsSet 𝕜 m n) := by
  have : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in
  have : ProperSpace (Matrix m n 𝕜) := FiniteDimensional.proper ℝ (Matrix m n 𝕜)
  open scoped Matrix.Norms.Frobenius in
  refine (isCompact_closedBall (0 : Matrix m n 𝕜) (Real.sqrt (Fintype.card n))).of_isClosed_subset
    (isClosed_unitaryColsSet 𝕜 m n) fun Q hQ ↦ ?_
  open scoped Matrix.Norms.Frobenius in
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg Q),
    frobenius_norm_sq_of_mem_unitaryColsSet hQ]

end UnitaryColsSet

/-! ### 2. Rectangular Thin SVD and Unitary Polar Decomposition over `[RCLike 𝕜]` -/

section ThinSVDAndPolar

private lemma norm_col_eq_one_of_isUnitaryCols {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq r] {U : Matrix m r 𝕜} (hU : U.IsUnitaryCols) (k : r) :
    ‖WithLp.toLp 2 (fun i : m ↦ U i k)‖ = 1 := by
  have hkk := congrFun (congrFun (isUnitaryCols_iff.mp hU) k) k
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hkk
  have hsq : ((‖WithLp.toLp 2 (fun i : m ↦ U i k)‖ ^ 2 : ℝ) : 𝕜) = 1 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, PiLp.inner_apply]
    convert hkk using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.star_def, mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by rw [one_pow]; exact_mod_cast hsq

private lemma isUnitaryCols_mul_conjTranspose_self {𝕜 n k r : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype r] [DecidableEq k] [DecidableEq r] {U : Matrix n r 𝕜} {V : Matrix k r 𝕜}
    (hU : U.IsUnitaryCols) (hVVh : V * Vᴴ = 1) : (U * Vᴴ).IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, isUnitaryCols_iff.mp hU, Matrix.one_mul, hVVh]

/-- **Rectangular thin SVD over `[RCLike 𝕜]`**: whenever `Fintype.card k ≤ Fintype.card n`,
every `H : Matrix n k 𝕜` factors as `H = U * diagonal (fun i ↦ (σᵢ(H) : 𝕜)) * Vᴴ` with
`U.IsUnitaryCols`, `V.IsUnitaryCols`, and `V * Vᴴ = 1`. -/
theorem exists_thinSVD_unitaryCols_of_card_le {𝕜 n k : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq k]
    (hcard : Fintype.card k ≤ Fintype.card n) (H : Matrix n k 𝕜) :
    ∃ (U : Matrix n (Fin (Fintype.card k)) 𝕜) (V : Matrix k (Fin (Fintype.card k)) 𝕜),
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ V * Vᴴ = 1 ∧
        H = U * diagonal (fun i : Fin (Fintype.card k) ↦
          (H.toEuclideanLin.singularValues i : 𝕜)) * Vᴴ := by
  classical
  let T := H.toEuclideanLin; let σ : Fin (Fintype.card k) → ℝ := fun i ↦ T.singularValues i
  let v := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  obtain ⟨w₀, hw₀⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let w := w₀.reindex (finCongr finrank_euclideanSpace)
  let emb : Fin (Fintype.card k) ↪ Fin (Fintype.card n) :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let U : Matrix n (Fin (Fintype.card k)) 𝕜 := Matrix.of fun i l ↦ (w (emb l)).ofLp i
  let V : Matrix k (Fin (Fintype.card k)) 𝕜 := Matrix.of fun j l ↦ (v l).ofLp j
  have hU : U.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun l₁ l₂ ↦ by
    have h := (orthonormal_iff_ite.mp w.orthonormal) (emb l₁) (emb l₂); rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, RCLike.inner_apply, mul_comm,
      emb.injective.eq_iff] using h
  have hV : V.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun l₁ l₂ ↦ by
    have h := (orthonormal_iff_ite.mp v.orthonormal) l₁ l₂; rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, V, RCLike.inner_apply, mul_comm] using h
  have hVVh : V * Vᴴ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := v.sum_inner_mul_inner (EuclideanSpace.single j₁ (1 : 𝕜))
      (EuclideanSpace.single j₂ (1 : 𝕜))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      one_mul, PiLp.single_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, V, RCLike.star_def, mul_comm, eq_comm] using h
  have hv_eq (l : Fin (Fintype.card k)) :
      v l = T.rightSingularBasis ⟨l.val, by simp [finrank_euclideanSpace]⟩ := by
    simp only [v, OrthonormalBasis.reindex_apply, finCongr_symm]
    exact congrArg T.rightSingularBasis (Fin.ext rfl)
  have hTv (l : Fin (Fintype.card k)) : T (v l) = (σ l : 𝕜) • w (emb l) := by
    rw [hv_eq l, T.apply_rightSingularBasis ⟨l.val, by simp [finrank_euclideanSpace]⟩]
    by_cases hσ0 : σ l = 0
    · simp [σ, hσ0]
    · have hw_eq : w (emb l) = w₀ ⟨l.val, by simp [finrank_euclideanSpace]; omega⟩ := by
        simp only [w, emb, OrthonormalBasis.reindex_apply, finCongr_symm]
        exact congrArg w₀ (Fin.ext rfl)
      rw [hw_eq, hw₀ ⟨l.val, by simp [finrank_euclideanSpace]⟩ _ rfl hσ0]
  refine ⟨U, V, hU, hV, hVVh, toEuclideanLin.injective <| v.toBasis.ext fun l ↦ ?_⟩
  simp only [OrthonormalBasis.coe_toBasis]
  have hVhv : Vᴴ *ᵥ (v l).ofLp = fun m ↦ if m = l then 1 else 0 := funext fun m ↦ by
    have h := (orthonormal_iff_ite.mp v.orthonormal) m l; rw [PiLp.inner_apply] at h
    simpa [Matrix.mulVec, dotProduct, V, RCLike.inner_apply, RCLike.star_def, mul_comm,
      eq_comm] using h
  refine (hTv l).trans (Eq.symm ?_); ext i
  change ((U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ) *ᵥ (v l).ofLp) i =
    (σ l : 𝕜) * (w (emb l)).ofLp i
  rw [← Matrix.mulVec_mulVec, hVhv]; simp [Matrix.mulVec, dotProduct, U, mul_comm]

/-- Predicate asserting that `P : Matrix n k 𝕜` is an orthonormal/unitary polar factor of
`H : Matrix n k 𝕜`: `P.IsUnitaryCols` and there exists a positive-semidefinite matrix
`Λ : Matrix k k 𝕜` such that `H = P * Λ`. -/
def IsUnitaryPolarFactor {𝕜 n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] (H P : Matrix n k 𝕜) : Prop :=
  P.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.PosSemidef ∧ H = P * Λ

section IsUnitaryPolarFactorBasic

variable {𝕜 n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
  [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]

/-- Definitional expansion of `Matrix.IsUnitaryPolarFactor`. -/
theorem isUnitaryPolarFactor_def (H P : Matrix n k 𝕜) :
    H.IsUnitaryPolarFactor P ↔
      P.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.PosSemidef ∧ H = P * Λ := Iff.rfl

/-- Simplification characterization of `Matrix.IsUnitaryPolarFactor`. -/
@[simp, grind =]
theorem isUnitaryPolarFactor_iff {H P : Matrix n k 𝕜} :
    H.IsUnitaryPolarFactor P ↔
      P.IsUnitaryCols ∧ ∃ Λ : Matrix k k 𝕜, Λ.PosSemidef ∧ H = P * Λ := Iff.rfl

/-- A unitary polar factor has unitary columns (`Pᴴ * P = 1`). -/
theorem IsUnitaryPolarFactor.isUnitaryCols {H P : Matrix n k 𝕜}
    (h : H.IsUnitaryPolarFactor P) : P.IsUnitaryCols := h.1

/-- For a unitary polar factor `P` of `H`, the matrix `Pᴴ * H` is positive semidefinite. -/
theorem IsUnitaryPolarFactor.posSemidef_conjTranspose_mul {H P : Matrix n k 𝕜}
    (h : H.IsUnitaryPolarFactor P) : (Pᴴ * H).PosSemidef := by
  obtain ⟨hP, Λ, hΛ, hH⟩ := h; rwa [hP.conjTranspose_mul_of_eq_mul hH]

/-- Reconstruction identity for a unitary polar factor: `H = P * (Pᴴ * H)`. -/
theorem IsUnitaryPolarFactor.eq_mul_conjTranspose_mul {H P : Matrix n k 𝕜}
    (h : H.IsUnitaryPolarFactor P) : H = P * (Pᴴ * H) := by
  obtain ⟨hP, Λ, _, hH⟩ := h; rwa [hP.conjTranspose_mul_of_eq_mul hH]

/-- Characterization of `Matrix.IsUnitaryPolarFactor` without existential quantifier via `Pᴴ * H`.
-/
theorem isUnitaryPolarFactor_iff_conjTranspose_mul {H P : Matrix n k 𝕜} :
    H.IsUnitaryPolarFactor P ↔
      P.IsUnitaryCols ∧ (Pᴴ * H).PosSemidef ∧ H = P * (Pᴴ * H) :=
  ⟨fun h ↦ ⟨h.isUnitaryCols, h.posSemidef_conjTranspose_mul, h.eq_mul_conjTranspose_mul⟩,
   fun ⟨hP, hPSD, hH⟩ ↦ ⟨hP, Pᴴ * H, hPSD, hH⟩⟩

end IsUnitaryPolarFactorBasic

section UnitaryPolarRCLike

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k]

/-- For any unitary polar factor `P` of `H`, the positive semidefinite factor `Pᴴ * H` equals the
canonical matrix modulus `CFC.sqrt (Hᴴ * H)`. -/
theorem IsUnitaryPolarFactor.conjTranspose_mul_eq {H P : Matrix n k 𝕜}
    (h : H.IsUnitaryPolarFactor P) : Pᴴ * H = CFC.sqrt (Hᴴ * H) := by
  classical
  have hPSD : (Pᴴ * H).PosSemidef := h.posSemidef_conjTranspose_mul
  have hsq : Hᴴ * H = (Pᴴ * H) * (Pᴴ * H) := by
    calc Hᴴ * H = (P * (Pᴴ * H))ᴴ * (P * (Pᴴ * H)) := by nth_rw 1 2 [h.eq_mul_conjTranspose_mul]
      _ = (Pᴴ * H)ᴴ * (Pᴴ * P) * (Pᴴ * H) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Pᴴ * H) * (Pᴴ * H) := by
          rw [isUnitaryCols_iff.mp h.isUnitaryCols, Matrix.mul_one, hPSD.isHermitian.eq]
  rw [hsq, CFC.sqrt_mul_self _ hPSD.nonneg]

/-- **Existence of a unitary polar factor**: whenever `Fintype.card k ≤ Fintype.card n`, every
`H : Matrix n k 𝕜` admits `P` with `H.IsUnitaryPolarFactor P`. -/
theorem exists_isUnitaryPolarFactor (hcard : Fintype.card k ≤ Fintype.card n) (H : Matrix n k 𝕜) :
    ∃ P : Matrix n k 𝕜, H.IsUnitaryPolarFactor P := by
  obtain ⟨U, V, hU, hV, hVVh, hH⟩ := exists_thinSVD_unitaryCols_of_card_le hcard H
  let Sdiag : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) 𝕜 :=
    diagonal fun i ↦ (H.toEuclideanLin.singularValues i : 𝕜)
  have hSdiag : Sdiag.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (H.toEuclideanLin.singularValues_nonneg i)
  refine ⟨U * Vᴴ, isUnitaryCols_mul_conjTranspose_self hU hVVh, V * Sdiag * Vᴴ,
    hSdiag.mul_mul_conjTranspose_same V, ?_⟩
  calc H = U * Sdiag * Vᴴ := hH
    _ = (U * Vᴴ) * (V * Sdiag * Vᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, isUnitaryCols_iff.mp hV, Matrix.one_mul]

/-- **Closed-graph limit stability of unitary polar decomposition**: if `Hseq → H` and
`Pseq → P` along a nontrivial filter `F` and `IsUnitaryPolarFactor (Hseq j) (Pseq j)` holds for
every `j`, then `IsUnitaryPolarFactor H P`. -/
theorem IsUnitaryPolarFactor.of_tendsto {α : Type*} {F : Filter α} [F.NeBot]
    {Hseq Pseq : α → Matrix n k 𝕜} {H P : Matrix n k 𝕜}
    (hH_lim : Tendsto Hseq F (𝓝 H)) (hP_lim : Tendsto Pseq F (𝓝 P))
    (hpol : ∀ j, (Hseq j).IsUnitaryPolarFactor (Pseq j)) : H.IsUnitaryPolarFactor P := by
  have hP_cols : P.IsUnitaryCols := mem_unitaryColsSet_iff.mp <|
    (isClosed_unitaryColsSet 𝕜 n k).mem_of_tendsto hP_lim
      (Eventually.of_forall fun j ↦ (hpol j).isUnitaryCols)
  have hP_conj : Tendsto (fun j ↦ (Pseq j)ᴴ) F (𝓝 Pᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto P).comp hP_lim
  have hΛ_lim : Tendsto (fun j ↦ (Pseq j)ᴴ * Hseq j) F (𝓝 (Pᴴ * H)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Pᴴ, H)).comp
      (hP_conj.prodMk_nhds hH_lim)
  have hH_eq : H = P * (Pᴴ * H) := tendsto_nhds_unique hH_lim <|
    (((continuous_fst.matrix_mul continuous_snd).tendsto (P, Pᴴ * H)).comp
      (hP_lim.prodMk_nhds hΛ_lim)).congr fun j ↦ (hpol j).eq_mul_conjTranspose_mul.symm
  have hHerm : (Pᴴ * H).IsHermitian := tendsto_nhds_unique
    ((continuous_id.matrix_conjTranspose.tendsto (Pᴴ * H)).comp hΛ_lim)
    (hΛ_lim.congr' (Eventually.of_forall fun j ↦
      (hpol j).posSemidef_conjTranspose_mul.isHermitian.eq.symm))
  refine isUnitaryPolarFactor_iff_conjTranspose_mul.mpr ⟨hP_cols,
    PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_, hH_eq⟩
  have hx_lim : Tendsto (fun j ↦ star x ⬝ᵥ (((Pseq j)ᴴ * Hseq j) *ᵥ x)) F
      (𝓝 (star x ⬝ᵥ ((Pᴴ * H) *ᵥ x))) :=
    ((show Continuous fun M : Matrix k k 𝕜 ↦ star x ⬝ᵥ (M *ᵥ x) by fun_prop).tendsto _).comp
      hΛ_lim
  have hnonneg_closed : IsClosed {z : 𝕜 | 0 ≤ z} := by
    rw [show {z : 𝕜 | 0 ≤ z} = RCLike.re ⁻¹' Set.Ici (0 : ℝ) ∩ RCLike.im ⁻¹' {(0 : ℝ)} from
      Set.ext fun _ ↦ RCLike.nonneg_iff]
    exact (isClosed_Ici.preimage RCLike.continuous_re).inter
      (isClosed_singleton.preimage RCLike.continuous_im)
  exact hnonneg_closed.mem_of_tendsto hx_lim
    (Eventually.of_forall fun j ↦ (hpol j).posSemidef_conjTranspose_mul.dotProduct_mulVec_nonneg x)

/-- **Uniqueness criterion (subsingleton form)**: whenever `Fintype.card k ≤ Fintype.card n`, the
set of unitary polar factors of `H : Matrix n k 𝕜` is a subsingleton if and only if
`H.rank = Fintype.card k`. -/
theorem subsingleton_isUnitaryPolarFactor_iff_rank_eq
    (hcard : Fintype.card k ≤ Fintype.card n) (H : Matrix n k 𝕜) :
    {P : Matrix n k 𝕜 | H.IsUnitaryPolarFactor P}.Subsingleton ↔ H.rank = Fintype.card k := by
  classical
  constructor
  · intro hsub; by_contra hne
    have hlt : H.rank < Fintype.card k := lt_of_le_of_ne H.rank_le_card_width hne
    obtain ⟨U, V, hU, hV, hVVh, hH⟩ := exists_thinSVD_unitaryCols_of_card_le hcard H
    let r := Fintype.card k; let i₀ : Fin r := ⟨H.rank, hlt⟩
    let σ : Fin r → ℝ := fun i ↦ H.toEuclideanLin.singularValues i
    have hσ0 : σ i₀ = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← H.rank_eq_finrank_range_toEuclideanLin]
    let s : Fin r → 𝕜 := fun i ↦ if i = i₀ then -1 else 1
    let U' : Matrix n (Fin r) 𝕜 := U * diagonal s
    have hU' : U'.IsUnitaryCols := by
      have hs_sq : (diagonal s)ᴴ * diagonal s = 1 := by
        rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i; by_cases hi : i = i₀ <;> simp [s, hi]
      rw [isUnitaryCols_iff, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
        isUnitaryCols_iff.mp hU, Matrix.one_mul, hs_sq]
    let Sdiag : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
    have hSdiag : Sdiag.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦
      RCLike.ofReal_nonneg.mpr (H.toEuclideanLin.singularValues_nonneg i)
    have hsSdiag : diagonal s * Sdiag = Sdiag := by
      rw [diagonal_mul_diagonal]; congr 1; funext i; by_cases hi : i = i₀ <;> simp [s, hi, hσ0]
    let Λ : Matrix k k 𝕜 := V * Sdiag * Vᴴ
    have hΛ : Λ.PosSemidef := hSdiag.mul_mul_conjTranspose_same V
    have hP₁ : H.IsUnitaryPolarFactor (U * Vᴴ) := ⟨isUnitaryCols_mul_conjTranspose_self hU hVVh,
      Λ, hΛ, by rw [hH]; simp only [Λ, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V,
        isUnitaryCols_iff.mp hV, Matrix.one_mul]⟩
    have hP₂ : H.IsUnitaryPolarFactor (U' * Vᴴ) := ⟨isUnitaryCols_mul_conjTranspose_self hU' hVVh,
      Λ, hΛ, by calc H = U * Sdiag * Vᴴ := hH
                    _ = U * (diagonal s * Sdiag) * Vᴴ := by rw [hsSdiag]
                    _ = (U' * Vᴴ) * Λ := by simp only [U', Λ, Matrix.mul_assoc]
                                            rw [← Matrix.mul_assoc Vᴴ V, isUnitaryCols_iff.mp hV,
                                              Matrix.one_mul]⟩
    have hUeq : U = U' := by
      simpa only [Matrix.mul_assoc, isUnitaryCols_iff.mp hV, Matrix.mul_one] using
        congrArg (· * V) (hsub hP₁ hP₂)
    have hcol0 : ∀ a : n, U a i₀ = 0 := fun a ↦ by
      have ha := congrFun (congrFun hUeq a) i₀
      simp only [U', Matrix.mul_diagonal, s, ↓reduceIte, mul_neg, mul_one] at ha
      have h2 : (2 : 𝕜) * U a i₀ = 0 := by calc (2 : 𝕜) * U a i₀ = U a i₀ - (-U a i₀) := by ring
        _ = 0 := by rw [← ha, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hdiag := congrFun (congrFun (isUnitaryCols_iff.mp hU) i₀) i₀
    simp [Matrix.mul_apply, hcol0] at hdiag
  · intro hrank P₁ h₁ P₂ h₂
    have hinj : Function.Injective H.mulVec := by
      have hadd := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card] at hadd
      have hker : LinearMap.ker H.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      exact LinearMap.ker_eq_bot.mp hker
    have hG : (Hᴴ * H).PosDef := Matrix.PosDef.conjTranspose_mul_self H hinj
    have hS_det : IsUnit (CFC.sqrt (Hᴴ * H)).det :=
      (isUnit_iff_isUnit_det _).mp (hG.isStrictlyPositive.isUnit_cfcSqrt (Hᴴ * H))
    have hP₁S : P₁ * CFC.sqrt (Hᴴ * H) = H := by
      rw [← h₁.conjTranspose_mul_eq, ← h₁.eq_mul_conjTranspose_mul]
    have hP₂S : P₂ * CFC.sqrt (Hᴴ * H) = H := by
      rw [← h₂.conjTranspose_mul_eq, ← h₂.eq_mul_conjTranspose_mul]
    calc P₁ = (P₁ * CFC.sqrt (Hᴴ * H)) * (CFC.sqrt (Hᴴ * H))⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hS_det, Matrix.mul_one]
      _ = (P₂ * CFC.sqrt (Hᴴ * H)) * (CFC.sqrt (Hᴴ * H))⁻¹ := by rw [hP₁S, hP₂S]
      _ = P₂ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hS_det, Matrix.mul_one]

/-- **Existence-and-uniqueness criterion**: whenever `Fintype.card k ≤ Fintype.card n`,
`H : Matrix n k 𝕜` has a unique unitary polar factor if and only if `H.rank = Fintype.card k`. -/
theorem existsUnique_isUnitaryPolarFactor_iff_rank_eq
    (hcard : Fintype.card k ≤ Fintype.card n) (H : Matrix n k 𝕜) :
    (∃! P : Matrix n k 𝕜, H.IsUnitaryPolarFactor P) ↔ H.rank = Fintype.card k := by
  rw [← subsingleton_isUnitaryPolarFactor_iff_rank_eq hcard H]
  refine ⟨fun ⟨_, _, huniq⟩ Q₁ hQ₁ Q₂ hQ₂ ↦ (huniq Q₁ hQ₁).trans (huniq Q₂ hQ₂).symm, ?_⟩
  intro hsub; obtain ⟨P, hP⟩ := exists_isUnitaryPolarFactor hcard H
  exact ⟨P, hP, fun Q hQ ↦ hsub hQ hP⟩

end UnitaryPolarRCLike

end ThinSVDAndPolar

/-! ### 3. Rectangular Trace Duality (`[Li 2026, Lemma 4.2]`) -/

section TraceDuality

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k]

private lemma two_mul_schattenNorm_one_sub_re_trace_eq
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜)
    {U : Matrix n (Fin (Fintype.card k)) 𝕜} {V : Matrix k (Fin (Fintype.card k)) 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hH : H = U * diagonal (fun i : Fin (Fintype.card k) ↦
      (H.toEuclideanLin.singularValues i : 𝕜)) * Vᴴ) :
    2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) =
      ∑ i : Fin (Fintype.card k), H.toEuclideanLin.singularValues i *
        ‖WithLp.toLp 2 (fun a : n ↦ U a i) -
          WithLp.toLp 2 (fun a : n ↦ (X * V) a i)‖ ^ 2 := by
  let r := Fintype.card k; let σ : Fin r → ℝ := fun i ↦ H.toEuclideanLin.singularValues i
  let u : Fin r → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 fun a : n ↦ U a i
  let q : Fin r → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 fun a : n ↦ (X * V) a i
  have hXV : (X * V).IsUnitaryCols := hX.mul hV
  have htr : RCLike.re (Xᴴ * H).trace = ∑ i : Fin r, σ i * RCLike.re ⟪q i, u i⟫_𝕜 := by
    have hprod : (Xᴴ * H).trace =
        ((X * V)ᴴ * U * diagonal fun i : Fin r ↦ (σ i : 𝕜)).trace := by
      calc (Xᴴ * H).trace
          = (Xᴴ * (U * diagonal (fun i : Fin r ↦ (σ i : 𝕜)) * Vᴴ)).trace := by
            conv_lhs => rw [hH]
        _ = ((Xᴴ * U * diagonal fun i : Fin r ↦ (σ i : 𝕜)) * Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Vᴴ * (Xᴴ * U * diagonal fun i : Fin r ↦ (σ i : 𝕜))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((X * V)ᴴ * U * diagonal fun i : Fin r ↦ (σ i : 𝕜)).trace := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.trace]; simp only [diag_apply, Matrix.mul_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ((X * V)ᴴ * U) i i = ⟪q i, u i⟫_𝕜 := by
      rw [PiLp.inner_apply]; simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.inner_apply,
        q, u, RCLike.star_def, mul_comm]
    rw [hinner, mul_comm _ (σ i : 𝕜), RCLike.re_ofReal_mul]
  have hgap_i (i : Fin r) : ‖u i - q i‖ ^ 2 = 2 * (1 - RCLike.re ⟪q i, u i⟫_𝕜) := by
    rw [norm_sub_sq (𝕜 := 𝕜), norm_col_eq_one_of_isUnitaryCols hU i,
      norm_col_eq_one_of_isUnitaryCols hXV i, inner_re_symm (𝕜 := 𝕜) (u i) (q i)]; ring
  rw [schattenNorm_one, htr, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hgap_i i]; ring

/-- **Rectangular trace duality inequality (`[Li 2026, Lemma 4.2]`)**: for any `X : Matrix n k 𝕜`
with unitary columns and any `H : Matrix n k 𝕜`, `RCLike.re (Xᴴ * H).trace ≤ schattenNorm 1 H`. -/
theorem re_trace_conjTranspose_mul_le_schattenNorm_one
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) :
    RCLike.re (Xᴴ * H).trace ≤ schattenNorm 1 H := by
  obtain ⟨U, V, hU, hV, _, hH⟩ := exists_thinSVD_unitaryCols_of_card_le hX.card_le H
  have hgap := two_mul_schattenNorm_one_sub_re_trace_eq hX H hU hV hH
  have hnonneg : 0 ≤ ∑ i : Fin (Fintype.card k), H.toEuclideanLin.singularValues i *
      ‖WithLp.toLp 2 (fun a : n ↦ U a i) - WithLp.toLp 2 (fun a : n ↦ (X * V) a i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (H.toEuclideanLin.singularValues_nonneg i) (sq_nonneg _)
  linarith

/-- For any unitary polar factor `P` of `H`, `RCLike.re (Pᴴ * H).trace = schattenNorm 1 H`. -/
theorem IsUnitaryPolarFactor.re_trace_conjTranspose_mul_eq
    {H P : Matrix n k 𝕜} (hP : H.IsUnitaryPolarFactor P) :
    RCLike.re (Pᴴ * H).trace = schattenNorm 1 H := by
  let Λ := Pᴴ * H; have hΛ : Λ.PosSemidef := hP.posSemidef_conjTranspose_mul
  have hsv : H.toEuclideanLin.singularValues = Λ.toEuclideanLin.singularValues := by
    let W : EuclideanSpace 𝕜 k →ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
      { toLinearMap := P.toEuclideanLin
        norm_map' := fun x ↦ by
          classical
          have hsq : ((‖P.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
            rw [RCLike.ofReal_pow, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
              ← inner_self_eq_norm_sq_to_K, ← LinearMap.adjoint_inner_right,
              ← toEuclideanLin_conjTranspose_eq_adjoint]
            have hcomp : Pᴴ.toEuclideanLin (P.toEuclideanLin x) = x := by
              have hmul : (Pᴴ * P).toEuclideanLin x = Pᴴ.toEuclideanLin (P.toEuclideanLin x) := by
                simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
              rw [← hmul, isUnitaryCols_iff.mp hP.isUnitaryCols, toEuclideanLin, toLpLin_one,
                LinearMap.id_apply]
            rw [hcomp]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (RCLike.ofReal_inj.mp hsq) }
    have hcomp : H.toEuclideanLin = W.toLinearMap.comp Λ.toEuclideanLin := by
      conv_lhs => rw [hP.eq_mul_conjTranspose_mul]
      ext x
      simp only [W, Λ, LinearMap.comp_apply, toEuclideanLin, toLpLin_mul_same]
    rw [hcomp, LinearMap.singularValues_linearIsometry_comp]
  have hsch : schattenNorm 1 H = schattenNorm 1 Λ := by rw [schattenNorm_one, schattenNorm_one, hsv]
  rw [hsch, schattenNorm_eq_re_trace_rpow 1 Λ, abs_of_posSemidef hΛ,
    CFC.rpow_one (ha := hΛ.nonneg), div_one, Real.rpow_one]

/-- **Rectangular trace duality equality characterization (`[Li 2026, Lemma 4.2]`)**: for
`X.IsUnitaryCols`, `RCLike.re (Xᴴ * H).trace = schattenNorm 1 H` if and only if
`H.IsUnitaryPolarFactor X`. -/
theorem re_trace_conjTranspose_mul_eq_schattenNorm_one_iff
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) :
    RCLike.re (Xᴴ * H).trace = schattenNorm 1 H ↔ H.IsUnitaryPolarFactor X := by
  refine ⟨fun heq ↦ ?_, fun hP ↦ hP.re_trace_conjTranspose_mul_eq⟩
  obtain ⟨U, V, hU, hV, _, hH⟩ := exists_thinSVD_unitaryCols_of_card_le hX.card_le H
  let r := Fintype.card k; let σ : Fin r → ℝ := fun i ↦ H.toEuclideanLin.singularValues i
  let Sdiag : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun i ↦ (σ i : 𝕜)
  have hgap := two_mul_schattenNorm_one_sub_re_trace_eq hX H hU hV hH
  rw [heq, sub_self, mul_zero] at hgap
  have hsum0 : ∑ i : Fin r, H.toEuclideanLin.singularValues i *
      ‖WithLp.toLp 2 (fun a : n ↦ U a i) -
        WithLp.toLp 2 (fun a : n ↦ (X * V) a i)‖ ^ 2 = 0 := hgap.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (Fin r)))
    fun (i : Fin r) _ ↦
      mul_nonneg (H.toEuclideanLin.singularValues_nonneg (i : ℕ)) (sq_nonneg _)).mp hsum0
  have hXVS : (X * V) * Sdiag = U * Sdiag := by
    ext a i; simp only [Matrix.mul_diagonal, Sdiag]
    rcases eq_or_ne (σ i) 0 with hσ0 | hσne
    · simp [hσ0]
    · have hsq0 : ‖WithLp.toLp 2 (fun a : n ↦ U a i) -
          WithLp.toLp 2 (fun a : n ↦ (X * V) a i)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left hσne
      have ha : U a i = (X * V) a i := congrFun (congrArg WithLp.ofLp
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))) a
      rw [ha]
  have hSdiag : Sdiag.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (H.toEuclideanLin.singularValues_nonneg i)
  refine ⟨hX, V * Sdiag * Vᴴ, hSdiag.mul_mul_conjTranspose_same V, ?_⟩
  calc H = (U * Sdiag) * Vᴴ := hH
    _ = ((X * V) * Sdiag) * Vᴴ := by rw [hXVS]
    _ = X * (V * Sdiag * Vᴴ) := by simp only [Matrix.mul_assoc]

end TraceDuality

/-! ### 4. Polar `sin Θ` Inequalities (`[Li 2026, Theorem 4.1]`) -/

section PolarSinTheta

open scoped Matrix.Norms.Frobenius

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k]

private lemma sinThetaFrobenius_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {U₁ U₂ W₁ W₂ : Submodule 𝕜 E}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hW : W₁ = W₂) :
    U₁.sinThetaFrobenius W₁ = U₂.sinThetaFrobenius W₂ := by
  subst hU; subst hW; rfl

private lemma toEuclideanLin_mul_conjTranspose_eq_starProjection [DecidableEq n]
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) :
    LinearMap.toContinuousLinearMap (X * Xᴴ).toEuclideanLin =
      (LinearMap.range X.toEuclideanLin).starProjection := by
  let S := LinearMap.range X.toEuclideanLin
  have hS : ∀ x ∈ S, (X * Xᴴ).toEuclideanLin x = x := by
    rintro _ ⟨y, rfl⟩
    have hcomp : (X * Xᴴ).toEuclideanLin (X.toEuclideanLin y) =
        X.toEuclideanLin ((Xᴴ * X).toEuclideanLin y) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, isUnitaryCols_iff.mp hX, toLpLin_one, LinearMap.id_apply]
  have hSorth : ∀ y ∈ Sᗮ, (X * Xᴴ).toEuclideanLin y = 0 := fun y hy ↦ by
    have hXH : Xᴴ.toEuclideanLin y = 0 := by
      ext j
      have h0 : ⟪X.toEuclideanLin (EuclideanSpace.single j 1), y⟫_𝕜 = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (⟨EuclideanSpace.single j 1, rfl⟩ : X.toEuclideanLin _ ∈ S) hy
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint] at h0
      simpa [EuclideanSpace.inner_single_left] using h0
    have hcomp : (X * Xᴴ).toEuclideanLin y = X.toEuclideanLin (Xᴴ.toEuclideanLin y) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hXH, map_zero]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (X * Xᴴ).toEuclideanLin x = S.starProjection x
  conv_lhs => rw [← S.starProjection_add_starProjection_orthogonal x]
  rw [map_add, hS _ (S.starProjection_apply_mem x), hSorth _ (Sᗮ.starProjection_apply_mem x),
    add_zero]

private lemma col_toLp_sub_proj_eq_starProjection_orthogonal
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) (j : k) :
    WithLp.toLp 2 (fun i : n ↦ (H - X * (Xᴴ * H)) i j) =
      (LinearMap.range X.toEuclideanLin)ᗮ.starProjection (WithLp.toLp 2 fun i : n ↦ H i j) := by
  classical
  let hj : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun i : n ↦ H i j
  have hcol : WithLp.toLp 2 (fun i : n ↦ (X * (Xᴴ * H)) i j) = (X * Xᴴ).toEuclideanLin hj := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [WithLp.ofLp_toLp, toLpLin_apply, mulVec, dotProduct, hj, Matrix.mul_apply,
      conjTranspose_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsub : WithLp.toLp 2 (fun i : n ↦ (H - X * (Xᴴ * H)) i j) =
      hj - (X * Xᴴ).toEuclideanLin hj := by
    rw [← hcol]; exact WithLp.ofLp_injective 2 (by ext i; simp [hj])
  have hproj : (X * Xᴴ).toEuclideanLin hj = (LinearMap.range X.toEuclideanLin).starProjection hj :=
    DFunLike.congr_fun (toEuclideanLin_mul_conjTranspose_eq_starProjection hX) hj
  rw [hsub, hproj, Submodule.starProjection_orthogonal_val]

omit [Fintype n] in
private lemma col_toLp_eq_toEuclideanLin_single (H : Matrix n k 𝕜) (j : k) :
    WithLp.toLp 2 (fun i : n ↦ H i j) = H.toEuclideanLin (EuclideanSpace.single j 1) :=
  WithLp.ofLp_injective 2 <| by ext i; simp [toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

/-- **Polar `sin Θ` Frobenius residual projection inequality (`[Li 2026, Theorem 4.1]`)**:
for any `X` with unitary columns, any `H : Matrix n k 𝕜`, and any subspace `U` containing
`LinearMap.range H.toEuclideanLin`, `‖H - X * (Xᴴ * H)‖ ^ 2 ≤
(U.sinThetaFrobenius (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (hU : LinearMap.range H.toEuclideanLin ≤ U) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 ≤
      (U.sinThetaFrobenius (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 := by
  classical
  let V := LinearMap.range X.toEuclideanLin
  have hgap : U.directedProjectionGap V ≤ U.sinThetaFrobenius V :=
    U.directedProjectionGap_le_sinThetaFrobenius V
  rw [frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq, Finset.mul_sum]
  simp_rw [Matrix.col_apply']
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let hj : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun i : n ↦ H i j
  have hj_mem : hj ∈ U :=
    hU ⟨EuclideanSpace.single j 1, (col_toLp_eq_toEuclideanLin_single H j).symm⟩
  have hsin : Vᗮ.starProjection hj = (U.sinThetaMap V) hj := by
    rw [Submodule.sinThetaMap_apply, Submodule.starProjection_eq_self_iff.mpr hj_mem]
  have hnorm_le : ‖Vᗮ.starProjection hj‖ ≤ U.sinThetaFrobenius V * ‖hj‖ := by
    rw [hsin]
    exact ((U.sinThetaMap V).le_opNorm hj).trans <| by
      rw [U.norm_sinThetaMap V]; exact mul_le_mul_of_nonneg_right hgap (norm_nonneg hj)
  rw [col_toLp_sub_proj_eq_starProjection_orthogonal hX H j, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Normalized division form of `Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius`. -/
theorem frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (hU : LinearMap.range H.toEuclideanLin ≤ U) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 / ‖H‖ ^ 2 ≤
      (U.sinThetaFrobenius (LinearMap.range X.toEuclideanLin)) ^ 2 :=
  div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _)
    (frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius hX H U hU)

/-- Specialization of `Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius` to
`U = LinearMap.range H.toEuclideanLin`. -/
theorem frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius_range
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 ≤
      ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 :=
  frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius hX H (LinearMap.range H.toEuclideanLin) le_rfl

/-- Normalized division specialization of
`Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius` to
`U = LinearMap.range H.toEuclideanLin`. -/
theorem frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius_range
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 / ‖H‖ ^ 2 ≤
      ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 :=
  frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius hX H (LinearMap.range H.toEuclideanLin)
    le_rfl

private lemma range_le_range_of_isUnitaryPolarFactor {H P : Matrix n k 𝕜}
    (hP : H.IsUnitaryPolarFactor P) :
    LinearMap.range H.toEuclideanLin ≤ LinearMap.range P.toEuclideanLin := by
  rintro _ ⟨x, rfl⟩; refine ⟨(Pᴴ * H).toEuclideanLin x, ?_⟩
  conv_rhs => rw [hP.eq_mul_conjTranspose_mul]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- Specialization of `Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius` to
`U = LinearMap.range P.toEuclideanLin` for any unitary polar factor `P` of `H`. -/
theorem IsUnitaryPolarFactor.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius
    {H P : Matrix n k 𝕜} (hP : H.IsUnitaryPolarFactor P) {X : Matrix n k 𝕜}
    (hX : X.IsUnitaryCols) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 ≤
      ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 :=
  _root_.Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius hX H
    (LinearMap.range P.toEuclideanLin) (range_le_range_of_isUnitaryPolarFactor hP)

/-- Normalized division specialization of
`Matrix.frobenius_norm_sq_sub_proj_le_sq_sinThetaFrobenius` to
`U = LinearMap.range P.toEuclideanLin` for any unitary polar factor `P` of `H`. -/
theorem IsUnitaryPolarFactor.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius
    {H P : Matrix n k 𝕜} (hP : H.IsUnitaryPolarFactor P) {X : Matrix n k 𝕜}
    (hX : X.IsUnitaryCols) :
    ‖H - X * (Xᴴ * H)‖ ^ 2 / ‖H‖ ^ 2 ≤
      ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 :=
  _root_.Matrix.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius hX H
    (LinearMap.range P.toEuclideanLin) (range_le_range_of_isUnitaryPolarFactor hP)

private lemma minSingularValue_mul_sq_sinThetaFrobenius_span_svd
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜)
    {U : Matrix n (Fin (Fintype.card k)) 𝕜} {V : Matrix k (Fin (Fintype.card k)) 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hH : H = U * diagonal (fun i : Fin (Fintype.card k) ↦
      (H.toEuclideanLin.singularValues i : 𝕜)) * Vᴴ) :
    let u : Fin (Fintype.card k) → EuclideanSpace 𝕜 n :=
      fun i ↦ WithLp.toLp 2 (fun a : n ↦ U a i)
    H.toEuclideanLin.minimalStretch *
        ((Submodule.span 𝕜 (Set.range u)).sinThetaFrobenius
          (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
      2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  intro u; let r := Fintype.card k; let σ : Fin r → ℝ := fun i ↦ H.toEuclideanLin.singularValues i
  let q : Fin r → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 fun a : n ↦ (X * V) a i
  let W := LinearMap.range X.toEuclideanLin
  have hu_orth : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    have h12 := congrFun (congrFun (isUnitaryCols_iff.mp hU) i₁) i₂; rw [PiLp.inner_apply]
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, u, RCLike.inner_apply,
      mul_comm] using h12
  have hsin_sq :
      (Submodule.span 𝕜 (Set.range u)).sinThetaFrobenius W ^ 2 =
        ∑ i : Fin r, ‖Wᗮ.starProjection (u i)‖ ^ 2 :=
    (Submodule.span 𝕜 (Set.range u)).sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal W
      hu_orth rfl
  have hproj_le (i : Fin r) : ‖Wᗮ.starProjection (u i)‖ ^ 2 ≤ ‖u i - q i‖ ^ 2 := by
    have hq_mem : q i ∈ W := ⟨WithLp.toLp 2 fun j : k ↦ V j i, WithLp.ofLp_injective 2 <| by
      ext a; simp [q, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply]⟩
    have hsplit : u i - q i = Wᗮ.starProjection (u i) + (W.starProjection (u i) - q i) := by
      have hp := (W.starProjection_add_starProjection_orthogonal (u i)).symm
      calc u i - q i = (W.starProjection (u i) + Wᗮ.starProjection (u i)) - q i := by
            conv_lhs => rw [hp]
        _ = Wᗮ.starProjection (u i) + (W.starProjection (u i) - q i) := by abel
    have horth : ⟪Wᗮ.starProjection (u i), W.starProjection (u i) - q i⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal (W.sub_mem (W.starProjection_apply_mem _) hq_mem)
        (Wᗮ.starProjection_apply_mem _)
    have hpyth : ‖u i - q i‖ ^ 2 =
        ‖Wᗮ.starProjection (u i)‖ ^ 2 + ‖W.starProjection (u i) - q i‖ ^ 2 := by
      rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    linarith [sq_nonneg ‖W.starProjection (u i) - q i‖]
  have hsum_le : H.toEuclideanLin.minimalStretch * ∑ i : Fin r, ‖Wᗮ.starProjection (u i)‖ ^ 2 ≤
      ∑ i : Fin r, σ i * ‖u i - q i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : i.val < Module.finrank 𝕜 (EuclideanSpace 𝕜 k) := by
      rw [finrank_euclideanSpace]; exact i.isLt
    exact (mul_le_mul_of_nonneg_left (hproj_le i) H.toEuclideanLin.minimalStretch_nonneg).trans
      (mul_le_mul_of_nonneg_right (H.toEuclideanLin.minimalStretch_le_singularValues hi)
        (sq_nonneg _))
  rw [hsin_sq, two_mul_schattenNorm_one_sub_re_trace_eq hX H hU hV hH]; exact hsum_le

/-- **Polar `sin Θ` coercivity on the column space of `H` (`[Li 2026, Theorem 4.1]`)**:
for any `X : Matrix n k 𝕜` with unitary columns and any `H : Matrix n k 𝕜`,
`H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
(LinearMap.range X.toEuclideanLin)) ^ 2 ≤ 2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace)`. -/
theorem minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul
    {X : Matrix n k 𝕜} (hX : X.IsUnitaryCols) (H : Matrix n k 𝕜) :
    H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
      2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  rcases eq_or_lt_of_le H.toEuclideanLin.minimalStretch_nonneg with h0 | hpos
  · rw [← h0, zero_mul]; linarith [re_trace_conjTranspose_mul_le_schattenNorm_one hX H]
  · have : Nontrivial (EuclideanSpace 𝕜 k) := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
      rw [H.toEuclideanLin.minimalStretch_of_subsingleton] at hpos; exact lt_irrefl 0 hpos
    have hinj : Function.Injective H.toEuclideanLin :=
      H.toEuclideanLin.minimalStretch_pos_iff.mp hpos
    obtain ⟨U, V, hU, hV, _, hH⟩ := exists_thinSVD_unitaryCols_of_card_le hX.card_le H
    let u : Fin (Fintype.card k) → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 fun a : n ↦ U a i
    have hU_span : LinearMap.range U.toEuclideanLin = Submodule.span 𝕜 (Set.range u) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨y, rfl⟩
        rw [show y = ∑ i, y.ofLp i • EuclideanSpace.single i (1 : 𝕜) by
          ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, ← col_toLp_eq_toEuclideanLin_single]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact ⟨EuclideanSpace.single i 1, (col_toLp_eq_toEuclideanLin_single U i).symm⟩
    have hrange_eq : LinearMap.range H.toEuclideanLin = Submodule.span 𝕜 (Set.range u) := by
      rw [← hU_span]; refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨y, rfl⟩; rw [hH]
        exact ⟨(diagonal (fun i : Fin (Fintype.card k) ↦
          (H.toEuclideanLin.singularValues i : 𝕜)) * Vᴴ).toEuclideanLin y,
          by simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]⟩
      · rw [← rank_eq_finrank_range_toEuclideanLin, ← rank_eq_finrank_range_toEuclideanLin,
          hU.rank_eq_card, Fintype.card_fin, rank_eq_finrank_range_toEuclideanLin,
          LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]
    rw [sinThetaFrobenius_congr hrange_eq rfl]
    exact minSingularValue_mul_sq_sinThetaFrobenius_span_svd hX H hU hV hH

/-- **Polar `sin Θ` coercivity on the column space of a polar factor (`[Li 2026, Theorem 4.1]`)**:
for any polar factor `P` of `H` and any `X` with unitary columns,
`H.toEuclideanLin.minimalStretch * ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
(LinearMap.range X.toEuclideanLin)) ^ 2 ≤ 2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace)`. -/
theorem IsUnitaryPolarFactor.minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul
    {H P : Matrix n k 𝕜} (hP : H.IsUnitaryPolarFactor P) {X : Matrix n k 𝕜}
    (hX : X.IsUnitaryCols) :
    H.toEuclideanLin.minimalStretch * ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
      2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  rcases eq_or_lt_of_le H.toEuclideanLin.minimalStretch_nonneg with h0 | hpos
  · rw [← h0, zero_mul]; linarith [re_trace_conjTranspose_mul_le_schattenNorm_one hX H]
  · have : Nontrivial (EuclideanSpace 𝕜 k) := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
      rw [H.toEuclideanLin.minimalStretch_of_subsingleton] at hpos; exact lt_irrefl 0 hpos
    have hinj : Function.Injective H.toEuclideanLin :=
      H.toEuclideanLin.minimalStretch_pos_iff.mp hpos
    have hrank : H.rank = Fintype.card k := by
      rw [rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
        finrank_euclideanSpace]
    have hrange_eq : LinearMap.range P.toEuclideanLin = LinearMap.range H.toEuclideanLin :=
      (Submodule.eq_of_le_of_finrank_eq (range_le_range_of_isUnitaryPolarFactor hP) <| by
        rw [← rank_eq_finrank_range_toEuclideanLin, ← rank_eq_finrank_range_toEuclideanLin,
          hrank, hP.isUnitaryCols.rank_eq_card]).symm
    rw [sinThetaFrobenius_congr hrange_eq rfl]
    exact _root_.Matrix.minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul hX H

end PolarSinTheta

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` over `ℂ` and `ℝ` -/

section FinTwoWitnesses

private lemma range_toEuclideanLin_fin_two_one {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin 2) (Fin 1) 𝕜) (v : EuclideanSpace 𝕜 (Fin 2)) {c : 𝕜} (hc : c ≠ 0)
    (hcol : WithLp.toLp 2 (fun i : Fin 2 ↦ M i 0) = c • v) :
    LinearMap.range M.toEuclideanLin = Submodule.span 𝕜 (Set.range fun _ : Unit ↦ v) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [show y = y.ofLp 0 • EuclideanSpace.single 0 (1 : 𝕜) by ext i; fin_cases i; simp]
    rw [map_smul, ← col_toLp_eq_toEuclideanLin_single, hcol, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; refine ⟨c⁻¹ • EuclideanSpace.single 0 (1 : 𝕜), ?_⟩
    rw [map_smul, ← col_toLp_eq_toEuclideanLin_single, hcol, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

private lemma sinThetaFrobenius_sq_fin_two_e0_e1 {𝕜 : Type*} [RCLike 𝕜]
    {H X : Matrix (Fin 2) (Fin 1) 𝕜}
    (hU : LinearMap.range H.toEuclideanLin =
      Submodule.span 𝕜 (Set.range fun _ : Unit ↦ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)))
    (hV : LinearMap.range X.toEuclideanLin =
      Submodule.span 𝕜 (Set.range fun _ : Unit ↦ EuclideanSpace.single (1 : Fin 2) (1 : 𝕜))) :
    ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range X.toEuclideanLin)) ^ 2 = 1 := by
  have horth : (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) ∈
      (LinearMap.range X.toEuclideanLin)ᗮ := by
    rw [hV, Submodule.mem_orthogonal]; intro y hy
    rw [Set.range_const, Submodule.mem_span_singleton] at hy; obtain ⟨c, rfl⟩ := hy
    simp [inner_smul_left, PiLp.inner_apply]
  have hu : Orthonormal 𝕜 (fun _ : Unit ↦ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) :=
    orthonormal_subsingleton_iff.mpr fun _ ↦ by simp
  rw [sinThetaFrobenius_congr hU rfl,
    (Submodule.span 𝕜 _).sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal
      (LinearMap.range X.toEuclideanLin) hu rfl,
    Fintype.sum_unique, Submodule.starProjection_eq_self_iff.mpr horth]
  simp

/-- Positive witness for `Matrix.unitaryColsSet` on `Matrix (Fin 2) (Fin 1) ℂ`. -/
theorem exists_mem_unitaryColsSet_fin_two_complex :
    ∃ Q : Matrix (Fin 2) (Fin 1) ℂ, Q ∈ unitaryColsSet ℂ (Fin 2) (Fin 1) :=
  ⟨Matrix.of fun i _ ↦ if i = 0 then Complex.I else 0,
    isUnitaryCols_iff.mpr <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩

/-- Negative witness for `Matrix.unitaryColsSet` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_not_mem_unitaryColsSet_fin_two_complex :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q ∉ unitaryColsSet ℂ (Fin 2) (Fin 2) :=
  ⟨0, not_isUnitaryCols_zero⟩

/-- Dimension obstruction witness: `unitaryColsSet ℝ (Fin 1) (Fin 2)` is empty. -/
theorem unitaryColsSet_empty_fin_one_fin_two_real :
    unitaryColsSet ℝ (Fin 1) (Fin 2) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro Q hQ
  have h := (unitaryColsSet_nonempty_iff ℝ (Fin 1) (Fin 2)).mp ⟨Q, hQ⟩; norm_num at h

/-- Non-vacuity witness for full-rank unique polar factorization over `ℂ` on `Fin 2`. -/
theorem existsUnique_isUnitaryPolarFactor_fin_two_complex :
    let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, 3]
    ∃! P : Matrix (Fin 2) (Fin 2) ℂ, H.IsUnitaryPolarFactor P := by
  intro H; refine (existsUnique_isUnitaryPolarFactor_iff_rank_eq le_rfl H).mpr ?_
  have hunit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (by simp [H, Matrix.det_diagonal])
  exact Matrix.mulVec_surjective_iff_rank_eq_card.mp
    (Matrix.mulVec_surjective_iff_isUnit.mpr hunit)

/-- Sharpness witness for rank-deficient non-uniqueness over `ℂ` on `Fin 2`: the rank-1 matrix
`Matrix.single 0 0 1` admits two distinct unitary polar factors `1` and `diagonal ![1, -1]`. -/
theorem not_existsUnique_isUnitaryPolarFactor_rank_one_fin_two_complex :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    H.IsUnitaryPolarFactor P₁ ∧ H.IsUnitaryPolarFactor P₂ ∧ P₁ ≠ P₂ ∧
      ¬ ∃! P : Matrix (Fin 2) (Fin 2) ℂ, H.IsUnitaryPolarFactor P := by
  extract_lets H P₁ P₂
  have hH_psd : H.PosSemidef := by
    have hdiag : H = diagonal ![1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [hdiag]; exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hP₁ : H.IsUnitaryPolarFactor P₁ := ⟨isUnitaryCols_one, H, hH_psd, by simp [P₁]⟩
  have hP₂_cols : P₂.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₂ : H.IsUnitaryPolarFactor P₂ :=
    ⟨hP₂_cols, H, hH_psd, Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [H, P₂, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hne : P₁ ≠ P₂ := fun heq ↦ by
    have h11 := congrFun (congrFun heq 1) 1; simp [P₁, P₂] at h11; norm_num at h11
  refine ⟨hP₁, hP₂, hne, fun ⟨P, _, huniq⟩ ↦ hne ((huniq P₁ hP₁).trans (huniq P₂ hP₂).symm)⟩

/-- Strict trace-duality witness over `ℂ` on `Fin 2`: a unitary-column matrix that is not a polar
factor achieves strictly smaller real trace than `schattenNorm 1 H`. -/
theorem re_trace_conjTranspose_mul_lt_schattenNorm_one_fin_two_complex :
    let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2 * Complex.I, 3]
    let X : Matrix (Fin 2) (Fin 2) ℂ := 1
    X.IsUnitaryCols ∧ RCLike.re (Xᴴ * H).trace < schattenNorm 1 H := by
  extract_lets H X; refine ⟨isUnitaryCols_one, ?_⟩
  let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 1]
  have hP_cols : P.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  let Λ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, 3]
  have hΛ : Λ.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP : H.IsUnitaryPolarFactor P := ⟨hP_cols, Λ, hΛ, Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [H, P, Λ, Matrix.mul_apply, Fin.sum_univ_two]; ring⟩
  have hsch : schattenNorm 1 H = 5 := by
    rw [← hP.re_trace_conjTranspose_mul_eq]
    have htr : (Pᴴ * H).trace = (5 : ℂ) := by
      simp [P, H, Matrix.trace, Fin.sum_univ_two]; linear_combination -2 * Complex.I_sq
    rw [htr]; norm_num
  have hXtr : RCLike.re (Xᴴ * H).trace = 3 := by simp [X, H, Matrix.trace, Fin.sum_univ_two]
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma polar_sinTheta_tight_witness_aux {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (hc : c ≠ 0)
    (H X : Matrix (Fin 2) (Fin 1) 𝕜) (hH : H = Matrix.of fun i _ ↦ if i = 0 then c else 0)
    (hX_eq : X = Matrix.of fun i _ ↦ if i = 1 then 1 else 0) :
    X.IsUnitaryCols ∧ ‖H - X * (Xᴴ * H)‖ ^ 2 = ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 ∧
      ‖H - X * (Xᴴ * H)‖ ^ 2 = ‖c‖ ^ 2 ∧
      0 < H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ∧
      H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
        2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  have hX : X.IsUnitaryCols := isUnitaryCols_iff.mpr <| Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j; simp [hX_eq, Matrix.mul_apply]
  have hXH : Xᴴ * H = 0 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j; simp [hX_eq, hH, Matrix.mul_apply]
  have hH_norm : ‖H‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_col_sq, Fintype.sum_unique, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [hH, Matrix.col_apply]
  have hres_norm : ‖H - X * (Xᴴ * H)‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [hXH, Matrix.mul_zero, sub_zero, hH_norm]
  have hU_span := range_toEuclideanLin_fin_two_one H (EuclideanSpace.single 0 (1 : 𝕜)) hc
    (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [hH]))
  have hV_span := range_toEuclideanLin_fin_two_one X (EuclideanSpace.single 1 (1 : 𝕜)) one_ne_zero
    (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [hX_eq]))
  have hsin_sq := sinThetaFrobenius_sq_fin_two_e0_e1 hU_span hV_span
  have hmin : H.toEuclideanLin.minimalStretch = ‖c‖ := by
    rw [LinearMap.minimalStretch_def, finrank_euclideanSpace, Fintype.card_fin, Nat.sub_self]
    have h1 := LinearMap.singularValues_eq_single_of_finrank_eq_one H.toEuclideanLin
      (by simp [finrank_euclideanSpace]) (x := EuclideanSpace.single 0 (1 : 𝕜)) (by simp)
    have hcol : H.toEuclideanLin (EuclideanSpace.single 0 (1 : 𝕜)) =
        c • EuclideanSpace.single 0 (1 : 𝕜) := by
      rw [← col_toLp_eq_toEuclideanLin_single]
      exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [hH])
    rw [h1, Finsupp.single_eq_same, hcol, norm_smul, PiLp.norm_single, norm_one, mul_one]
  refine ⟨hX, by rw [hres_norm, hsin_sq, hH_norm, one_mul], hres_norm,
    by rw [hmin, hsin_sq, mul_one]; exact norm_pos_iff.mpr hc,
    minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul hX H⟩

open scoped Matrix.Norms.Frobenius in
/-- Tightness witness for polar `sin Θ` inequalities over `ℝ` on `Fin 2 × Fin 1`, attaining exact
equality `‖H - X * (Xᵀ * H)‖ ^ 2 = (sinThetaFrobenius)^2 * ‖H‖^2 = 1`. -/
theorem polar_sinTheta_tight_witness_fin_two_real :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    X.IsUnitaryCols ∧ ‖H - X * (Xᴴ * H)‖ ^ 2 = ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 ∧
      0 < ‖H - X * (Xᴴ * H)‖ ^ 2 ∧
      0 < H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ∧
      H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
        2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  extract_lets H X
  obtain ⟨hX, heq, hres, hmin, hle⟩ :=
    polar_sinTheta_tight_witness_aux (1 : ℝ) one_ne_zero H X rfl rfl
  exact ⟨hX, heq, by rw [hres]; norm_num, hmin, hle⟩

open scoped Matrix.Norms.Frobenius in
/-- Tightness witness for polar `sin Θ` inequalities over `ℂ` on `Fin 2 × Fin 1`, with complex
scaling `2 * I`: `‖H - X * (Xᴴ * H)‖ ^ 2 = (sinThetaFrobenius)^2 * ‖H‖^2 = 4`. -/
theorem polar_sinTheta_tight_witness_fin_two_complex :
    let H : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 * Complex.I else 0
    let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    X.IsUnitaryCols ∧ ‖H - X * (Xᴴ * H)‖ ^ 2 = ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 * ‖H‖ ^ 2 ∧
      ‖H - X * (Xᴴ * H)‖ ^ 2 = 4 ∧
      0 < H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ∧
      H.toEuclideanLin.minimalStretch * ((LinearMap.range H.toEuclideanLin).sinThetaFrobenius
        (LinearMap.range X.toEuclideanLin)) ^ 2 ≤
        2 * (schattenNorm 1 H - RCLike.re (Xᴴ * H).trace) := by
  extract_lets H X
  obtain ⟨hX, heq, hres, hmin, hle⟩ :=
    polar_sinTheta_tight_witness_aux (2 * Complex.I) (by norm_num) H X rfl rfl
  exact ⟨hX, heq, by rw [hres]; norm_num, hmin, hle⟩

end FinTwoWitnesses

end Matrix
