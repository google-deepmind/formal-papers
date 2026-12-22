module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.NumericalAnalysis.LinearAlgebra.Quasimatrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Compact Singular Value Decomposition of Hilbert Quasimatrices

This module develops diagonal operators on finite-dimensional Euclidean spaces, compact singular
value decompositions (SVDs) of finite-column Hilbert-space quasimatrices, canonical sorted
compact SVDs, and explicit Moore–Penrose pseudoinverse formulas, all proved under standard Lean
axioms:

1. **Diagonal continuous linear operators on `EuclideanSpace ℝ (Fin p)`**:
   `HilbertQuasimatrix.diagEuclideanCLM` with coordinate action, basis-vector action,
   self-adjointness, composition, and left/right inverses for nonvanishing diagonals.
2. **Compact SVD structure and operator calculus (`HilbertQuasimatrix.CompactSVD`)**:
   factorization `synthesisCLM x = synthesisCLM leftVec ∘L diagEuclideanCLM singularVal ∘L
   analysisCLM rightVec` indexed by `Fin (Module.finrank ℝ (colSpan x))` with orthonormal left
   and right singular vectors, `leftVec k ∈ colSpan x`, and strictly positive singular values;
   operator API (`leftCLM`, `diagCLM`, `invDiagCLM`, `rightCLM`), isometry and range-projector
   identities (`U_n ∘L U_n^* = rangeProj x`, `Ξ ∘L Ξ* = rangeProj S.rightVec`), kernel and
   orthogonal-complement characterization (`ker_synthesisCLM`,
   `colSpan_rightVec_eq_ker_orthogonal`), and isometric coordinate representation on `colSpan x`.
3. **Canonical sorted compact SVD (`HilbertQuasimatrix.canonicalCompactSVD`)**:
   corestriction `synthesisOntoColSpan x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] colSpan x`,
   dimension bound `finrank_colSpan_le_finrank_euclidean`, canonical realization with `Antitone`
   singular values (`antitone_singularVal_canonicalCompactSVD`), and `Inhabited (CompactSVD x)`.
4. **Compact-SVD Moore–Penrose pseudoinverse formulas**:
   closed range of `synthesisCLM x` and `synthesisCLM x ∘L (synthesisCLM x).adjoint`, explicit
   pseudoinverses `X_n^\dagger = Ξ Λ⁻¹ U_n^*` (`CompactSVD.moorePenrose_synthesisCLM`),
   `(X_n X_n^*)^\dagger = U_n Λ⁻² U_n^*` (`CompactSVD.moorePenrose_synthesisCLM_comp_adjoint`),
   and normal-equation identity `X_n^\dagger = X_n^* (X_n X_n^*)^\dagger`
   (`moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose`).

## Main declarations

- `HilbertQuasimatrix.diagEuclideanCLM`, `HilbertQuasimatrix.diagEuclideanCLM_def`,
  `HilbertQuasimatrix.diagEuclideanCLM_apply`, `HilbertQuasimatrix.diagEuclideanCLM_single`,
  `HilbertQuasimatrix.adjoint_diagEuclideanCLM`,
  `HilbertQuasimatrix.diagEuclideanCLM_comp_diagEuclideanCLM`,
  `HilbertQuasimatrix.diagEuclideanCLM_one`, `HilbertQuasimatrix.diagEuclideanCLM_comp_inv`,
  `HilbertQuasimatrix.inv_comp_diagEuclideanCLM`.
- `HilbertQuasimatrix.CompactSVD`, `HilbertQuasimatrix.CompactSVD.leftCLM`,
  `HilbertQuasimatrix.CompactSVD.diagCLM`, `HilbertQuasimatrix.CompactSVD.invDiagCLM`,
  `HilbertQuasimatrix.CompactSVD.rightCLM`, `HilbertQuasimatrix.CompactSVD.colSpan_leftVec`,
  `HilbertQuasimatrix.CompactSVD.decomp_clm`,
  `HilbertQuasimatrix.CompactSVD.rightCLM_comp_adjoint_rightCLM`,
  `HilbertQuasimatrix.CompactSVD.leftCLM_comp_adjoint_leftCLM`,
  `HilbertQuasimatrix.CompactSVD.adjoint_synthesisCLM_eq`,
  `HilbertQuasimatrix.CompactSVD.ker_synthesisCLM`,
  `HilbertQuasimatrix.CompactSVD.colSpan_rightVec_eq_ker_orthogonal`,
  `HilbertQuasimatrix.CompactSVD.exists_eq_leftCLM_of_mem`.
- `HilbertQuasimatrix.synthesisOntoColSpan`,
  `HilbertQuasimatrix.finrank_colSpan_le_finrank_euclidean`,
  `HilbertQuasimatrix.canonicalCompactSVD`,
  `HilbertQuasimatrix.canonicalCompactSVD_singularVal_def`,
  `HilbertQuasimatrix.antitone_singularVal_canonicalCompactSVD`,
  `HilbertQuasimatrix.instInhabitedCompactSVD`.
- `HilbertQuasimatrix.isClosed_range_synthesisCLM`,
  `HilbertQuasimatrix.CompactSVD.moorePenrose_synthesisCLM`,
  `HilbertQuasimatrix.isClosed_range_synthesisCLM_comp_adjoint`,
  `HilbertQuasimatrix.CompactSVD.moorePenrose_synthesisCLM_comp_adjoint`,
  `HilbertQuasimatrix.moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose`.

## References

* Martin Hanke, Otmar Scherzer, *Addendum on data driven regularization by projection*,
  arXiv:2508.07709 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace HilbertQuasimatrix

/-! ### 1. Diagonal Operators on `EuclideanSpace ℝ (Fin p)` -/

section DiagonalEuclidean

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin p)` multiplying the `k`-th
coordinate by `d k`. -/
noncomputable def diagEuclideanCLM {p : ℕ} (d : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 (fun k ↦ d k * ξ k)
      map_add' := fun _ _ ↦ by ext k; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext k; simp [mul_left_comm] }

theorem diagEuclideanCLM_def {p : ℕ} (d : Fin p → ℝ) (ξ : EuclideanSpace ℝ (Fin p)) :
    diagEuclideanCLM d ξ = WithLp.toLp 2 (fun k ↦ d k * ξ k) := by rfl

@[simp, grind =]
theorem diagEuclideanCLM_apply {p : ℕ} (d : Fin p → ℝ) (ξ : EuclideanSpace ℝ (Fin p))
    (k : Fin p) : diagEuclideanCLM d ξ k = d k * ξ k := by rfl

/-- Action of `diagEuclideanCLM d` on `EuclideanSpace.single k c`. -/
@[simp]
theorem diagEuclideanCLM_single {p : ℕ} (d : Fin p → ℝ) (k : Fin p) (c : ℝ) :
    diagEuclideanCLM d (EuclideanSpace.single k c) = EuclideanSpace.single k (d k * c) := by
  ext i; by_cases hik : i = k <;> simp [hik]

/-- A real diagonal operator on `EuclideanSpace ℝ (Fin p)` is self-adjoint. -/
@[simp]
theorem adjoint_diagEuclideanCLM {p : ℕ} (d : Fin p → ℝ) :
    (diagEuclideanCLM d).adjoint = diagEuclideanCLM d := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (diagEuclideanCLM d) (diagEuclideanCLM d)).mpr
    fun ξ η ↦ ?_).symm
  simp only [PiLp.inner_apply, diagEuclideanCLM_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Composition of diagonal operators multiplies diagonal entries pointwise. -/
@[simp]
theorem diagEuclideanCLM_comp_diagEuclideanCLM {p : ℕ} (d₁ d₂ : Fin p → ℝ) :
    diagEuclideanCLM d₁ ∘L diagEuclideanCLM d₂ = diagEuclideanCLM (fun k ↦ d₁ k * d₂ k) := by
  ext ξ k; simp [mul_assoc]

/-- The diagonal operator with constant diagonal `1` is the identity continuous linear map. -/
@[simp]
theorem diagEuclideanCLM_one {p : ℕ} :
    diagEuclideanCLM (fun _ : Fin p ↦ (1 : ℝ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  ext ξ k; simp

/-- Right inverse identity `Λ ∘L Λ⁻¹ = id` for a diagonal operator with nonzero diagonal entries. -/
theorem diagEuclideanCLM_comp_inv {p : ℕ} {d : Fin p → ℝ} (hd : ∀ k, d k ≠ 0) :
    diagEuclideanCLM d ∘L diagEuclideanCLM (fun k ↦ (d k)⁻¹) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  rw [diagEuclideanCLM_comp_diagEuclideanCLM]
  have h1 : (fun k : Fin p ↦ d k * (d k)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ mul_inv_cancel₀ (hd k)
  rw [h1, diagEuclideanCLM_one]

/-- Left inverse identity `Λ⁻¹ ∘L Λ = id` for a diagonal operator with nonzero diagonal entries. -/
theorem inv_comp_diagEuclideanCLM {p : ℕ} {d : Fin p → ℝ} (hd : ∀ k, d k ≠ 0) :
    diagEuclideanCLM (fun k ↦ (d k)⁻¹) ∘L diagEuclideanCLM d =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
  rw [diagEuclideanCLM_comp_diagEuclideanCLM]
  have h1 : (fun k : Fin p ↦ (d k)⁻¹ * d k) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ inv_mul_cancel₀ (hd k)
  rw [h1, diagEuclideanCLM_one]

end DiagonalEuclidean

/-! ### 2. Compact Singular Value Decomposition (`CompactSVD`) -/

section Helpers

private lemma synthesisCLM_single {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) (k : Fin n) (c : ℝ) :
    synthesisCLM x (EuclideanSpace.single k c) = c • x k := by
  rw [synthesisCLM_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma synthesisCLM_single_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) (k : Fin n) :
    synthesisCLM x (EuclideanSpace.single k 1) = x k := by
  rw [synthesisCLM_single, one_smul]

private lemma range_synthesisCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (x : Fin n → H) : (synthesisCLM x).range = colSpan x :=
  (colSpan_eq_range_synthesisCLM x).symm

private lemma starProjection_congr_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  ext u
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((SetLike.ext_iff.mp h _).mpr (Submodule.starProjection_apply_mem V u)) fun w hw ↦ ?_
  rw [real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero u w ((SetLike.ext_iff.mp h w).mp hw)

private lemma rangeProj_congr_colSpan {ι κ : Type*} [Finite ι] [Finite κ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : ι → H} {C : κ → H}
    (h : colSpan B = colSpan C) : rangeProj B = rangeProj C := by
  rw [rangeProj_def, rangeProj_def]; exact starProjection_congr_eq h

private lemma analysisCLM_comp_synthesisCLM_of_orthonormal {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Q : Fin m → H} (hQ : Orthonormal ℝ Q) :
    analysisCLM Q ∘L synthesisCLM Q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  rw [analysisCLM_comp_synthesisCLM, (orthonormal_iff_gramMatrix_eq_one Q).mp hQ, map_one]; rfl

private lemma adjoint_synthesisCLM_comp_self_of_orthonormal {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Fin m → H}
    (hQ : Orthonormal ℝ Q) :
    (synthesisCLM Q).adjoint ∘L synthesisCLM Q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  rw [adjoint_synthesisCLM]; exact analysisCLM_comp_synthesisCLM_of_orthonormal hQ

private lemma isometry_synthesisCLM_of_orthonormal {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Fin m → H}
    (hQ : Orthonormal ℝ Q) : Isometry (synthesisCLM Q) :=
  (synthesisCLM Q).isometry_iff_adjoint_comp_self.mpr
    (adjoint_synthesisCLM_comp_self_of_orthonormal hQ)

end Helpers

section CompactSVDDef

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Compact singular value decomposition `X_n = U_n Λ Ξ*` of `X_n = synthesisCLM x` associated
with `n` vectors `x : Fin n → X`, indexed by `Fin p` where `p = Module.finrank ℝ (colSpan x)`. -/
structure CompactSVD {n : ℕ} (x : Fin n → X) where
  /-- Orthonormal left singular vectors `u_1, ..., u_p` in `X` spanning `colSpan x`. -/
  leftVec : Fin (Module.finrank ℝ (colSpan x)) → X
  /-- Strictly positive singular values `σ_1, ..., σ_p`. -/
  singularVal : Fin (Module.finrank ℝ (colSpan x)) → ℝ
  /-- Orthonormal right singular vectors `ξ_1, ..., ξ_p` in `EuclideanSpace ℝ (Fin n)`. -/
  rightVec : Fin (Module.finrank ℝ (colSpan x)) → EuclideanSpace ℝ (Fin n)
  /-- The left singular vectors `u_1, ..., u_p` are orthonormal in `X`. -/
  orthonormal_leftVec : Orthonormal ℝ leftVec
  /-- Every left singular vector lies in the column span `colSpan x`. -/
  leftVec_mem : ∀ k, leftVec k ∈ colSpan x
  /-- Every singular value in the compact SVD is strictly positive. -/
  singularVal_pos : ∀ k, 0 < singularVal k
  /-- The right singular vectors `ξ_1, ..., ξ_p` are orthonormal in `EuclideanSpace ℝ (Fin n)`. -/
  orthonormal_rightVec : Orthonormal ℝ rightVec
  /-- Compact SVD factorization `X_n = U_n ∘L Λ ∘L Ξ*`. -/
  decomp :
    synthesisCLM x = synthesisCLM leftVec ∘L diagEuclideanCLM singularVal ∘L analysisCLM rightVec

end CompactSVDDef

namespace CompactSVD

section Operators

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {n : ℕ} {x : Fin n → X} (S : CompactSVD x)

/-- Left singular quasimatrix synthesis operator `U_n : ℝ^p →L[ℝ] X`. -/
noncomputable def leftCLM : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] X :=
  synthesisCLM S.leftVec

theorem leftCLM_def : S.leftCLM = synthesisCLM S.leftVec := by rfl

theorem leftCLM_single_one (k : Fin (Module.finrank ℝ (colSpan x))) :
    S.leftCLM (EuclideanSpace.single k 1) = S.leftVec k :=
  synthesisCLM_single_one S.leftVec k

/-- Diagonal singular-value operator `Λ : ℝ^p →L[ℝ] ℝ^p`. -/
noncomputable def diagCLM :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) :=
  diagEuclideanCLM S.singularVal

theorem diagCLM_def : S.diagCLM = diagEuclideanCLM S.singularVal := by rfl

@[simp, grind =]
theorem diagCLM_apply (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))))
    (k : Fin (Module.finrank ℝ (colSpan x))) : S.diagCLM ξ k = S.singularVal k * ξ k := by rfl

/-- Inverse diagonal singular-value operator `Λ⁻¹ : ℝ^p →L[ℝ] ℝ^p`. -/
noncomputable def invDiagCLM :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) :=
  diagEuclideanCLM (fun k ↦ (S.singularVal k)⁻¹)

theorem invDiagCLM_def : S.invDiagCLM = diagEuclideanCLM (fun k ↦ (S.singularVal k)⁻¹) := by rfl

@[simp, grind =]
theorem invDiagCLM_apply (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))))
    (k : Fin (Module.finrank ℝ (colSpan x))) :
    S.invDiagCLM ξ k = (S.singularVal k)⁻¹ * ξ k := by rfl

/-- Right singular synthesis operator `Ξ : ℝ^p →L[ℝ] ℝ^n`. -/
noncomputable def rightCLM :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  synthesisCLM S.rightVec

theorem rightCLM_def : S.rightCLM = synthesisCLM S.rightVec := by rfl

/-- Every compact-SVD singular value is nonzero. -/
theorem singularVal_ne_zero (k : Fin (Module.finrank ℝ (colSpan x))) : S.singularVal k ≠ 0 :=
  (S.singularVal_pos k).ne'

@[simp]
theorem adjoint_diagCLM : S.diagCLM.adjoint = S.diagCLM := adjoint_diagEuclideanCLM S.singularVal

@[simp]
theorem adjoint_invDiagCLM : S.invDiagCLM.adjoint = S.invDiagCLM :=
  adjoint_diagEuclideanCLM (fun k ↦ (S.singularVal k)⁻¹)

@[simp]
theorem diagCLM_comp_invDiagCLM :
    S.diagCLM ∘L S.invDiagCLM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :=
  diagEuclideanCLM_comp_inv S.singularVal_ne_zero

@[simp]
theorem invDiagCLM_comp_diagCLM :
    S.invDiagCLM ∘L S.diagCLM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :=
  inv_comp_diagEuclideanCLM S.singularVal_ne_zero

@[simp]
theorem diagCLM_comp_invDiagCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    S.diagCLM ∘L (S.invDiagCLM ∘L G) = G := by
  rw [← ContinuousLinearMap.comp_assoc, S.diagCLM_comp_invDiagCLM, ContinuousLinearMap.id_comp]

@[simp]
theorem invDiagCLM_comp_diagCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    S.invDiagCLM ∘L (S.diagCLM ∘L G) = G := by
  rw [← ContinuousLinearMap.comp_assoc, S.invDiagCLM_comp_diagCLM, ContinuousLinearMap.id_comp]

/-- The orthonormal left singular vectors `u_1, ..., u_p` span `colSpan x`. -/
theorem colSpan_leftVec : colSpan S.leftVec = colSpan x := by
  have hle : colSpan S.leftVec ≤ colSpan x := by
    rw [colSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact S.leftVec_mem k
  have hfin : Module.finrank ℝ (colSpan S.leftVec) = Module.finrank ℝ (colSpan x) := by
    rw [colSpan_def, finrank_span_eq_card S.orthonormal_leftVec.linearIndependent, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- The adjoint of `Ξ = S.rightCLM` is `analysisCLM S.rightVec`. -/
theorem adjoint_rightCLM : S.rightCLM.adjoint = analysisCLM S.rightVec :=
  adjoint_synthesisCLM S.rightVec

/-- Compact SVD factorization written in terms of `leftCLM`, `diagCLM`, and `rightCLM.adjoint`. -/
theorem decomp_clm : synthesisCLM x = S.leftCLM ∘L S.diagCLM ∘L S.rightCLM.adjoint := by
  rw [S.decomp, leftCLM_def, diagCLM_def, adjoint_rightCLM]

/-- `Ξ* ∘L Ξ = id` on `ℝ^p`. -/
@[simp]
theorem adjoint_rightCLM_comp_rightCLM :
    S.rightCLM.adjoint ∘L S.rightCLM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :=
  adjoint_synthesisCLM_comp_self_of_orthonormal S.orthonormal_rightVec

@[simp]
theorem adjoint_rightCLM_comp_rightCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    S.rightCLM.adjoint ∘L (S.rightCLM ∘L G) = G := by
  rw [← ContinuousLinearMap.comp_assoc, S.adjoint_rightCLM_comp_rightCLM,
    ContinuousLinearMap.id_comp]

/-- `Ξ = S.rightCLM` is an isometry from `ℝ^p` into `ℝ^n`. -/
theorem isometry_rightCLM : Isometry S.rightCLM :=
  isometry_synthesisCLM_of_orthonormal S.orthonormal_rightVec

@[simp]
theorem norm_rightCLM_apply (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    ‖S.rightCLM ξ‖ = ‖ξ‖ := by
  simpa using S.isometry_rightCLM.dist_eq ξ 0

/-- `Ξ ∘L Ξ*` is the orthogonal range projection onto `colSpan S.rightVec` in `ℝ^n`. -/
theorem rightCLM_comp_adjoint_rightCLM :
    S.rightCLM ∘L S.rightCLM.adjoint = rangeProj S.rightVec := by
  rw [adjoint_rightCLM, rightCLM_def,
    ← rangeProj_eq_synthesisCLM_comp_analysisCLM_of_orthonormal S.orthonormal_rightVec]

end Operators

section CompleteX

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {n : ℕ} {x : Fin n → X} (S : CompactSVD x)

/-- The adjoint of `U_n = S.leftCLM` is `analysisCLM S.leftVec`. -/
theorem adjoint_leftCLM : S.leftCLM.adjoint = analysisCLM S.leftVec :=
  adjoint_synthesisCLM S.leftVec

/-- `U_n^* ∘L U_n = id` on `ℝ^p`. -/
@[simp]
theorem adjoint_leftCLM_comp_leftCLM :
    S.leftCLM.adjoint ∘L S.leftCLM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :=
  adjoint_synthesisCLM_comp_self_of_orthonormal S.orthonormal_leftVec

@[simp]
theorem adjoint_leftCLM_comp_leftCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    S.leftCLM.adjoint ∘L (S.leftCLM ∘L G) = G := by
  rw [← ContinuousLinearMap.comp_assoc, S.adjoint_leftCLM_comp_leftCLM,
    ContinuousLinearMap.id_comp]

/-- `U_n = S.leftCLM` is an isometry from `ℝ^p` into `X`. -/
theorem isometry_leftCLM : Isometry S.leftCLM :=
  isometry_synthesisCLM_of_orthonormal S.orthonormal_leftVec

@[simp]
theorem norm_leftCLM_apply (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x)))) :
    ‖S.leftCLM ξ‖ = ‖ξ‖ := by
  simpa using S.isometry_leftCLM.dist_eq ξ 0

/-- `U_n ∘L U_n^* = P_{X_n}` is the orthogonal projection onto `colSpan x`. -/
theorem leftCLM_comp_adjoint_leftCLM : S.leftCLM ∘L S.leftCLM.adjoint = rangeProj x := by
  rw [adjoint_leftCLM, leftCLM_def,
    ← rangeProj_eq_synthesisCLM_comp_analysisCLM_of_orthonormal S.orthonormal_leftVec]
  exact rangeProj_congr_colSpan S.colSpan_leftVec

/-- Adjoint compact SVD factorization `X_n^* = Ξ ∘L Λ ∘L U_n^*`. -/
theorem adjoint_synthesisCLM_eq :
    (synthesisCLM x).adjoint = S.rightCLM ∘L S.diagCLM ∘L S.leftCLM.adjoint := by
  rw [S.decomp_clm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, S.adjoint_diagCLM, ContinuousLinearMap.comp_assoc]

/-- The kernel of `X_n` is `(colSpan S.rightVec)ᗮ` in `ℝ^n`. -/
theorem ker_synthesisCLM : (synthesisCLM x).ker = (colSpan S.rightVec)ᗮ := by
  have hrange : S.rightCLM.range = colSpan S.rightVec := range_synthesisCLM S.rightVec
  rw [← hrange, S.rightCLM.orthogonal_range]
  ext ξ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [S.decomp_clm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hdiag : S.diagCLM (S.rightCLM.adjoint ξ) = 0 :=
    S.isometry_leftCLM.injective (by simpa using h)
  simpa [← ContinuousLinearMap.comp_apply] using congrArg S.invDiagCLM hdiag

/-- The right singular subspace `colSpan S.rightVec` equals `(synthesisCLM x).kerᗮ` in `ℝ^n`. -/
theorem colSpan_rightVec_eq_ker_orthogonal :
    colSpan S.rightVec = (synthesisCLM x).kerᗮ := by
  rw [S.ker_synthesisCLM, Submodule.orthogonal_orthogonal]

/-- Every vector `v ∈ colSpan x` equals `U_n (U_n^* v)`. -/
theorem leftCLM_adjoint_leftCLM_of_mem {v : X} (hv : v ∈ colSpan x) :
    S.leftCLM (S.leftCLM.adjoint v) = v := by
  calc
    S.leftCLM (S.leftCLM.adjoint v) = (S.leftCLM ∘L S.leftCLM.adjoint) v := rfl
    _ = rangeProj x v := by rw [S.leftCLM_comp_adjoint_leftCLM]
    _ = v := by rw [rangeProj_def]; exact Submodule.starProjection_eq_self_iff.mpr hv

/-- Isometric coordinate norm identity `‖U_n^* v‖ = ‖v‖` for every `v ∈ colSpan x`. -/
theorem norm_adjoint_leftCLM_of_mem {v : X} (hv : v ∈ colSpan x) :
    ‖S.leftCLM.adjoint v‖ = ‖v‖ := by
  rw [← S.norm_leftCLM_apply, S.leftCLM_adjoint_leftCLM_of_mem hv]

/-- Isometric coordinate representation of `X_n`: every `v ∈ colSpan x` admits a unique
coordinate vector `ξ ∈ ℝ^p` (namely `ξ = U_n^* v`) with `v = U_n ξ` and `‖v‖ = ‖ξ‖`. -/
theorem exists_eq_leftCLM_of_mem {v : X} (hv : v ∈ colSpan x) :
    ∃! ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (colSpan x))),
      v = S.leftCLM ξ ∧ ‖v‖ = ‖ξ‖ := by
  refine ⟨S.leftCLM.adjoint v, ⟨(S.leftCLM_adjoint_leftCLM_of_mem hv).symm,
    (S.norm_adjoint_leftCLM_of_mem hv).symm⟩, ?_⟩
  rintro ξ ⟨rfl, -⟩
  exact (DFunLike.congr_fun S.adjoint_leftCLM_comp_leftCLM ξ).symm

end CompleteX

end CompactSVD

/-! ### 3. Canonical Sorted Realization (`canonicalCompactSVD`) -/

section CanonicalCompactSVD

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Synthesis map `X_n` corestricted as a linear map onto `colSpan x`. -/
noncomputable def synthesisOntoColSpan {n : ℕ} (x : Fin n → X) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] colSpan x :=
  LinearMap.codRestrict (colSpan x) (synthesisCLM x).toLinearMap fun ξ ↦ by
    rw [colSpan_eq_range_synthesisCLM]
    exact LinearMap.mem_range_self (synthesisCLM x).toLinearMap ξ

theorem synthesisOntoColSpan_def {n : ℕ} (x : Fin n → X) :
    synthesisOntoColSpan x =
      LinearMap.codRestrict (colSpan x) (synthesisCLM x).toLinearMap fun ξ ↦ by
        rw [colSpan_eq_range_synthesisCLM]
        exact LinearMap.mem_range_self (synthesisCLM x).toLinearMap ξ := by rfl

@[simp, grind =]
theorem coe_synthesisOntoColSpan_apply {n : ℕ} (x : Fin n → X) (ξ : EuclideanSpace ℝ (Fin n)) :
    (synthesisOntoColSpan x ξ : X) = synthesisCLM x ξ := by rfl

private lemma finrank_range_synthesisOntoColSpan {n : ℕ} (x : Fin n → X) :
    Module.finrank ℝ (LinearMap.range (synthesisOntoColSpan x)) =
      Module.finrank ℝ (colSpan x) := by
  have htop : LinearMap.range (synthesisOntoColSpan x) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro v
    have hv : (v : X) ∈ (synthesisCLM x).range := by rw [range_synthesisCLM]; exact v.property
    obtain ⟨ξ, hξ⟩ := hv
    exact ⟨ξ, Subtype.ext ((coe_synthesisOntoColSpan_apply x ξ).trans hξ)⟩
  rw [htop, finrank_top]

/-- The dimension of `colSpan x` is at most the dimension of `EuclideanSpace ℝ (Fin n)`. -/
theorem finrank_colSpan_le_finrank_euclidean {n : ℕ} (x : Fin n → X) :
    Module.finrank ℝ (colSpan x) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [← finrank_range_synthesisOntoColSpan]
  exact LinearMap.finrank_range_le (synthesisOntoColSpan x)

/-- Canonical compact singular value decomposition of `synthesisCLM x` constructed from the
ordered singular system of `synthesisOntoColSpan x`. -/
noncomputable def canonicalCompactSVD {n : ℕ} (x : Fin n → X) : CompactSVD x where
  leftVec k :=
    ((synthesisOntoColSpan x).leftSingularVector
      (Fin.castLE (finrank_colSpan_le_finrank_euclidean x) k) : X)
  singularVal k := (synthesisOntoColSpan x).singularValues (k : ℕ)
  rightVec k :=
    (synthesisOntoColSpan x).rightSingularBasis
      (Fin.castLE (finrank_colSpan_le_finrank_euclidean x) k)
  orthonormal_leftVec := by
    let A := synthesisOntoColSpan x
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [← Submodule.coe_inner, A.inner_leftSingularVector]
    have hpos : 0 < A.singularValues (i : ℕ) := by
      rw [A.singularValues_pos_iff_lt_finrank_range, finrank_range_synthesisOntoColSpan]
      exact i.isLt
    have hne : A.singularValues (i : ℕ) ≠ 0 := hpos.ne'
    rcases eq_or_ne i j with rfl | hij
    · simp [hne]
    · simp [hij]
  leftVec_mem k :=
    ((synthesisOntoColSpan x).leftSingularVector
      (Fin.castLE (finrank_colSpan_le_finrank_euclidean x) k)).property
  singularVal_pos k := by
    rw [(synthesisOntoColSpan x).singularValues_pos_iff_lt_finrank_range,
      finrank_range_synthesisOntoColSpan]
    exact k.isLt
  orthonormal_rightVec :=
    (synthesisOntoColSpan x).rightSingularBasis.orthonormal.comp
      (Fin.castLE (finrank_colSpan_le_finrank_euclidean x))
      (Fin.castLE_injective (finrank_colSpan_le_finrank_euclidean x))
  decomp := by
    let A := synthesisOntoColSpan x
    let emb := Fin.castLE (finrank_colSpan_le_finrank_euclidean x)
    let embInj : Fin (Module.finrank ℝ (colSpan x)) ↪
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨emb, Fin.castLE_injective (finrank_colSpan_le_finrank_euclidean x)⟩
    ext ξ
    rw [← coe_synthesisOntoColSpan_apply, A.apply_eq_sum_singularValues_smul ξ]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hmap :
        (∑ i ∈ Finset.univ.map embInj,
            A.singularValues i • ⟪A.rightSingularBasis i, ξ⟫_ℝ • A.leftSingularVector i) =
          ∑ k : Fin (Module.finrank ℝ (colSpan x)),
            A.singularValues (emb k) • ⟪A.rightSingularBasis (emb k), ξ⟫_ℝ •
              A.leftSingularVector (emb k) :=
      Finset.sum_map Finset.univ embInj
        (fun i ↦ A.singularValues i • ⟪A.rightSingularBasis i, ξ⟫_ℝ • A.leftSingularVector i)
    have hsum :
        (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
            A.singularValues i • ⟪A.rightSingularBasis i, ξ⟫_ℝ • A.leftSingularVector i) =
          ∑ k : Fin (Module.finrank ℝ (colSpan x)),
            A.singularValues (emb k) • ⟪A.rightSingularBasis (emb k), ξ⟫_ℝ •
              A.leftSingularVector (emb k) := by
      rw [← hmap]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hge : Module.finrank ℝ (colSpan x) ≤ (i : ℕ) := by
        by_contra hlt
        exact hi (Finset.mem_map.mpr
          ⟨⟨i.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hzero : A.singularValues i = 0 := by
        rw [A.singularValues_eq_zero_iff_le_finrank_range, finrank_range_synthesisOntoColSpan]
        exact hge
      simp [hzero]
    rw [hsum, Submodule.coe_sum]
    simp only [ContinuousLinearMap.comp_apply, synthesisCLM_apply, diagEuclideanCLM_apply,
      analysisCLM_apply, SetLike.val_smul, smul_smul, A, emb, Fin.val_castLE]

theorem canonicalCompactSVD_singularVal_def {n : ℕ} (x : Fin n → X)
    (k : Fin (Module.finrank ℝ (colSpan x))) :
    (canonicalCompactSVD x).singularVal k =
      (synthesisOntoColSpan x).singularValues (k : ℕ) := by rfl

/-- The singular values of `canonicalCompactSVD x` are arranged in nonincreasing (`Antitone`)
order. -/
theorem antitone_singularVal_canonicalCompactSVD {n : ℕ} (x : Fin n → X) :
    Antitone (canonicalCompactSVD x).singularVal :=
  fun _ _ hij ↦ (synthesisOntoColSpan x).singularValues_antitone hij

/-- `CompactSVD x` is canonically inhabited for every finite sample family `x : Fin n → X`. -/
noncomputable instance instInhabitedCompactSVD {n : ℕ} (x : Fin n → X) : Inhabited (CompactSVD x) :=
  ⟨canonicalCompactSVD x⟩

end CanonicalCompactSVD

/-! ### 4. Moore–Penrose Pseudoinverse Formulas via Compact SVD -/

section SynthesisMoorePenrose

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The range of `synthesisCLM x` is closed in `X` because `colSpan x` is finite-dimensional. -/
theorem isClosed_range_synthesisCLM {n : ℕ} (x : Fin n → X) :
    IsClosed ((synthesisCLM x).range : Set X) := by
  rw [range_synthesisCLM]
  exact Submodule.isClosed_of_finiteDimensional (colSpan x)

section CompleteMoorePenrose

variable [CompleteSpace X]

/-- For every compact SVD `X_n = U_n Λ Ξ*`, `X_n^\dagger = Ξ Λ⁻¹ U_n^*`. -/
theorem CompactSVD.moorePenrose_synthesisCLM {n : ℕ} {x : Fin n → X} (S : CompactSVD x) :
    (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x) =
      S.rightCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint := by
  let A := synthesisCLM x
  let B := S.rightCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint
  have hAB : A ∘L B = rangeProj x := by
    simp [A, B, S.decomp_clm, ContinuousLinearMap.comp_assoc, S.leftCLM_comp_adjoint_leftCLM]
  have hBA : B ∘L A = rangeProj S.rightVec := by
    simp [A, B, S.decomp_clm, ContinuousLinearMap.comp_assoc, S.rightCLM_comp_adjoint_rightCLM]
  have hABA : A ∘L B ∘L A = A := by simp [A, B, S.decomp_clm, ContinuousLinearMap.comp_assoc]
  have hBAB : B ∘L A ∘L B = B := by simp [A, B, S.decomp_clm, ContinuousLinearMap.comp_assoc]
  have hMP : LinearMap.IsMoorePenroseInverse (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] X)
      (B : X →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hABA
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hBAB
      isSymmetric_comp := by
        change ((A ∘L B : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [hAB]; exact isSymmetric_rangeProj x
      isSymmetric_comp' := by
        change ((B ∘L A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric
        rw [hBA]; exact isSymmetric_rangeProj S.rightVec }
  exact ((A.eq_moorePenrose_iff_isMoorePenroseInverse (isClosed_range_synthesisCLM x) B).mp
    hMP).symm

/-- The frame operator `X_n X_n^*` has finite-dimensional, hence closed, range in `X`. -/
theorem isClosed_range_synthesisCLM_comp_adjoint {n : ℕ} (x : Fin n → X) :
    IsClosed ((synthesisCLM x ∘L (synthesisCLM x).adjoint).range : Set X) := by
  have hle : (synthesisCLM x ∘L (synthesisCLM x).adjoint).range ≤ colSpan x := by
    rw [← range_synthesisCLM]; exact LinearMap.range_comp_le_range _ _
  have : FiniteDimensional ℝ (synthesisCLM x ∘L (synthesisCLM x).adjoint).range :=
    Submodule.finiteDimensional_of_le hle
  exact Submodule.isClosed_of_finiteDimensional _

/-- Compact-SVD formula `(X_n X_n^*)^\dagger = U_n Λ⁻² U_n^*`. -/
theorem CompactSVD.moorePenrose_synthesisCLM_comp_adjoint {n : ℕ} {x : Fin n → X}
    (S : CompactSVD x) :
    (synthesisCLM x ∘L (synthesisCLM x).adjoint).moorePenrose
        (isClosed_range_synthesisCLM_comp_adjoint x) =
      S.leftCLM ∘L S.invDiagCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint := by
  let M := synthesisCLM x ∘L (synthesisCLM x).adjoint
  let N := S.leftCLM ∘L S.invDiagCLM ∘L S.invDiagCLM ∘L S.leftCLM.adjoint
  have hM : M = S.leftCLM ∘L S.diagCLM ∘L S.diagCLM ∘L S.leftCLM.adjoint := by
    simp [M, S.decomp_clm, ContinuousLinearMap.comp_assoc]
  have hMN : M ∘L N = rangeProj x := by
    simp [hM, N, ContinuousLinearMap.comp_assoc, S.leftCLM_comp_adjoint_leftCLM]
  have hNM : N ∘L M = rangeProj x := by
    simp [hM, N, ContinuousLinearMap.comp_assoc, S.leftCLM_comp_adjoint_leftCLM]
  have hMNM : M ∘L N ∘L M = M := by simp [hM, N, ContinuousLinearMap.comp_assoc]
  have hNMN : N ∘L M ∘L N = N := by simp [hM, N, ContinuousLinearMap.comp_assoc]
  have hMP : LinearMap.IsMoorePenroseInverse (M : X →ₗ[ℝ] X) (N : X →ₗ[ℝ] X) :=
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hMNM
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hNMN
      isSymmetric_comp := by
        change ((M ∘L N : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [hMN]; exact isSymmetric_rangeProj x
      isSymmetric_comp' := by
        change ((N ∘L M : X →L[ℝ] X) : X →ₗ[ℝ] X).IsSymmetric
        rw [hNM]; exact isSymmetric_rangeProj x }
  exact ((M.eq_moorePenrose_iff_isMoorePenroseInverse
    (isClosed_range_synthesisCLM_comp_adjoint x) N).mp hMP).symm

/-- Normal-equation identity `X_n^\dagger = X_n^* (X_n X_n^*)^\dagger`. -/
theorem moorePenrose_synthesisCLM_eq_adjoint_comp_moorePenrose {n : ℕ} (x : Fin n → X) :
    (synthesisCLM x).moorePenrose (isClosed_range_synthesisCLM x) =
      (synthesisCLM x).adjoint ∘L
        (synthesisCLM x ∘L (synthesisCLM x).adjoint).moorePenrose
          (isClosed_range_synthesisCLM_comp_adjoint x) := by
  let S := canonicalCompactSVD x
  rw [S.moorePenrose_synthesisCLM, S.moorePenrose_synthesisCLM_comp_adjoint,
    S.adjoint_synthesisCLM_eq]
  simp [ContinuousLinearMap.comp_assoc]

end CompleteMoorePenrose

end SynthesisMoorePenrose

end HilbertQuasimatrix
