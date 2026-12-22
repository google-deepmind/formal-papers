module

public import PaperLib.Optimization.RobustControl.Rellich.Global
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Complex Ky Fan Variational Principles, Hermitian Pencils, and Analytic Simple Eigenpairs

This module develops three foundational components for extremal trace problems and `k`-numerical
ranges of complex and `RCLike` matrices, proved under standard Lean axioms:

1. **Complex/`RCLike` Ky Fan maximum and minimum trace principles**: for a Hermitian matrix
   `M : Matrix ι ι 𝕜` over `[RCLike 𝕜]` and an isometric frame `U : Matrix ι (Fin k) 𝕜` with
   `Uᴴ * U = 1`, the compressed real trace `RCLike.re (Uᴴ * M * U).trace` is bounded above by the
   sum of the `k` largest sorted eigenvalues `hM.eigenvalues₀` and bounded below by the sum of the
   `k` smallest sorted eigenvalues (`Fin.rev`), with explicit attainment, full equality
   characterization via `M`-invariance of `LinearMap.range U.mulVecLin` and eigenvalue matching,
   and spectral-gap uniqueness modulo right multiplication by `unitaryGroup (Fin k) 𝕜`.
2. **Generalized Hermitian pencil `(A, B)` Ky Fan principles**: for Hermitian `A` and positive-
   definite `B` over `[RCLike 𝕜]`, normalizing via `S = CFC.sqrt B` and `M = S⁻¹ * A * S⁻¹`
   yields bijective bridges for `B`-orthonormal frames `Xᴴ * B * X = 1`, compressed quadratic
   forms `Xᴴ * A * X`, and generalized eigenvectors `A *ᵥ e = μ • (B *ᵥ e)`, transporting both
   upper and lower Ky Fan bounds, attainments, and spectral-gap uniqueness.
3. **Analytic simple eigenprojections, unit eigenvectors, and Hellmann–Feynman derivative**: for an
   entrywise real-analytic Hermitian family `A : ℝ → Matrix (Fin d) (Fin d) ℂ`, Rellich's theorem
   combined with Lagrange spectral interpolation constructs a real-analytic rank-one Hermitian
   idempotent projector and a real-analytic unit eigenvector on a neighborhood of any simple
   eigenvalue, accompanied by the general Hellmann–Feynman derivative formula for differentiable
   eigenpairs.

## Main declarations

* `Matrix.IsHermitian.re_trace_le_sum_eigenvalues₀_of_conjTranspose_mul_eq_one`,
  `Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_eq_sum_eigenvalues₀_iff`,
  `Matrix.IsHermitian.mul_eq_mul_conjTranspose_mul_of_re_trace_eq`,
  `Matrix.IsHermitian.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_eigenvalues₀`: `RCLike` Ky Fan
  maximum principle, attainment, invariance characterization, and spectral-gap uniqueness.
* `Matrix.IsHermitian.sum_rev_eigenvalues₀_le_re_trace_conjTranspose_mul`,
  `Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_eq_sum_rev_eigenvalues₀_iff`,
  `Matrix.IsHermitian.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_rev_eigenvalues₀`: dual
  (bottom-`k` minimum) Ky Fan principle, attainment, characterization, and spectral-gap uniqueness.
* `Matrix.posDef_cfcSqrt_of_posDef`, `Matrix.isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt`,
  `Matrix.conjTranspose_mul_posDef_eq_one_iff`, `Matrix.conjTranspose_mul_eq_cfcSqrt_sandwich`,
  `Matrix.mulVec_eq_smul_posDef_iff`, `Matrix.PosDef.re_trace_pencil_le_sum_eigenvalues₀`,
  `Matrix.PosDef.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀`,
  `Matrix.PosDef.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_eigenvalues₀`,
  `Matrix.PosDef.sum_rev_eigenvalues₀_le_re_trace_pencil`,
  `Matrix.PosDef.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀`,
  `Matrix.PosDef.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_rev_eigenvalues₀`:
  generalized Hermitian pencil `(A, B)` square-root bridges and Ky Fan principles.
* `Matrix.exists_analyticOnNhd_simpleEigenprojection_at`,
  `Matrix.hasDerivAt_eigenvalue_of_differentiable_eigenvector`,
  `Matrix.exists_degenerate_kyFan_nonUnique_and_simple_analytic_finTwo`: real-analytic simple
  spectral projector, unit eigenvector continuation, Hellmann–Feynman derivative, and `Fin 2`
  non-vacuity and spectral-gap necessity witnesses.

## References

* Maksim V. Kukushkin, Mikhail S. Arbatskiy, Dmitriy E. Balandin, Alexey V. Churov, *Diagonal
  Multi-omics Integration of Heterogeneous Datasets*, arXiv:2608.16968 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Matrix

/-! ### 1. Complex/`RCLike` Ky Fan Maximum and Minimum Trace Principles -/

section ComplexKyFan

private lemma orthonormal_cols_of_conjTranspose_mul_eq_one {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq κ] {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) :
    Orthonormal 𝕜 (fun j : κ ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 ι)) := by
  rw [orthonormal_iff_ite]; intro j₁ j₂; rw [PiLp.inner_apply]
  have hgram := congr_fun (congr_fun hU j₁) j₂
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, RCLike.inner_apply,
    RCLike.star_def, Matrix.col_apply] at hgram ⊢
  refine (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hgram

private lemma trace_conjTranspose_mul_mul_eq_sum_inner {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix ι ι 𝕜) (U : Matrix ι κ 𝕜) :
    (Uᴴ * M * U).trace =
      ∑ j : κ, ⟪WithLp.toLp 2 (U.col j), M.toEuclideanLin (WithLp.toLp 2 (U.col j))⟫_𝕜 := by
  change (Uᴴ * M * U).trace = ∑ j : κ, ⟪(WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 ι),
    (WithLp.toLp 2 (M *ᵥ U.col j) : EuclideanSpace 𝕜 ι)⟫_𝕜
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_smul_toLp_col_eq {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype κ]
    (U : Matrix ι κ 𝕜) (c : κ → 𝕜) :
    ∑ j : κ, c j • (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 ι) = WithLp.toLp 2 (U *ᵥ c) := by
  ext a; simp [Matrix.mulVec, dotProduct, mul_comm]

private noncomputable def toEuclideanLinearIsometryOfGram {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {U : Matrix ι κ 𝕜} (hU : Uᴴ * U = 1) :
    EuclideanSpace 𝕜 κ →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
  LinearMap.isometryOfInner U.toEuclideanLin fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, (Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin) y⟫_𝕜 = ⟪x, y⟫_𝕜
    rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hU,
      Matrix.toLpLin_one, LinearMap.id_apply]

private lemma re_trace_eq_sum_eigenvalues₀ {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ 𝕜} (hH : H.IsHermitian) :
    RCLike.re H.trace = ∑ i : Fin (Fintype.card κ), hH.eigenvalues₀ i := by
  rw [hH.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.IsHermitian.eigenvalues, e]

private lemma sum_filter_lt_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), f j =
      ∑ i : Fin k, f (Fin.castLE hk i) :=
  Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma mul_eq_mul_conjTranspose_mul_iff_range_invariant {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι ι 𝕜) {U : Matrix ι κ 𝕜}
    (hU : Uᴴ * U = 1) :
    (∀ x : κ → 𝕜, M *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) ↔ M * U = U * (Uᴴ * M * U) := by
  constructor
  · intro hinv; ext i j
    obtain ⟨c, hc⟩ := hinv (Pi.single j 1)
    rw [mulVec_single_one] at hc
    have hc' : U *ᵥ c = M *ᵥ U.col j := hc
    have hc_eq : c = (Uᴴ * M * U).col j := by
      calc c = (1 : Matrix κ κ 𝕜) *ᵥ c := (one_mulVec c).symm
        _ = (Uᴴ * U) *ᵥ c := by rw [hU]
        _ = Uᴴ *ᵥ (U *ᵥ c) := (mulVec_mulVec c Uᴴ U).symm
        _ = Uᴴ *ᵥ (M *ᵥ U.col j) := by rw [hc']
        _ = (Uᴴ * M * U).col j := by
          ext a; simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcol := congr_fun hc' i; rw [hc_eq] at hcol
    calc (M * U) i j = (M *ᵥ U.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (U *ᵥ (Uᴴ * M * U).col j) i := hcol.symm
      _ = (U * (Uᴴ * M * U)) i j := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro hMU x
    exact ⟨(Uᴴ * M * U) *ᵥ x, by
      change U *ᵥ ((Uᴴ * M * U) *ᵥ x) = M *ᵥ (U *ᵥ x); rw [mulVec_mulVec, ← hMU, ← mulVec_mulVec]⟩

private lemma exists_unitaryGroup_mul_eq_of_same_range {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {U₁ U₂ : Matrix ι κ 𝕜}
    (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (hrange : LinearMap.range U₂.mulVecLin ≤ LinearMap.range U₁.mulVecLin) :
    ∃ Q ∈ unitaryGroup κ 𝕜, U₂ = U₁ * Q := by
  let Q : Matrix κ κ 𝕜 := U₁ᴴ * U₂
  have hU₁Q : U₁ * Q = U₂ := by
    ext i j
    obtain ⟨q, hq⟩ := hrange ⟨Pi.single j 1, mulVec_single_one U₂ j⟩
    have hq' : U₁ *ᵥ q = U₂.col j := hq
    have hq_eq : q = Q.col j := by
      calc q = (1 : Matrix κ κ 𝕜) *ᵥ q := (one_mulVec q).symm
        _ = (U₁ᴴ * U₁) *ᵥ q := by rw [hU₁]
        _ = U₁ᴴ *ᵥ (U₁ *ᵥ q) := (mulVec_mulVec q U₁ᴴ U₁).symm
        _ = U₁ᴴ *ᵥ U₂.col j := by rw [hq']
        _ = Q.col j := by ext a; simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    calc (U₁ * Q) i j = (U₁ *ᵥ Q.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (U₁ *ᵥ q) i := by rw [← hq_eq]
      _ = U₂ i j := congr_fun hq' i
  have hQ_gram : Qᴴ * Q = 1 := by
    simpa only [Q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hU₂]
      using congrArg (U₂ᴴ * ·) hU₁Q
  exact ⟨Q, by rw [mem_unitaryGroup_iff']; simpa [star_eq_conjTranspose] using hQ_gram, hU₁Q.symm⟩

section SquareHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma re_trace_gap_identity {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (hkpos : 0 < k) {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr hM
    let v := hT.eigenvectorBasis finrank_euclideanSpace
    let u : Fin k → EuclideanSpace 𝕜 ι := fun i ↦ WithLp.toLp 2 (U.col i)
    let c : Fin (Fintype.card ι) → ℝ := fun j ↦ ∑ i : Fin k, ‖⟪v j, u i⟫_𝕜‖ ^ 2
    let lam0 : ℝ := hM.eigenvalues₀ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩
    (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) - RCLike.re (Uᴴ * M * U).trace =
      ∑ i : Fin k, (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          (lam0 - hM.eigenvalues₀ j) * c j := by
  intro hT v u c lam0
  have hu : Orthonormal 𝕜 u := orthonormal_cols_of_conjTranspose_mul_eq_one hU
  have htr : RCLike.re (Uᴴ * M * U).trace = ∑ j, hM.eigenvalues₀ j * c j := by
    rw [trace_conjTranspose_mul_mul_eq_sum_inner, map_sum]
    have hdiag : ∀ i : Fin k, RCLike.re ⟪u i, M.toEuclideanLin (u i)⟫_𝕜 =
        ∑ j, hM.eigenvalues₀ j * ‖⟪v j, u i⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [inner_re_symm]
      simpa only [IsHermitian.eigenvalues₀, OrthonormalBasis.repr_apply_apply] using
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace (u i)
    change ∑ i : Fin k, RCLike.re ⟪u i, M.toEuclideanLin (u i)⟫_𝕜 = _
    simp_rw [hdiag]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hcmass : ∑ j : Fin (Fintype.card ι), c j = k := by
    rw [show (∑ j, c j) = ∑ i : Fin k, ∑ j, ‖⟪v j, u i⟫_𝕜‖ ^ 2 from Finset.sum_comm]
    have hparse : ∀ i : Fin k, ∑ j, ‖⟪v j, u i⟫_𝕜‖ ^ 2 = 1 := fun i ↦ by
      simpa only [hu.1 i, one_pow] using v.sum_sq_norm_inner_right (u i)
    simp [hparse]
  have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ ¬ (j : ℕ) < k) =
      Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)) := by ext j; simp [not_lt]
  have hsplit_main : ∑ j, hM.eigenvalues₀ j * c j =
      (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) * c (Fin.castLE hk i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          hM.eigenvalues₀ j * c j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin _ ↦ (j : ℕ) < k),
      sum_filter_lt_eq_sum_fin hk (fun j ↦ hM.eigenvalues₀ j * c j), hfilt]
  have hsplit_mass : ∑ j, c j = (∑ i : Fin k, c (Fin.castLE hk i)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)), c j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin _ ↦ (j : ℕ) < k),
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
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hrhs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
      (lam0 - hM.eigenvalues₀ j) * c j =
      lam0 * (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)), c j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
          hM.eigenvalues₀ j * c j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htr, hsplit_main, hrhs1, hrhs2, hdiff_mass]; ring

/-- **Ky Fan maximum principle over `RCLike` (upper bound)**: for `hM : M.IsHermitian`,
`k ≤ Fintype.card ι`, and any `U : Matrix ι (Fin k) 𝕜` with `Uᴴ * U = 1`,
`RCLike.re (Uᴴ * M * U).trace` is at most the sum of the `k` largest eigenvalues of `M`. -/
theorem IsHermitian.re_trace_le_sum_eigenvalues₀_of_conjTranspose_mul_eq_one
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    RCLike.re (Uᴴ * M * U).trace ≤ ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  have hle := hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
    (orthonormal_cols_of_conjTranspose_mul_eq_one hU)
  have hlhs : RCLike.re (Uᴴ * M * U).trace =
      ∑ i : Fin k, RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 (U.col i)),
        WithLp.toLp 2 (U.col i)⟫_𝕜 := by
    rw [trace_conjTranspose_mul_mul_eq_sum_inner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ inner_re_symm _ _
  have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦
      (j : ℕ) < Fintype.card (Fin k)), hT.eigenvalues finrank_euclideanSpace j =
      ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
    rw [Fintype.card_fin]; exact sum_filter_lt_eq_sum_fin hk _
  rw [hlhs, ← hrhs]; exact hle

/-- **Ky Fan maximum principle over `RCLike` (attainment)**: for `hM : M.IsHermitian` and
`k ≤ Fintype.card ι`, there exists `U : Matrix ι (Fin k) 𝕜` with `Uᴴ * U = 1` attaining
`RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)`. -/
theorem IsHermitian.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ U : Matrix ι (Fin k) 𝕜, Uᴴ * U = 1 ∧
      RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let U : Matrix ι (Fin k) 𝕜 := Matrix.of fun a i ↦ (v (Fin.castLE hk i)).ofLp a
  have hU : Uᴴ * U = 1 := by
    ext i₁ i₂
    have h := (orthonormal_iff_ite.mp v.orthonormal) (Fin.castLE hk i₁) (Fin.castLE hk i₂)
    rw [PiLp.inner_apply] at h
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      RCLike.inner_apply, RCLike.star_def, (Fin.castLE_injective hk).eq_iff] at h ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans h
  refine ⟨U, hU, ?_⟩
  rw [trace_conjTranspose_mul_mul_eq_sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : WithLp.toLp 2 (U.col i) = v (Fin.castLE hk i) := by ext a; rfl
  rw [hcol, hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.castLE hk i),
    inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 (Fin.castLE hk i)]
  simp [IsHermitian.eigenvalues₀]

private lemma range_invariant_and_orth_of_re_trace_eq {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1)
    (htrace : RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    (∀ x : Fin k → 𝕜, M *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) ∧
      (∀ (hkpos : 0 < k) (j : Fin (Fintype.card ι)),
        hM.eigenvalues₀ j <
          hM.eigenvalues₀ ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩ →
        ∀ x : Fin k → 𝕜,
          ⟪(isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace j,
            WithLp.toLp 2 (U *ᵥ x)⟫_𝕜 = 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine ⟨fun x ↦ ?_, fun h0 ↦ (Nat.lt_irrefl 0 h0).elim⟩
    rw [show x = 0 from funext fun i ↦ i.elim0, mulVec_zero, mulVec_zero]
    exact ⟨0, mulVec_zero U⟩
  · have hT := isSymmetric_toEuclideanLin_iff.mpr hM
    let v := hT.eigenvectorBasis finrank_euclideanSpace
    let u : Fin k → EuclideanSpace 𝕜 ι := fun i ↦ WithLp.toLp 2 (U.col i)
    let c : Fin (Fintype.card ι) → ℝ := fun j ↦ ∑ i : Fin k, ‖⟪v j, u i⟫_𝕜‖ ^ 2
    let idx0 : Fin (Fintype.card ι) := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩
    let lam0 : ℝ := hM.eigenvalues₀ idx0
    have hu : Orthonormal 𝕜 u := orthonormal_cols_of_conjTranspose_mul_eq_one hU
    have hc0 : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc1 : ∀ j, c j ≤ 1 := fun j ↦ by
      have hb := hu.sum_inner_products_le (s := Finset.univ) (v j)
      simp_rw [norm_inner_symm _ (v j)] at hb
      simpa only [c, v.orthonormal.1 j, one_pow] using hb
    have hgap : 0 =
        ∑ i : Fin k, (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ k ≤ (j : ℕ)),
            (lam0 - hM.eigenvalues₀ j) * c j := by
      have h := re_trace_gap_identity hM hk hkpos hU; dsimp only at h
      rwa [htrace, sub_self] at h
    have hnn1 : ∀ i : Fin k,
        0 ≤ (hM.eigenvalues₀ (Fin.castLE hk i) - lam0) * (1 - c (Fin.castLE hk i)) := fun i ↦
      mul_nonneg (sub_nonneg.mpr (hM.eigenvalues₀_antitone (by
        change (i : ℕ) ≤ k - 1; have := i.isLt; omega))) (sub_nonneg.mpr (hc1 (Fin.castLE hk i)))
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
    let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := LinearMap.range U.toEuclideanLin
    have hmemW_iff : ∀ w : EuclideanSpace 𝕜 ι, w ∈ W ↔ w.ofLp ∈ LinearMap.range U.mulVecLin :=
      fun w ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, congrArg WithLp.ofLp hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 y, WithLp.ofLp_injective 2 hy⟩⟩
    have hu_memW : ∀ a : Fin k, u a ∈ W := fun a ↦
      (hmemW_iff (u a)).mpr ⟨Pi.single a 1, mulVec_single_one U a⟩
    have hv_mem : ∀ j : Fin (Fintype.card ι), lam0 < hM.eigenvalues₀ j → v j ∈ W := fun j hj ↦ by
      have hjlt : (j : ℕ) < k := by
        by_contra hnot
        have hjge : idx0 ≤ j := by change k - 1 ≤ (j : ℕ); omega
        linarith [hM.eigenvalues₀_antitone hjge]
      let i : Fin k := ⟨j.val, hjlt⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn1 a).mp hsum1 i
        (Finset.mem_univ i)
      rw [show Fin.castLE hk i = j from Fin.ext rfl] at hterm
      have hcj : c j = 1 := by rcases mul_eq_zero.mp hterm with hlam | hc_eq <;> linarith
      let p : EuclideanSpace 𝕜 ι := ∑ a : Fin k, ⟪u a, v j⟫_𝕜 • u a
      have hp_mem : p ∈ W := Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hu_memW a)
      have hc_eq : ∑ a : Fin k, ‖⟪u a, v j⟫_𝕜‖ ^ 2 = c j :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_inner_symm]
      have hp_inner : ⟪v j, p⟫_𝕜 = (c j : 𝕜) := by
        simp only [p, inner_sum, inner_smul_right]; rw [← hc_eq, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← inner_conj_symm (u a) (v j), RCLike.conj_mul, RCLike.norm_conj, RCLike.ofReal_pow]
      have hp_sq : ‖p‖ ^ 2 = c j := by
        have h1 : ⟪p, p⟫_𝕜 = (c j : 𝕜) := by
          rw [hu.inner_sum, ← hc_eq, RCLike.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [RCLike.conj_mul, RCLike.ofReal_pow]
        have h2 := congr_arg RCLike.re h1
        rwa [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
          RCLike.ofReal_re] at h2
      have hvp_norm : ‖v j - p‖ ^ 2 = 0 := by
        have hsub := @norm_sub_sq 𝕜 _ _ _ _ (v j) p
        rw [v.orthonormal.1 j, one_pow, hp_inner, RCLike.ofReal_re, hp_sq, hcj] at hsub; linarith
      rwa [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvp_norm))]
    have hv_orth : ∀ j : Fin (Fintype.card ι), hM.eigenvalues₀ j < lam0 →
        ∀ x : Fin k → 𝕜, ⟪v j, WithLp.toLp 2 (U *ᵥ x)⟫_𝕜 = 0 := fun j hj x ↦ by
      have hjge : k ≤ (j : ℕ) := by
        by_contra hnot
        have hjle : j ≤ idx0 := by change (j : ℕ) ≤ k - 1; omega
        linarith [hM.eigenvalues₀_antitone hjle]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hsum2 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjge⟩)
      have hcj : c j = 0 := by rcases mul_eq_zero.mp hterm with hlam | hc_eq <;> linarith
      have hinner_u : ∀ a : Fin k, ⟪v j, u a⟫_𝕜 = 0 := fun a ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          sq_nonneg ‖⟪v j, u b⟫_𝕜‖).mp hcj a (Finset.mem_univ a)))
      rw [← sum_smul_toLp_col_eq, inner_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, hinner_u i, mul_zero]
    refine ⟨fun x ↦ ?_, fun _ j hj x ↦ hv_orth j hj x⟩
    let w : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (U *ᵥ x)
    have hwW : w ∈ W := (hmemW_iff w).mpr ⟨x, rfl⟩
    let s_gt := Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ lam0 < hM.eigenvalues₀ j)
    let s_eq := Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ hM.eigenvalues₀ j = lam0)
    have hw_repr : w = (∑ j ∈ s_gt, ⟪v j, w⟫_𝕜 • v j) + (∑ j ∈ s_eq, ⟪v j, w⟫_𝕜 • v j) := by
      have hdisj : Disjoint s_gt s_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
      rw [← Finset.sum_union hdisj]; conv_lhs => rw [← v.sum_repr' w]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
      simp only [s_gt, s_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hjnot
      rw [hv_orth j (lt_of_le_of_ne (not_lt.mp hjnot.1) hjnot.2) x, zero_smul]
    let w_gt : EuclideanSpace 𝕜 ι := ∑ j ∈ s_gt, ⟪v j, w⟫_𝕜 • v j
    let y : EuclideanSpace 𝕜 ι := ∑ j ∈ s_eq, ⟪v j, w⟫_𝕜 • v j
    have hw_gt_mem : w_gt ∈ W :=
      Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hv_mem j (Finset.mem_filter.mp hj).2)
    have hy_mem : y ∈ W := by
      have hy_eq : y = w - w_gt := eq_sub_of_add_eq' hw_repr.symm
      rw [hy_eq]; exact W.sub_mem hwW hw_gt_mem
    have hMw : M.toEuclideanLin w =
        (∑ j ∈ s_gt, (⟪v j, w⟫_𝕜 * (hM.eigenvalues₀ j : 𝕜)) • v j) + (lam0 : 𝕜) • y := by
      conv_lhs => rw [hw_repr]
      rw [map_add, map_sum, map_sum, Finset.smul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace j, smul_smul]; rfl
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjeq : hT.eigenvalues finrank_euclideanSpace j = lam0 := (Finset.mem_filter.mp hj).2
        rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace j, smul_smul, hjeq,
          mul_comm, ← smul_smul]
    have hMw_mem : M.toEuclideanLin w ∈ W := by
      rw [hMw]
      refine W.add_mem ?_ (W.smul_mem _ hy_mem)
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (hv_mem j (Finset.mem_filter.mp hj).2)
    exact (hmemW_iff (M.toEuclideanLin w)).mp hMw_mem

private lemma eigenvalues₀_eq_of_re_trace_eq {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1)
    (htrace : RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    ∀ i : Fin k,
      (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm i) = hM.eigenvalues₀ (Fin.castLE hk i) := by
  have hH := isHermitian_conjTranspose_mul_mul U hM
  have hle_eig : ∀ j : Fin (Fintype.card (Fin k)),
      hH.eigenvalues₀ j ≤ hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) := fun j ↦
    LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
      (isSymmetric_toEuclideanLin_iff.mpr hM) (isSymmetric_toEuclideanLin_iff.mpr hH)
      finrank_euclideanSpace finrank_euclideanSpace (toEuclideanLinearIsometryOfGram hU)
      (fun x ↦ by
        change ⟪(Uᴴ * M * U).toEuclideanLin x, x⟫_𝕜 =
          ⟪M.toEuclideanLin (U.toEuclideanLin x), U.toEuclideanLin x⟫_𝕜
        rw [← inner_conj_symm, ← Matrix.inner_toEuclideanLin_toEuclideanLin, inner_conj_symm])
      (by simpa using hk) j
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).toEquiv
  have hsum_top : ∑ j : Fin (Fintype.card (Fin k)),
      hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) =
      ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) := by
    rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg hM.eigenvalues₀ (Fin.ext rfl)
  have hsum_diff : ∑ j : Fin (Fintype.card (Fin k)),
      (hM.eigenvalues₀ (Fin.castLE (by simpa using hk) j) - hH.eigenvalues₀ j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_top, ← re_trace_eq_sum_eigenvalues₀ hH, htrace, sub_self]
  intro i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle_eig j)).mp
    hsum_diff (Fin.cast (Fintype.card_fin k).symm i) (Finset.mem_univ _)
  exact (sub_eq_zero.mp hterm).symm.trans (congrArg hM.eigenvalues₀ (Fin.ext rfl))

/-- **Ky Fan maximum principle over `RCLike` (equality characterization)**: for `M.IsHermitian`
and `U : Matrix ι (Fin k) 𝕜` with `Uᴴ * U = 1`, equality
`RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)` holds iff the
column space `LinearMap.range U.mulVecLin` is `M`-invariant and the sorted eigenvalues of
`Uᴴ * M * U` match the `k` largest sorted eigenvalues of `M`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_eq_sum_eigenvalues₀_iff
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) ↔
      (∀ x : Fin k → 𝕜, M *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) ∧
        (∀ i : Fin k,
          (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm i) = hM.eigenvalues₀ (Fin.castLE hk i)) := by
  refine ⟨fun htrace ↦
      ⟨(range_invariant_and_orth_of_re_trace_eq hM hk hU htrace).1,
        eigenvalues₀_eq_of_re_trace_eq hM hk hU htrace⟩,
    fun ⟨_hinv, heig⟩ ↦ ?_⟩
  rw [re_trace_eq_sum_eigenvalues₀ (isHermitian_conjTranspose_mul_mul U hM)]
  let e : Fin (Fintype.card (Fin k)) ≃ Fin k := (Fin.castOrderIso (Fintype.card_fin k)).toEquiv
  rw [← e.symm.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ by simpa [e] using heig i

/-- **Frame invariance at Ky Fan equality**: if `Uᴴ * U = 1` attains the Ky Fan maximum sum for
`hM : M.IsHermitian`, then `M * U = U * (Uᴴ * M * U)`. -/
theorem IsHermitian.mul_eq_mul_conjTranspose_mul_of_re_trace_eq
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1)
    (htrace : RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) :
    M * U = U * (Uᴴ * M * U) :=
  (mul_eq_mul_conjTranspose_mul_iff_range_invariant M hU).mp
    ((hM.re_trace_conjTranspose_mul_eq_sum_eigenvalues₀_iff hk hU).mp htrace).1

/-- **Spectral-gap uniqueness of Ky Fan maximizers modulo `unitaryGroup (Fin k) 𝕜`**: if `0 < k`,
`k < Fintype.card ι`, and `λ_k(M) < λ_{k-1}(M)`, then any two frames `U₁, U₂` with `Uᵢᴴ * Uᵢ = 1`
attaining the Ky Fan maximum sum satisfy `U₂ = U₁ * Q` for some `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem IsHermitian.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_eigenvalues₀
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hkpos : 0 < k) (hklt : k < Fintype.card ι)
    (hgap : hM.eigenvalues₀ ⟨k, hklt⟩ <
      hM.eigenvalues₀ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩)
    {U₁ U₂ : Matrix ι (Fin k) 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (htr₁ : RCLike.re (U₁ᴴ * M * U₁).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hklt.le i))
    (htr₂ : RCLike.re (U₂ᴴ * M * U₂).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hklt.le i)) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, U₂ = U₁ * Q := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hM
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  let Vtop : Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
    Submodule.span 𝕜 (Set.range fun i : Fin k ↦ v (Fin.castLE hklt.le i))
  have hdim_Vtop : Module.finrank 𝕜 Vtop = k := by
    have hli : LinearIndependent 𝕜 (fun i : Fin k ↦ v (Fin.castLE hklt.le i)) :=
      v.orthonormal.linearIndependent.comp _ (Fin.castLE_injective hklt.le)
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin k)
  have hsub_Vtop : ∀ {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1),
      RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hklt.le i) →
      LinearMap.range U.toEuclideanLin = Vtop := fun {U} hU htr ↦ by
    have horth := (range_invariant_and_orth_of_re_trace_eq hM hklt.le hU htr).2 hkpos
    have hle : LinearMap.range U.toEuclideanLin ≤ Vtop := by
      rintro w ⟨x, rfl⟩
      have hw : U.toEuclideanLin x =
          ∑ j : Fin (Fintype.card ι), ⟪v j, WithLp.toLp 2 (U *ᵥ x.ofLp)⟫_𝕜 • v j := by
        exact (v.sum_repr' (WithLp.toLp 2 (U *ᵥ x.ofLp))).symm
      rw [hw]
      refine Submodule.sum_mem Vtop fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · rw [show v j = v (Fin.castLE hklt.le ⟨j.val, hj⟩) from congrArg v (Fin.ext rfl)]
        exact Submodule.smul_mem Vtop _ (Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩)
      · have hjge : (⟨k, hklt⟩ : Fin (Fintype.card ι)) ≤ j := by change k ≤ (j : ℕ); omega
        rw [horth j (lt_of_le_of_lt (hM.eigenvalues₀_antitone hjge) hgap) x.ofLp, zero_smul]
        exact Vtop.zero_mem
    have hinj : Function.Injective U.toEuclideanLin :=
      (toEuclideanLinearIsometryOfGram hU).injective
    have hdim_U : Module.finrank 𝕜 (LinearMap.range U.toEuclideanLin) = k := by
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim_U.trans hdim_Vtop.symm)
  have heq_range : LinearMap.range U₂.toEuclideanLin = LinearMap.range U₁.toEuclideanLin :=
    (hsub_Vtop hU₂ htr₂).trans (hsub_Vtop hU₁ htr₁).symm
  refine exists_unitaryGroup_mul_eq_of_same_range hU₁ hU₂ ?_
  rintro _ ⟨x, rfl⟩
  have hmem : U₂.toEuclideanLin (WithLp.toLp 2 x) ∈ LinearMap.range U₁.toEuclideanLin := by
    rw [← heq_range]; exact ⟨WithLp.toLp 2 x, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y.ofLp, congrArg WithLp.ofLp hy⟩

/-- **Dual Ky Fan minimum principle over `RCLike` (lower bound)**: for `hM : M.IsHermitian`,
`k ≤ Fintype.card ι`, and `U : Matrix ι (Fin k) 𝕜` with `Uᴴ * U = 1`, the sum of the `k` smallest
eigenvalues of `M` is at most `RCLike.re (Uᴴ * M * U).trace`. -/
theorem IsHermitian.sum_rev_eigenvalues₀_le_re_trace_conjTranspose_mul
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hk i).rev) ≤ RCLike.re (Uᴴ * M * U).trace := by
  have hneg := hM.neg.re_trace_le_sum_eigenvalues₀_of_conjTranspose_mul_eq_one hk hU
  rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg] at hneg
  simp_rw [hM.eigenvalues₀_neg, Finset.sum_neg_distrib] at hneg
  linarith

/-- **Dual Ky Fan minimum principle over `RCLike` (attainment)**: there exists
`U : Matrix ι (Fin k) 𝕜` with `Uᴴ * U = 1` attaining the bottom-`k` eigenvalue sum
`RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hk i).rev)`. -/
theorem IsHermitian.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ U : Matrix ι (Fin k) 𝕜, Uᴴ * U = 1 ∧
      RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hk i).rev) := by
  obtain ⟨U, hU, htr⟩ := hM.neg.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀ hk
  rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg] at htr
  simp_rw [hM.eigenvalues₀_neg, Finset.sum_neg_distrib] at htr
  exact ⟨U, hU, by linarith⟩

/-- **Dual Ky Fan minimum principle (equality characterization)**: equality at the bottom-`k`
eigenvalue sum holds iff `LinearMap.range U.mulVecLin` is `M`-invariant and the sorted eigenvalues
of `Uᴴ * M * U` match the bottom `k` eigenvalues of `M`. -/
theorem IsHermitian.re_trace_conjTranspose_mul_eq_sum_rev_eigenvalues₀_iff
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {U : Matrix ι (Fin k) 𝕜} (hU : Uᴴ * U = 1) :
    RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hk i).rev) ↔
      (∀ x : Fin k → 𝕜, M *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) ∧
        (∀ i : Fin k,
          (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀
            (Fin.cast (Fintype.card_fin k).symm i) =
              hM.eigenvalues₀ ((Fin.castLE hk (Fin.rev i)).rev)) := by
  have hlhs : (RCLike.re (Uᴴ * M * U).trace =
      ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hk i).rev)) ↔
      RCLike.re (Uᴴ * (-M) * U).trace = ∑ i : Fin k, hM.neg.eigenvalues₀ (Fin.castLE hk i) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg]
    simp_rw [hM.eigenvalues₀_neg, Finset.sum_neg_distrib]; constructor <;> intro h <;> linarith
  rw [hlhs, hM.neg.re_trace_conjTranspose_mul_eq_sum_eigenvalues₀_iff hk hU]
  have hinv_iff : (∀ x : Fin k → 𝕜, (-M) *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) ↔
      (∀ x : Fin k → 𝕜, M *ᵥ (U *ᵥ x) ∈ LinearMap.range U.mulVecLin) := by
    constructor <;> intro h x
    · obtain ⟨y, hy⟩ := h x
      exact ⟨-y, by
        change U *ᵥ (-y) = M *ᵥ (U *ᵥ x)
        have hy' : U *ᵥ y = -(M *ᵥ (U *ᵥ x)) := by simpa [neg_mulVec] using hy
        rw [mulVec_neg, hy', neg_neg]⟩
    · obtain ⟨y, hy⟩ := h x
      exact ⟨-y, by
        change U *ᵥ (-y) = (-M) *ᵥ (U *ᵥ x)
        have hy' : U *ᵥ y = M *ᵥ (U *ᵥ x) := hy; rw [mulVec_neg, neg_mulVec, hy']⟩
  have hcongr : (isHermitian_conjTranspose_mul_mul U hM.neg).eigenvalues₀ =
      (isHermitian_conjTranspose_mul_mul U hM).neg.eigenvalues₀ :=
    IsHermitian.eigenvalues₀_congr (by rw [Matrix.mul_neg, Matrix.neg_mul]) _ _
  refine and_congr hinv_iff ⟨fun heig i ↦ ?_, fun heig i ↦ ?_⟩
  · have hi := heig i.rev
    have hrev : (Fin.cast (Fintype.card_fin k).symm i.rev).rev =
        Fin.cast (Fintype.card_fin k).symm i := by
      ext; simp [Fin.val_rev]; have := i.isLt; omega
    rw [hcongr, (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀_neg,
      hM.eigenvalues₀_neg, hrev] at hi
    linarith
  · have hi := heig i.rev
    rw [Fin.rev_rev] at hi
    have hrev : (Fin.cast (Fintype.card_fin k).symm i).rev =
        Fin.cast (Fintype.card_fin k).symm i.rev := by
      ext; simp [Fin.val_rev]
    rw [hcongr, (isHermitian_conjTranspose_mul_mul U hM).eigenvalues₀_neg,
      hM.eigenvalues₀_neg, hrev, hi]

/-- **Spectral-gap uniqueness of dual Ky Fan minimizers modulo `unitaryGroup (Fin k) 𝕜`**:
when `0 < k`, `k < Fintype.card ι`, and `λ_{n - k}(M) < λ_{n - k - 1}(M)`, any two frames `U₁, U₂`
with `Uᵢᴴ * Uᵢ = 1` attaining the bottom-`k` eigenvalue sum satisfy `U₂ = U₁ * Q` for some
`Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem IsHermitian.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_rev_eigenvalues₀
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) {k : ℕ} (hkpos : 0 < k) (hklt : k < Fintype.card ι)
    (hgap : hM.eigenvalues₀ ⟨Fintype.card ι - k, Nat.sub_lt (Nat.lt_trans hkpos hklt) hkpos⟩ <
      hM.eigenvalues₀ ⟨Fintype.card ι - k - 1, by omega⟩)
    {U₁ U₂ : Matrix ι (Fin k) 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (htr₁ : RCLike.re (U₁ᴴ * M * U₁).trace =
      ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hklt.le i).rev))
    (htr₂ : RCLike.re (U₂ᴴ * M * U₂).trace =
      ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hklt.le i).rev)) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, U₂ = U₁ * Q := by
  have hgap_neg : hM.neg.eigenvalues₀ ⟨k, hklt⟩ <
      hM.neg.eigenvalues₀ ⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩ := by
    rw [hM.eigenvalues₀_neg, hM.eigenvalues₀_neg,
      show (⟨k, hklt⟩ : Fin (Fintype.card ι)).rev = ⟨Fintype.card ι - k - 1, by omega⟩ by
        ext; simp [Fin.val_rev]; omega,
      show (⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩ :
          Fin (Fintype.card ι)).rev =
        ⟨Fintype.card ι - k, Nat.sub_lt (Nat.lt_trans hkpos hklt) hkpos⟩ by
        ext; simp [Fin.val_rev]; omega]
    linarith
  have hneg_tr : ∀ {U : Matrix ι (Fin k) 𝕜},
      RCLike.re (Uᴴ * M * U).trace = ∑ i : Fin k, hM.eigenvalues₀ ((Fin.castLE hklt.le i).rev) →
      RCLike.re (Uᴴ * (-M) * U).trace = ∑ i : Fin k, hM.neg.eigenvalues₀ (Fin.castLE hklt.le i) :=
    fun htr ↦ by
      rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg, map_neg, htr]
      simp_rw [hM.eigenvalues₀_neg, Finset.sum_neg_distrib]
  exact hM.neg.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_eigenvalues₀ hkpos hklt hgap_neg
    hU₁ hU₂ (hneg_tr htr₁) (hneg_tr htr₂)

end SquareHermitian

end ComplexKyFan

/-! ### 2. Generalized Hermitian Pencil `(A, B)` Ky Fan Principles over `[RCLike 𝕜]` -/

section GeneralizedPencil

private lemma cfcSqrt_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint]
    (B : Matrix ι ι 𝕜) : (CFC.sqrt B).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)

private lemma cfcSqrt_isHermitian {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint]
    (B : Matrix ι ι 𝕜) : (CFC.sqrt B).IsHermitian :=
  (cfcSqrt_posSemidef B).isHermitian

/-- **Pencil Gram-matrix bridge**: for positive-definite `B` with `S = CFC.sqrt B`, a rectangular
matrix `M` satisfies `Mᴴ * B * M = 1` if and only if `(S * M)ᴴ * (S * M) = 1`. -/
theorem conjTranspose_mul_posDef_eq_one_iff {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint] [DecidableEq κ]
    {B : Matrix ι ι 𝕜} (hB : B.PosDef) (M : Matrix ι κ 𝕜) :
    Mᴴ * B * M = 1 ↔ (CFC.sqrt B * M)ᴴ * (CFC.sqrt B * M) = 1 := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSH : (CFC.sqrt B)ᴴ = CFC.sqrt B := (cfcSqrt_isHermitian B).eq
  have hident : (CFC.sqrt B * M)ᴴ * (CFC.sqrt B * M) = Mᴴ * B * M := by
    calc (CFC.sqrt B * M)ᴴ * (CFC.sqrt B * M)
        = Mᴴ * (CFC.sqrt B * CFC.sqrt B) * M := by
          rw [conjTranspose_mul, hSH]; simp [Matrix.mul_assoc]
      _ = Mᴴ * B * M := by rw [hsq]
  rw [hident]

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For a positive-definite matrix `B` over `[RCLike 𝕜]`, its continuous-functional-calculus
square root `CFC.sqrt B` is positive definite and invertible (`IsUnit`). -/
theorem posDef_cfcSqrt_of_posDef {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B).PosDef ∧ IsUnit (CFC.sqrt B) := by
  have hunit : IsUnit (CFC.sqrt B) := hB.isStrictlyPositive.isUnit_cfcSqrt B
  exact ⟨(cfcSqrt_posSemidef B).posDef_iff_isUnit.mpr hunit, hunit⟩

/-- Normalizing a Hermitian matrix `A` by `(CFC.sqrt B)⁻¹` on both sides produces a Hermitian
matrix `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (B : Matrix ι ι 𝕜) : ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).IsHermitian := by
  have hinv : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := (cfcSqrt_isHermitian B).inv.eq
  have h := isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA
  rwa [hinv] at h

/-- **Pencil quadratic-form bridge**: for `hB : B.PosDef` with `S = CFC.sqrt B` and
`N = S⁻¹ * A * S⁻¹`, one has `Mᴴ * A * M = (S * M)ᴴ * N * (S * M)`. -/
theorem conjTranspose_mul_eq_cfcSqrt_sandwich {κ : Type*}
    (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.PosDef) (M : Matrix ι κ 𝕜) :
    Mᴴ * A * M =
      (CFC.sqrt B * M)ᴴ * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * M) := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  have hSH : (CFC.sqrt B)ᴴ = CFC.sqrt B := (cfcSqrt_isHermitian B).eq
  calc Mᴴ * A * M
      = Mᴴ * ((CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B)) * M := by
        rw [mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_one]
    _ = (Mᴴ * CFC.sqrt B) * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * M) := by
        simp [Matrix.mul_assoc]
    _ = (CFC.sqrt B * M)ᴴ * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * M) := by
        rw [conjTranspose_mul, hSH]

/-- **Generalized eigenvector bridge**: for `hB : B.PosDef`, `S = CFC.sqrt B`, and
`M = S⁻¹ * A * S⁻¹`, `A *ᵥ e = μ • (B *ᵥ e)` iff `M *ᵥ (S *ᵥ e) = μ • (S *ᵥ e)`. -/
theorem mulVec_eq_smul_posDef_iff (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (e : ι → 𝕜) (μ : 𝕜) :
    A *ᵥ e = μ • (B *ᵥ e) ↔
      ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (CFC.sqrt B *ᵥ e) =
        μ • (CFC.sqrt B *ᵥ e) := by
  let S := CFC.sqrt B
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  have hsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hlhs : (S⁻¹ * A * S⁻¹) *ᵥ (S *ᵥ e) = S⁻¹ *ᵥ (A *ᵥ e) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hdet,
      Matrix.mul_one, ← mulVec_mulVec]
  change A *ᵥ e = μ • (B *ᵥ e) ↔ (S⁻¹ * A * S⁻¹) *ᵥ (S *ᵥ e) = μ • (S *ᵥ e)
  rw [hlhs]
  refine ⟨fun hAe ↦ ?_, fun hMe ↦ ?_⟩
  · rw [hAe, mulVec_smul, ← hsq, ← mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hdet,
      one_mulVec]
  · have hmul := congrArg (S *ᵥ ·) hMe
    rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, mulVec_smul, mulVec_mulVec, hsq] at hmul

/-- **Generalized pencil Ky Fan maximum principle (upper bound)**: for `hA : A.IsHermitian`,
`hB : B.PosDef`, `k ≤ Fintype.card ι`, and any `B`-orthonormal frame `F : Matrix ι (Fin k) 𝕜`
(`Fᴴ * B * F = 1`), `RCLike.re (Fᴴ * A * F).trace` is at most the sum of the `k` largest
eigenvalues of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem PosDef.re_trace_pencil_le_sum_eigenvalues₀ {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {F : Matrix ι (Fin k) 𝕜} (hF : Fᴴ * B * F = 1) :
    RCLike.re (Fᴴ * A * F).trace ≤
      ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ (Fin.castLE hk i) := by
  have hU := (conjTranspose_mul_posDef_eq_one_iff hB F).mp hF
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F]
  exact hM.re_trace_le_sum_eigenvalues₀_of_conjTranspose_mul_eq_one hk hU

/-- **Generalized pencil Ky Fan maximum principle (attainment)**: there exists
`F : Matrix ι (Fin k) 𝕜` with `Fᴴ * B * F = 1` attaining the upper Ky Fan sum of
`(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem PosDef.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ F : Matrix ι (Fin k) 𝕜, Fᴴ * B * F = 1 ∧
      RCLike.re (Fᴴ * A * F).trace =
        ∑ i : Fin k,
          (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ (Fin.castLE hk i) := by
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  obtain ⟨U, hU, htr⟩ := hM.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_eigenvalues₀ hk
  have hdet : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  let F : Matrix ι (Fin k) 𝕜 := (CFC.sqrt B)⁻¹ * U
  have hSF : CFC.sqrt B * F = U := by
    change CFC.sqrt B * ((CFC.sqrt B)⁻¹ * U) = U
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  refine ⟨F, (conjTranspose_mul_posDef_eq_one_iff hB F).mpr (hSF.symm ▸ hU), ?_⟩
  rwa [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F, hSF]

/-- **Generalized pencil Ky Fan maximum principle (spectral-gap uniqueness)**: under a strict
spectral gap `λ_k(M) < λ_{k-1}(M)` of `M = (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`, any two
`B`-orthonormal maximizers `F₁, F₂` satisfy `F₂ = F₁ * Q` for some `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem PosDef.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_eigenvalues₀
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {k : ℕ} (hkpos : 0 < k) (hklt : k < Fintype.card ι)
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ ⟨k, hklt⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
        ⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩)
    {F₁ F₂ : Matrix ι (Fin k) 𝕜} (hF₁ : F₁ᴴ * B * F₁ = 1) (hF₂ : F₂ᴴ * B * F₂ = 1)
    (htr₁ : RCLike.re (F₁ᴴ * A * F₁).trace =
      ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ (Fin.castLE hklt.le i))
    (htr₂ : RCLike.re (F₂ᴴ * A * F₂).trace =
      ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ (Fin.castLE hklt.le i)) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, F₂ = F₁ * Q := by
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F₁] at htr₁
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F₂] at htr₂
  obtain ⟨Q, hQ, hUQ⟩ := hM.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_eigenvalues₀ hkpos hklt
    hgap ((conjTranspose_mul_posDef_eq_one_iff hB F₁).mp hF₁)
    ((conjTranspose_mul_posDef_eq_one_iff hB F₂).mp hF₂) htr₁ htr₂
  have hdet : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  exact ⟨Q, hQ, by
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] using
      congrArg ((CFC.sqrt B)⁻¹ * ·) hUQ⟩

/-- **Generalized pencil dual Ky Fan minimum principle (lower bound)**: for `hA : A.IsHermitian`,
`hB : B.PosDef`, `k ≤ Fintype.card ι`, and `Fᴴ * B * F = 1`, the sum of the `k` smallest
eigenvalues of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` is at most `RCLike.re (Fᴴ * A * F).trace`. -/
theorem PosDef.sum_rev_eigenvalues₀_le_re_trace_pencil {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι)
    {F : Matrix ι (Fin k) 𝕜} (hF : Fᴴ * B * F = 1) :
    ∑ i : Fin k,
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀ ((Fin.castLE hk i).rev) ≤
      RCLike.re (Fᴴ * A * F).trace := by
  have hU := (conjTranspose_mul_posDef_eq_one_iff hB F).mp hF
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F]
  exact hM.sum_rev_eigenvalues₀_le_re_trace_conjTranspose_mul hk hU

/-- **Generalized pencil dual Ky Fan minimum principle (attainment)**: there exists
`F : Matrix ι (Fin k) 𝕜` with `Fᴴ * B * F = 1` attaining the bottom-`k` eigenvalue sum. -/
theorem PosDef.exists_pencil_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ F : Matrix ι (Fin k) 𝕜, Fᴴ * B * F = 1 ∧
      RCLike.re (Fᴴ * A * F).trace =
        ∑ i : Fin k,
          (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
            ((Fin.castLE hk i).rev) := by
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  obtain ⟨U, hU, htr⟩ := hM.exists_conjTranspose_mul_eq_one_re_trace_eq_sum_rev_eigenvalues₀ hk
  have hdet : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  let F : Matrix ι (Fin k) 𝕜 := (CFC.sqrt B)⁻¹ * U
  have hSF : CFC.sqrt B * F = U := by
    change CFC.sqrt B * ((CFC.sqrt B)⁻¹ * U) = U
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  refine ⟨F, (conjTranspose_mul_posDef_eq_one_iff hB F).mpr (hSF.symm ▸ hU), ?_⟩
  rwa [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F, hSF]

/-- **Generalized pencil dual Ky Fan minimum principle (spectral-gap uniqueness)**: under a strict
bottom-`k` spectral gap `λ_{n-k}(M) < λ_{n-k-1}(M)`, any two `B`-orthonormal minimizers `F₁, F₂`
satisfy `F₂ = F₁ * Q` for some `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem PosDef.exists_unitaryGroup_mul_eq_of_re_trace_pencil_eq_sum_rev_eigenvalues₀
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosDef)
    {k : ℕ} (hkpos : 0 < k) (hklt : k < Fintype.card ι)
    (hgap : (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
        ⟨Fintype.card ι - k, Nat.sub_lt (Nat.lt_trans hkpos hklt) hkpos⟩ <
      (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
        ⟨Fintype.card ι - k - 1, by omega⟩)
    {F₁ F₂ : Matrix ι (Fin k) 𝕜} (hF₁ : F₁ᴴ * B * F₁ = 1) (hF₂ : F₂ᴴ * B * F₂ = 1)
    (htr₁ : RCLike.re (F₁ᴴ * A * F₁).trace =
      ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
          ((Fin.castLE hklt.le i).rev))
    (htr₂ : RCLike.re (F₂ᴴ * A * F₂).trace =
      ∑ i : Fin k,
        (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B).eigenvalues₀
          ((Fin.castLE hklt.le i).rev)) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, F₂ = F₁ * Q := by
  have hM := isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt hA B
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F₁] at htr₁
  rw [conjTranspose_mul_eq_cfcSqrt_sandwich A hB F₂] at htr₂
  obtain ⟨Q, hQ, hUQ⟩ := hM.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_rev_eigenvalues₀
    hkpos hklt hgap ((conjTranspose_mul_posDef_eq_one_iff hB F₁).mp hF₁)
    ((conjTranspose_mul_posDef_eq_one_iff hB F₂).mp hF₂) htr₁ htr₂
  have hdet : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hB).2
  exact ⟨Q, hQ, by
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul] using
      congrArg ((CFC.sqrt B)⁻¹ * ·) hUQ⟩

end GeneralizedPencil

/-! ### 3. Analytic Simple Eigenprojections, Unit Eigenvectors, and Hellmann–Feynman Derivative -/

section AnalyticPerturbation

private lemma rootMultiplicity_prod_X_sub_C {d : ℕ} (c : Fin d → ℝ) (μ₀ : ℝ) :
    Polynomial.rootMultiplicity (μ₀ : ℂ) (∏ i : Fin d, (X - C (c i : ℂ))) =
      (Finset.univ.filter fun i : Fin d ↦ c i = μ₀).card := by
  classical
  have hne : (∏ i : Fin d, (X - C (c i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  rw [← Polynomial.count_roots, Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases hca : c a = μ₀
    · subst hca
      have hnot : a ∉ s.filter (fun i ↦ c i = c a) := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [↓reduceIte, Finset.card_insert_of_notMem hnot]
      exact congrArg (· + 1) ih
    · have hne_c : (μ₀ : ℂ) ≠ (c a : ℂ) := fun heq ↦ hca (Complex.ofReal_inj.mp heq.symm)
      simp [hca, hne_c, ih]

private lemma lagrange_spectral_projector_props {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {c : Fin d → ℝ}
    (hchar : M.charpoly = ∏ r : Fin d, (X - C (c r : ℂ)))
    (i₀ : Fin d) (hsep : ∀ r : Fin d, r ≠ i₀ → c r ≠ c i₀) :
    let p : ℂ[X] := ∏ r ∈ Finset.univ.erase i₀,
      (C (((c i₀ - c r : ℝ) : ℂ)⁻¹) * (X - C (c r : ℂ)))
    let P : Matrix (Fin d) (Fin d) ℂ := Polynomial.aeval M p
    P.IsHermitian ∧ P * P = P ∧ P.rank = 1 ∧
      (∀ v : Fin d → ℂ, M *ᵥ (P *ᵥ v) = (c i₀ : ℂ) • (P *ᵥ v)) ∧
      (∀ v : Fin d → ℂ, M *ᵥ v = (c i₀ : ℂ) • v → P *ᵥ v = v) := by
  intro p P
  have hp_eval_eq : p.eval (c i₀ : ℂ) = 1 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hne : ((c i₀ - c r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hsep r (Finset.ne_of_mem_erase hr)).symm)
    rw [← Complex.ofReal_sub]
    exact inv_mul_cancel₀ hne
  have hp_eval_ne : ∀ μ : ℝ, μ ≠ c i₀ → (∃ r : Fin d, c r = μ) → p.eval (μ : ℂ) = 0 := by
    rintro μ hμ ⟨r, rfl⟩
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨fun h ↦ hμ (h ▸ rfl), Finset.mem_univ r⟩) (by simp)
  have heig_mem : ∀ j : Fin d, ∃ r : Fin d, c r = hM.eigenvalues j := fun j ↦ by
    have hrt : M.charpoly.IsRoot (hM.eigenvalues j : ℂ) := by
      rw [hM.charpoly_eq, IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hchar, IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hrt
    obtain ⟨r, -, hr⟩ := hrt
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Complex.ofReal_inj] at hr
    exact ⟨r, hr.symm⟩
  let U : Matrix (Fin d) (Fin d) ℂ := hM.eigenvectorUnitary
  have hU_mem : U ∈ unitaryGroup (Fin d) ℂ := hM.eigenvectorUnitary.property
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
  have hU_mul_star : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU_mem
  let eig : Fin d → ℝ := hM.eigenvalues
  have hM_spec : M = U * diagonal (fun j ↦ (eig j : ℂ)) * Uᴴ := by
    simpa only [U, eig, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hM.spectral_theorem
  let φ : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun D ↦ U * D * Uᴴ
      map_one' := by rw [Matrix.mul_one, hU_mul_star]
      map_mul' := fun Y₁ Y₂ ↦ by
        calc U * (Y₁ * Y₂) * Uᴴ = U * Y₁ * (Uᴴ * U) * Y₂ * Uᴴ := by
              rw [hU_star_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (U * Y₁ * Uᴴ) * (U * Y₂ * Uᴴ) := by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z ↦ by simp [Algebra.algebraMap_eq_smul_one, hU_mul_star] }
  let ψ : (Fin d → ℂ) →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := diagonal
      map_one' := diagonal_one
      map_mul' := fun x y ↦ (diagonal_mul_diagonal x y).symm
      map_zero' := diagonal_zero
      map_add' := fun x y ↦ (diagonal_add x y).symm
      commutes' := fun z ↦ by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Algebra.algebraMap_eq_smul_one, diagonal_apply_ne _ hij, one_apply_ne hij] }
  have hP_diag : P = U * diagonal (fun j ↦ p.eval (eig j : ℂ)) * Uᴴ := by
    have h1 : Polynomial.aeval M p = Polynomial.aeval (φ (ψ fun j ↦ (eig j : ℂ))) p :=
      congrArg (fun N ↦ Polynomial.aeval N p) hM_spec
    have h2 := Polynomial.aeval_algHom_apply φ (ψ fun j ↦ (eig j : ℂ)) p
    have h3 := Polynomial.aeval_algHom_apply ψ (fun j : Fin d ↦ (eig j : ℂ)) p
    change Polynomial.aeval M p = _; rw [h1, h2, h3]
    change U * diagonal (Polynomial.aeval (fun j : Fin d ↦ (eig j : ℂ)) p) * Uᴴ = _
    congr 3; ext j; simp
  have hcard_eig : (Finset.univ.filter fun j : Fin d ↦ eig j = c i₀).card = 1 := by
    have hchar_eig : M.charpoly = ∏ j : Fin d, (X - C (eig j : ℂ)) := by
      simpa only [eig, RCLike.ofReal_eq_complex_ofReal] using hM.charpoly_eq
    have h12 : (Finset.univ.filter fun j : Fin d ↦ eig j = c i₀).card =
        (Finset.univ.filter fun r : Fin d ↦ c r = c i₀).card := by
      rw [← rootMultiplicity_prod_X_sub_C eig (c i₀), ← hchar_eig, hchar,
        rootMultiplicity_prod_X_sub_C]
    have hfilt : (Finset.univ.filter fun r : Fin d ↦ c r = c i₀) = {i₀} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr ↦ by_contra fun hne ↦ hsep r hne hr, fun hr ↦ hr ▸ rfl⟩
    rw [h12, hfilt, Finset.card_singleton]
  obtain ⟨j₀, hj₀_mem⟩ := Finset.card_eq_one.mp hcard_eig
  have hj₀_iff : ∀ j : Fin d, eig j = c i₀ ↔ j = j₀ := fun j ↦ by
    simpa [Finset.ext_iff] using congrArg (j ∈ ·) hj₀_mem
  have hd_val : (fun j : Fin d ↦ p.eval (eig j : ℂ)) =
      fun j : Fin d ↦ if j = j₀ then (1 : ℂ) else 0 := by
    ext j; split_ifs with hj
    · rw [(hj₀_iff j).mpr hj, hp_eval_eq]
    · exact hp_eval_ne (eig j) (mt (hj₀_iff j).mp hj) (heig_mem j)
  let D₀ : Matrix (Fin d) (Fin d) ℂ := diagonal fun j : Fin d ↦ if j = j₀ then (1 : ℂ) else 0
  have hP_eq : P = U * D₀ * Uᴴ := by simpa only [D₀, hd_val] using hP_diag
  have hD₀_herm : D₀.IsHermitian := by
    ext a b; by_cases hab : a = b
    · subst hab; simp only [D₀, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
    · simp [D₀, diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
  have hD₀_idem : D₀ * D₀ = D₀ := by
    simp only [D₀, diagonal_mul_diagonal]; congr 1; ext j; split_ifs <;> simp
  have hMD₀ : (diagonal fun j : Fin d ↦ (eig j : ℂ)) * D₀ = (c i₀ : ℂ) • D₀ := by
    ext a b; by_cases hab : a = b
    · subst hab
      simp only [D₀, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      split_ifs with ha
      · simp [(hj₀_iff a).mpr ha]
      · simp
    · simp [D₀, diagonal_apply_ne _ hab]
  have hP_herm : P.IsHermitian := by
    rw [hP_eq]
    simpa [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Uᴴ hD₀_herm
  have hP_idem : P * P = P := by
    have hP_phi : P = φ D₀ := hP_eq
    rw [hP_phi, ← map_mul, hD₀_idem]
  have hP_rank : P.rank = 1 := by
    have hIdem : IsIdempotentElem P := hP_idem
    have htr_rank : (P.rank : ℂ) = P.trace := by
      rw [← Matrix.finrank_range_mulVecLin, ← Matrix.trace_mulVecLin_eq]
      exact (LinearMap.trace_eq_finrank_range_of_isIdempotentElem
        (hIdem.map Matrix.toLinAlgEquiv')).symm
    have htr_one : P.trace = (1 : ℕ) := by
      rw [hP_eq, Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul]
      simp [D₀, Matrix.trace_diagonal]
    exact Nat.cast_injective (R := ℂ) (htr_rank.trans htr_one)
  refine ⟨hP_herm, hP_idem, hP_rank, ?_, ?_⟩
  · intro v
    have hMP : M * P = (c i₀ : ℂ) • P := by
      have hM_phi : M = φ (diagonal fun j ↦ (eig j : ℂ)) := hM_spec
      have hP_phi : P = φ D₀ := hP_eq
      rw [hM_phi, hP_phi, ← map_mul, hMD₀, map_smul]
    rw [mulVec_mulVec, hMP, smul_mulVec]
  · intro v hv
    let w := Uᴴ *ᵥ v
    have hUw : U *ᵥ w = v := by rw [mulVec_mulVec, hU_mul_star, one_mulVec]
    have hdiag_w : (diagonal fun j : Fin d ↦ (eig j : ℂ)) *ᵥ w = (c i₀ : ℂ) • w := by
      have h1 := congrArg (Uᴴ *ᵥ ·) hv
      rw [hM_spec, mulVec_mulVec] at h1
      have hassoc : Uᴴ * (U * diagonal (fun j : Fin d ↦ (eig j : ℂ)) * Uᴴ) =
          diagonal (fun j : Fin d ↦ (eig j : ℂ)) * Uᴴ := by
        calc Uᴴ * (U * diagonal (fun j : Fin d ↦ (eig j : ℂ)) * Uᴴ)
            = (Uᴴ * U) * diagonal (fun j : Fin d ↦ (eig j : ℂ)) * Uᴴ := by
              simp [Matrix.mul_assoc]
          _ = diagonal (fun j : Fin d ↦ (eig j : ℂ)) * Uᴴ := by
              rw [hU_star_mul, Matrix.one_mul]
      rwa [hassoc, ← mulVec_mulVec, mulVec_smul] at h1
    have hD₀w : D₀ *ᵥ w = w := by
      ext j; simp only [D₀, mulVec_diagonal]
      split_ifs with hj
      · simp
      · have hj_eq := congr_fun hdiag_w j
        simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj_eq
        have hne : ((eig j : ℂ) - (c i₀ : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hj ((hj₀_iff j).mp (Complex.ofReal_inj.mp h))
        have hzero : ((eig j : ℂ) - (c i₀ : ℂ)) * w j = 0 := by linear_combination hj_eq
        rw [(mul_eq_zero.mp hzero).resolve_left hne, mul_zero]
    rw [hP_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hD₀w, hUw]

private lemma analyticAt_entry_mul {d : ℕ} {P Q : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ}
    (hP : ∀ i j, AnalyticAt ℝ (fun t ↦ P t i j) θ)
    (hQ : ∀ i j, AnalyticAt ℝ (fun t ↦ Q t i j) θ) (i j : Fin d) :
    AnalyticAt ℝ (fun t ↦ (P t * Q t) i j) θ := by
  have heq : (fun t ↦ (P t * Q t) i j) = fun t ↦ ∑ k : Fin d, P t i k * Q t k j := by
    ext t; simp [Matrix.mul_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ (hP i k).mul (hQ k j)

private lemma analyticAt_entry_list_prod {d : ℕ} {α : Type*} (l : List α)
    (F : α → ℝ → Matrix (Fin d) (Fin d) ℂ) {θ : ℝ}
    (hF : ∀ r ∈ l, ∀ i j, AnalyticAt ℝ (fun t ↦ F r t i j) θ) :
    ∀ i j, AnalyticAt ℝ (fun t ↦ (l.map fun r ↦ F r t).prod i j) θ := by
  induction l with
  | nil => intro i j; simp only [List.map_nil, List.prod_nil]; exact analyticAt_const
  | cons a l ih =>
    intro i j
    have heq : (fun t ↦ ((a :: l).map fun r ↦ F r t).prod i j) =
        fun t ↦ (F a t * (l.map fun r ↦ F r t).prod) i j := by
      ext t; simp
    rw [heq]
    exact analyticAt_entry_mul (hF a List.mem_cons_self)
      (ih fun r hr ↦ hF r (List.mem_cons_of_mem a hr)) i j

private lemma aeval_finset_prod_eq_list_prod {R A α : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (M : A) (g : α → R[X]) :
    ∀ l : List α, Polynomial.aeval M (l.map g).prod = (l.map fun r ↦ Polynomial.aeval M (g r)).prod
  | [] => by simp
  | a :: l => by simp [aeval_finset_prod_eq_list_prod M g l]

private lemma analyticAt_inv_sqrt_pos {f : ℝ → ℝ} {θ : ℝ} (hf : AnalyticAt ℝ f θ) (hpos : 0 < f θ) :
    AnalyticAt ℝ (fun t ↦ (Real.sqrt (f t))⁻¹) θ := by
  have hsqrt : AnalyticAt ℝ Real.sqrt (f θ) :=
    (((analyticAt_log hpos).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      dsimp only [Pi.mul_apply]; rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  exact (hsqrt.comp hf).inv (Real.sqrt_pos.mpr hpos).ne'

/-- **Analytic simple eigenprojection and unit eigenvector continuation**: let
`A : ℝ → Matrix (Fin d) (Fin d) ℂ` be entrywise real-analytic and Hermitian on `ℝ`. If `μ₀ : ℝ` is
a simple root of `(A θ₀).charpoly` (`Polynomial.rootMultiplicity (μ₀ : ℂ) (A θ₀).charpoly = 1`),
there exist an open neighborhood `U` of `θ₀`, a real-analytic eigenvalue branch `μ : ℝ → ℝ`, a
real-analytic matrix family `P : ℝ → Matrix (Fin d) (Fin d) ℂ`, and a real-analytic vector family
`v : ℝ → (Fin d → ℂ)` on `U` such that `μ θ₀ = μ₀` and for every `θ ∈ U`:
* `P θ` is the Lagrange-interpolating spectral projector onto `ker (A θ - μ θ • 1)`, satisfying
  `(P θ).IsHermitian`, `P θ * P θ = P θ`, `(P θ).rank = 1`,
  `A θ *ᵥ (P θ *ᵥ w) = (μ θ : ℂ) • (P θ *ᵥ w)`, and `A θ *ᵥ w = (μ θ : ℂ) • w → P θ *ᵥ w = w`;
* `v θ` is a unit eigenvector of `A θ` with eigenvalue `μ θ`:
  `A θ *ᵥ v θ = (μ θ : ℂ) • v θ` and `star (v θ) ⬝ᵥ v θ = 1`. -/
theorem exists_analyticOnNhd_simpleEigenprojection_at {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i j, AnalyticOnNhd ℝ (fun θ ↦ A θ i j) univ)
    (hHerm : ∀ θ : ℝ, (A θ).IsHermitian) {θ₀ μ₀ : ℝ}
    (hsimple : Polynomial.rootMultiplicity (μ₀ : ℂ) (A θ₀).charpoly = 1) :
    ∃ (U : Set ℝ) (μ : ℝ → ℝ) (P : ℝ → Matrix (Fin d) (Fin d) ℂ) (v : ℝ → (Fin d → ℂ)),
      IsOpen U ∧ θ₀ ∈ U ∧ μ θ₀ = μ₀ ∧
      AnalyticOnNhd ℝ μ U ∧
      (∀ i j, AnalyticOnNhd ℝ (fun θ ↦ P θ i j) U) ∧
      (∀ i, AnalyticOnNhd ℝ (fun θ ↦ v θ i) U) ∧
      (∀ θ ∈ U, (P θ).IsHermitian ∧ P θ * P θ = P θ ∧ (P θ).rank = 1 ∧
        (∀ w : Fin d → ℂ, A θ *ᵥ (P θ *ᵥ w) = (μ θ : ℂ) • (P θ *ᵥ w)) ∧
        (∀ w : Fin d → ℂ, A θ *ᵥ w = (μ θ : ℂ) • w → P θ *ᵥ w = w)) ∧
      (∀ θ ∈ U, A θ *ᵥ v θ = (μ θ : ℂ) • v θ ∧ star (v θ) ⬝ᵥ v θ = 1) := by
  classical
  obtain ⟨lam, hlam_ana, hlam_fac⟩ :=
    RobustControl.exists_analyticOnNhd_charpoly_eq_prod_univ hA hHerm
  have hcard1 : (Finset.univ.filter fun i : Fin d ↦ lam i θ₀ = μ₀).card = 1 := by
    rw [← rootMultiplicity_prod_X_sub_C (fun i ↦ lam i θ₀) μ₀, ← hlam_fac θ₀, hsimple]
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_in : i₀ ∈ Finset.univ.filter fun i : Fin d ↦ lam i θ₀ = μ₀ := by
    rw [hi₀_mem]; exact Finset.mem_singleton_self i₀
  have hi₀_val : lam i₀ θ₀ = μ₀ := (Finset.mem_filter.mp hi₀_in).2
  have hsep₀ : ∀ r : Fin d, r ≠ i₀ → lam r θ₀ ≠ lam i₀ θ₀ := fun r hr heq ↦ by
    have hmem : r ∈ ({i₀} : Finset (Fin d)) :=
      hi₀_mem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq.trans hi₀_val⟩
    exact hr (Finset.mem_singleton.mp hmem)
  let polyFactor : Fin d → ℝ → ℂ[X] := fun r θ ↦
    C (((lam i₀ θ - lam r θ : ℝ) : ℂ)⁻¹) * (X - C (lam r θ : ℂ))
  let F : Fin d → ℝ → Matrix (Fin d) (Fin d) ℂ := fun r θ ↦
    (((lam i₀ θ - lam r θ : ℝ) : ℂ)⁻¹) •
      (A θ - ((lam r θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
  let P : ℝ → Matrix (Fin d) (Fin d) ℂ := fun θ ↦
    Polynomial.aeval (A θ) (∏ r ∈ Finset.univ.erase i₀, polyFactor r θ)
  let l₀ : List (Fin d) := (Finset.univ.erase i₀).toList
  have hP_list : ∀ θ : ℝ, P θ = (l₀.map fun r ↦ F r θ).prod := fun θ ↦ by
    dsimp only [P, l₀]
    have hprod : (∏ r ∈ Finset.univ.erase i₀, polyFactor r θ) =
        ((Finset.univ.erase i₀).toList.map fun r ↦ polyFactor r θ).prod :=
      (Finset.prod_map_toList (Finset.univ.erase i₀) (fun r ↦ polyFactor r θ)).symm
    rw [hprod, aeval_finset_prod_eq_list_prod]
    congr 1; refine List.map_congr_left fun r _ ↦ ?_
    simp [polyFactor, F, Algebra.algebraMap_eq_smul_one]
  have hlam_cont : ∀ r : Fin d, Continuous (lam r) := fun r ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hlam_ana r x trivial).continuousAt
  let U₁ : Set ℝ := {θ : ℝ | ∀ r ∈ Finset.univ.erase i₀, lam i₀ θ - lam r θ ≠ 0}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro θ hθ
    have hmem : ∀ r ∈ Finset.univ.erase i₀, ∀ᶠ t in 𝓝 θ, lam i₀ t - lam r t ≠ 0 := fun r hr ↦
      (((hlam_cont i₀).sub (hlam_cont r)).continuousAt.eventually_ne (hθ r hr))
    exact (Filter.eventually_all_finset (Finset.univ.erase i₀)).mpr hmem
  have hθ₀_U₁ : θ₀ ∈ U₁ := fun r hr ↦
    sub_ne_zero.mpr (hsep₀ r (Finset.ne_of_mem_erase hr)).symm
  have hP_props : ∀ θ ∈ U₁, (P θ).IsHermitian ∧ P θ * P θ = P θ ∧ (P θ).rank = 1 ∧
      (∀ w : Fin d → ℂ, A θ *ᵥ (P θ *ᵥ w) = (lam i₀ θ : ℂ) • (P θ *ᵥ w)) ∧
      (∀ w : Fin d → ℂ, A θ *ᵥ w = (lam i₀ θ : ℂ) • w → P θ *ᵥ w = w) := fun θ hθ ↦
    lagrange_spectral_projector_props (hHerm θ) (hlam_fac θ) i₀ fun r hr heq ↦
      hθ r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩) (sub_eq_zero.mpr heq.symm)
  have hP_ana : ∀ i j, AnalyticOnNhd ℝ (fun θ ↦ P θ i j) U₁ := by
    intro i j θ hθ
    have heqP : (fun t ↦ P t i j) = fun t ↦ (l₀.map fun r ↦ F r t).prod i j :=
      funext fun t ↦ congr_fun (congr_fun (hP_list t) i) j
    rw [heqP]
    refine analyticAt_entry_list_prod l₀ F (fun r hr a b ↦ ?_) i j
    have hr_erase : r ∈ Finset.univ.erase i₀ := Finset.mem_toList.mp hr
    have hinv_real : AnalyticAt ℝ (fun t ↦ (lam i₀ t - lam r t)⁻¹) θ :=
      ((hlam_ana i₀ θ trivial).sub (hlam_ana r θ trivial)).inv (hθ r hr_erase)
    have hinv_C : AnalyticAt ℝ (fun t ↦ (((lam i₀ t - lam r t : ℝ) : ℂ)⁻¹)) θ := by
      have heq : (fun t ↦ (((lam i₀ t - lam r t : ℝ) : ℂ)⁻¹)) =
          fun t ↦ Complex.ofRealCLM ((lam i₀ t - lam r t)⁻¹) := by ext t; simp
      rw [heq]; exact (Complex.ofRealCLM.analyticAt _).comp hinv_real
    have hmat_C : AnalyticAt ℝ
        (fun t ↦ (A t - ((lam r t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a b) θ := by
      have heq : (fun t ↦ (A t - ((lam r t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a b) =
          fun t ↦ A t a b - Complex.ofRealCLM (lam r t) * (1 : Matrix (Fin d) (Fin d) ℂ) a b := by
        ext t; simp
      rw [heq]; exact (hA a b θ trivial).sub
        (((Complex.ofRealCLM.analyticAt _).comp (hlam_ana r θ trivial)).mul analyticAt_const)
    have hentry : (fun t ↦ F r t a b) =
        fun t ↦ (((lam i₀ t - lam r t : ℝ) : ℂ)⁻¹) *
          (A t - ((lam r t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) a b := by ext t; simp [F]
    rw [hentry]; exact hinv_C.mul hmat_C
  have hrt₀ : (A θ₀).charpoly.IsRoot (μ₀ : ℂ) := by
    rw [hlam_fac θ₀, ← hi₀_val, IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  obtain ⟨w₀, hw₀_ne, hw₀_eig⟩ := RobustControl.exists_nonzero_mulVec_of_charpoly_isRoot hrt₀
  let u : ℝ → (Fin d → ℂ) := fun θ ↦ P θ *ᵥ w₀
  have hu_θ₀ : u θ₀ = w₀ := (hP_props θ₀ hθ₀_U₁).2.2.2.2 w₀ (by simpa [hi₀_val] using hw₀_eig)
  let Nsq : ℝ → ℝ := fun θ ↦ ∑ k : Fin d, Complex.normSq (u θ k)
  have hu_ana : ∀ k : Fin d, AnalyticOnNhd ℝ (fun θ ↦ u θ k) U₁ := fun k θ hθ ↦ by
    have heq : (fun t ↦ u t k) = fun t ↦ ∑ j : Fin d, P t k j * w₀ j := by
      ext t; simp [u, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hP_ana k j θ hθ).mul analyticAt_const
  have hNsq_ana : AnalyticOnNhd ℝ Nsq U₁ := fun θ hθ ↦ by
    refine Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ?_
    have heq : (fun t ↦ Complex.normSq (u t k)) =
        fun t ↦ (Complex.reCLM (u t k)) * (Complex.reCLM (u t k)) +
          (Complex.imCLM (u t k)) * (Complex.imCLM (u t k)) := by
      ext t; simp [Complex.normSq_apply]
    rw [heq]
    have hre := (Complex.reCLM.analyticAt _).comp (hu_ana k θ hθ)
    have him := (Complex.imCLM.analyticAt _).comp (hu_ana k θ hθ)
    exact (hre.mul hre).add (him.mul him)
  have hNsq_pos₀ : 0 < Nsq θ₀ := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw₀_ne
    refine Finset.sum_pos' (fun k _ ↦ Complex.normSq_nonneg _) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    rw [hu_θ₀]; exact Complex.normSq_pos.mpr hk₀
  let V : Set ℝ := {θ : ℝ | θ ∈ U₁ ∧ 0 < Nsq θ}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro θ ⟨hθ₁, hθ_pos⟩
    filter_upwards [hU₁_open.mem_nhds hθ₁,
      (hNsq_ana θ hθ₁).continuousAt.eventually (lt_mem_nhds hθ_pos)] with t ht₁ ht₂
    exact ⟨ht₁, ht₂⟩
  let v : ℝ → (Fin d → ℂ) := fun θ k ↦ (((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) * u θ k
  have hv_ana : ∀ k : Fin d, AnalyticOnNhd ℝ (fun θ ↦ v θ k) V := fun k θ hθ ↦ by
    have hscale_C : AnalyticAt ℝ (fun t ↦ (((Real.sqrt (Nsq t))⁻¹ : ℝ) : ℂ)) θ := by
      have heq : (fun t ↦ (((Real.sqrt (Nsq t))⁻¹ : ℝ) : ℂ)) =
          fun t ↦ Complex.ofRealCLM ((Real.sqrt (Nsq t))⁻¹) := by ext t; simp
      rw [heq]
      exact (Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_inv_sqrt_pos (hNsq_ana θ hθ.1) hθ.2)
    exact hscale_C.mul (hu_ana k θ hθ.1)
  refine ⟨V, lam i₀, P, v, hV_open, ⟨hθ₀_U₁, hNsq_pos₀⟩, hi₀_val,
    fun θ _ ↦ hlam_ana i₀ θ trivial,
    fun i j θ hθ ↦ hP_ana i j θ hθ.1,
    hv_ana,
    fun θ hθ ↦ hP_props θ hθ.1,
    fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · have hvec : v θ = (((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) • u θ := rfl
    rw [hvec, mulVec_smul, (hP_props θ hθ.1).2.2.2.1 w₀, smul_comm]
  · simp only [v, dotProduct, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
    have hterm : ∀ k : Fin d,
        (((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (u θ k) *
          ((((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) * u θ k) =
        ((((Real.sqrt (Nsq θ))⁻¹) ^ 2 * Complex.normSq (u θ k) : ℝ) : ℂ) := fun k ↦ by
      calc (((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (u θ k) *
            ((((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) * u θ k)
          = ((((Real.sqrt (Nsq θ))⁻¹ : ℝ) : ℂ) ^ 2) *
              (u θ k * (starRingEnd ℂ) (u θ k)) := by ring
        _ = ((((Real.sqrt (Nsq θ))⁻¹) ^ 2 * Complex.normSq (u θ k) : ℝ) : ℂ) := by
            rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have hsq : ((Real.sqrt (Nsq θ))⁻¹) ^ 2 * Nsq θ = 1 := by
      rw [inv_pow, Real.sq_sqrt hθ.2.le, inv_mul_cancel₀ hθ.2.ne']
    exact congrArg Complex.ofReal hsq

/-- **Hellmann–Feynman derivative formula**: for differentiable families
`A : ℝ → Matrix (Fin d) (Fin d) ℂ`, `μ : ℝ → ℝ`, and `v : ℝ → (Fin d → ℂ)` at `θ₀` with
`(A θ₀).IsHermitian`, `A θ *ᵥ v θ = (μ θ : ℂ) • v θ`, and `star (v θ) ⬝ᵥ v θ = 1` near `θ₀`,
the eigenvalue branch satisfies `HasDerivAt μ (RCLike.re (star (v θ₀) ⬝ᵥ (A' *ᵥ v θ₀))) θ₀`. -/
theorem hasDerivAt_eigenvalue_of_differentiable_eigenvector {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {A' : Matrix (Fin d) (Fin d) ℂ}
    {μ : ℝ → ℝ} {v : ℝ → (Fin d → ℂ)} {θ₀ : ℝ}
    (hHerm : (A θ₀).IsHermitian)
    (hA : ∀ i j, HasDerivAt (fun θ ↦ A θ i j) (A' i j) θ₀)
    (hμ : DifferentiableAt ℝ μ θ₀)
    (hv : ∀ i, DifferentiableAt ℝ (fun θ ↦ v θ i) θ₀)
    (heig : ∀ᶠ θ in 𝓝 θ₀, A θ *ᵥ v θ = (μ θ : ℂ) • v θ)
    (hunit : ∀ᶠ θ in 𝓝 θ₀, star (v θ) ⬝ᵥ v θ = 1) :
    HasDerivAt μ (RCLike.re (star (v θ₀) ⬝ᵥ (A' *ᵥ v θ₀))) θ₀ := by
  have hre : ∀ i, HasDerivAt (fun θ ↦ (v θ i).re) ((deriv (fun θ ↦ v θ i) θ₀).re) θ₀ := fun i ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ (hv i).hasDerivAt
  have him : ∀ i, HasDerivAt (fun θ ↦ (v θ i).im) ((deriv (fun θ ↦ v θ i) θ₀).im) θ₀ := fun i ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀ (hv i).hasDerivAt
  have hAre : ∀ i j, HasDerivAt (fun θ ↦ (A θ i j).re) (A' i j).re θ₀ := fun i j ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ (hA i j)
  have hAim : ∀ i j, HasDerivAt (fun θ ↦ (A θ i j).im) (A' i j).im θ₀ := fun i j ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ₀ (hA i j)
  let v' : Fin d → ℂ := fun i ↦ deriv (fun θ ↦ v θ i) θ₀
  have hunit_re_ev :
      (fun θ ↦ ∑ i : Fin d, ((v θ i).re * (v θ i).re + (v θ i).im * (v θ i).im)) =ᶠ[𝓝 θ₀]
        fun _ ↦ (1 : ℝ) := hunit.mono fun θ hθ ↦ by
    have h1 := congrArg Complex.re hθ
    simpa [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_re] using h1
  have hunit_deriv : ∑ i : Fin d,
      (((v' i).re * (v θ₀ i).re + (v θ₀ i).re * (v' i).re) +
       ((v' i).im * (v θ₀ i).im + (v θ₀ i).im * (v' i).im)) = 0 := by
    have hd : HasDerivAt
        (fun θ ↦ ∑ i : Fin d, ((v θ i).re * (v θ i).re + (v θ i).im * (v θ i).im)) _ θ₀ :=
      HasDerivAt.fun_sum fun i _ ↦ ((hre i).mul (hre i)).add ((him i).mul (him i))
    exact hd.unique ((hasDerivAt_const θ₀ (1 : ℝ)).congr_of_eventuallyEq hunit_re_ev)
  have hray_re_ev : (fun θ ↦ ∑ i : Fin d, ∑ j : Fin d,
      ((v θ i).re * ((A θ i j).re * (v θ j).re - (A θ i j).im * (v θ j).im) +
       (v θ i).im * ((A θ i j).re * (v θ j).im + (A θ i j).im * (v θ j).re))) =ᶠ[𝓝 θ₀] μ :=
    (heig.and hunit).mono fun θ ⟨hθ_eig, hθ_unit⟩ ↦ by
      have h1 : star (v θ) ⬝ᵥ (A θ *ᵥ v θ) = (μ θ : ℂ) := by
        rw [hθ_eig, dotProduct_smul, hθ_unit, smul_eq_mul, mul_one]
      have h2 := congrArg Complex.re h1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
        Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re] at h2
      refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h2
      ring
  have hray_deriv : HasDerivAt (fun θ ↦ ∑ i : Fin d, ∑ j : Fin d,
      ((v θ i).re * ((A θ i j).re * (v θ j).re - (A θ i j).im * (v θ j).im) +
       (v θ i).im * ((A θ i j).re * (v θ j).im + (A θ i j).im * (v θ j).re)))
      (∑ i : Fin d, ∑ j : Fin d,
        (((v' i).re * ((A θ₀ i j).re * (v θ₀ j).re - (A θ₀ i j).im * (v θ₀ j).im) +
          (v θ₀ i).re * (((A' i j).re * (v θ₀ j).re + (A θ₀ i j).re * (v' j).re) -
            ((A' i j).im * (v θ₀ j).im + (A θ₀ i j).im * (v' j).im))) +
         ((v' i).im * ((A θ₀ i j).re * (v θ₀ j).im + (A θ₀ i j).im * (v θ₀ j).re) +
          (v θ₀ i).im * (((A' i j).re * (v θ₀ j).im + (A θ₀ i j).re * (v' j).im) +
            ((A' i j).im * (v θ₀ j).re + (A θ₀ i j).im * (v' j).re))))) θ₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : HasDerivAt (fun θ ↦ (A θ i j).re * (v θ j).re - (A θ i j).im * (v θ j).im)
        (((A' i j).re * (v θ₀ j).re + (A θ₀ i j).re * (v' j).re) -
          ((A' i j).im * (v θ₀ j).im + (A θ₀ i j).im * (v' j).im)) θ₀ :=
      ((hAre i j).mul (hre j)).sub ((hAim i j).mul (him j))
    have h2 : HasDerivAt (fun θ ↦ (A θ i j).re * (v θ j).im + (A θ i j).im * (v θ j).re)
        (((A' i j).re * (v θ₀ j).im + (A θ₀ i j).re * (v' j).im) +
          ((A' i j).im * (v θ₀ j).re + (A θ₀ i j).im * (v' j).re)) θ₀ :=
      ((hAre i j).mul (him j)).add ((hAim i j).mul (hre j))
    exact ((hre i).mul h1).add ((him i).mul h2)
  have hderiv_eq := (hray_deriv.congr_of_eventuallyEq hray_re_ev.symm).unique hμ.hasDerivAt
  have heig₀ : A θ₀ *ᵥ v θ₀ = (μ θ₀ : ℂ) • v θ₀ := heig.self_of_nhds
  have hHerm_re : ∀ i j, (A θ₀ j i).re = (A θ₀ i j).re := fun i j ↦ by
    simpa [conjTranspose_apply, RCLike.star_def] using
      congrArg Complex.re (congr_fun (congr_fun hHerm.eq i) j)
  have hHerm_im : ∀ i j, (A θ₀ j i).im = -(A θ₀ i j).im := fun i j ↦ by
    have h := congrArg Complex.im (congr_fun (congr_fun hHerm.eq i) j)
    simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h; linarith
  have heig₀_re : ∀ i, ∑ j : Fin d,
      ((A θ₀ i j).re * (v θ₀ j).re - (A θ₀ i j).im * (v θ₀ j).im) = μ θ₀ * (v θ₀ i).re := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congr_fun heig₀ i)
  have heig₀_im : ∀ i, ∑ j : Fin d,
      ((A θ₀ i j).re * (v θ₀ j).im + (A θ₀ i j).im * (v θ₀ j).re) = μ θ₀ * (v θ₀ i).im := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, add_comm] using congrArg Complex.im (congr_fun heig₀ i)
  have htarget : RCLike.re (star (v θ₀) ⬝ᵥ (A' *ᵥ v θ₀)) =
      ∑ i : Fin d, ∑ j : Fin d,
        ((v θ₀ i).re * ((A' i j).re * (v θ₀ j).re - (A' i j).im * (v θ₀ j).im) +
         (v θ₀ i).im * ((A' i j).re * (v θ₀ j).im + (A' i j).im * (v θ₀ j).re)) := by
    simp only [RCLike.re_eq_complex_re, dotProduct, Matrix.mulVec, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let T₀ : Fin d → Fin d → ℝ := fun i j ↦
    (v θ₀ i).re * ((A' i j).re * (v θ₀ j).re - (A' i j).im * (v θ₀ j).im) +
      (v θ₀ i).im * ((A' i j).re * (v θ₀ j).im + (A' i j).im * (v θ₀ j).re)
  let T₁ : Fin d → Fin d → ℝ := fun i j ↦
    (v' i).re * ((A θ₀ i j).re * (v θ₀ j).re - (A θ₀ i j).im * (v θ₀ j).im) +
      (v' i).im * ((A θ₀ i j).re * (v θ₀ j).im + (A θ₀ i j).im * (v θ₀ j).re)
  have halg : (∑ i : Fin d, ∑ j : Fin d,
      (((v' i).re * ((A θ₀ i j).re * (v θ₀ j).re - (A θ₀ i j).im * (v θ₀ j).im) +
        (v θ₀ i).re * (((A' i j).re * (v θ₀ j).re + (A θ₀ i j).re * (v' j).re) -
          ((A' i j).im * (v θ₀ j).im + (A θ₀ i j).im * (v' j).im))) +
       ((v' i).im * ((A θ₀ i j).re * (v θ₀ j).im + (A θ₀ i j).im * (v θ₀ j).re) +
        (v θ₀ i).im * (((A' i j).re * (v θ₀ j).im + (A θ₀ i j).re * (v' j).im) +
          ((A' i j).im * (v θ₀ j).re + (A θ₀ i j).im * (v' j).re))))) =
      RCLike.re (star (v θ₀) ⬝ᵥ (A' *ᵥ v θ₀)) := by
    have hsplit : ∀ i j : Fin d,
        (((v' i).re * ((A θ₀ i j).re * (v θ₀ j).re - (A θ₀ i j).im * (v θ₀ j).im) +
          (v θ₀ i).re * (((A' i j).re * (v θ₀ j).re + (A θ₀ i j).re * (v' j).re) -
            ((A' i j).im * (v θ₀ j).im + (A θ₀ i j).im * (v' j).im))) +
         ((v' i).im * ((A θ₀ i j).re * (v θ₀ j).im + (A θ₀ i j).im * (v θ₀ j).re) +
          (v θ₀ i).im * (((A' i j).re * (v θ₀ j).im + (A θ₀ i j).re * (v' j).im) +
            ((A' i j).im * (v θ₀ j).re + (A θ₀ i j).im * (v' j).re)))) =
        T₀ i j + T₁ i j + T₁ j i := fun i j ↦ by
      dsimp only [T₀, T₁]; rw [hHerm_re i j, hHerm_im i j]; ring
    have hsum3 : (∑ i : Fin d, ∑ j : Fin d, (T₀ i j + T₁ i j + T₁ j i)) =
        (∑ i, ∑ j, T₀ i j) + (∑ i, ∑ j, T₁ i j) + (∑ i, ∑ j, T₁ j i) := by
      simp_rw [Finset.sum_add_distrib]
    simp_rw [hsplit]
    rw [hsum3, ← htarget, Finset.sum_comm (f := fun i j ↦ T₁ j i)]
    have hs1 : ∑ x : Fin d, ∑ y : Fin d, T₁ x y =
        ∑ x : Fin d, ((v' x).re * (μ θ₀ * (v θ₀ x).re) + (v' x).im * (μ θ₀ * (v θ₀ x).im)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [T₁]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, heig₀_re x, heig₀_im x]
    rw [hs1]
    have hzero : 2 * ∑ x : Fin d,
        ((v' x).re * (μ θ₀ * (v θ₀ x).re) + (v' x).im * (μ θ₀ * (v θ₀ x).im)) = 0 := by
      calc 2 * ∑ x : Fin d, ((v' x).re * (μ θ₀ * (v θ₀ x).re) + (v' x).im * (μ θ₀ * (v θ₀ x).im))
          = μ θ₀ * ∑ x : Fin d, (((v' x).re * (v θ₀ x).re + (v θ₀ x).re * (v' x).re) +
              ((v' x).im * (v θ₀ x).im + (v θ₀ x).im * (v' x).im)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hunit_deriv, mul_zero]
    linarith
  rw [← halg, hderiv_eq]; exact hμ.hasDerivAt

/-- **Non-vacuity and spectral-gap necessity witness on `Fin 2`**:
1. For the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℂ` (degenerate spectrum `λ_0 = λ_1 = 1`),
   there exist two isometric `2 × 1` frames `U₁, U₂` attaining the `k = 1` Ky Fan maximum that are
   *not* related by right multiplication by any `Q ∈ unitaryGroup (Fin 1) ℂ` (confirming that the
   strict spectral-gap hypothesis in
   `IsHermitian.exists_unitaryGroup_mul_eq_of_re_trace_eq_sum_eigenvalues₀` is essential).
2. For the non-degenerate Hermitian family `A θ = diagonal ![2 + θ, -1]` at `θ₀ = 0`, `μ₀ = 2` is a
   simple root of `(A 0).charpoly`, instantiating `exists_analyticOnNhd_simpleEigenprojection_at`
   on a genuine `Fin 2` complex Hermitian family. -/
theorem exists_degenerate_kyFan_nonUnique_and_simple_analytic_finTwo :
    (∃ (U₁ U₂ : Matrix (Fin 2) (Fin 1) ℂ),
      U₁ᴴ * U₁ = 1 ∧ U₂ᴴ * U₂ = 1 ∧
      RCLike.re (U₁ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U₁).trace =
        ∑ i : Fin 1,
          (isHermitian_one (α := ℂ) (n := Fin 2)).eigenvalues₀ (Fin.castLE (by decide) i) ∧
      RCLike.re (U₂ᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U₂).trace =
        ∑ i : Fin 1,
          (isHermitian_one (α := ℂ) (n := Fin 2)).eigenvalues₀ (Fin.castLE (by decide) i) ∧
      ¬ ∃ Q ∈ unitaryGroup (Fin 1) ℂ, U₂ = U₁ * Q) ∧
    (∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, AnalyticOnNhd ℝ (fun θ ↦ A θ i j) univ) ∧
      (∀ θ : ℝ, (A θ).IsHermitian) ∧
      Polynomial.rootMultiplicity (2 : ℂ) (A 0).charpoly = 1) := by
  refine ⟨?_, ?_⟩
  · let U₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun a _ ↦ if a = 0 then 1 else 0
    let U₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun a _ ↦ if a = 1 then 1 else 0
    have hU₁ : U₁ᴴ * U₁ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [U₁, Matrix.mul_apply]
    have hU₂ : U₂ᴴ * U₂ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [U₂, Matrix.mul_apply]
    have hH : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := isHermitian_one
    have heig0 : hH.eigenvalues₀ ⟨0, by decide⟩ = 1 := by
      have hT := isSymmetric_toEuclideanLin_iff.mpr hH
      have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT finrank_euclideanSpace
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (fun _ _ _ ↦ le_rfl) fun r ↦ by
          change (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin _ = ((1 : ℝ) : ℂ) • _
          simp [Matrix.toEuclideanLin]
      exact congrFun heq ⟨0, by decide⟩
    have htr_val : ∑ i : Fin 1, hH.eigenvalues₀ (Fin.castLE (by decide) i) = 1 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact heig0
    refine ⟨U₁, U₂, hU₁, hU₂, ?_, ?_, ?_⟩
    · rw [Matrix.mul_one, hU₁, trace_one, htr_val]; simp
    · rw [Matrix.mul_one, hU₂, trace_one, htr_val]; simp
    · rintro ⟨Q, _, hQ⟩
      have hrow1 := congr_fun (congr_fun hQ 1) 0
      simp [U₁, U₂, Matrix.mul_apply] at hrow1
  · let c : Fin 2 → ℝ → ℝ := fun i θ ↦ if i = 0 then 2 + θ else -1
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦ diagonal fun i ↦ (c i θ : ℂ)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i j θ _
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi
          have heq : (fun t ↦ A t 0 0) = fun t ↦ (2 : ℂ) + Complex.ofRealCLM t := by
            ext t; simp [A, c]
          rw [heq]; exact analyticAt_const.add (Complex.ofRealCLM.analyticAt _)
        · have heq : (fun t ↦ A t i i) = fun _ ↦ (-1 : ℂ) := by ext t; simp [A, c, hi]
          rw [heq]; exact analyticAt_const
      · have heq : (fun t ↦ A t i j) = fun _ ↦ (0 : ℂ) := by
          ext t; simp [A, diagonal_apply_ne _ hij]
        rw [heq]; exact analyticAt_const
    · intro θ; ext i j
      by_cases hij : i = j
      · subst hij; simp [A]
      · simp [A, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
    · have hchar : (A 0).charpoly = ∏ i : Fin 2, (X - C (c i 0 : ℂ)) := by
        simp [A, charpoly_diagonal]
      change Polynomial.rootMultiplicity ((2 : ℝ) : ℂ) (A 0).charpoly = 1
      rw [hchar, rootMultiplicity_prod_X_sub_C (fun i ↦ c i 0) 2]
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ c i 0 = 2) = {0} := by
        ext i; fin_cases i <;> simp [c]; norm_num
      rw [hfilt, Finset.card_singleton]

end AnalyticPerturbation

end Matrix
end
