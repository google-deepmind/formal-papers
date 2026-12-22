module

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Jordan–Wielandt Dilations and Hermitian/Singular-Value Residual Bounds

This module develops Parlett's residual bound for Hermitian matrix eigenvalues, the unitary
singular value decomposition of square matrices over `ℝ` or `ℂ`, and spectral perturbation
theory for the canonical Jordan–Wielandt Hermitian block dilation `Matrix.blockDilation`
(`PaperLib.Analysis.Matrix.SpectralFunction`): Euclidean block action and residual norm-square
identity, explicit unitary block diagonalization and `±σ` eigenvalue pairing, and the resulting
coupled residual bound for approximate singular triples, together with sharpness and non-Hermitian
necessity witnesses on `Fin 2`.

## Main declarations

- `Matrix.IsHermitian.le_norm_sub_of_forall_le_abs_sub`,
  `Matrix.IsHermitian.exists_eigenvalues_abs_sub_le_of_norm_sub_le`,
  `Matrix.IsHermitian.exists_eigenvalues₀_abs_sub_le_of_norm_sub_le`: Parlett's Hermitian
  eigenvalue residual bounds over `RCLike` fields.
- `Matrix.exists_mem_unitaryGroup_eq_mul_diagonal_singularValues`: unitary singular value
  factorization `B = U * diagonal σ * Vᴴ` of a square matrix over an `RCLike` field.
- `Matrix.norm_sq_toLp_sumElim`, `Matrix.toEuclideanLin_blockDilation_toLp_sumElim`,
  `Matrix.norm_sq_toEuclideanLin_blockDilation_sub_smul`: Euclidean block action and residual
  norm-square identity for `Matrix.blockDilation`.
- `Matrix.unitaryGroup_blockDilation_conj_of_svd`,
  `Matrix.exists_mem_unitaryGroup_blockDilation_eq`,
  `Matrix.multiset_eigenvalues_blockDilation`,
  `Matrix.blockDilation_eigenvalues_mem_pm_singularValues`,
  `Matrix.singularValues_mem_range_blockDilation_eigenvalues`,
  `Matrix.neg_singularValues_mem_range_blockDilation_eigenvalues`,
  `Matrix.mem_range_blockDilation_eigenvalues_iff`: unitary block diagonalization of
  `blockDilation B` and correspondence between its eigenvalues and `±` singular values of `B`.
- `Matrix.exists_singularValues_abs_sub_le_of_residual`,
  `Matrix.exists_fin_singularValues_abs_sub_le_of_residual`: coupled residual bound locating an
  exact singular value within `(1 / √2) * √(‖Bᴴ u - σ v‖² + ‖B v - σ u‖²)` of `σ ≥ 0` under
  standard Lean axioms.
- `Matrix.exists_singularValues_residual_sharpness_fin_two`,
  `Matrix.exists_nonHermitian_parlett_counterexample_fin_two`: concrete `2 × 2` sharpness and
  non-Hermitian necessity witnesses under standard Lean axioms.

## References

* Jens Winkler, Michael Denhard, Bernhard A. Schmitt, *Krylov Methods for Adjoint-Free Singular
  Vector Based Perturbations in Dynamical Systems*, arXiv:2209.06326 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Polynomial
open scoped BigOperators InnerProductSpace

namespace Matrix

/-! ### 1. Parlett's Hermitian Eigenvalue Residual Bound -/

section Parlett

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inner_eigenvectorBasis_toEuclideanLin_sub_smul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) (μ : ℝ) (i : n) :
    ⟪hA.eigenvectorBasis i, A.toEuclideanLin x - (μ : 𝕜) • x⟫_𝕜 =
      ((hA.eigenvalues i - μ : ℝ) : 𝕜) * ⟪hA.eigenvectorBasis i, x⟫_𝕜 := by
  have heig : A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
    ext j
    rw [toLpLin_apply, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact congr_fun (hA.mulVec_eigenvectorBasis i) j
  have hadj : ⟪hA.eigenvectorBasis i, A.toEuclideanLin x⟫_𝕜 =
      ⟪A.toEuclideanLin (hA.eigenvectorBasis i), x⟫_𝕜 :=
    ((isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis i) x).symm
  rw [inner_sub_right, hadj, heig, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    RCLike.ofReal_sub, sub_mul]

/-- Lower bound on the Euclidean residual of a Hermitian matrix: if every eigenvalue of `A` lies
at distance at least `δ ≥ 0` from a real shift `μ`, then `δ * ‖x‖ ≤ ‖A x - μ x‖` for all `x`. -/
theorem IsHermitian.le_norm_sub_of_forall_le_abs_sub {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ i : n, δ ≤ |hA.eigenvalues i - μ|) :
    δ * ‖x‖ ≤ ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ := by
  let b := hA.eigenvectorBasis
  have hparseval_x : ∑ i : n, ‖⟪b i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [OrthonormalBasis.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hparseval_r :
      ∑ i : n, ‖⟪b i, A.toEuclideanLin x - (μ : 𝕜) • x⟫_𝕜‖ ^ 2 =
        ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ ^ 2 := by
    simpa [OrthonormalBasis.repr_apply_apply] using
      b.sum_sq_norm_inner_right (A.toEuclideanLin x - (μ : 𝕜) • x)
  have hsq : (δ * ‖x‖) ^ 2 ≤ ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ ^ 2 := by
    rw [mul_pow, ← hparseval_x, ← hparseval_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change δ ^ 2 * ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 ≤
      ‖⟪hA.eigenvectorBasis i, A.toEuclideanLin x - (μ : 𝕜) • x⟫_𝕜‖ ^ 2
    rw [inner_eigenvectorBasis_toEuclideanLin_sub_smul hA x μ i, norm_mul, RCLike.norm_ofReal,
      mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hsep i) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg hδ (norm_nonneg x)) (norm_nonneg _)).mp hsq

/-- **Parlett's Hermitian eigenvalue residual bound** (index-set form): if `A` is Hermitian,
`x ≠ 0`, and `‖A x - μ x‖ ≤ ε * ‖x‖` for real `μ, ε`, then `A` possesses an eigenvalue within
distance `ε` of `μ`. -/
theorem IsHermitian.exists_eigenvalues_abs_sub_le_of_norm_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) {μ ε : ℝ}
    (hres : ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ ≤ ε * ‖x‖) :
    ∃ i : n, |hA.eigenvalues i - μ| ≤ ε := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hne : (Finset.univ : Finset n).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hx (by ext i; exact False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i : n ↦ |hA.eigenvalues i - μ|) hne
  have hle : |hA.eigenvalues i₀ - μ| * ‖x‖ ≤ ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ :=
    hA.le_norm_sub_of_forall_le_abs_sub x (abs_nonneg _) fun i ↦ hi₀ i (Finset.mem_univ i)
  exact ⟨i₀, le_of_mul_le_mul_right (hle.trans hres) hxpos⟩

/-- **Parlett's Hermitian eigenvalue residual bound** (sorted `Fin (Fintype.card n)` form): under
the same hypotheses, one of the nonincreasingly ordered eigenvalues `hA.eigenvalues₀ j` lies
within distance `ε` of `μ`. -/
theorem IsHermitian.exists_eigenvalues₀_abs_sub_le_of_norm_sub_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : EuclideanSpace 𝕜 n} (hx : x ≠ 0) {μ ε : ℝ}
    (hres : ‖A.toEuclideanLin x - (μ : 𝕜) • x‖ ≤ ε * ‖x‖) :
    ∃ j : Fin (Fintype.card n), |hA.eigenvalues₀ j - μ| ≤ ε := by
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_abs_sub_le_of_norm_sub_le hx hres
  have hmem : (hA.eigenvalues i : 𝕜) ∈
      Multiset.map (RCLike.ofReal ∘ hA.eigenvalues₀) Finset.univ.val := by
    rw [← hA.roots_charpoly_eq_eigenvalues₀, hA.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  exact ⟨j, (RCLike.ofReal_injective hj) ▸ hi⟩

end Parlett

/-! ### 2. Unitary Singular Value Decomposition of Square Matrices -/

section UnitarySVD

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every square matrix `B` over `ℝ` or `ℂ` admits unitary matrices `U, V ∈ unitaryGroup n 𝕜`
such that `B = U * diagonal (fun j ↦ (toEuclideanLin B).singularValues (equivFin n j)) * Vᴴ`. -/
theorem exists_mem_unitaryGroup_eq_mul_diagonal_singularValues (B : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, ∃ V ∈ unitaryGroup n 𝕜,
      B = U *
        diagonal (fun j : n ↦ ((toEuclideanLin B).singularValues (Fintype.equivFin n j) : 𝕜)) *
          Vᴴ := by
  let π : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let b₀ := EuclideanSpace.basisFun n 𝕜
  let e : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) := b₀.reindex π
  obtain ⟨U₀, V₀, hfact⟩ :=
    (toEuclideanLin B).exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  obtain ⟨Ug, hUg⟩ := (UnitaryGroup.toLinearIsometryEquiv (ι := n) (𝕜 := 𝕜)).surjective U₀
  obtain ⟨Wg, hWg⟩ := (UnitaryGroup.toLinearIsometryEquiv (ι := n) (𝕜 := 𝕜)).surjective V₀
  let d : n → 𝕜 := fun j ↦ ((toEuclideanLin B).singularValues (π j) : 𝕜)
  have hdiag : toLin e.toBasis e.toBasis
      (diagonal fun k : Fin (Fintype.card n) ↦ ((toEuclideanLin B).singularValues k : 𝕜)) =
      toEuclideanLin (diagonal d) := by
    refine b₀.toBasis.ext fun j ↦ ?_
    have hej : b₀ j = e (π j) := by simp [e, OrthonormalBasis.reindex_apply]
    have h1 : toLin e.toBasis e.toBasis
        (diagonal fun k : Fin (Fintype.card n) ↦ ((toEuclideanLin B).singularValues k : 𝕜))
          (b₀ j) = d j • b₀ j := by rw [hej, toLin_diagonal_apply_self]
    have h2 : toEuclideanLin (diagonal d) (b₀ j) = d j • b₀ j := by
      rw [toEuclideanLin_eq_toLin_orthonormal, toLin_diagonal_apply_self]
    exact h1.trans h2.symm
  refine ⟨(Ug : Matrix n n 𝕜), Ug.property, (Wg : Matrix n n 𝕜)ᴴ, (star Wg).property, ?_⟩
  rw [conjTranspose_conjTranspose]
  apply toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hUx : ∀ y, U₀ y = toEuclideanLin (Ug : Matrix n n 𝕜) y := fun y ↦ by
    rw [← hUg, UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
  have hWx : V₀ x = toEuclideanLin (Wg : Matrix n n 𝕜) x := by
    rw [← hWg, UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
  have hmul : toEuclideanLin ((Ug : Matrix n n 𝕜) * diagonal d * (Wg : Matrix n n 𝕜)) x =
      toEuclideanLin (Ug : Matrix n n 𝕜)
        (toEuclideanLin (diagonal d) (toEuclideanLin (Wg : Matrix n n 𝕜) x)) := by
    simp [toLpLin_apply, mulVec_mulVec]
  calc
    toEuclideanLin B x
      = U₀ (toLin e.toBasis e.toBasis
          (diagonal fun k : Fin (Fintype.card n) ↦
            ((toEuclideanLin B).singularValues k : 𝕜)) (V₀ x)) :=
        LinearMap.congr_fun hfact x
    _ = toEuclideanLin ((Ug : Matrix n n 𝕜) * diagonal d * (Wg : Matrix n n 𝕜)) x := by
        rw [hdiag, hWx, hUx, hmul]

end UnitarySVD

/-! ### 3. Euclidean Block Action and Residual Identity for `Matrix.blockDilation` -/

section JordanWielandtEuclidean

/-- Squared Euclidean norm of a block vector `WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)` in
`EuclideanSpace 𝕜 (m ⊕ n)`. -/
theorem norm_sq_toLp_sumElim {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ‖WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp : m ⊕ n → 𝕜)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

/-- Action of `(blockDilation B).toEuclideanLin` on a partitioned Euclidean vector `(u, v)`. -/
theorem toEuclideanLin_blockDilation_toLp_sumElim {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜)
    (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (blockDilation B).toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : m ⊕ n → 𝕜)) =
      WithLp.toLp 2
        (Sum.elim (B.toEuclideanLin v).ofLp (Bᴴ.toEuclideanLin u).ofLp : m ⊕ n → 𝕜) := by
  ext k
  rcases k with i | j <;> simp [blockDilation_def, toLpLin_apply, fromBlocks_mulVec]

/-- **Jordan–Wielandt Euclidean residual norm-square identity**: for a block vector `(u, v)` and
scalar shift `μ`, the squared residual norm of `blockDilation B` splits into the sum of the
squared forward and adjoint singular-pair residuals. -/
theorem norm_sq_toEuclideanLin_blockDilation_sub_smul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜)
    (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) (μ : 𝕜) :
    ‖(blockDilation B).toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : m ⊕ n → 𝕜)) -
        μ • WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : m ⊕ n → 𝕜)‖ ^ 2 =
      ‖B.toEuclideanLin v - μ • u‖ ^ 2 + ‖Bᴴ.toEuclideanLin u - μ • v‖ ^ 2 := by
  have hsub :
      (blockDilation B).toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : m ⊕ n → 𝕜)) -
          μ • WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : m ⊕ n → 𝕜) =
        WithLp.toLp 2 (Sum.elim (B.toEuclideanLin v - μ • u).ofLp
          (Bᴴ.toEuclideanLin u - μ • v).ofLp : m ⊕ n → 𝕜) := by
    rw [toEuclideanLin_blockDilation_toLp_sumElim]
    ext k
    rcases k with i | j <;> rfl
  rw [hsub, norm_sq_toLp_sumElim]

end JordanWielandtEuclidean

/-! ### 4. Unitary Block Diagonalization and Eigenvalues of `Matrix.blockDilation` -/

section JordanWielandtSpectrum

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Given a unitary factorization `B = U * diagonal σ * Vᴴ` of a square matrix `B`, the explicit
block matrix `W = (1 / √2) • fromBlocks U U V (-V)` is unitary and conjugates `blockDilation B`
to `fromBlocks (diagonal σ) 0 0 (diagonal (-σ))`. -/
theorem unitaryGroup_blockDilation_conj_of_svd {B U V : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup n 𝕜) (σ : n → ℝ)
    (hB : B = U * diagonal (fun j : n ↦ (σ j : 𝕜)) * Vᴴ) :
    let W : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := (1 / Real.sqrt 2 : ℝ) • fromBlocks U U V (-V)
    W ∈ unitaryGroup (n ⊕ n) 𝕜 ∧
      star W * blockDilation B * W =
        fromBlocks (diagonal fun j : n ↦ (σ j : 𝕜)) 0 0 (diagonal fun j : n ↦ -(σ j : 𝕜)) := by
  intro W
  have hUstarU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hVstarV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hc_sq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    linarith
  have hhalf_two : ∀ M : Matrix n n 𝕜, (1 / 2 : ℝ) • (M + M) = M := fun M ↦ by
    rw [← two_smul ℝ M, smul_smul]; norm_num
  have hWstar : star W = (1 / Real.sqrt 2 : ℝ) • fromBlocks Uᴴ Vᴴ Uᴴ (-Vᴴ) := by
    change Wᴴ = _; simp [W, conjTranspose_smul, fromBlocks_conjTranspose]
  have hWmem : W ∈ unitaryGroup (n ⊕ n) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    change star W * W = 1
    rw [hWstar]; dsimp [W]
    rw [smul_mul_smul_comm, hc_sq, fromBlocks_multiply]
    simp only [mul_neg, neg_mul, neg_neg, hUstarU, hVstarV, add_neg_cancel,
      fromBlocks_smul, smul_zero, hhalf_two 1, fromBlocks_one]
  refine ⟨hWmem, ?_⟩
  let D : Matrix n n 𝕜 := diagonal fun j : n ↦ (σ j : 𝕜)
  have hDstar : Dᴴ = D := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [D, RCLike.conj_ofReal]
    · simp [D, diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]
  have hBstar : Bᴴ = V * D * Uᴴ := by
    rw [hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDstar, mul_assoc]
  have hBU : Bᴴ * U = V * D := by rw [hBstar, mul_assoc, hUstarU, mul_one]
  have hBV : B * V = U * D := by rw [hB, mul_assoc, hVstarV, mul_one]
  rw [hWstar]
  have hBD : blockDilation B * fromBlocks U U V (-V) =
      fromBlocks (U * D) (-(U * D)) (V * D) (V * D) := by
    simp [blockDilation_def, fromBlocks_multiply, mul_neg, hBU, hBV]
  have hMBM : fromBlocks Uᴴ Vᴴ Uᴴ (-Vᴴ) * (blockDilation B * fromBlocks U U V (-V)) =
      fromBlocks (D + D) 0 0 (-(D + D)) := by
    rw [hBD, fromBlocks_multiply]
    have hUD : Uᴴ * (U * D) = D := by rw [← mul_assoc, hUstarU, one_mul]
    have hVD : Vᴴ * (V * D) = D := by rw [← mul_assoc, hVstarV, one_mul]
    simp [mul_neg, neg_mul, hUD, hVD, neg_add_rev]
  calc
    ((1 / Real.sqrt 2 : ℝ) • fromBlocks Uᴴ Vᴴ Uᴴ (-Vᴴ)) * blockDilation B * W
      = ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) •
          (fromBlocks Uᴴ Vᴴ Uᴴ (-Vᴴ) * (blockDilation B * fromBlocks U U V (-V))) := by
        simp [W, mul_assoc, smul_smul]
    _ = (1 / 2 : ℝ) • fromBlocks (D + D) 0 0 (-(D + D)) := by rw [hc_sq, hMBM]
    _ = fromBlocks D 0 0 (-D) := by rw [fromBlocks_smul, smul_zero, smul_neg, hhalf_two D]
    _ = fromBlocks (diagonal fun j : n ↦ (σ j : 𝕜)) 0 0 (diagonal fun j : n ↦ -(σ j : 𝕜)) := by
        simp [D, ← diagonal_neg]

/-- Every square matrix `B : Matrix n n 𝕜` admits a unitary `(n ⊕ n) × (n ⊕ n)` matrix `W` that
block-diagonalizes `blockDilation B` into `diag(σ(B), -σ(B))`. -/
theorem exists_mem_unitaryGroup_blockDilation_eq (B : Matrix n n 𝕜) :
    ∃ W ∈ unitaryGroup (n ⊕ n) 𝕜,
      star W * blockDilation B * W =
        fromBlocks
          (diagonal fun j : n ↦ ((toEuclideanLin B).singularValues (Fintype.equivFin n j) : 𝕜))
          0 0
          (diagonal fun j : n ↦
            -((toEuclideanLin B).singularValues (Fintype.equivFin n j) : 𝕜)) := by
  obtain ⟨U, hU, V, hV, hB⟩ := exists_mem_unitaryGroup_eq_mul_diagonal_singularValues B
  obtain ⟨hWmem, hWconj⟩ := unitaryGroup_blockDilation_conj_of_svd hU hV
    (fun j : n ↦ (toEuclideanLin B).singularValues (Fintype.equivFin n j)) hB
  exact ⟨_, hWmem, hWconj⟩

private lemma multiset_roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → 𝕜) :
    (∏ k : ι, (X - C (f k))).roots = Multiset.map f Finset.univ.val := by
  classical
  change (Finset.univ.val.map (fun k : ι ↦ X - C (f k))).prod.roots = _
  have hmem0 : (0 : 𝕜[X]) ∉ Finset.univ.val.map (fun k : ι ↦ X - C (f k)) := by
    intro h0
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp h0
    exact X_sub_C_ne_zero (f k) hk
  rw [Polynomial.roots_multiset_prod _ hmem0]
  simp [Multiset.bind_map, Polynomial.roots_X_sub_C]

/-- Exact multiset identity between the eigenvalues of `blockDilation B` and the paired singular
values `± σ_j(B)` counted with multiplicity. -/
theorem multiset_eigenvalues_blockDilation (B : Matrix n n 𝕜) :
    Multiset.map (isHermitian_blockDilation B).eigenvalues Finset.univ.val =
      Multiset.map
        (Sum.elim (fun j : n ↦ (toEuclideanLin B).singularValues (Fintype.equivFin n j))
          (fun j : n ↦ -(toEuclideanLin B).singularValues (Fintype.equivFin n j)))
        Finset.univ.val := by
  obtain ⟨W, hW, hconj⟩ := exists_mem_unitaryGroup_blockDilation_eq B
  let σ : n → ℝ := fun j ↦ (toEuclideanLin B).singularValues (Fintype.equivFin n j)
  let d : n ⊕ n → ℝ := Sum.elim σ (fun j ↦ -σ j)
  have hWmul : W * star W = 1 := mem_unitaryGroup_iff.mp hW
  have hchar : (blockDilation B).charpoly = (star W * blockDilation B * W).charpoly := by
    calc
      (blockDilation B).charpoly = (blockDilation B * (W * star W)).charpoly := by
        rw [hWmul, mul_one]
      _ = (star W * blockDilation B * W).charpoly := by
        rw [← mul_assoc, Matrix.charpoly_mul_comm, mul_assoc]
  have hdiag :
      fromBlocks (diagonal fun j : n ↦ (σ j : 𝕜)) 0 0 (diagonal fun j : n ↦ -(σ j : 𝕜)) =
        diagonal (fun k : n ⊕ n ↦ (d k : 𝕜)) := by
    rw [fromBlocks_diagonal]; congr 1; ext k; rcases k with i | i <;> simp [d]
  have hchar_eq :
      ∏ k : n ⊕ n, (X - C ((isHermitian_blockDilation B).eigenvalues k : 𝕜)) =
        ∏ k : n ⊕ n, (X - C (d k : 𝕜)) := by
    rw [← (isHermitian_blockDilation B).charpoly_eq, hchar, hconj, hdiag, charpoly_diagonal]
  have hroots :
      Multiset.map (RCLike.ofReal (K := 𝕜) ∘ (isHermitian_blockDilation B).eigenvalues)
        Finset.univ.val = Multiset.map (RCLike.ofReal (K := 𝕜) ∘ d) Finset.univ.val := by
    change Multiset.map (fun k : n ⊕ n ↦ ((isHermitian_blockDilation B).eigenvalues k : 𝕜))
        Finset.univ.val = Multiset.map (fun k : n ⊕ n ↦ (d k : 𝕜)) Finset.univ.val
    rw [← multiset_roots_prod_X_sub_C (𝕜 := 𝕜), ← multiset_roots_prod_X_sub_C (𝕜 := 𝕜),
      hchar_eq]
  rw [← Multiset.map_map (RCLike.ofReal (K := 𝕜)) (isHermitian_blockDilation B).eigenvalues,
    ← Multiset.map_map (RCLike.ofReal (K := 𝕜)) d] at hroots
  exact Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜)) hroots

/-- Every eigenvalue of `blockDilation B` equals `± (toEuclideanLin B).singularValues j` for some
`j : Fin (Fintype.card n)`. -/
theorem blockDilation_eigenvalues_mem_pm_singularValues (B : Matrix n n 𝕜) (k : n ⊕ n) :
    ∃ j : Fin (Fintype.card n),
      (isHermitian_blockDilation B).eigenvalues k = (toEuclideanLin B).singularValues j ∨
        (isHermitian_blockDilation B).eigenvalues k = -(toEuclideanLin B).singularValues j := by
  have hmem : (isHermitian_blockDilation B).eigenvalues k ∈
      Multiset.map (isHermitian_blockDilation B).eigenvalues Finset.univ.val :=
    Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [multiset_eigenvalues_blockDilation B] at hmem
  obtain ⟨m, _, hm⟩ := Multiset.mem_map.mp hmem
  rcases m with i | i
  · exact ⟨Fintype.equivFin n i, Or.inl hm.symm⟩
  · exact ⟨Fintype.equivFin n i, Or.inr hm.symm⟩

/-- Every singular value `(toEuclideanLin B).singularValues j` (`j : Fin (Fintype.card n)`) lies
in the eigenvalue range of `blockDilation B`. -/
theorem singularValues_mem_range_blockDilation_eigenvalues (B : Matrix n n 𝕜)
    (j : Fin (Fintype.card n)) :
    (toEuclideanLin B).singularValues j ∈
      Set.range (isHermitian_blockDilation B).eigenvalues := by
  let i : n := (Fintype.equivFin n).symm j
  have hmem : (toEuclideanLin B).singularValues j ∈
      Multiset.map (isHermitian_blockDilation B).eigenvalues Finset.univ.val := by
    rw [multiset_eigenvalues_blockDilation B]
    exact Multiset.mem_map.mpr ⟨Sum.inl i, Finset.mem_univ _, by simp [i]⟩
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
  exact ⟨k, hk⟩

/-- Every negated singular value `-(toEuclideanLin B).singularValues j` lies in the eigenvalue
range of `blockDilation B`. -/
theorem neg_singularValues_mem_range_blockDilation_eigenvalues (B : Matrix n n 𝕜)
    (j : Fin (Fintype.card n)) :
    -(toEuclideanLin B).singularValues j ∈
      Set.range (isHermitian_blockDilation B).eigenvalues := by
  let i : n := (Fintype.equivFin n).symm j
  have hmem : -(toEuclideanLin B).singularValues j ∈
      Multiset.map (isHermitian_blockDilation B).eigenvalues Finset.univ.val := by
    rw [multiset_eigenvalues_blockDilation B]
    exact Multiset.mem_map.mpr ⟨Sum.inr i, Finset.mem_univ _, by simp [i]⟩
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
  exact ⟨k, hk⟩

/-- A real number `μ` belongs to the eigenvalue range of `blockDilation B` if and only if
`μ = ± (toEuclideanLin B).singularValues j` for some `j : Fin (Fintype.card n)`. -/
theorem mem_range_blockDilation_eigenvalues_iff (B : Matrix n n 𝕜) {μ : ℝ} :
    μ ∈ Set.range (isHermitian_blockDilation B).eigenvalues ↔
      ∃ j : Fin (Fintype.card n),
        μ = (toEuclideanLin B).singularValues j ∨ μ = -(toEuclideanLin B).singularValues j := by
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ blockDilation_eigenvalues_mem_pm_singularValues B k,
    fun ⟨j, hj⟩ ↦ hj.elim (fun h ↦ h ▸ singularValues_mem_range_blockDilation_eigenvalues B j)
      (fun h ↦ h ▸ neg_singularValues_mem_range_blockDilation_eigenvalues B j)⟩

end JordanWielandtSpectrum

/-! ### 5. Singular-Pair Residual Bound -/

section SingularResidual

/-- **Singular-pair residual bound**: for any square matrix `B : Matrix n n 𝕜`, unit Euclidean
vectors `u, v`, and nonnegative scalar `σ ≥ 0`, `B` has a singular value within distance
`(1 / √2) * √(‖Bᴴ u - σ v‖² + ‖B v - σ u‖²)` of `σ`. -/
theorem exists_singularValues_abs_sub_le_of_residual {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) {u v : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ j : Fin (Fintype.card n), |(toEuclideanLin B).singularValues j - σ| ≤
      (1 / Real.sqrt 2) * Real.sqrt
        (‖Bᴴ.toEuclideanLin u - (σ : 𝕜) • v‖ ^ 2 + ‖B.toEuclideanLin v - (σ : 𝕜) • u‖ ^ 2) := by
  let z : EuclideanSpace 𝕜 (n ⊕ n) := WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp : n ⊕ n → 𝕜)
  have hz_sq : ‖z‖ ^ 2 = 2 := by rw [norm_sq_toLp_sumElim, hu, hv]; norm_num
  have hz_norm : ‖z‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg z), hz_sq]
  have hz_ne : z ≠ 0 := by rw [← norm_pos_iff, hz_norm]; exact Real.sqrt_pos.mpr (by norm_num)
  let R : ℝ :=
    Real.sqrt (‖Bᴴ.toEuclideanLin u - (σ : 𝕜) • v‖ ^ 2 + ‖B.toEuclideanLin v - (σ : 𝕜) • u‖ ^ 2)
  let ε : ℝ := (1 / Real.sqrt 2) * R
  have hres_norm : ‖(blockDilation B).toEuclideanLin z - (σ : 𝕜) • z‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toEuclideanLin_blockDilation_sub_smul, add_comm]
  have hres_le : ‖(blockDilation B).toEuclideanLin z - (σ : 𝕜) • z‖ ≤ ε * ‖z‖ := by
    rw [hres_norm, hz_norm]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact (by dsimp [ε]; field_simp [hsqrt2_ne] : ε * Real.sqrt 2 = R).symm.le
  obtain ⟨k, hk⟩ :=
    (isHermitian_blockDilation B).exists_eigenvalues_abs_sub_le_of_norm_sub_le hz_ne hres_le
  obtain ⟨j, hjk | hjk⟩ := blockDilation_eigenvalues_mem_pm_singularValues B k
  · exact ⟨j, hjk ▸ hk⟩
  · refine ⟨j, ?_⟩
    have hs : 0 ≤ (toEuclideanLin B).singularValues j :=
      (toEuclideanLin B).singularValues_nonneg j
    have hneg_abs : |-(toEuclideanLin B).singularValues j - σ| =
        (toEuclideanLin B).singularValues j + σ := by
      rw [show -(toEuclideanLin B).singularValues j - σ =
        -((toEuclideanLin B).singularValues j + σ) by ring, abs_neg,
        abs_of_nonneg (add_nonneg hs hσ)]
    have habs : |(toEuclideanLin B).singularValues j - σ| ≤
        |-(toEuclideanLin B).singularValues j - σ| := by
      rw [abs_le, hneg_abs]; constructor <;> linarith
    exact habs.trans (hjk ▸ hk)

/-- Specialization of `Matrix.exists_singularValues_abs_sub_le_of_residual` to `Fin n`-indexed
square matrices. -/
theorem exists_fin_singularValues_abs_sub_le_of_residual {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜) {u v : EuclideanSpace 𝕜 (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ j : Fin n, |(toEuclideanLin B).singularValues j - σ| ≤
      (1 / Real.sqrt 2) * Real.sqrt
        (‖Bᴴ.toEuclideanLin u - (σ : 𝕜) • v‖ ^ 2 + ‖B.toEuclideanLin v - (σ : 𝕜) • u‖ ^ 2) := by
  obtain ⟨j, hj⟩ := exists_singularValues_abs_sub_le_of_residual B hu hv hσ
  exact ⟨Fin.cast (Fintype.card_fin n) j, by simpa using hj⟩

end SingularResidual

/-! ### 6. Sharpness and Non-Hermitian Necessity Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `2 × 2` non-Hermitian matrix `B` on `Fin 2` with singular values `3` and `1` and unit
vectors `u, v` at trial value `σ = 2` for which the singular-pair residual bound holds with exact
equality (`min_j |σ_j(B) - σ| = 1 = (1 / √2) * √(‖Bᴴ u - σ v‖² + ‖B v - σ u‖²)`). -/
theorem exists_singularValues_residual_sharpness_fin_two :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (u v : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
      ¬ B.IsHermitian ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ 0 ≤ σ ∧
        (1 / Real.sqrt 2) * Real.sqrt
          (‖Bᴴ.toEuclideanLin u - σ • v‖ ^ 2 + ‖B.toEuclideanLin v - σ • u‖ ^ 2) = 1 ∧
        (∀ j : Fin 2, |(toEuclideanLin B).singularValues j - σ| = 1) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then 1 else 0
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu1 : ‖u‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg u)]; simp [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hv1 : ‖v‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v)]; simp [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine ⟨B, u, v, 2, ?_, hu1, hv1, by norm_num, ?_, ?_⟩
  · intro hH
    have h10 : B 1 0 = B 0 1 := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hH.eq 0) 1
    norm_num [B] at h10
  · have hBv : B.toEuclideanLin v - (2 : ℝ) • u = u := by
      ext i
      fin_cases i <;>
        norm_num [B, u, v, toLpLin_apply, mulVec_eq_sum, Fin.sum_univ_two, Function.swap]
    have hBtu : Bᴴ.toEuclideanLin u - (2 : ℝ) • v = v := by
      ext i
      fin_cases i <;>
        norm_num [B, u, v, toLpLin_apply, mulVec_eq_sum, Fin.sum_univ_two, Function.swap]
    rw [hBtu, hBv, hv1, hu1, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  · let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖B.toEuclideanLin x‖ = ‖D.toEuclideanLin x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [B, D, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toLpLin_apply, mulVec, dotProduct]
      ring
    have hsv_eq : (toEuclideanLin B).singularValues = (toEuclideanLin D).singularValues :=
      LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq
    let b₀ := EuclideanSpace.basisFun (Fin 2) ℝ
    let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have hπ : Antitone (fun k : Fin 2 ↦ ‖(![(1 : ℝ), 3] : Fin 2 → ℝ) (π k)‖) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · simp [π]
      · exact absurd hab (by decide)
      · exact le_rfl
    intro j
    rw [hsv_eq, toEuclideanLin_eq_toLin_orthonormal,
      Matrix.singularValues_toLin_diagonal b₀ ![(1 : ℝ), 3] π hπ j]
    fin_cases j <;> norm_num [π]

/-- Concrete `2 × 2` non-Hermitian Jordan-block matrix `A` on `Fin 2` demonstrating that
Hermiticity cannot be dropped in Parlett's residual bound: `A.charpoly = X ^ 2` splits over `ℝ`
with unique eigenvalue `0`, and `‖A x - 1 • x‖ ≤ (1 / 2) * ‖x‖` holds for a nonzero vector `x`,
yet every root `r` of `A.charpoly` satisfies `|r - 1| = 1 > 1 / 2`. -/
theorem exists_nonHermitian_parlett_counterexample_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) (μ ε : ℝ),
      ¬ A.IsHermitian ∧ x ≠ 0 ∧ A.charpoly.Splits ∧
        ‖A.toEuclideanLin x - μ • x‖ ≤ ε * ‖x‖ ∧ ∀ r : ℝ, A.charpoly.IsRoot r → ε < |r - μ| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hchar : A.charpoly = X ^ 2 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]; simp [A]
  refine ⟨A, x, 1, 1 / 2, ?_, ?_, hchar ▸ Splits.pow Splits.X 2, ?_, ?_⟩
  · intro hH
    have h10 : A 1 0 = A 0 1 := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hH.eq 0) 1
    norm_num [A] at h10
  · intro hx0; have h1 : (x : Fin 2 → ℝ) 1 = 0 := by simp [hx0]
    norm_num [x] at h1
  · have hAx : A.toEuclideanLin x - (1 : ℝ) • x = WithLp.toLp 2 ![0, -1] := by
      ext i
      fin_cases i <;>
        simp [A, x, toLpLin_apply, mulVec_eq_sum, Fin.sum_univ_two, Function.swap]
    have hres_sq : ‖A.toEuclideanLin x - (1 : ℝ) • x‖ ^ 2 = 1 := by
      rw [hAx]; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx_sq : ‖x‖ ^ 2 = 5 := by simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hsq_le : ‖A.toEuclideanLin x - (1 : ℝ) • x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      rw [hres_sq, mul_pow, hx_sq]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp hsq_le
  · intro r hr
    rw [hchar, IsRoot.def, eval_pow, eval_X, sq_eq_zero_iff] at hr
    rw [hr]; norm_num

end Witnesses

end Matrix
