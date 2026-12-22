module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Right Unitary Procrustes Distance and Factored Matrix Distance Bounds

Universe-polymorphic `[RCLike 𝕜]` theory of right-action unitary Procrustes distance and low-rank
matrix factorization geometry in `namespace PaperLib.Matrix`, extending
`PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic` and `PaperLib.Analysis.OperatorSpace.Defs`:

1. **Matrix norm and singular-value bridges over `[RCLike 𝕜]`**:
   - Identification of `Matrix.l2OpNorm` with the largest singular value
     (`PaperLib.Matrix.l2OpNorm_eq_singularValues_zero`) and the C\*-identity
     `PaperLib.Matrix.l2OpNorm_mul_conjTranspose_self`.
   - Frobenius–operator norm submultiplicativity (`PaperLib.Matrix.frobenius_mul_le_l2OpNorm_mul`,
     `PaperLib.Matrix.frobenius_mul_le_mul_l2OpNorm`) and Weyl singular-value perturbation under
     the Frobenius norm (`PaperLib.Matrix.abs_singularValues_sub_le_frobenius`).
   - Singular values of Gram products (`PaperLib.Matrix.singularValues_mul_conjTranspose`),
     nonnegativity of the real trace of products of positive semidefinite matrices
     (`PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef`), and lower bounding `‖X * Dᴴ‖ ^ 2` by
     the smallest singular value of `X * Xᴴ`
     (`PaperLib.Matrix.singularValues_min_sq_mul_frobenius_sq_le`).
2. **Right unitary Procrustes distance**:
   - Closed-form minimum distance `PaperLib.Matrix.rightProcrustesDist` over
     `Matrix.unitaryGroup r 𝕜` (`PaperLib.Matrix.isLeast_frobenius_sub_mul_unitary_sq`,
     `PaperLib.Matrix.isLeast_frobenius_sub_mul_unitary`), symmetry, unitary invariance, and
     attainment by a unitary alignment `R` making `(V * R)ᴴ * W` positive semidefinite
     (`PaperLib.Matrix.exists_unitary_posSemidef_conjTranspose_mul`).
3. **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht factor-distance inequality**:
   - `PaperLib.Matrix.tu_factor_distance_sq_le`: for any `W, V : Matrix m r 𝕜`,
     `2 * (√2 - 1) * (V * Vᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) *
       rightProcrustesDist W V ^ 2 ≤ ‖W * Wᴴ - V * Vᴴ‖ ^ 2`.
   - Private exact-equality sharpness check on `Matrix (Fin 2) (Fin 1) ℂ`.

## Main declarations

- `PaperLib.Matrix.l2OpNorm_eq_singularValues_zero`,
  `PaperLib.Matrix.l2OpNorm_mul_conjTranspose_self`, `PaperLib.Matrix.l2OpNorm_le_frobenius`,
  `PaperLib.Matrix.frobenius_conjTranspose`, `PaperLib.Matrix.frobenius_mul_le_l2OpNorm_mul`,
  `PaperLib.Matrix.frobenius_mul_le_mul_l2OpNorm`,
  `PaperLib.Matrix.abs_singularValues_sub_le_l2OpNorm`,
  `PaperLib.Matrix.abs_singularValues_sub_le_frobenius`.
- `PaperLib.Matrix.re_trace_mul_nonneg_of_posSemidef`,
  `PaperLib.Matrix.singularValues_mul_conjTranspose`,
  `PaperLib.Matrix.singularValues_min_sq_mul_frobenius_sq_le`.
- `PaperLib.Matrix.rightProcrustesDist`, `PaperLib.Matrix.rightProcrustesDist_def`,
  `PaperLib.Matrix.rightProcrustesDist_nonneg`, `PaperLib.Matrix.rightProcrustesDist_self`,
  `PaperLib.Matrix.rightProcrustesDist_le_frobenius_sub_mul`,
  `PaperLib.Matrix.exists_unitary_posSemidef_conjTranspose_mul`,
  `PaperLib.Matrix.isLeast_frobenius_sub_mul_unitary_sq`,
  `PaperLib.Matrix.isLeast_frobenius_sub_mul_unitary`.
- `PaperLib.Matrix.tu_factor_distance_sq_le`.

## References

* Junhyung Lyle Kim, George Kollias, Amir Kalev, Ken X. Wei, Anastasios Kyrillidis, *Fast
  quantum state reconstruction via accelerated non-convex programming*, arXiv:2104.07006 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Matrix Norm, Trace, and Singular-Value Bridges over `[RCLike 𝕜]` -/

section NormSingularBridges

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p : Type*} [RCLike 𝕜]

/-- The Euclidean operator norm `Matrix.l2OpNorm A` equals the leading singular value
`A.toEuclideanLin.singularValues 0`. -/
theorem l2OpNorm_eq_singularValues_zero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    l2OpNorm A = A.toEuclideanLin.singularValues 0 := by
  rw [l2OpNorm_def]
  exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin

/-- The C\*-identity for `Matrix.l2OpNorm`: `l2OpNorm (A * Aᴴ) = l2OpNorm A ^ 2`. -/
theorem l2OpNorm_mul_conjTranspose_self [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    l2OpNorm (A * Aᴴ) = l2OpNorm A ^ 2 := by
  have h : l2OpNorm ((Aᴴ)ᴴ * Aᴴ) = l2OpNorm Aᴴ * l2OpNorm Aᴴ := by
    open scoped Matrix.Norms.L2Operator in
    exact Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose, l2OpNorm_conjTranspose] at h
  rw [sq, h]

/-- The Euclidean operator norm is bounded above by the Frobenius norm. -/
theorem l2OpNorm_le_frobenius [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    l2OpNorm A ≤ ‖A‖ := by
  rw [l2OpNorm_def]
  exact Matrix.l2_opNorm_le_frobeniusNorm A

/-- Frobenius norm is preserved by conjugate transposition. -/
theorem frobenius_conjTranspose [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖Aᴴ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, conjTranspose_conjTranspose,
    trace_mul_comm]

/-- Squared Frobenius norm as the sum of squared Euclidean norms of the columns of `A`. -/
private theorem frobenius_norm_sq_eq_sum_col_sq [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ j : n, ‖(WithLp.toLp 2 fun i : m ↦ A i j : EuclideanSpace 𝕜 m)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- Left Frobenius–operator submultiplicativity: `‖A * B‖ ≤ l2OpNorm A * ‖B‖`. -/
theorem frobenius_mul_le_l2OpNorm_mul [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ l2OpNorm A * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (l2OpNorm A * ‖B‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_col_sq (A * B), mul_pow, frobenius_norm_sq_eq_sum_col_sq B,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let colB : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun k ↦ B k j
    have hcol : (WithLp.toLp 2 fun i : m ↦ (A * B) i j : EuclideanSpace 𝕜 m) =
        toEuclideanRectCLM A colB := by
      ext i
      simp [colB, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol]
    have hle : ‖toEuclideanRectCLM A colB‖ ≤ l2OpNorm A * ‖colB‖ := by
      rw [l2OpNorm_def]
      exact (toEuclideanRectCLM A).le_opNorm colB
    have hsq' : ‖toEuclideanRectCLM A colB‖ ^ 2 ≤ (l2OpNorm A * ‖colB‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa only [mul_pow] using hsq'
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (l2OpNorm_nonneg A) (norm_nonneg B))).mp hsq

/-- Right Frobenius–operator submultiplicativity: `‖A * B‖ ≤ ‖A‖ * l2OpNorm B`. -/
theorem frobenius_mul_le_mul_l2OpNorm [Fintype m] [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * l2OpNorm B := by
  classical
  calc
    ‖A * B‖ = ‖(A * B)ᴴ‖ := (frobenius_conjTranspose _).symm
    _ = ‖Bᴴ * Aᴴ‖ := by rw [conjTranspose_mul]
    _ ≤ l2OpNorm Bᴴ * ‖Aᴴ‖ := frobenius_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = ‖A‖ * l2OpNorm B := by rw [l2OpNorm_conjTranspose, frobenius_conjTranspose, mul_comm]

/-- Weyl's perturbation inequality for matrix singular values under the Euclidean operator norm. -/
theorem abs_singularValues_sub_le_l2OpNorm [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) (k : ℕ) :
    |A.toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤
      l2OpNorm (A - B) := by
  rw [l2OpNorm_def]
  simpa [map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le A.toEuclideanLin B.toEuclideanLin k

/-- Weyl's perturbation inequality for matrix singular values under the Frobenius norm. -/
theorem abs_singularValues_sub_le_frobenius [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) (k : ℕ) :
    |A.toEuclideanLin.singularValues k - B.toEuclideanLin.singularValues k| ≤ ‖A - B‖ :=
  (abs_singularValues_sub_le_l2OpNorm A B k).trans (l2OpNorm_le_frobenius (A - B))

/-- The real part of the trace of the product of two positive semidefinite matrices over
`[RCLike 𝕜]` is nonnegative. -/
theorem re_trace_mul_nonneg_of_posSemidef [Fintype n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  obtain ⟨X, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨Y, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  have htr : (Xᴴ * X * (Yᴴ * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Y,
      trace_mul_comm Y, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [htr, ← frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
  exact sq_nonneg _

/-- The `k`-th singular value of `V * Vᴴ` equals the square of the `k`-th singular value of `V`. -/
theorem singularValues_mul_conjTranspose [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n 𝕜) (k : ℕ) :
    (V * Vᴴ).toEuclideanLin.singularValues k = V.toEuclideanLin.singularValues k ^ 2 := by
  by_cases hk : k < Fintype.card m
  · have hpos : (V * Vᴴ).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ
    have h1 := Matrix.singularValues_toEuclideanLin_of_posSemidef hpos ⟨k, hk⟩
    have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m :=
      finrank_euclideanSpace
    have h2 := LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      V.toEuclideanLin hm hk
    have hcomp : V.toEuclideanLin ∘ₗ LinearMap.adjoint V.toEuclideanLin =
        (V * Vᴴ).toEuclideanLin := by
      have hadj : LinearMap.adjoint V.toEuclideanLin = Vᴴ.toEuclideanLin :=
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint V).symm
      rw [hadj]
      ext x i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hsym_eq : hpos.isHermitian.eigenvalues₀ ⟨k, hk⟩ =
        V.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues hm ⟨k, hk⟩ := by
      have hsym : (V * Vᴴ).toEuclideanLin.IsSymmetric :=
        isSymmetric_toEuclideanLin_iff.mpr hpos.isHermitian
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hcomp.symm
        hsym V.toEuclideanLin.isSymmetric_self_comp_adjoint hm
      exact congrFun hcongr ⟨k, hk⟩
    rw [h1, h2, hsym_eq]
  · push Not at hk
    have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) ≤ k := by
      simpa [finrank_euclideanSpace] using hk
    rw [LinearMap.singularValues_of_finrank_le _ hm,
      LinearMap.singularValues_of_finrank_le_right _ hm, zero_pow two_ne_zero]

/-- Lower bound on `‖X * Dᴴ‖ ^ 2` via the smallest singular value of `X * Xᴴ`:
for `X, D : Matrix m n 𝕜`,
`(X * Xᴴ).toEuclideanLin.singularValues (Fintype.card n - 1) * ‖D‖ ^ 2 ≤ ‖X * Dᴴ‖ ^ 2`. -/
theorem singularValues_min_sq_mul_frobenius_sq_le [Fintype m] [DecidableEq m]
    [Fintype n] (X D : Matrix m n 𝕜) :
    (X * Xᴴ).toEuclideanLin.singularValues (Fintype.card n - 1) * ‖D‖ ^ 2 ≤ ‖X * Dᴴ‖ ^ 2 := by
  classical
  rw [singularValues_mul_conjTranspose, ← frobenius_conjTranspose D,
    frobenius_norm_sq_eq_sum_col_sq (X * Dᴴ), frobenius_norm_sq_eq_sum_col_sq Dᴴ, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let colD : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun k ↦ Dᴴ k j
  have hcol : (WithLp.toLp 2 fun i : m ↦ (X * Dᴴ) i j : EuclideanSpace 𝕜 m) =
      X.toEuclideanLin colD := by
    ext i
    simp [colD, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  have hmem : colD ∈ X.toEuclideanLin.rightSingularBasis.spanIndices
      {i | (i : ℕ) ≤ Fintype.card n - 1} := by
    have hset : {i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) |
        (i : ℕ) ≤ Fintype.card n - 1} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hi : (i : ℕ) < Fintype.card n := by
        simpa [finrank_euclideanSpace] using i.isLt
      omega
    rw [hset, OrthonormalBasis.spanIndices_eq_span, Set.image_univ,
      ← OrthonormalBasis.coe_toBasis, X.toEuclideanLin.rightSingularBasis.toBasis.span_eq]
    trivial
  have hle := LinearMap.singularValues_mul_norm_le_norm_apply X.toEuclideanLin hmem
  have hsq : (X.toEuclideanLin.singularValues (Fintype.card n - 1) * ‖colD‖) ^ 2 ≤
      ‖X.toEuclideanLin colD‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (LinearMap.singularValues_nonneg _ _) (norm_nonneg _)) hle 2
  simpa only [mul_pow] using hsq

end NormSingularBridges

/-! ### 2. Right Unitary Procrustes Distance -/

section RightUnitaryProcrustes

open scoped Matrix.Norms.Frobenius

variable {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m] [Fintype r] [DecidableEq r]

/-- The right unitary Procrustes distance `min_{R ∈ U(r)} ‖W - V * R‖_F`, given in closed form by
`√(‖W‖_F ^ 2 + ‖V‖_F ^ 2 - 2 * schattenNorm 1 (Vᴴ * W))`. -/
@[expose]
def rightProcrustesDist (W V : Matrix m r 𝕜) : ℝ :=
  Real.sqrt (‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W))

/-- Definitional unfolding of `PaperLib.Matrix.rightProcrustesDist`. -/
theorem rightProcrustesDist_def (W V : Matrix m r 𝕜) :
    rightProcrustesDist W V = Real.sqrt (‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W)) := rfl

/-- `PaperLib.Matrix.rightProcrustesDist` is nonnegative. -/
@[simp]
theorem rightProcrustesDist_nonneg (W V : Matrix m r 𝕜) :
    0 ≤ rightProcrustesDist W V :=
  Real.sqrt_nonneg _

/-- For any unitary matrix `R ∈ unitaryGroup r 𝕜`,
`‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W) ≤ ‖W - V * R‖ ^ 2`. -/
theorem frobenius_sub_mul_unitary_sq_ge (W V : Matrix m r 𝕜) (R : unitaryGroup r 𝕜) :
    ‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W) ≤
      ‖W - V * (R : Matrix r r 𝕜)‖ ^ 2 := by
  have hR : (R : Matrix r r 𝕜) * (R : Matrix r r 𝕜)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp R.property
  rw [frobenius_sub_mul_unitary_sq_eq W V hR]
  have htr : RCLike.re (Wᴴ * V * (R : Matrix r r 𝕜)).trace ≤ schattenNorm 1 (Vᴴ * W) := by
    have hconj : (Vᴴ * W)ᴴ = Wᴴ * V := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← hconj]
    exact re_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary (Vᴴ * W) R
  linarith

/-- There exists a unitary matrix `R ∈ unitaryGroup r 𝕜` such that `(V * R)ᴴ * W` is positive
semidefinite and `‖W - V * R‖ ^ 2 = ‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W)`. -/
theorem exists_unitary_posSemidef_conjTranspose_mul_sq (W V : Matrix m r 𝕜) :
    ∃ R : unitaryGroup r 𝕜,
      ((V * (R : Matrix r r 𝕜))ᴴ * W).PosSemidef ∧
        ‖W - V * (R : Matrix r r 𝕜)‖ ^ 2 =
          ‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W) := by
  obtain ⟨P, Q, σ, hσ, hSVD⟩ := exists_unitary_svd (Vᴴ * W)
  refine ⟨P * star Q, ?_, ?_⟩
  · have hP : (P : Matrix r r 𝕜)ᴴ * (P : Matrix r r 𝕜) = 1 :=
      mem_unitaryGroup_iff'.mp P.property
    have hQstar : ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) = (Q : Matrix r r 𝕜)ᴴ := rfl
    have hprod : (V * ((P * star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜))ᴴ * W =
        (Q : Matrix r r 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (Q : Matrix r r 𝕜)ᴴ := by
      rw [Submonoid.coe_mul, hQstar, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, hSVD]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P : Matrix r r 𝕜)ᴴ (P : Matrix r r 𝕜), hP, Matrix.one_mul]
    rw [hprod]
    have hdiag : (diagonal (fun i ↦ (σ i : 𝕜))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact RCLike.ofReal_nonneg.mpr (hσ i)
    exact hdiag.mul_mul_conjTranspose_same (Q : Matrix r r 𝕜)
  · have hR : ((P * star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) *
        ((P * star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp (P * star Q).property
    rw [frobenius_sub_mul_unitary_sq_eq W V hR]
    have hconj : Wᴴ * V = (Vᴴ * W)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hconj, re_trace_conjTranspose_mul_eq_schattenNorm_one_of_svd hσ hSVD]

/-- Nonnegativity of the radicand `‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W)`. -/
theorem two_mul_schattenNorm_one_conjTranspose_mul_le_sq_add_sq (W V : Matrix m r 𝕜) :
    2 * schattenNorm 1 (Vᴴ * W) ≤ ‖W‖ ^ 2 + ‖V‖ ^ 2 := by
  obtain ⟨R, _, hEq⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq W V
  have h0 : 0 ≤ ‖W - V * (R : Matrix r r 𝕜)‖ ^ 2 := sq_nonneg _
  linarith

/-- Squared closed-form identity for `Matrix.rightProcrustesDist`. -/
theorem rightProcrustesDist_sq (W V : Matrix m r 𝕜) :
    rightProcrustesDist W V ^ 2 = ‖W‖ ^ 2 + ‖V‖ ^ 2 - 2 * schattenNorm 1 (Vᴴ * W) :=
  Real.sq_sqrt (sub_nonneg.mpr (two_mul_schattenNorm_one_conjTranspose_mul_le_sq_add_sq W V))

/-- **Right unitary Procrustes attainment with PSD alignment**: there exists `R ∈ unitaryGroup r 𝕜`
such that `(V * R)ᴴ * W` is positive semidefinite and `‖W - V * R‖ = rightProcrustesDist W V`. -/
theorem exists_unitary_posSemidef_conjTranspose_mul (W V : Matrix m r 𝕜) :
    ∃ R : unitaryGroup r 𝕜,
      ((V * (R : Matrix r r 𝕜))ᴴ * W).PosSemidef ∧
        ‖W - V * (R : Matrix r r 𝕜)‖ = rightProcrustesDist W V := by
  obtain ⟨R, hpsd, hsq⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq W V
  refine ⟨R, hpsd, ?_⟩
  rw [rightProcrustesDist_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Upper bound: `rightProcrustesDist W V ≤ ‖W - V * R‖` for every `R ∈ unitaryGroup r 𝕜`. -/
theorem rightProcrustesDist_le_frobenius_sub_mul (W V : Matrix m r 𝕜) (R : unitaryGroup r 𝕜) :
    rightProcrustesDist W V ≤ ‖W - V * (R : Matrix r r 𝕜)‖ := by
  refine (sq_le_sq₀ (rightProcrustesDist_nonneg W V) (norm_nonneg _)).mp ?_
  rw [rightProcrustesDist_sq]
  exact frobenius_sub_mul_unitary_sq_ge W V R

/-- `rightProcrustesDist W V ^ 2` is the exact minimum of `‖W - V * R‖ ^ 2` over
`R ∈ unitaryGroup r 𝕜`. -/
theorem isLeast_frobenius_sub_mul_unitary_sq (W V : Matrix m r 𝕜) :
    IsLeast
      ((fun R : Matrix r r 𝕜 ↦ ‖W - V * R‖ ^ 2) '' (unitaryGroup r 𝕜 : Set (Matrix r r 𝕜)))
      (rightProcrustesDist W V ^ 2) := by
  constructor
  · obtain ⟨R, _, hsq⟩ := exists_unitary_posSemidef_conjTranspose_mul_sq W V
    exact ⟨(R : Matrix r r 𝕜), R.property, by dsimp only; rw [hsq, rightProcrustesDist_sq]⟩
  · rintro _ ⟨R, hR, rfl⟩
    rw [rightProcrustesDist_sq]
    exact frobenius_sub_mul_unitary_sq_ge W V ⟨R, hR⟩

/-- `rightProcrustesDist W V` is the exact minimum of `‖W - V * R‖` over `R ∈ unitaryGroup r 𝕜`. -/
theorem isLeast_frobenius_sub_mul_unitary (W V : Matrix m r 𝕜) :
    IsLeast
      ((fun R : Matrix r r 𝕜 ↦ ‖W - V * R‖) '' (unitaryGroup r 𝕜 : Set (Matrix r r 𝕜)))
      (rightProcrustesDist W V) := by
  constructor
  · obtain ⟨R, _, hEq⟩ := exists_unitary_posSemidef_conjTranspose_mul W V
    exact ⟨(R : Matrix r r 𝕜), R.property, hEq⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact rightProcrustesDist_le_frobenius_sub_mul W V ⟨R, hR⟩

/-- Self-distance vanishes: `rightProcrustesDist V V = 0`. -/
@[simp]
theorem rightProcrustesDist_self (V : Matrix m r 𝕜) :
    rightProcrustesDist V V = 0 := by
  refine le_antisymm ?_ (rightProcrustesDist_nonneg V V)
  have h := rightProcrustesDist_le_frobenius_sub_mul V V (1 : unitaryGroup r 𝕜)
  simpa using h

/-- Right unitary invariance in the second argument. -/
theorem rightProcrustesDist_mul_unitary_right (W V : Matrix m r 𝕜) (Q : unitaryGroup r 𝕜) :
    rightProcrustesDist W (V * (Q : Matrix r r 𝕜)) = rightProcrustesDist W V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨R, _, hR⟩ := exists_unitary_posSemidef_conjTranspose_mul W V
    have hle := rightProcrustesDist_le_frobenius_sub_mul W (V * (Q : Matrix r r 𝕜)) (star Q * R)
    have hQ : (Q : Matrix r r 𝕜) * (Q : Matrix r r 𝕜)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp Q.property
    have hQstar : ((star Q : unitaryGroup r 𝕜) : Matrix r r 𝕜) = (Q : Matrix r r 𝕜)ᴴ := rfl
    have hmul : V * (Q : Matrix r r 𝕜) * ((star Q * R : unitaryGroup r 𝕜) : Matrix r r 𝕜) =
        V * (R : Matrix r r 𝕜) := by
      rw [Submonoid.coe_mul, hQstar, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Q : Matrix r r 𝕜) (Q : Matrix r r 𝕜)ᴴ, hQ, Matrix.one_mul]
    rwa [hmul, hR] at hle
  · obtain ⟨R, _, hR⟩ := exists_unitary_posSemidef_conjTranspose_mul W (V * (Q : Matrix r r 𝕜))
    have hle := rightProcrustesDist_le_frobenius_sub_mul W V (Q * R)
    have hmul : V * ((Q * R : unitaryGroup r 𝕜) : Matrix r r 𝕜) =
        V * (Q : Matrix r r 𝕜) * (R : Matrix r r 𝕜) := by
      rw [Submonoid.coe_mul, Matrix.mul_assoc]
    rw [hmul, hR] at hle
    exact hle

/-- Symmetry of `Matrix.rightProcrustesDist`. -/
theorem rightProcrustesDist_symm (W V : Matrix m r 𝕜) :
    rightProcrustesDist W V = rightProcrustesDist V W := by
  rw [rightProcrustesDist_def, rightProcrustesDist_def, add_comm (‖W‖ ^ 2)]
  have hsch : schattenNorm 1 (Vᴴ * W) = schattenNorm 1 (Wᴴ * V) := by
    rw [← schattenNorm_conjTranspose (by norm_num : (0 : ℝ) < 1) (Vᴴ * W),
      conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hsch]

end RightUnitaryProcrustes

/-! ### 3. Tu–Boczar–Simchowitz–Soltanolkotabi–Recht Factor-Distance Inequality -/

section TuFactorDistance

open scoped Matrix.Norms.Frobenius

variable {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- Key algebraic identity for the squared Frobenius difference `‖Y * Yᴴ - X * Xᴴ‖ ^ 2` when
`Xᴴ * (Y - X)` is Hermitian. -/
private theorem frobenius_mul_conjTranspose_sub_sq_identity (X Y : Matrix m r 𝕜)
    (hHerm : (Xᴴ * (Y - X)).IsHermitian) :
    let D := Y - X
    ‖Y * Yᴴ - X * Xᴴ‖ ^ 2 =
      2 * ‖X * Dᴴ‖ ^ 2 +
        ‖((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D‖ ^ 2 +
        (4 - 2 * Real.sqrt 2) * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
  intro D
  have hD_herm : Dᴴ * X = Xᴴ * D := by
    have h := hHerm.eq
    rwa [conjTranspose_mul, conjTranspose_conjTranspose] at h
  have hY : Y = X + D := by simp [D]
  have hdiff : Y * Yᴴ - X * Xᴴ = X * Dᴴ + D * Xᴴ + D * Dᴴ := by
    rw [hY, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hdiff_herm : (Y * Yᴴ - X * Xᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  -- Expand LHS = Re Tr((X*Dᴴ + D*Xᴴ + D*Dᴴ)²)
  have hlhs : ‖Y * Yᴴ - X * Xᴴ‖ ^ 2 =
      2 * ‖X * Dᴴ‖ ^ 2 + 2 * ‖Xᴴ * D‖ ^ 2 + ‖Dᴴ * D‖ ^ 2 +
        4 * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hdiff_herm.eq, hdiff]
    have h1 : (X * Dᴴ * (X * Dᴴ)).trace = ((Xᴴ * D)ᴴ * (Xᴴ * D)).trace := by
      rw [hHerm.eq, Matrix.mul_assoc, trace_mul_comm X, ← Matrix.mul_assoc Dᴴ X,
        hD_herm, Matrix.mul_assoc, hD_herm]
    have h2 : (D * Xᴴ * (D * Xᴴ)).trace = ((Xᴴ * D)ᴴ * (Xᴴ * D)).trace := by
      rw [hHerm.eq, Matrix.mul_assoc, trace_mul_comm D, ← Matrix.mul_assoc Xᴴ D, Matrix.mul_assoc]
    have h3 : (X * Dᴴ * (D * Xᴴ)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm (X * Dᴴ),
        Matrix.mul_assoc]
    have h4 : (D * Xᴴ * (X * Dᴴ)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have h5 : (D * Dᴴ * (D * Dᴴ)).trace = ((Dᴴ * D)ᴴ * (Dᴴ * D)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm D,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have h6 : (X * Dᴴ * (D * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm X, ← Matrix.mul_assoc Dᴴ D, Matrix.mul_assoc (Dᴴ * D),
        hD_herm, trace_mul_comm (Dᴴ * D)]
    have h7 : (D * Dᴴ * (X * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [trace_mul_comm (D * Dᴴ), h6]
    have h8 : (D * Xᴴ * (D * Dᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm D, ← Matrix.mul_assoc Xᴴ D, Matrix.mul_assoc]
    have h9 : (D * Dᴴ * (D * Xᴴ)).trace = (Xᴴ * D * (Dᴴ * D)).trace := by
      rw [trace_mul_comm (D * Dᴴ), h8]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add, map_add, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, ← frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    ring
  -- Expand the square term ‖√2 • (Xᴴ * D) + Dᴴ * D‖ ^ 2
  have hsq_term : ‖((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D‖ ^ 2 =
      2 * ‖Xᴴ * D‖ ^ 2 + ‖Dᴴ * D‖ ^ 2 +
        2 * Real.sqrt 2 * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    have hDD_herm : (Dᴴ * D).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    have hsum_herm : (((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, hHerm.eq, hDD_herm.eq]
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hsum_herm.eq]
    have htr_comm : (Dᴴ * D * (Xᴴ * D)).trace = (Xᴴ * D * (Dᴴ * D)).trace :=
      trace_mul_comm (Dᴴ * D) (Xᴴ * D)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hA : RCLike.re (Xᴴ * D * (Xᴴ * D)).trace = ‖Xᴴ * D‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hHerm.eq]
    have hB : RCLike.re (Dᴴ * D * (Dᴴ * D)).trace = ‖Dᴴ * D‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hDD_herm.eq]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul, map_add, mul_add, RCLike.re_ofReal_mul, htr_comm, hA, hB]
    nlinarith [hsq2]
  rw [hlhs, hsq_term]
  ring

/-- **Tu–Boczar–Simchowitz–Soltanolkotabi–Recht factor-distance inequality** (ICML 2016,
Lemma 5.4, generalized over any `[RCLike 𝕜]`): for `W, V : Matrix m r 𝕜`,
`2 * (√2 - 1) * σ_{|r| - 1}(V * Vᴴ) * rightProcrustesDist W V ^ 2 ≤ ‖W * Wᴴ - V * Vᴴ‖ ^ 2`. -/
theorem tu_factor_distance_sq_le (W V : Matrix m r 𝕜) :
    2 * (Real.sqrt 2 - 1) * (V * Vᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) *
        rightProcrustesDist W V ^ 2 ≤
      ‖W * Wᴴ - V * Vᴴ‖ ^ 2 := by
  obtain ⟨R, hpsd, hdist⟩ := exists_unitary_posSemidef_conjTranspose_mul W V
  set X : Matrix m r 𝕜 := V * (R : Matrix r r 𝕜)
  set D : Matrix m r 𝕜 := W - X
  have hXX : X * Xᴴ = V * Vᴴ := by
    have hR : (R : Matrix r r 𝕜) * (R : Matrix r r 𝕜)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp R.property
    simp only [X, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R : Matrix r r 𝕜) (R : Matrix r r 𝕜)ᴴ, hR, Matrix.one_mul]
  have hXhW : Xᴴ * W = Xᴴ * X + Xᴴ * D := by
    simp only [D, Matrix.mul_sub]
    abel
  have hHerm : (Xᴴ * D).IsHermitian := by
    have h1 : (Xᴴ * W).IsHermitian := hpsd.isHermitian
    have h2 : (Xᴴ * X).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
    have hEq : Xᴴ * D = Xᴴ * W - Xᴴ * X := by
      rw [hXhW]
      abel
    rw [hEq]
    exact h1.sub h2
  have hid := frobenius_mul_conjTranspose_sub_sq_identity X W hHerm
  have hDD_psd : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  have htr_nonneg : 0 ≤ RCLike.re (Xᴴ * W * (Dᴴ * D)).trace :=
    re_trace_mul_nonneg_of_posSemidef hpsd hDD_psd
  have htr_split : RCLike.re (Xᴴ * W * (Dᴴ * D)).trace =
      ‖X * Dᴴ‖ ^ 2 + RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by
    rw [hXhW, Matrix.add_mul, trace_add, map_add]
    have hXXDD : (Xᴴ * X * (Dᴴ * D)).trace = ((X * Dᴴ)ᴴ * (X * Dᴴ)).trace := by
      symm
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        trace_mul_comm D, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X]
    rw [hXXDD, ← frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
  have htr_lb : -‖X * Dᴴ‖ ^ 2 ≤ RCLike.re (Xᴴ * D * (Dᴴ * D)).trace := by linarith
  have hcoeff_nonneg : 0 ≤ 4 - 2 * Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  have hstep1 : 2 * (Real.sqrt 2 - 1) * ‖X * Dᴴ‖ ^ 2 ≤ ‖W * Wᴴ - X * Xᴴ‖ ^ 2 := by
    have hsq_nonneg : 0 ≤ ‖((Real.sqrt 2 : ℝ) : 𝕜) • (Xᴴ * D) + Dᴴ * D‖ ^ 2 := sq_nonneg _
    have hmul_lb : (4 - 2 * Real.sqrt 2) * (-‖X * Dᴴ‖ ^ 2) ≤
        (4 - 2 * Real.sqrt 2) * RCLike.re (Xᴴ * D * (Dᴴ * D)).trace :=
      mul_le_mul_of_nonneg_left htr_lb hcoeff_nonneg
    dsimp only at hid
    linarith
  have hstep2 : (X * Xᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) * ‖D‖ ^ 2 ≤
      ‖X * Dᴴ‖ ^ 2 :=
    singularValues_min_sq_mul_frobenius_sq_le X D
  have hconst_nonneg : 0 ≤ 2 * (Real.sqrt 2 - 1) := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hstep3 : 2 * (Real.sqrt 2 - 1) *
      ((X * Xᴴ).toEuclideanLin.singularValues (Fintype.card r - 1) * ‖D‖ ^ 2) ≤
      2 * (Real.sqrt 2 - 1) * ‖X * Dᴴ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hstep2 hconst_nonneg
  rw [← hdist, ← hXX]
  linarith

/-- Sharpness witness for `PaperLib.Matrix.tu_factor_distance_sq_le`: for orthogonal rank-1 complex
factors `V = [1; 0]` and `W = [0; √(√2 - 1)]`, equality holds identically. -/
private theorem tu_factor_distance_sq_sharp_witness :
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let t : ℝ := Real.sqrt (Real.sqrt 2 - 1)
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 0 else (t : ℂ)
    2 * (Real.sqrt 2 - 1) * (V * Vᴴ).toEuclideanLin.singularValues 0 *
        rightProcrustesDist W V ^ 2 =
      ‖W * Wᴴ - V * Vᴴ‖ ^ 2 := by
  intro V t W
  have hrt_nonneg : 0 ≤ Real.sqrt 2 - 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have ht_sq : t ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt hrt_nonneg
  have hVhW : Vᴴ * W = 0 := by
    ext i j
    simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_sq : ‖V‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [V, Matrix.trace, Matrix.mul_apply]
  have hW_sq : ‖W‖ ^ 2 = t ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [W, Matrix.trace, Matrix.mul_apply, sq]
  have hdist_sq : rightProcrustesDist W V ^ 2 = t ^ 2 + 1 := by
    rw [rightProcrustesDist_sq, hVhW, schattenNorm_zero (by norm_num : (0 : ℝ) < 1),
      hW_sq, hV_sq]
    ring
  have hVV_sv : (V * Vᴴ).toEuclideanLin.singularValues 0 = 1 := by
    rw [← l2OpNorm_eq_singularValues_zero, l2OpNorm_mul_conjTranspose_self]
    have hV_op : l2OpNorm V = 1 := by
      refine le_antisymm ?_ ?_
      · exact (l2OpNorm_le_frobenius V).trans (by
          have : ‖V‖ = 1 := (sq_eq_sq₀ (norm_nonneg V) zero_le_one).mp (by simpa using hV_sq)
          exact le_of_eq this)
      · simpa [V] using norm_entry_le_l2OpNorm V 0 0
    rw [hV_op, one_pow]
  have hdiff_sq : ‖W * Wᴴ - V * Vᴴ‖ ^ 2 = t ^ 4 + 1 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self]
    simp [V, W, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hVV_sv, hdist_sq, hdiff_sq, ht_sq]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq2]

end TuFactorDistance

end PaperLib.Matrix
