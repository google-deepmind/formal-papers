module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Contraction Trace Maximization, Orthogonal Procrustes, and Bures–Wasserstein Bridge

Schur-complement contraction equivalence, real contraction trace maximization with exact SVD block
characterization of `Matrix.traceMaximizerSet` (including singular matrices), the real orthogonal
Procrustes theorem, and the Bures–Wasserstein trace–nuclear-norm bridge, built on top of
`Matrix.nuclearNorm` (`PaperLib.Analysis.Matrix.NuclearNorm`), `Matrix.schattenNorm`
(`PaperLib.Analysis.Matrix.SchattenNorm`), and `TauCeti.gaussianWassersteinSq`.

## Main declarations

- **Nuclear norm bridges & inequalities**: `Matrix.nuclearNorm_eq_schattenNorm_one`,
  `Matrix.nuclearNorm_one`, `Matrix.nuclearNorm_mul_orthogonal`,
  `Matrix.nuclearNorm_of_posSemidef`, `Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self`,
  `Matrix.frobenius_norm_eq_tauCeti_frobenius`, `Matrix.l2_opNorm_le_frobeniusNorm`,
  `Matrix.nuclearNorm_le_sqrt_mul_frobeniusNorm`,
  `Matrix.frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm`.
- **Schur contraction equivalence**:
  `Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one`,
  `Matrix.posSemidef_fromBlocks_one_conjTranspose_iff_l2_opNorm_le_one`.
- **Contraction trace bound & `Matrix.traceMaximizerSet`**:
  `Matrix.norm_trace_mul_le_l2_opNorm_mul_nuclearNorm`,
  `Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one`, `Matrix.exists_real_svd`,
  `Matrix.traceMaximizerSet`, `Matrix.traceMaximizerSet_def`, `Matrix.mem_traceMaximizerSet_iff`,
  `Matrix.isGreatest_trace_mul_contractions`, `Matrix.traceMaximizerSet_nonempty`,
  `Matrix.mem_traceMaximizerSet_iff_of_svd`,
  `Matrix.mem_traceMaximizerSet_iff_exists_nullBlock_of_svd`,
  `Matrix.mul_transpose_mem_traceMaximizerSet_of_svd`,
  `Matrix.exists_orthogonal_mem_traceMaximizerSet`,
  `Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero`,
  `Matrix.exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero`,
  `Matrix.subsingleton_traceMaximizerSet_iff_det_ne_zero`,
  `Matrix.traceMaximizerSet_smul_of_pos`, `Matrix.mem_traceMaximizerSet_transpose_iff`,
  `Matrix.traceMaximizerSet_zero`, `Matrix.mem_traceMaximizerSet_neg_iff`.
- **Orthogonal Procrustes & Bures–Wasserstein bridge**: `Matrix.frobenius_sub_mul_sq_eq`,
  `Matrix.frobenius_sub_mul_sq_ge`, `Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq`,
  `Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet`,
  `Matrix.isLeast_frobenius_sub_sq_orthogonal`, `Matrix.isLeast_frobenius_sub_orthogonal`,
  `Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm`,
  `Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm`,
  `Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm`,
  `Matrix.isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq`.
- **Non-vacuity & sharpness witnesses (`Fin 2`)**: `Matrix.traceMaximizerSet_one_fin_two`,
  `Matrix.nuclearNorm_rankOne_fin_two`, `Matrix.one_mem_traceMaximizerSet_rankOne_fin_two`,
  `Matrix.diagSign_mem_traceMaximizerSet_rankOne_fin_two`,
  `Matrix.rankOne_mem_traceMaximizerSet_rankOne_fin_two`,
  `Matrix.rankOne_not_orthogonal_fin_two`,
  `Matrix.not_subsingleton_traceMaximizerSet_rankOne_fin_two`,
  `Matrix.zero_contraction_not_mem_traceMaximizerSet_one_fin_two`,
  `Matrix.not_posSemidef_fromBlocks_two_smul_one_fin_two`.

## References

* A. Afham, Richard Kueng, Chris Ferrie, *Quantum mean states are nicer than you think: fast
  algorithms to compute states maximizing average fidelity*, arXiv:2206.08183 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace Matrix

private lemma mem_unitaryGroup_of_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) : U ∈ unitaryGroup ι ℝ :=
  mem_unitaryGroup_iff'.mpr <| by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU

private lemma transpose_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) : (Uᵀ)ᵀ * Uᵀ = 1 := by
  simpa only [transpose_transpose] using mul_eq_one_comm.mp hU

private lemma ofReal_norm_sq_toEuclideanLin_eq_inner {𝕜 l n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [DecidableEq n]
    (B : Matrix l n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ((‖B.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, (Bᴴ * B).toEuclideanLin x⟫_𝕜 := by
  classical
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-! ### 1. Nuclear Norm Bridges to Schatten-1 and Square-Root Trace -/

section NuclearNormBridges

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The nuclear norm equals `Matrix.schattenNorm 1 A`. -/
theorem nuclearNorm_eq_schattenNorm_one (A : Matrix m n ℝ) :
    nuclearNorm A = schattenNorm 1 A := by
  have h := schattenNorm_eq_tauCeti_schatten (p := (1 : ENNReal)) ENNReal.one_ne_top A
  rw [ENNReal.toReal_one, TauCeti.UnitarilyInvariantSeminorm.schatten_one] at h
  exact h.symm

/-- Right multiplication by a real orthogonal matrix (`Vᵀ * V = 1`) preserves the nuclear norm. -/
theorem nuclearNorm_mul_orthogonal {V : Matrix n n ℝ} (hV : Vᵀ * V = 1)
    (A : Matrix m n ℝ) : nuclearNorm (A * V) = nuclearNorm A := by
  rw [← Matrix.transpose_transpose V]
  exact nuclearNorm_mul_transpose_of_transpose_mul_self (transpose_transpose_mul_self hV) A

/-- For a real positive semidefinite matrix `A`, its nuclear norm equals its trace. -/
theorem nuclearNorm_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    nuclearNorm A = A.trace := by
  rw [nuclearNorm_eq_schattenNorm_one, schattenNorm_eq_re_trace_rpow 1 A, abs_of_posSemidef hA,
    CFC.rpow_one (ha := hA.nonneg), div_one, Real.rpow_one, RCLike.re_to_real]

@[simp]
theorem nuclearNorm_one : nuclearNorm (1 : Matrix n n ℝ) = Fintype.card n := by
  rw [nuclearNorm_of_posSemidef PosSemidef.one]; simp [trace]

/-- Real trace-square-root formula: `nuclearNorm C = (CFC.sqrt (Cᵀ * C)).trace`. -/
theorem nuclearNorm_eq_trace_sqrt_transpose_mul_self (C : Matrix m n ℝ) :
    nuclearNorm C = (CFC.sqrt (Cᵀ * C)).trace := by
  classical
  let G : Matrix n n ℝ := Cᵀ * C
  have hG : G.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  let S : Matrix n n ℝ := CFC.sqrt G
  have hS : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hSS : Sᵀ * S = Cᵀ * C := by
    have hSh : Sᴴ = S := hS.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at hSh
    rw [hSh]; exact CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hnorm (x : EuclideanSpace ℝ n) : ‖S.toEuclideanLin x‖ = ‖C.toEuclideanLin x‖ := by
    have hsq : ‖S.toEuclideanLin x‖ ^ 2 = ‖C.toEuclideanLin x‖ ^ 2 := by
      have h1 := ofReal_norm_sq_toEuclideanLin_eq_inner S x
      have h2 := ofReal_norm_sq_toEuclideanLin_eq_inner C x
      simp only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] at h1 h2
      rw [h1, h2, hSS]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsing : S.toEuclideanLin.singularValues = C.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq hnorm
  rw [nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hsing,
    ← TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← nuclearNorm_def,
    nuclearNorm_of_posSemidef hS]

end NuclearNormBridges

/-! ### 2. Matrix Norm Comparison Inequalities -/

section FrobeniusTrace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm equals `RCLike.re (Aᴴ * A).trace`. -/
theorem frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace :=
  (re_trace_conjTranspose_mul_self A).symm

/-- Under `Matrix.Norms.Frobenius`, the squared real Frobenius norm equals `(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul_self (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    (re_trace_conjTranspose_mul_self A).symm

end FrobeniusTrace

section NormComparisons

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, the matrix Frobenius norm equals the `TauCeti` unitarily
invariant Frobenius seminorm of `A.toEuclideanLin`. -/
theorem frobenius_norm_eq_tauCeti_frobenius (A : Matrix m n 𝕜) :
    ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 (EuclideanSpace 𝕜 n)
      (EuclideanSpace 𝕜 m) A.toEuclideanLin :=
  (frobenius_toEuclideanLin A).symm

open scoped Matrix.Norms.Frobenius in
/-- The Euclidean `ℓ²` operator norm is bounded above by the Frobenius norm: `‖A‖_op ≤ ‖A‖_F`.
The LHS uses `Matrix.instL2OpNormedAddCommGroup` and the RHS uses `Matrix.Norms.Frobenius` so
the statement is unambiguous regardless of open scoped instances. -/
theorem l2_opNorm_le_frobeniusNorm (A : Matrix m n 𝕜) :
    @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ :=
  l2_opNorm_le_frobenius_norm A

open scoped Matrix.Norms.Frobenius in
/-- **Dimension-sharp nuclear–Frobenius bound**: under `Matrix.Norms.Frobenius`,
`nuclearNorm A ≤ √(min |m| |n|) * ‖A‖_F`. -/
theorem nuclearNorm_le_sqrt_mul_frobeniusNorm (A : Matrix m n ℝ) :
    nuclearNorm A ≤ Real.sqrt (min (Fintype.card m) (Fintype.card n) : ℕ) * ‖A‖ := by
  have hrank : A.rank ≤ min (Fintype.card m) (Fintype.card n) := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, le_min_iff]
    exact ⟨(Submodule.finrank_le _).trans_eq finrank_euclideanSpace,
      (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace⟩
  exact (nuclearNorm_le_sqrt_rank_mul_frobenius A).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hrank)) (norm_nonneg A)

open scoped Matrix.Norms.Frobenius in
/-- **Hölder interpolation between operator, Frobenius, and nuclear norms**:
`‖A‖_F ^ 2 ≤ ‖A‖_op * nuclearNorm A`. -/
theorem frobeniusNorm_sq_le_l2_opNorm_mul_nuclearNorm (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 ≤ @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm A * nuclearNorm A := by
  have hop : @Norm.norm (Matrix m n ℝ) instL2OpNormedAddCommGroup.toNorm A =
      A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
  rw [frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le A (min_le_right _ _),
    nuclearNorm_eq_sum_singularValues, Fin.sum_univ_eq_sum_range, hop, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (A.toEuclideanLin.singularValues_antitone (Nat.zero_le _))
    (A.toEuclideanLin.singularValues_nonneg _)

end NormComparisons

/-! ### 3. Schur-Complement Contraction Equivalence -/

section SchurContraction

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- A matrix `P` is an `ℓ²` contraction (`‖P‖ ≤ 1`) if and only if `1 - Pᴴ * P` is positive
semidefinite. -/
theorem posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one (P : Matrix m n 𝕜) :
    (1 - Pᴴ * P).PosSemidef ↔ ‖P‖ ≤ 1 := by
  classical
  have hherm : (1 - Pᴴ * P).IsHermitian :=
    isHermitian_one.sub (isHermitian_conjTranspose_mul_self P)
  have hclm : ‖P‖ ≤ 1 ↔ ∀ x : EuclideanSpace 𝕜 n, ‖P.toEuclideanLin x‖ ≤ ‖x‖ := by
    rw [l2_opNorm_def, LinearEquiv.trans_apply, ContinuousLinearMap.opNorm_le_iff zero_le_one]
    simp
  rw [hclm]
  have hquad (x : EuclideanSpace 𝕜 n) :
      star x.ofLp ⬝ᵥ (1 - Pᴴ * P) *ᵥ x.ofLp =
        ((‖x‖ ^ 2 - ‖P.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) := by
    have hinner : ⟪x, (1 - Pᴴ * P).toEuclideanLin x⟫_𝕜 =
        ((‖x‖ ^ 2 - ‖P.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, toLpLin_one, LinearMap.id_apply,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_sub, RCLike.ofReal_pow,
        ofReal_norm_sq_toEuclideanLin_eq_inner P x]
    simpa only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct,
      Pi.star_apply, RCLike.star_def, mul_comm] using hinner
  constructor
  · intro hpsd x
    have h0 : 0 ≤ star x.ofLp ⬝ᵥ (1 - Pᴴ * P) *ᵥ x.ofLp := hpsd.dotProduct_mulVec_nonneg x.ofLp
    rw [hquad x] at h0
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (sub_nonneg.mp (RCLike.ofReal_nonneg.mp h0))
  · intro hle
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
    change 0 ≤ star x.ofLp ⬝ᵥ (1 - Pᴴ * P) *ᵥ x.ofLp
    rw [hquad x]
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2))

/-- **Schur contraction equivalence** (general `[RCLike 𝕜]`): `fromBlocks 1 P Pᴴ 1` is positive
semidefinite if and only if `‖P‖ ≤ 1` in `Matrix.Norms.L2Operator`. -/
theorem posSemidef_fromBlocks_one_conjTranspose_iff_l2_opNorm_le_one [DecidableEq m]
    (P : Matrix m n 𝕜) :
    (fromBlocks (1 : Matrix m m 𝕜) P Pᴴ (1 : Matrix n n 𝕜)).PosSemidef ↔ ‖P‖ ≤ 1 := by
  have : Invertible (1 : Matrix m m 𝕜) := invertibleOne
  rw [PosDef.fromBlocks₁₁ P (1 : Matrix n n 𝕜) PosDef.one, inv_one, Matrix.mul_one]
  exact posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one P

end SchurContraction

/-! ### 4. Contraction Trace Bound and `Matrix.traceMaximizerSet` -/

section TraceBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- **General rectangular Hölder / von Neumann trace bound**: for `C : Matrix m n ℝ` and
`P : Matrix n m ℝ`, `‖(C * P).trace‖ ≤ ‖P‖_op * nuclearNorm C`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_nuclearNorm (C : Matrix m n ℝ) (P : Matrix n m ℝ) :
    ‖(C * P).trace‖ ≤ ‖P‖ * nuclearNorm C := by
  have htr : (C * P).trace = LinearMap.trace ℝ (EuclideanSpace ℝ n)
      (P.toEuclideanLin ∘ₗ C.toEuclideanLin) := by
    rw [trace_mul_comm, show P.toEuclideanLin ∘ₗ C.toEuclideanLin = (P * C).toEuclideanLin from
        (toLpLin_mul_same (p := 2) P C).symm, toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (P * C) (EuclideanSpace.basisFun n ℝ).toBasis).symm
  let A := C.toEuclideanLin
  let v := A.rightSingularBasis
  rw [htr, LinearMap.trace_eq_sum_inner _ v]
  have hterm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))) :
      ⟪v i, (P.toEuclideanLin ∘ₗ A) (v i)⟫_ℝ =
        A.singularValues i * ⟪v i, P.toEuclideanLin (A.leftSingularVector i)⟫_ℝ := by
    rw [LinearMap.comp_apply, LinearMap.apply_rightSingularBasis, map_smul, inner_smul_right,
      RCLike.ofReal_real_eq_id, id_eq]
  calc ‖∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)),
          ⟪v i, (P.toEuclideanLin ∘ₗ A) (v i)⟫_ℝ‖
      = ‖∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), A.singularValues i *
          ⟪v i, P.toEuclideanLin (A.leftSingularVector i)⟫_ℝ‖ := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ ≤ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), ‖A.singularValues i *
          ⟪v i, P.toEuclideanLin (A.leftSingularVector i)⟫_ℝ‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), ‖P‖ * A.singularValues i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (A.singularValues_nonneg _), mul_comm ‖P‖]
        refine mul_le_mul_of_nonneg_left ?_ (A.singularValues_nonneg _)
        calc ‖⟪v i, P.toEuclideanLin (A.leftSingularVector i)⟫_ℝ‖
            ≤ ‖v i‖ * ‖P.toEuclideanLin (A.leftSingularVector i)‖ := norm_inner_le_norm _ _
          _ = ‖P.toEuclideanLin (A.leftSingularVector i)‖ := by rw [v.orthonormal.1 i, one_mul]
          _ ≤ ‖P‖ * ‖A.leftSingularVector i‖ := P.l2_opNorm_mulVec _
          _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left (A.norm_leftSingularVector_le_one i)
              (norm_nonneg P)
          _ = ‖P‖ := mul_one _
    _ = ‖P‖ * nuclearNorm C := by
        rw [← Finset.mul_sum, nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
        congr 1
        exact A.sum_fin_singularValues id rfl

/-- **Contraction trace bound**: if `‖P‖_op ≤ 1`, then `|(C * P).trace| ≤ nuclearNorm C`. -/
theorem abs_trace_mul_le_nuclearNorm_of_opNorm_le_one {C : Matrix m n ℝ} {P : Matrix n m ℝ}
    (hP : ‖P‖ ≤ 1) : |(C * P).trace| ≤ nuclearNorm C := by
  calc |(C * P).trace| = ‖(C * P).trace‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖P‖ * nuclearNorm C := norm_trace_mul_le_l2_opNorm_mul_nuclearNorm C P
    _ ≤ 1 * nuclearNorm C := mul_le_mul_of_nonneg_right hP (nuclearNorm_nonneg C)
    _ = nuclearNorm C := one_mul _

end TraceBound

section RealSVDAndMaximizer

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_one_of_orthogonal {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) : ‖Q‖ ≤ 1 := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    conjTranspose_eq_transpose_of_trivial, hQ, sub_self]
  exact PosSemidef.zero

private lemma l2_opNorm_mul_orthogonal {m : Type*} [Fintype m] (A : Matrix m n ℝ)
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) : ‖A * V‖ = ‖A‖ := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hle : ∀ (B : Matrix m n ℝ) (W : Matrix n n ℝ), Wᵀ * W = 1 → ‖B * W‖ ≤ ‖B‖ :=
    fun B W hW ↦ (l2_opNorm_mul B W).trans (mul_le_of_le_one_right (norm_nonneg B)
      (l2_opNorm_le_one_of_orthogonal hW))
  refine le_antisymm (hle A V hV) ?_
  have h := hle (A * V) Vᵀ (transpose_transpose_mul_self hV)
  rwa [Matrix.mul_assoc, hV', Matrix.mul_one] at h

private lemma l2_opNorm_orthogonal_mul {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (A : Matrix m n ℝ) : ‖U * A‖ = ‖A‖ := by
  have h := l2_opNorm_mul_orthogonal Aᵀ (transpose_transpose_mul_self hU)
  rw [← transpose_mul] at h
  simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using h

omit [DecidableEq n] in
private lemma sum_filter_eq_sum_subtype {p : n → Prop} [DecidablePred p] (f : n → ℝ) :
    ∑ a ∈ Finset.univ.filter p, f a = ∑ a : {x : n // p x}, f a.val :=
  Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f

private lemma transpose_mul_submatrix_cols {p : n → Prop} {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) :
    Vᵀ * V.submatrix id (Subtype.val : {i : n // p i} → n) =
      (1 : Matrix n n ℝ).submatrix id (Subtype.val : {i : n // p i} → n) := by
  ext i j
  change ∑ k, V k i * V k j.val = (1 : Matrix n n ℝ) i j.val
  simpa only [Matrix.mul_apply, transpose_apply] using congrFun (congrFun hV i) j.val

private lemma submatrix_cols_transpose_mul {p : n → Prop} {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) :
    (U.submatrix id (Subtype.val : {i : n // p i} → n))ᵀ * U =
      (1 : Matrix n n ℝ).submatrix (Subtype.val : {i : n // p i} → n) id := by
  ext i j
  change ∑ k, U k i.val * U k j = (1 : Matrix n n ℝ) i.val j
  simpa only [Matrix.mul_apply, transpose_apply] using congrFun (congrFun hU i.val) j

private lemma submatrix_one_mul_mul_submatrix_one {p : n → Prop} [DecidablePred p]
    (K : Matrix {i : n // p i} {i : n // p i} ℝ) (i j : n) :
    ((1 : Matrix n n ℝ).submatrix id (Subtype.val : {i : n // p i} → n) * K *
        (1 : Matrix n n ℝ).submatrix (Subtype.val : {i : n // p i} → n) id) i j =
      if h : p i ∧ p j then K ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  change ∑ l : {l : n // p l},
      (∑ k : {k : n // p k}, (1 : Matrix n n ℝ) i k.val * K k l) * (1 : Matrix n n ℝ) l.val j = _
  by_cases h : p i ∧ p j
  · simp only [h, and_self, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, h.2⟩]
    · rw [one_apply_eq, mul_one, Finset.sum_eq_single ⟨i, h.1⟩]
      · simp
      · intro k _ hki; have : i ≠ k.val := fun he ↦ hki (Subtype.ext he.symm); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro l _ hlj; have : l.val ≠ j := fun he ↦ hlj (Subtype.ext he); simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l.val = j
    · have hi0 : ¬ p i := fun hi ↦ h ⟨hi, hlj ▸ l.property⟩
      rw [Finset.sum_eq_zero, zero_mul]
      intro k _; have : i ≠ k.val := fun he ↦ hi0 (he ▸ k.property); simp [this]
    · simp [hlj]

private lemma submatrix_one_mul_submatrix_one {p : n → Prop} [DecidablePred p] (i j : n) :
    ((1 : Matrix n n ℝ).submatrix id (Subtype.val : {i : n // p i} → n) *
        (1 : Matrix n n ℝ).submatrix (Subtype.val : {i : n // p i} → n) id) i j =
      if p i ∧ i = j then 1 else 0 := by
  have h := submatrix_one_mul_mul_submatrix_one (p := p) (1 : Matrix _ _ ℝ) i j
  rw [Matrix.mul_one] at h
  rw [h]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : p i <;> simp [hi]
  · by_cases hp : p i ∧ p j <;> simp [hp, hij, Subtype.ext_iff]

/-- **Existence of a real singular value decomposition**: every square real matrix `C` factors
as `C = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and `σ ≥ 0`. -/
theorem exists_real_svd (C : Matrix n n ℝ) :
    ∃ (U V : Matrix n n ℝ) (σ : n → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ C = U * diagonal σ * Vᵀ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let C' := C.submatrix e.symm e.symm
  obtain ⟨U', W', hC'⟩ := exists_unitary_mul_diagonal_mul_unitary C'
  let U : Matrix n n ℝ := (U' : Matrix _ _ ℝ).submatrix e e
  let W : Matrix n n ℝ := (W' : Matrix _ _ ℝ).submatrix e e
  let σ : n → ℝ := fun i ↦ C'.toEuclideanLin.singularValues (e i)
  have hU : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp (submatrix_equiv_mem_unitary.mpr U'.property)
  have hWt : (Wᵀ)ᵀ * Wᵀ = 1 := by
    simpa only [transpose_transpose, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp (submatrix_equiv_mem_unitary.mpr W'.property)
  refine ⟨U, Wᵀ, σ, hU, hWt, fun i ↦ C'.toEuclideanLin.singularValues_nonneg _, ?_⟩
  have hdiag : (diagonal (fun i : Fin (Fintype.card n) ↦
      C'.toEuclideanLin.singularValues i)).submatrix e e = diagonal σ := by
    ext i j; simp [diagonal, σ, e.injective.eq_iff]
  have hCsub : C'.submatrix e e = C := by ext i j; simp [C']
  have hmul : ((U' : Matrix _ _ ℝ) *
      diagonal (fun i : Fin (Fintype.card n) ↦ C'.toEuclideanLin.singularValues i) *
      (W' : Matrix _ _ ℝ)).submatrix e e = U * diagonal σ * W := by
    rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, hdiag]
  rw [transpose_transpose, ← hCsub, ← hmul]
  exact congrArg (fun M ↦ M.submatrix e e) hC'

private lemma eq_zero_of_l2_opNorm_le_one_of_diag_eq_one {M : Matrix n n ℝ} (hM : ‖M‖ ≤ 1)
    {i : n} (hii : M i i = 1) :
    (∀ k, k ≠ i → M k i = 0) ∧ (∀ j, j ≠ i → M i j = 0) := by
  have col_zero : ∀ {N : Matrix n n ℝ}, ‖N‖ ≤ 1 → N i i = 1 → ∀ k, k ≠ i → N k i = 0 := by
    intro N hN hNii k hki
    let e : EuclideanSpace ℝ n := EuclideanSpace.single i (1 : ℝ)
    have hle1 : ‖(EuclideanSpace.equiv n ℝ).symm (N *ᵥ e)‖ ≤ 1 := by
      simpa [e] using (N.l2_opNorm_mulVec e).trans (mul_le_of_le_one_left (norm_nonneg e) hN)
    have hsq : ∑ r : n, (N r i) ^ 2 ≤ 1 := by
      have hsq' := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      rw [EuclideanSpace.norm_sq_eq] at hsq'
      simpa [e, Matrix.mulVec_single, Real.norm_eq_abs, sq_abs] using hsq'
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i, k} : Finset n))
      (Finset.subset_univ _) fun r _ _ ↦ sq_nonneg (N r i)
    rw [Finset.sum_pair hki.symm, hNii, one_pow] at hpair
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  refine ⟨col_zero hM hii, fun j hji ↦ ?_⟩
  have hMt : ‖Mᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hM
  exact col_zero hMt (by simpa using hii) j hji

/-- The set of real contractions maximizing `P ↦ (C * P).trace`, achieving `nuclearNorm C`. -/
def traceMaximizerSet (C : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {P | ‖P‖ ≤ 1 ∧ (C * P).trace = nuclearNorm C}

/-- Definitional expansion of `Matrix.traceMaximizerSet`. -/
theorem traceMaximizerSet_def (C : Matrix n n ℝ) :
    traceMaximizerSet C = {P | ‖P‖ ≤ 1 ∧ (C * P).trace = nuclearNorm C} := rfl

@[simp, grind =]
theorem mem_traceMaximizerSet_iff {C P : Matrix n n ℝ} :
    P ∈ traceMaximizerSet C ↔ ‖P‖ ≤ 1 ∧ (C * P).trace = nuclearNorm C := Iff.rfl

/-- Given a real SVD `C = U * diagonal σ * Vᵀ` with `σ ≥ 0`, the orthogonal matrix `V * Uᵀ`
belongs to `traceMaximizerSet C`. -/
theorem mul_transpose_mem_traceMaximizerSet_of_svd {C U V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hC : C = U * diagonal σ * Vᵀ) : V * Uᵀ ∈ traceMaximizerSet C := by
  have hVU_orth : (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV,
      Matrix.one_mul, mul_eq_one_comm.mp hU]
  refine ⟨l2_opNorm_le_one_of_orthogonal hVU_orth, ?_⟩
  calc (C * (V * Uᵀ)).trace
      = (U * diagonal σ * (Vᵀ * V) * Uᵀ).trace := by rw [hC]; simp only [Matrix.mul_assoc]
    _ = (U * diagonal σ * Uᵀ).trace := by rw [hV, Matrix.mul_one]
    _ = (Uᵀ * U * diagonal σ).trace := trace_mul_cycle _ _ _
    _ = (diagonal σ).trace := by rw [hU, Matrix.one_mul]
    _ = nuclearNorm C := by rw [trace_diagonal, hC, nuclearNorm_of_svd hU hV hσ]

/-- There always exists an orthogonal matrix `Q` (`Qᵀ * Q = 1`) in `traceMaximizerSet C`. -/
theorem exists_orthogonal_mem_traceMaximizerSet (C : Matrix n n ℝ) :
    ∃ Q : Matrix n n ℝ, Qᵀ * Q = 1 ∧ Q ∈ traceMaximizerSet C := by
  obtain ⟨U, V, σ, hU, hV, hσ, hC⟩ := exists_real_svd C
  refine ⟨V * Uᵀ, ?_, mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hC⟩
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV,
    Matrix.one_mul, mul_eq_one_comm.mp hU]

/-- `traceMaximizerSet C` is always nonempty. -/
theorem traceMaximizerSet_nonempty (C : Matrix n n ℝ) : (traceMaximizerSet C).Nonempty := by
  obtain ⟨Q, _, hQ⟩ := exists_orthogonal_mem_traceMaximizerSet C; exact ⟨Q, hQ⟩

/-- **Variational characterization of the nuclear norm**: the maximum of `P ↦ (C * P).trace` over
the operator-norm unit ball `{P | ‖P‖ ≤ 1}` is `nuclearNorm C`. -/
theorem isGreatest_trace_mul_contractions (C : Matrix n n ℝ) :
    IsGreatest ((fun P ↦ (C * P).trace) '' {P : Matrix n n ℝ | ‖P‖ ≤ 1}) (nuclearNorm C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := traceMaximizerSet_nonempty C; exact ⟨Q, hQ.1, hQ.2⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact (le_abs_self _).trans (abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hP)

private lemma l2_opNorm_le_one_of_block_diag {M : Matrix n n ℝ} (σ : n → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hact : ∀ i j, (0 < σ i ∨ 0 < σ j) → M i j = if i = j then 1 else 0)
    (hnull : ‖M.submatrix (Subtype.val : {i : n // σ i = 0} → n)
      (Subtype.val : {i : n // σ i = 0} → n)‖ ≤ 1) : ‖M‖ ≤ 1 := by
  let K := M.submatrix (Subtype.val : {i : n // σ i = 0} → n)
    (Subtype.val : {i : n // σ i = 0} → n)
  rw [l2_opNorm_def, LinearEquiv.trans_apply, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro x; rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change ∑ i : n, ((M *ᵥ x.ofLp) i) ^ 2 ≤ ∑ i : n, (x.ofLp i) ^ 2
  let x₀ : EuclideanSpace ℝ {i : n // σ i = 0} := WithLp.toLp 2 fun i ↦ x.ofLp i.val
  have hzero_row (i : n) (hi : σ i = 0) : (M *ᵥ x.ofLp) i = (K *ᵥ x₀.ofLp) ⟨i, hi⟩ := by
    simp only [mulVec, dotProduct, K, submatrix_apply, x₀]
    rw [← sum_filter_eq_sum_subtype (p := fun j ↦ σ j = 0) fun j ↦ M i j * x.ofLp j]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hjne : σ j ≠ 0 := by simpa using hj
    have hpos : 0 < σ j := lt_of_le_of_ne (hσ j) hjne.symm
    have hne : i ≠ j := fun heq ↦ hjne (heq ▸ hi)
    simp [hact i j (Or.inr hpos), hne]
  have hpos_row (i : n) (hi : 0 < σ i) : (M *ᵥ x.ofLp) i = x.ofLp i := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [hact i i (Or.inl hi)]
    · intro j _ hji; simp [hact i j (Or.inl hi), hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hK_sq : ∑ i : {i : n // σ i = 0}, ((K *ᵥ x₀.ofLp) i) ^ 2 ≤
      ∑ i : {i : n // σ i = 0}, (x₀.ofLp i) ^ 2 := by
    have hle1 : ‖(EuclideanSpace.equiv _ ℝ).symm (K *ᵥ x₀.ofLp)‖ ≤ ‖x₀‖ :=
      (K.l2_opNorm_mulVec x₀).trans (mul_le_of_le_one_left (norm_nonneg _) hnull)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using show
      ∑ i : {i : n // σ i = 0}, ‖(K *ᵥ x₀.ofLp) i‖ ^ 2 ≤
        ∑ i : {i : n // σ i = 0}, ‖x₀.ofLp i‖ ^ 2 from hsq
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ σ i = 0)
        fun i ↦ ((M *ᵥ x.ofLp) i) ^ 2,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ σ i = 0)
        fun i ↦ (x.ofLp i) ^ 2]
  refine add_le_add ?_ (le_of_eq <| Finset.sum_congr rfl fun i hi ↦ by
    have hne : σ i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [hpos_row i (lt_of_le_of_ne (hσ i) hne.symm)])
  rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype]
  calc ∑ a : {x : n // σ x = 0}, ((M *ᵥ x.ofLp) a.val) ^ 2
      = ∑ a : {x : n // σ x = 0}, ((K *ᵥ x₀.ofLp) a) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hzero_row a.val a.property]
    _ ≤ ∑ a : {x : n // σ x = 0}, (x₀.ofLp a) ^ 2 := hK_sq

/-- **Exact SVD block characterization of `traceMaximizerSet`** (rotated coordinates): given a real
SVD `C = U * diagonal σ * Vᵀ` with `σ ≥ 0`, `P ∈ traceMaximizerSet C` if and only if
`P' = Vᵀ * P * U` acts as the identity on `{i | 0 < σ i}`, has zero off-diagonal blocks connecting
active and zero indices, and restricts to a contraction on `{i | σ i = 0}`. -/
theorem mem_traceMaximizerSet_iff_of_svd {C U V P : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hC : C = U * diagonal σ * Vᵀ) :
    P ∈ traceMaximizerSet C ↔
      (∀ i j, (0 < σ i ∨ 0 < σ j) → (Vᵀ * P * U) i j = if i = j then 1 else 0) ∧
        ‖(Vᵀ * P * U).submatrix (Subtype.val : {i : n // σ i = 0} → n)
          (Subtype.val : {i : n // σ i = 0} → n)‖ ≤ 1 := by
  let P' : Matrix n n ℝ := Vᵀ * P * U
  have hP'_norm : ‖P'‖ = ‖P‖ := by
    rw [show P' = Vᵀ * (P * U) by simp only [P', Matrix.mul_assoc],
      l2_opNorm_orthogonal_mul (transpose_transpose_mul_self hV), l2_opNorm_mul_orthogonal P hU]
  have htr : (C * P).trace = ∑ i, σ i * P' i i := by
    calc (C * P).trace = ((U * diagonal σ) * (Vᵀ * P)).trace := by
          rw [hC]; simp only [Matrix.mul_assoc]
      _ = (Vᵀ * P * (U * diagonal σ)).trace := trace_mul_comm _ _
      _ = (P' * diagonal σ).trace := by simp only [P', Matrix.mul_assoc]
      _ = (diagonal σ * P').trace := trace_mul_comm _ _
      _ = ∑ i, σ i * P' i i := by simp [trace, Matrix.mul_apply, diagonal]
  have hnuc : nuclearNorm C = ∑ i, σ i := hC ▸ nuclearNorm_of_svd hU hV hσ
  constructor
  · rintro ⟨hP_le, hP_tr⟩
    have hP'_le : ‖P'‖ ≤ 1 := hP'_norm.le.trans hP_le
    have hdiag_le (i : n) : P' i i ≤ 1 := (le_abs_self _).trans <|
      (Real.norm_eq_abs _).symm.trans_le <| (norm_apply_le_l2_opNorm P' i i).trans hP'_le
    have hdiff : ∑ i : n, σ i * (1 - P' i i) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [← hnuc, ← htr, hP_tr, sub_self]
    have hdiag_one {i : n} (hi : 0 < σ i) : P' i i = 1 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hσ j) (sub_nonneg.mpr (hdiag_le j))).mp hdiff i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 hi.ne'
      · linarith
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · change P' i j = if i = j then 1 else 0
      rcases eq_or_ne i j with rfl | hne
      · simp only [↓reduceIte]; exact hdiag_one (hij.elim id id)
      · simp only [hne, ↓reduceIte]
        rcases hij with hi | hj
        · exact (eq_zero_of_l2_opNorm_le_one_of_diag_eq_one hP'_le (hdiag_one hi)).2 j hne.symm
        · exact (eq_zero_of_l2_opNorm_le_one_of_diag_eq_one hP'_le (hdiag_one hj)).1 i hne
    · change ‖P'.submatrix (Subtype.val : {i : n // σ i = 0} → n)
        (Subtype.val : {i : n // σ i = 0} → n)‖ ≤ 1
      classical
      have hblk := (posSemidef_fromBlocks_one_iff_opNorm_le_one P').mpr hP'_le
      have hsub := hblk.submatrix (Sum.map (Subtype.val : {i : n // σ i = 0} → n)
        (Subtype.val : {i : n // σ i = 0} → n))
      rw [← posSemidef_fromBlocks_one_iff_opNorm_le_one]
      convert hsub using 1
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, Subtype.ext_iff]
  · rintro ⟨hact, hnull⟩
    refine ⟨hP'_norm.symm.le.trans (l2_opNorm_le_one_of_block_diag σ hσ hact hnull), ?_⟩
    rw [htr, hnuc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hσ i) with hi | hi
    · simp [← hi]
    · have h1 : P' i i = 1 := by simpa using hact i i (Or.inl hi)
      rw [h1, mul_one]

/-- **Explicit block-parametrization of `traceMaximizerSet`** (`P = V₁ U₁ᵀ + V₀ K U₀ᵀ`):
given a real SVD `C = U * diagonal σ * Vᵀ` with `σ ≥ 0`, `P ∈ traceMaximizerSet C` if and only if
there exists a contraction `K` on `{i // σ i = 0}` with `P = V₁ * U₁ᵀ + V₀ * K * U₀ᵀ`. -/
theorem mem_traceMaximizerSet_iff_exists_nullBlock_of_svd {C U V P : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hC : C = U * diagonal σ * Vᵀ) :
    P ∈ traceMaximizerSet C ↔
      ∃ K : Matrix {i : n // σ i = 0} {i : n // σ i = 0} ℝ, ‖K‖ ≤ 1 ∧
        P = V.submatrix id (Subtype.val : {i : n // 0 < σ i} → n) *
              (U.submatrix id (Subtype.val : {i : n // 0 < σ i} → n))ᵀ +
            V.submatrix id (Subtype.val : {i : n // σ i = 0} → n) * K *
              (U.submatrix id (Subtype.val : {i : n // σ i = 0} → n))ᵀ := by
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let V₁ := V.submatrix id (Subtype.val : {i : n // 0 < σ i} → n)
  let U₁ := U.submatrix id (Subtype.val : {i : n // 0 < σ i} → n)
  let V₀ := V.submatrix id (Subtype.val : {i : n // σ i = 0} → n)
  let U₀ := U.submatrix id (Subtype.val : {i : n // σ i = 0} → n)
  have hrec (K : Matrix {i : n // σ i = 0} {i : n // σ i = 0} ℝ) :
      Vᵀ * (V₁ * U₁ᵀ + V₀ * K * U₀ᵀ) * U =
        Matrix.of fun i j ↦
          if h : σ i = 0 ∧ σ j = 0 then K ⟨i, h.1⟩ ⟨j, h.2⟩
          else if i = j then 1 else 0 := by
    rw [Matrix.mul_add, Matrix.add_mul,
      show Vᵀ * (V₁ * U₁ᵀ) * U = (Vᵀ * V₁) * (U₁ᵀ * U) by simp only [Matrix.mul_assoc],
      show Vᵀ * (V₀ * K * U₀ᵀ) * U = (Vᵀ * V₀) * K * (U₀ᵀ * U) by simp only [Matrix.mul_assoc],
      transpose_mul_submatrix_cols hV, submatrix_cols_transpose_mul hU,
      transpose_mul_submatrix_cols hV, submatrix_cols_transpose_mul hU]
    ext i j
    rw [Matrix.add_apply, Matrix.of_apply,
      submatrix_one_mul_submatrix_one (p := fun i ↦ 0 < σ i) i j,
      submatrix_one_mul_mul_submatrix_one (p := fun i ↦ σ i = 0) K i j]
    by_cases h : σ i = 0 ∧ σ j = 0
    · simp [h]
    · simp only [h, ↓reduceDIte, add_zero]
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) fun he ↦ h ⟨he.symm, he.symm⟩
        simp [hpos]
      · simp [hij]
  rw [mem_traceMaximizerSet_iff_of_svd hU hV hσ hC]
  constructor
  · rintro ⟨hact, hnull⟩
    let K := (Vᵀ * P * U).submatrix (Subtype.val : {i : n // σ i = 0} → n)
      (Subtype.val : {i : n // σ i = 0} → n)
    refine ⟨K, hnull, ?_⟩
    have hconj : Vᵀ * P * U = Vᵀ * (V₁ * U₁ᵀ + V₀ * K * U₀ᵀ) * U := by
      rw [hrec K]; ext i j; simp only [Matrix.of_apply]
      by_cases h : σ i = 0 ∧ σ j = 0
      · simp [h, K]
      · have hor : 0 < σ i ∨ 0 < σ j := by
          by_contra hc; push Not at hc
          exact h ⟨le_antisymm hc.1 (hσ i), le_antisymm hc.2 (hσ j)⟩
        simpa [h] using hact i j hor
    calc P = V * (Vᵀ * P * U) * Uᵀ := by
          simp only [Matrix.mul_assoc, hUUt, Matrix.mul_one]
          rw [← Matrix.mul_assoc V Vᵀ, hVVt, Matrix.one_mul]
      _ = V * (Vᵀ * (V₁ * U₁ᵀ + V₀ * K * U₀ᵀ) * U) * Uᵀ := by rw [hconj]
      _ = V₁ * U₁ᵀ + V₀ * K * U₀ᵀ := by
          simp only [Matrix.mul_assoc, hUUt, Matrix.mul_one]
          rw [← Matrix.mul_assoc V Vᵀ, hVVt, Matrix.one_mul]
  · rintro ⟨K, hK, rfl⟩
    rw [hrec K]
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have hnot : ¬ (σ i = 0 ∧ σ j = 0) :=
        fun ⟨hi, hj⟩ ↦ hij.elim (fun h ↦ h.ne' hi) (fun h ↦ h.ne' hj)
      simp [hnot]
    · have hsub : (Matrix.of fun i j ↦
          if h : σ i = 0 ∧ σ j = 0 then K ⟨i, h.1⟩ ⟨j, h.2⟩
          else if i = j then 1 else 0).submatrix
            (Subtype.val : {i : n // σ i = 0} → n)
            (Subtype.val : {i : n // σ i = 0} → n) = K := by ext i j; simp [i.property, j.property]
      rwa [hsub]

/-- **Uniqueness when invertible (SVD form)**: if `C = U * diagonal σ * Vᵀ` is invertible
(`C.det ≠ 0`), then `traceMaximizerSet C = {V * Uᵀ}`. -/
theorem traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero {C U V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hC : C = U * diagonal σ * Vᵀ) (hdet : C.det ≠ 0) :
    traceMaximizerSet C = {V * Uᵀ} := by
  have hpos (i : n) : 0 < σ i := lt_of_le_of_ne (hσ i) fun h0 ↦ hdet <| by
    rw [hC, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h0.symm,
      mul_zero, zero_mul]
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  ext P
  rw [Set.mem_singleton_iff, mem_traceMaximizerSet_iff_of_svd hU hV hσ hC]
  constructor
  · rintro ⟨hact, _⟩
    have h1 : Vᵀ * P * U = 1 := by
      ext i j; rw [Matrix.one_apply]; exact hact i j (Or.inl (hpos i))
    calc P = V * (Vᵀ * P * U) * Uᵀ := by
          simp only [Matrix.mul_assoc, hUUt, Matrix.mul_one]
          rw [← Matrix.mul_assoc V Vᵀ, hVVt, Matrix.one_mul]
      _ = V * Uᵀ := by rw [h1, Matrix.mul_one]
  · rintro rfl
    exact (mem_traceMaximizerSet_iff_of_svd hU hV hσ hC).mp
      (mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hC)

/-- **Uniqueness when invertible**: if `C.det ≠ 0`, then `traceMaximizerSet C` is a singleton
`{Q}` with `Q` orthogonal (`Qᵀ * Q = 1`). -/
theorem exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero {C : Matrix n n ℝ}
    (hdet : C.det ≠ 0) :
    ∃ Q : Matrix n n ℝ, Qᵀ * Q = 1 ∧ traceMaximizerSet C = {Q} := by
  obtain ⟨U, V, σ, hU, hV, hσ, hC⟩ := exists_real_svd C
  refine ⟨V * Uᵀ, ?_, traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU hV hσ hC hdet⟩
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV,
    Matrix.one_mul, mul_eq_one_comm.mp hU]

/-- **Sharp uniqueness criterion**: `traceMaximizerSet C` is a subsingleton (equivalently, has a
unique element) if and only if `C.det ≠ 0`. -/
theorem subsingleton_traceMaximizerSet_iff_det_ne_zero (C : Matrix n n ℝ) :
    (traceMaximizerSet C).Subsingleton ↔ C.det ≠ 0 := by
  constructor
  · intro hsub hdet
    obtain ⟨U, V, σ, hU, hV, hσ, hC⟩ := exists_real_svd C
    have hdet_ne : ∀ {W : Matrix n n ℝ}, Wᵀ * W = 1 → W.det ≠ 0 := fun hW h0 ↦ by
      have h1 := congrArg det hW; simp [det_mul, det_transpose, h0] at h1
    have hprod : ∏ i : n, σ i = 0 := by
      have h0 : U.det * (∏ i, σ i) * V.det = 0 := by
        simpa [hC, det_mul, det_diagonal, det_transpose] using hdet
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hdet_ne hV))).resolve_left
        (hdet_ne hU)
    obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod
    let P₀ : Matrix n n ℝ :=
      V.submatrix id (Subtype.val : {i : n // 0 < σ i} → n) *
        (U.submatrix id (Subtype.val : {i : n // 0 < σ i} → n))ᵀ +
      V.submatrix id (Subtype.val : {i : n // σ i = 0} → n) * (0 : Matrix _ _ ℝ) *
        (U.submatrix id (Subtype.val : {i : n // σ i = 0} → n))ᵀ
    have hP₀ : P₀ ∈ traceMaximizerSet C :=
      (mem_traceMaximizerSet_iff_exists_nullBlock_of_svd hU hV hσ hC).mpr ⟨0, by simp, rfl⟩
    have heq : V * Uᵀ = P₀ :=
      hsub (mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hC) hP₀
    have hconj := congrArg (fun M ↦ (Vᵀ * M * U) i₀ i₀) heq
    have hlhs : Vᵀ * (V * Uᵀ) * U = 1 := by
      calc Vᵀ * (V * Uᵀ) * U = (Vᵀ * V) * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV, hU, Matrix.one_mul]
    have hrhs : (Vᵀ * P₀ * U) i₀ i₀ = 0 := by
      simp only [P₀, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      have hassoc : Vᵀ * (V.submatrix id (Subtype.val : {i : n // 0 < σ i} → n) *
          (U.submatrix id (Subtype.val : {i : n // 0 < σ i} → n))ᵀ) * U =
          (Vᵀ * V.submatrix id (Subtype.val : {i : n // 0 < σ i} → n)) *
            ((U.submatrix id (Subtype.val : {i : n // 0 < σ i} → n))ᵀ * U) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, transpose_mul_submatrix_cols hV, submatrix_cols_transpose_mul hU,
        submatrix_one_mul_submatrix_one (p := fun i ↦ 0 < σ i)]
      simp [hi₀]
    rw [hlhs, one_apply_eq, hrhs] at hconj
    exact one_ne_zero hconj
  · intro hdet
    obtain ⟨Q, _, hQ⟩ := exists_orthogonal_traceMaximizerSet_eq_singleton_of_det_ne_zero hdet
    rw [hQ]; exact Set.subsingleton_singleton

/-- Positive scalar invariance of `traceMaximizerSet`. -/
theorem traceMaximizerSet_smul_of_pos {c : ℝ} (hc : 0 < c) (C : Matrix n n ℝ) :
    traceMaximizerSet (c • C) = traceMaximizerSet C := by
  ext P
  simp only [mem_traceMaximizerSet_iff, Matrix.smul_mul, trace_smul, smul_eq_mul,
    nuclearNorm_smul, abs_of_nonneg hc.le, mul_eq_mul_left_iff, hc.ne', or_false]

/-- Transpose duality: `P ∈ traceMaximizerSet C ↔ Pᵀ ∈ traceMaximizerSet Cᵀ`. -/
theorem mem_traceMaximizerSet_transpose_iff {C P : Matrix n n ℝ} :
    P ∈ traceMaximizerSet C ↔ Pᵀ ∈ traceMaximizerSet Cᵀ := by
  have hnorm : ‖Pᵀ‖ = ‖P‖ := by
    simpa only [← conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose P
  have htr : (Cᵀ * Pᵀ).trace = (C * P).trace := by
    rw [← transpose_mul, trace_transpose, trace_mul_comm]
  simp only [mem_traceMaximizerSet_iff, hnorm, htr, nuclearNorm_transpose]

/-- For the zero matrix, every contraction maximizes `P ↦ (0 * P).trace = 0`. -/
@[simp]
theorem traceMaximizerSet_zero :
    traceMaximizerSet (0 : Matrix n n ℝ) = {P : Matrix n n ℝ | ‖P‖ ≤ 1} := by
  ext P; simp [traceMaximizerSet_def]

/-- Negation symmetry for `traceMaximizerSet`. -/
theorem mem_traceMaximizerSet_neg_iff {C P : Matrix n n ℝ} :
    P ∈ traceMaximizerSet (-C) ↔ -P ∈ traceMaximizerSet C := by
  simp [mem_traceMaximizerSet_iff]

end RealSVDAndMaximizer

/-! ### 5. Real Orthogonal Procrustes Theorem -/

section OrthogonalProcrustes

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

/-- **Quadratic expansion for orthogonal Procrustes**: for `L, M : Matrix m n ℝ` and orthogonal
`Q` (`Qᵀ * Q = 1`), `‖L - M * Q‖_F² = ‖L‖_F² + ‖M‖_F² - 2 * (Lᵀ * M * Q).trace`. -/
theorem frobenius_sub_mul_sq_eq (L M : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    ‖L - M * Q‖ ^ 2 = ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * (Lᵀ * M * Q).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self]
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hexp : (L - M * Q)ᵀ * (L - M * Q) =
      Lᵀ * L - Lᵀ * M * Q - Qᵀ * Mᵀ * L + Qᵀ * Mᵀ * M * Q := by
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]; abel
  have hQ_tr : (Qᵀ * Mᵀ * M * Q).trace = (Mᵀ * M).trace := by
    calc (Qᵀ * Mᵀ * M * Q).trace = ((Qᵀ * (Mᵀ * M)) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * Qᵀ * (Mᵀ * M)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      _ = (Mᵀ * M).trace := by rw [hQt, Matrix.one_mul]
  have hcross : (Qᵀ * Mᵀ * L).trace = (Lᵀ * M * Q).trace := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hexp, trace_add, trace_sub, trace_sub, hQ_tr, hcross]; ring

/-- **Orthogonal Procrustes lower bound**: for every orthogonal `Q` (`Qᵀ * Q = 1`),
`‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M) ≤ ‖L - M * Q‖_F²`. -/
theorem frobenius_sub_mul_sq_ge (L M : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M) ≤ ‖L - M * Q‖ ^ 2 := by
  rw [frobenius_sub_mul_sq_eq L M hQ]
  have htr : (Lᵀ * M * Q).trace ≤ nuclearNorm (Lᵀ * M) := (le_abs_self _).trans <|
    abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (l2_opNorm_le_one_of_orthogonal hQ)
  linarith

/-- **Characterization of orthogonal Procrustes minimizers**: an orthogonal matrix `Q` attains
the Procrustes minimum `‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M)` if and only if
`Q ∈ traceMaximizerSet (Lᵀ * M)`. -/
theorem frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet (L M : Matrix m n ℝ)
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    ‖L - M * Q‖ ^ 2 = ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M) ↔
      Q ∈ traceMaximizerSet (Lᵀ * M) := by
  rw [frobenius_sub_mul_sq_eq L M hQ, mem_traceMaximizerSet_iff]
  exact ⟨fun h ↦ ⟨l2_opNorm_le_one_of_orthogonal hQ, by linarith⟩, fun ⟨_, htr⟩ ↦ by linarith⟩

/-- **Matrix AM–GM inequality**: `2 * nuclearNorm (Lᵀ * M) ≤ ‖L‖_F² + ‖M‖_F²`. -/
theorem two_mul_nuclearNorm_transpose_mul_le_sq_add_sq (L M : Matrix m n ℝ) :
    2 * nuclearNorm (Lᵀ * M) ≤ ‖L‖ ^ 2 + ‖M‖ ^ 2 := by
  obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  have heq := (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax
  linarith [sq_nonneg ‖L - M * Q‖]

/-- **Real Orthogonal Procrustes Theorem (squared form)**: over `{Q | Qᵀ * Q = 1}`, the minimum
of `‖L - M * Q‖_F²` is `‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M)`. -/
theorem isLeast_frobenius_sub_sq_orthogonal (L M : Matrix m n ℝ) :
    IsLeast ((fun Q ↦ ‖L - M * Q‖ ^ 2) '' {Q : Matrix n n ℝ | Qᵀ * Q = 1})
      (‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    exact ⟨Q, hQ, (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact frobenius_sub_mul_sq_ge L M hQ

/-- **Real Orthogonal Procrustes Theorem (distance form)**: over `{Q | Qᵀ * Q = 1}`, the minimum
of `‖L - M * Q‖_F` is `√(‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M))`. -/
theorem isLeast_frobenius_sub_orthogonal (L M : Matrix m n ℝ) :
    IsLeast ((fun Q ↦ ‖L - M * Q‖) '' {Q : Matrix n n ℝ | Qᵀ * Q = 1})
      (Real.sqrt (‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQmax⟩ := exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    refine ⟨Q, hQ, ?_⟩
    rw [← (frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax,
      Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨Q, hQ, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, frobenius_sub_mul_sq_ge L M hQ⟩

end OrthogonalProcrustes

/-! ### 6. Loewner / Bures Trace–Nuclear-Norm Identity -/

section BuresBridge

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

section BuresSqrt

attribute [local instance] Classical.decEq

/-- **Bures–nuclear-norm trace identity** for rectangular factors `L : Matrix m n ℝ` and
`M : Matrix m k ℝ`:
`(CFC.sqrt (CFC.sqrt (L * Lᵀ) * (M * Mᵀ) * CFC.sqrt (L * Lᵀ))).trace = nuclearNorm (Lᵀ * M)`. -/
theorem trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm [DecidableEq k]
    (L : Matrix m n ℝ) (M : Matrix m k ℝ) :
    (CFC.sqrt (CFC.sqrt (L * Lᵀ) * (M * Mᵀ) * CFC.sqrt (L * Lᵀ))).trace =
      nuclearNorm (Lᵀ * M) := by
  let A : Matrix m m ℝ := L * Lᵀ
  have hA : A.PosSemidef := by
    simpa only [A, conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose L
  have hsqrt_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hh : (CFC.sqrt A).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    simpa only [conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hsqrt_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let H : Matrix m k ℝ := CFC.sqrt A * M
  have hHHt : H * Hᵀ = CFC.sqrt A * (M * Mᵀ) * CFC.sqrt A := by
    simp only [H, transpose_mul, hsqrt_symm, Matrix.mul_assoc]
  have hHtH : Hᵀ * H = (Lᵀ * M)ᵀ * (Lᵀ * M) := by
    calc Hᵀ * H = Mᵀ * (CFC.sqrt A)ᵀ * (CFC.sqrt A * M) := by simp [H, transpose_mul]
      _ = Mᵀ * (CFC.sqrt A * CFC.sqrt A) * M := by rw [hsqrt_symm]; simp only [Matrix.mul_assoc]
      _ = Mᵀ * (L * Lᵀ) * M := by rw [hsqrt_sq]
      _ = (Lᵀ * M)ᵀ * (Lᵀ * M) := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  calc (CFC.sqrt (CFC.sqrt (L * Lᵀ) * (M * Mᵀ) * CFC.sqrt (L * Lᵀ))).trace
      = (CFC.sqrt ((Hᵀ)ᵀ * Hᵀ)).trace := by rw [transpose_transpose, hHHt]
    _ = nuclearNorm Hᵀ := (nuclearNorm_eq_trace_sqrt_transpose_mul_self Hᵀ).symm
    _ = nuclearNorm H := nuclearNorm_transpose H
    _ = (CFC.sqrt (Hᵀ * H)).trace := nuclearNorm_eq_trace_sqrt_transpose_mul_self H
    _ = (CFC.sqrt ((Lᵀ * M)ᵀ * (Lᵀ * M))).trace := by rw [hHtH]
    _ = nuclearNorm (Lᵀ * M) := (nuclearNorm_eq_trace_sqrt_transpose_mul_self (Lᵀ * M)).symm

end BuresSqrt

open scoped Matrix.Norms.Frobenius in
/-- **Bures–Wasserstein formula in terms of Gram/Cholesky factors** (arbitrary means):
`TauCeti.gaussianWassersteinSq m₁ m₂ (L * Lᵀ) (M * Mᵀ)` equals
`‖m₁ - m₂‖² + ‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M)`. -/
theorem gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm [DecidableEq m] [DecidableEq k]
    (m₁ m₂ : EuclideanSpace ℝ m) (L : Matrix m n ℝ) (M : Matrix m k ℝ) :
    TauCeti.gaussianWassersteinSq m₁ m₂ (L * Lᵀ) (M * Mᵀ) =
      ‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M) := by
  rw [TauCeti.gaussianWassersteinSq_def, trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm,
    trace_mul_comm L Lᵀ, trace_mul_comm M Mᵀ,
    ← frobenius_norm_sq_eq_trace_transpose_mul_self L,
    ← frobenius_norm_sq_eq_trace_transpose_mul_self M]

open scoped Matrix.Norms.Frobenius in
/-- **Centered Bures–Wasserstein formula in terms of Gram/Cholesky factors**:
`TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ)` equals
`‖L‖_F² + ‖M‖_F² - 2 * nuclearNorm (Lᵀ * M)`. -/
theorem gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm [DecidableEq m] [DecidableEq k]
    (L : Matrix m n ℝ) (M : Matrix m k ℝ) :
    TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ) =
      ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * nuclearNorm (Lᵀ * M) := by
  rw [gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm]; simp

open scoped Matrix.Norms.Frobenius in
/-- **Procrustes representation of centered Bures–Wasserstein squared distance**: for factors
`L, M : Matrix m n ℝ`, `TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ)` is the least value
of `‖L - M * Q‖_F²` over orthogonal `Q : Matrix n n ℝ`. -/
theorem isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq [DecidableEq m] [DecidableEq n]
    (L M : Matrix m n ℝ) :
    IsLeast ((fun Q ↦ ‖L - M * Q‖ ^ 2) '' {Q : Matrix n n ℝ | Qᵀ * Q = 1})
      (TauCeti.gaussianWassersteinSq 0 0 (L * Lᵀ) (M * Mᵀ)) := by
  rw [gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm]
  exact isLeast_frobenius_sub_sq_orthogonal L M

end BuresBridge

/-! ### 7. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- **Invertible witness**: for `C = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `traceMaximizerSet 1 = {1}`. -/
theorem traceMaximizerSet_one_fin_two :
    traceMaximizerSet (1 : Matrix (Fin 2) (Fin 2) ℝ) = {1} := by
  simpa using traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero
    (C := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (U := 1) (V := 1) (σ := fun _ ↦ 1)
    (by simp) (by simp) (fun _ ↦ zero_le_one) (by simp) (by simp)

/-- Nuclear norm of the rank-1 witness `diagonal ![1, 0]` on `Fin 2` equals `1`. -/
theorem nuclearNorm_rankOne_fin_two :
    nuclearNorm (diagonal (![1, 0] : Fin 2 → ℝ)) = 1 := by
  rw [nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num

/-- The identity `1` is an orthogonal maximizer for `diagonal ![1, 0]`. -/
theorem one_mem_traceMaximizerSet_rankOne_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ traceMaximizerSet (diagonal (![1, 0] : Fin 2 → ℝ)) := by
  rw [mem_traceMaximizerSet_iff, nuclearNorm_rankOne_fin_two, Matrix.mul_one, trace_diagonal,
    Fin.sum_univ_two]
  exact ⟨l2_opNorm_one_le, by norm_num⟩

/-- The reflection `diagonal ![1, -1]` is a distinct orthogonal maximizer for `diagonal ![1, 0]`. -/
theorem diagSign_mem_traceMaximizerSet_rankOne_fin_two :
    diagonal (![1, -1] : Fin 2 → ℝ) ∈ traceMaximizerSet (diagonal (![1, 0] : Fin 2 → ℝ)) := by
  have horth : (diagonal (![1, -1] : Fin 2 → ℝ))ᵀ * diagonal (![1, -1] : Fin 2 → ℝ) = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
  rw [mem_traceMaximizerSet_iff, nuclearNorm_rankOne_fin_two, diagonal_mul_diagonal,
    trace_diagonal, Fin.sum_univ_two]
  exact ⟨l2_opNorm_le_one_of_orthogonal horth, by norm_num⟩

/-- The projection `diagonal ![1, 0]` is a non-orthogonal strict contraction in
`traceMaximizerSet (diagonal ![1, 0])`. -/
theorem rankOne_mem_traceMaximizerSet_rankOne_fin_two :
    diagonal (![1, 0] : Fin 2 → ℝ) ∈ traceMaximizerSet (diagonal (![1, 0] : Fin 2 → ℝ)) := by
  have hnorm : ‖diagonal (![1, 0] : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  rw [mem_traceMaximizerSet_iff, nuclearNorm_rankOne_fin_two, diagonal_mul_diagonal,
    trace_diagonal, Fin.sum_univ_two]
  exact ⟨hnorm, by norm_num⟩

/-- The maximizer `diagonal ![1, 0]` is not orthogonal (`Aᵀ * A ≠ 1`). -/
theorem rankOne_not_orthogonal_fin_two :
    (diagonal (![1, 0] : Fin 2 → ℝ))ᵀ * diagonal (![1, 0] : Fin 2 → ℝ) ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  norm_num [diagonal_transpose, diagonal_mul_diagonal] at h11

/-- **Singular sharpness witness**: `traceMaximizerSet (diagonal ![1, 0])` is not a subsingleton
(it contains distinct orthogonal maximizers `1` and `diagonal ![1, -1]`). -/
theorem not_subsingleton_traceMaximizerSet_rankOne_fin_two :
    ¬ (traceMaximizerSet (diagonal (![1, 0] : Fin 2 → ℝ))).Subsingleton := by
  intro hsub
  have heq := hsub one_mem_traceMaximizerSet_rankOne_fin_two
    diagSign_mem_traceMaximizerSet_rankOne_fin_two
  have h11 := congrFun (congrFun heq 1) 1
  norm_num [one_apply, diagonal] at h11

/-- **Non-maximizer contraction witness**: `0` is a contraction (`‖0‖ ≤ 1`) that does not belong
to `traceMaximizerSet (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem zero_contraction_not_mem_traceMaximizerSet_one_fin_two :
    ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ traceMaximizerSet (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have htr := h.2
  simp [nuclearNorm_one] at htr

/-- **Non-tautology witness for Schur contraction equivalence**: `2 • 1` on `Fin 2` has operator
norm `> 1`, so `fromBlocks 1 (2 • 1) (2 • 1)ᵀ 1` is not positive semidefinite. -/
theorem not_posSemidef_fromBlocks_two_smul_one_fin_two :
    ¬ (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1)
        (((2 : ℝ) • 1)ᵀ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  rw [posSemidef_fromBlocks_one_iff_opNorm_le_one]
  intro hle
  have h00 := (norm_apply_le_l2_opNorm ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0).trans hle
  norm_num at h00

end FinTwoWitnesses

end Matrix

end
