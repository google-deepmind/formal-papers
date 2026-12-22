module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedPinv
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Generalized Linear Least Squares and the Joint Gram Range Operator

This module develops the variational optimality, affine solution-set geometry, minimum-norm
uniqueness, and Hilbert-space operator Moore–Penrose reformulation of generalized linear least
squares (GLS) under standard Lean axioms:

1. **Generalized linear least squares (`Matrix.IsGLSSol`)**: minimization of `‖L x‖` over the
   Euclidean least-squares minimizers of `‖K x - g‖` over `[RCLike 𝕜]`, normal-equation and
   joint-Gram orthogonality criteria (with real symmetric specialization), optimality of
   `x₀ = (K.weightedPinv L).toEuclideanLin g`, affine coset `x₀ + ker(Kᴴ K + Lᴴ L)`, unique
   selection in `range(Kᴴ K + Lᴴ L)`, and Pythagorean minimum Euclidean norm characterization.
2. **Joint Gram range space (`Matrix.GramRangeSpace`) and restricted operator
   (`Matrix.gramRangeOp`)**: finite-dimensional real inner-product space on `range(Kᵀ K + Lᵀ L)`
   with `⟪u, v⟫ = ⟪(Kᵀ K + Lᵀ L) u, v⟫_ℝ = ⟪K u, K v⟫_ℝ + ⟪L u, L v⟫_ℝ` and contraction `v ↦ K v`.
3. **Adjoint, stacked least squares, and operator Moore–Penrose realization**: stacked formula
   `(Matrix.fromRows K L).pinv (y, 0) = ((K.jointGram L).pinv * Kᵀ) y`, Hilbert-space adjoint
   `((gramRangeOp K L).adjoint y).val = ((K.jointGram L).pinv * Kᵀ) y`, operator Moore–Penrose
   identity `((gramRangeOp K L).moorePenroseInverse g).val = (K.weightedPinv L).toEuclideanLin g`,
   and variational minimum-norm characterization on `GramRangeSpace K L`.
4. **Concrete `Fin 2` separation witnesses**: `2 × 2` real matrices showing `K.pinv g` need not
   solve `K.IsGLSSol L g` and separating `(gramRangeOp K L).moorePenroseInverse g` from `0` and
   `K.pinv g`.

## Main declarations

- `Matrix.IsGLSSol`, `Matrix.isGLSSol_iff_normal_and_jointGram_orthog`,
  `Matrix.isGLSSol_iff_normal_and_jointGram_orthog_real`, `Matrix.isGLSSol_weightedPinv`,
  `Matrix.isGLSSol_iff_sub_mem_ker_jointGram`, `Matrix.setOf_isGLSSol_eq`,
  `Matrix.existsUnique_mem_range_jointGram_isGLSSol`,
  `Matrix.eq_weightedPinv_iff_isGLSSol_and_forall_norm_le`.
- `Matrix.GramRangeSpace`, `Matrix.GramRangeSpace.equivRange`, `Matrix.gramRangeOp`,
  `Matrix.norm_gramRangeOp_apply_le`.
- `Matrix.pinv_fromRows_inl_eq_pinv_jointGram_mul_transpose`, `Matrix.val_adjoint_gramRangeOp`,
  `Matrix.val_moorePenroseInverse_gramRangeOp`, `Matrix.eq_moorePenroseInverse_gramRangeOp_iff`.
- `Matrix.exists_not_isGLSSol_pinv_fin_two`,
  `Matrix.exists_gramRangeOp_moorePenroseInverse_ne_zero_fin_two`.

## References

* Haibo Li, *Krylov iterative methods for linear least squares problems with linear equality
  constraints*, arXiv:2501.01655 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Generalized Linear Least Squares (`Matrix.IsGLSSol`) -/

section GLSSolDefs

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- A vector `x : EuclideanSpace 𝕜 n` is a *generalized linear least-squares (GLS) solution* for
`(K, L, g)` if `x` minimizes `‖K x - g‖` over `EuclideanSpace 𝕜 n` and minimizes the seminorm
`‖L x‖` among all least-squares minimizers of `‖K · - g‖`. -/
def IsGLSSol (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) (g : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) : Prop :=
  K.IsLeastSquaresSol g x ∧ ∀ y : EuclideanSpace 𝕜 n,
    K.IsLeastSquaresSol g y → ‖L.toEuclideanLin x‖ ≤ ‖L.toEuclideanLin y‖

/-- Definitional unfolding of `Matrix.IsGLSSol`. -/
theorem isGLSSol_def (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) (g : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    K.IsGLSSol L g x ↔ K.IsLeastSquaresSol g x ∧ ∀ y : EuclideanSpace 𝕜 n,
      K.IsLeastSquaresSol g y → ‖L.toEuclideanLin x‖ ≤ ‖L.toEuclideanLin y‖ := by rfl

/-- Simplification characterization of `Matrix.IsGLSSol`. -/
@[simp, grind =] theorem isGLSSol_iff {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} :
    K.IsGLSSol L g x ↔ K.IsLeastSquaresSol g x ∧ ∀ y : EuclideanSpace 𝕜 n,
      K.IsLeastSquaresSol g y → ‖L.toEuclideanLin x‖ ≤ ‖L.toEuclideanLin y‖ := by rfl

/-- With zero weight `L = 0`, `Matrix.IsGLSSol` reduces to `Matrix.IsLeastSquaresSol`. -/
theorem isGLSSol_zero_right (K : Matrix m n 𝕜) (g : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    K.IsGLSSol (0 : Matrix p n 𝕜) g x ↔ K.IsLeastSquaresSol g x := by simp

private lemma isLeastSquaresSol_add_of_mem_ker {K : Matrix m n 𝕜} {g : EuclideanSpace 𝕜 m}
    {x z : EuclideanSpace 𝕜 n} (hx : K.IsLeastSquaresSol g x)
    (hz : z ∈ LinearMap.ker K.toEuclideanLin) :
    K.IsLeastSquaresSol g (x + z) := by
  classical
  rw [isLeastSquaresSol_iff_toEuclideanLin_eq, map_add, LinearMap.mem_ker.mp hz, add_zero]
  exact isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx

end GLSSolDefs

section GLSSolOptimality

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p]

/-- **Normal-equation and joint-Gram orthogonality criterion for GLS.** A vector `x` solves the
generalized linear least-squares problem `K.IsGLSSol L g x` if and only if
`Kᴴ (K x - g) = 0` and `⟪(K.jointGram L) x, z⟫_𝕜 = 0` for every `z ∈ ker K`. -/
theorem isGLSSol_iff_normal_and_jointGram_orthog {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} :
    K.IsGLSSol L g x ↔
      Kᴴ.toEuclideanLin (K.toEuclideanLin x - g) = 0 ∧
        ∀ z ∈ LinearMap.ker K.toEuclideanLin, ⟪(K.jointGram L).toEuclideanLin x, z⟫_𝕜 = 0 := by
  have hnorm_eq :
      K.IsLeastSquaresSol g x ↔ Kᴴ.toEuclideanLin (K.toEuclideanLin x - g) = 0 := by
    rw [isLeastSquaresSol_iff_normal_eq, map_sub, sub_eq_zero, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [isGLSSol_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hnorm_eq.mp hx, fun z hz ↦ ?_⟩, fun ⟨hnorm, horth⟩ ↦ ?_⟩
  · rw [inner_jointGram_toEuclideanLin_left, LinearMap.mem_ker.mp hz, inner_zero_right, zero_add]
    set u := L.toEuclideanLin x
    set v := L.toEuclideanLin z
    by_cases hv : v = 0
    · rw [hv, inner_zero_right]
    · have hv_norm : (‖v‖ : 𝕜) ^ 2 ≠ 0 := by
        exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
      set c : 𝕜 := -(⟪v, u⟫_𝕜 / ((‖v‖ : 𝕜) ^ 2))
      have hcz : c • z ∈ LinearMap.ker K.toEuclideanLin := Submodule.smul_mem _ c hz
      have hy : K.IsLeastSquaresSol g (x + c • z) := isLeastSquaresSol_add_of_mem_ker hx hcz
      have hle_sq : ‖u‖ ^ 2 ≤ ‖u + c • v‖ ^ 2 := by
        have hle := hmin (x + c • z) hy
        rw [map_add, map_smul] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hvu : ⟪v, u + c • v⟫_𝕜 = 0 := by
        rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        have hmul : c * (‖v‖ : 𝕜) ^ 2 = -⟪v, u⟫_𝕜 := by
          dsimp [c]; rw [neg_mul, div_mul_cancel₀ _ hv_norm]
        rw [hmul, add_neg_cancel]
      have horth_cv : ⟪u + c • v, -(c • v)⟫_𝕜 = 0 := by
        rw [inner_neg_right, ← inner_conj_symm, inner_smul_left, hvu, mul_zero, map_zero,
          neg_zero]
      have hpyth : ‖u‖ ^ 2 = ‖u + c • v‖ ^ 2 + ‖c • v‖ ^ 2 := by
        conv_lhs => rw [show u = (u + c • v) + -(c • v) by abel]
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_cv, norm_neg, ← sq,
          ← sq]
      have hcv0 : c • v = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖c • v‖]))
      have hc0 : c = 0 := (smul_eq_zero.mp hcv0).resolve_right hv
      have hvu0 : ⟪v, u⟫_𝕜 = 0 := by
        dsimp [c] at hc0
        exact (div_eq_zero_iff.mp (neg_eq_zero.mp hc0)).resolve_right hv_norm
      rw [← inner_conj_symm, hvu0, map_zero]
  · have hx : K.IsLeastSquaresSol g x := hnorm_eq.mpr hnorm
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hdiff : y - x ∈ LinearMap.ker K.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy,
        isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx, sub_self]
    have hLorth : ⟪L.toEuclideanLin x, L.toEuclideanLin (y - x)⟫_𝕜 = 0 := by
      have h := horth (y - x) hdiff
      rwa [inner_jointGram_toEuclideanLin_left, LinearMap.mem_ker.mp hdiff, inner_zero_right,
        zero_add] at h
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy_split : L.toEuclideanLin y = L.toEuclideanLin x + L.toEuclideanLin (y - x) := by
      rw [← map_add, add_sub_cancel]
    rw [hy_split, sq (‖L.toEuclideanLin x + L.toEuclideanLin (y - x)‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hLorth, ← sq, ← sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Eldén's weighted pseudoinverse solves the GLS problem**:
`(K.weightedPinv L).toEuclideanLin g` is a generalized linear least-squares solution for
`(K, L, g)`. -/
theorem isGLSSol_weightedPinv (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) (g : EuclideanSpace 𝕜 m) :
    K.IsGLSSol L g ((K.weightedPinv L).toEuclideanLin g) := by
  set x₀ := (K.weightedPinv L).toEuclideanLin g
  rw [isGLSSol_iff_normal_and_jointGram_orthog]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hls : K.IsLeastSquaresSol g x₀ := by
      rw [isLeastSquaresSol_iff_toEuclideanLin_eq]
      dsimp [x₀]
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_weightedPinv]
    have hnorm := isLeastSquaresSol_iff_normal_eq.mp hls
    rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] at hnorm
    rw [map_sub, hnorm, sub_self]
  · have hpz : K.nullSpaceProj.toEuclideanLin z = z := by
      rw [toEuclideanLin_nullSpaceProj_eq_starProjection_ker, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff]
      exact hz
    calc ⟪(K.jointGram L).toEuclideanLin x₀, z⟫_𝕜
        = ⟪(K.jointGram L).toEuclideanLin x₀, K.nullSpaceProj.toEuclideanLin z⟫_𝕜 := by rw [hpz]
      _ = ⟪(K.nullSpaceProj * K.jointGram L * K.weightedPinv L).toEuclideanLin g, z⟫_𝕜 := by
          rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
            conjTranspose_nullSpaceProj]
          dsimp [x₀]
          simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
      _ = 0 := by
          rw [nullSpaceProj_mul_jointGram_mul_weightedPinv, map_zero, LinearMap.zero_apply,
            inner_zero_left]

/-- **Kernel characterization of GLS solutions.** `x` solves `K.IsGLSSol L g x` if and only if
`x - (K.weightedPinv L).toEuclideanLin g ∈ ker (K.jointGram L).toEuclideanLin`. -/
theorem isGLSSol_iff_sub_mem_ker_jointGram {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} :
    K.IsGLSSol L g x ↔
      x - (K.weightedPinv L).toEuclideanLin g ∈ LinearMap.ker (K.jointGram L).toEuclideanLin := by
  set x₀ := (K.weightedPinv L).toEuclideanLin g
  have hx₀ : K.IsGLSSol L g x₀ := isGLSSol_weightedPinv K L g
  refine ⟨fun hx ↦ ?_, fun hker ↦ ?_⟩
  · obtain ⟨_, hox⟩ := isGLSSol_iff_normal_and_jointGram_orthog.mp hx
    obtain ⟨_, hox₀⟩ := isGLSSol_iff_normal_and_jointGram_orthog.mp hx₀
    have hdK : x - x₀ ∈ LinearMap.ker K.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx.1,
        isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx₀.1, sub_self]
    have hinner : ⟪(K.jointGram L).toEuclideanLin (x - x₀), x - x₀⟫_𝕜 = 0 := by
      rw [map_sub, inner_sub_left, hox (x - x₀) hdK, hox₀ (x - x₀) hdK, sub_zero]
    have hre := re_inner_jointGram_toEuclideanLin_self K L (x - x₀)
    rw [hinner, map_zero] at hre
    have h1 : 0 ≤ ‖K.toEuclideanLin (x - x₀)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖L.toEuclideanLin (x - x₀)‖ ^ 2 := sq_nonneg _
    rw [ker_toEuclideanLin_jointGram, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rw [ker_toEuclideanLin_jointGram, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
      map_sub, map_sub, sub_eq_zero, sub_eq_zero] at hker
    obtain ⟨hKx, hLx⟩ := hker
    rw [isGLSSol_iff]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [isLeastSquaresSol_iff_toEuclideanLin_eq, hKx]
      exact isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx₀.1
    · rw [hLx]; exact hx₀.2 y hy

/-- **Affine solution-set structure of GLS**: the set of GLS solutions for `(K, L, g)` is the
coset `(K.weightedPinv L).toEuclideanLin g + ker (K.jointGram L).toEuclideanLin`. -/
theorem setOf_isGLSSol_eq (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) (g : EuclideanSpace 𝕜 m) :
    {x | K.IsGLSSol L g x} =
      (fun z ↦ (K.weightedPinv L).toEuclideanLin g + z) ''
        (LinearMap.ker (K.jointGram L).toEuclideanLin : Set (EuclideanSpace 𝕜 n)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
    isGLSSol_iff_sub_mem_ker_jointGram]
  refine ⟨fun hx ↦ ⟨x - (K.weightedPinv L).toEuclideanLin g, hx, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rwa [add_sub_cancel_left]

/-- `(K.weightedPinv L).toEuclideanLin g` is the unique GLS solution lying in
`range (K.jointGram L).toEuclideanLin`. -/
theorem mem_range_jointGram_and_isGLSSol_iff {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} :
    x ∈ LinearMap.range (K.jointGram L).toEuclideanLin ∧ K.IsGLSSol L g x ↔
      x = (K.weightedPinv L).toEuclideanLin g := by
  set x₀ := (K.weightedPinv L).toEuclideanLin g
  have hx₀_range : x₀ ∈ LinearMap.range (K.jointGram L).toEuclideanLin :=
    range_toEuclideanLin_weightedPinv_le K L ⟨g, rfl⟩
  refine ⟨fun ⟨hrange, hgls⟩ ↦ ?_, ?_⟩
  · have hsub_range : x - x₀ ∈ (LinearMap.ker (K.jointGram L).toEuclideanLin)ᗮ := by
      rw [ker_toEuclideanLin_jointGram, ← range_toEuclideanLin_jointGram]
      exact Submodule.sub_mem _ hrange hx₀_range
    have hsub_ker : x - x₀ ∈ LinearMap.ker (K.jointGram L).toEuclideanLin :=
      isGLSSol_iff_sub_mem_ker_jointGram.mp hgls
    have hbot : x - x₀ ∈ (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) := by
      rw [← Submodule.inf_orthogonal_eq_bot (LinearMap.ker (K.jointGram L).toEuclideanLin)]
      exact ⟨hsub_ker, hsub_range⟩
    rw [Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp hbot
  · rintro rfl
    exact ⟨hx₀_range, isGLSSol_weightedPinv K L g⟩

/-- **Pythagorean minimum-norm decomposition for GLS**: for every GLS solution `x` of `(K, L, g)`,
`‖x‖ ^ 2` splits into `‖(K.weightedPinv L).toEuclideanLin g‖ ^ 2` plus
`‖x - (K.weightedPinv L).toEuclideanLin g‖ ^ 2`. -/
theorem norm_sq_eq_norm_weightedPinv_sq_add_norm_sub_sq {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : K.IsGLSSol L g x) :
    ‖x‖ ^ 2 =
      ‖(K.weightedPinv L).toEuclideanLin g‖ ^ 2 +
        ‖x - (K.weightedPinv L).toEuclideanLin g‖ ^ 2 := by
  set x₀ := (K.weightedPinv L).toEuclideanLin g
  have hx₀_orth : x₀ ∈ (LinearMap.ker (K.jointGram L).toEuclideanLin)ᗮ := by
    rw [ker_toEuclideanLin_jointGram, ← range_toEuclideanLin_jointGram]
    exact range_toEuclideanLin_weightedPinv_le K L ⟨g, rfl⟩
  have hd_ker : x - x₀ ∈ LinearMap.ker (K.jointGram L).toEuclideanLin :=
    isGLSSol_iff_sub_mem_ker_jointGram.mp hx
  have horth : ⟪x₀, x - x₀⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hx₀_orth (x - x₀) hd_ker
  conv_lhs => rw [(add_sub_cancel x₀ x).symm]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- `(K.weightedPinv L).toEuclideanLin g` has minimum Euclidean norm among all GLS solutions of
`(K, L, g)`. -/
theorem norm_weightedPinv_le_of_isGLSSol {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} (hx : K.IsGLSSol L g x) :
    ‖(K.weightedPinv L).toEuclideanLin g‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_weightedPinv_sq_add_norm_sub_sq hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Minimum-norm characterization of Eldén's weighted pseudoinverse**:
`x = (K.weightedPinv L).toEuclideanLin g` if and only if `x` is a GLS solution of minimal
Euclidean norm. -/
theorem eq_weightedPinv_iff_isGLSSol_and_forall_norm_le {K : Matrix m n 𝕜} {L : Matrix p n 𝕜}
    {g : EuclideanSpace 𝕜 m} {x : EuclideanSpace 𝕜 n} :
    x = (K.weightedPinv L).toEuclideanLin g ↔
      K.IsGLSSol L g x ∧ ∀ y : EuclideanSpace 𝕜 n, K.IsGLSSol L g y → ‖x‖ ≤ ‖y‖ := by
  refine ⟨?_, fun ⟨hx, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨isGLSSol_weightedPinv K L g, fun _ hy ↦ norm_weightedPinv_le_of_isGLSSol hy⟩
  · have hle : ‖x‖ ^ 2 ≤ ‖(K.weightedPinv L).toEuclideanLin g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ (isGLSSol_weightedPinv K L g)) 2
    have hsq := norm_sq_eq_norm_weightedPinv_sq_add_norm_sub_sq hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg ‖x - (K.weightedPinv L).toEuclideanLin g‖])))

end GLSSolOptimality

section GLSSolExistsUnique

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- Existence and uniqueness of a GLS solution in `range (K.jointGram L).toEuclideanLin`. -/
theorem existsUnique_mem_range_jointGram_isGLSSol (K : Matrix m n 𝕜) (L : Matrix p n 𝕜)
    (g : EuclideanSpace 𝕜 m) :
    ∃! x : EuclideanSpace 𝕜 n,
      x ∈ LinearMap.range (K.jointGram L).toEuclideanLin ∧ K.IsGLSSol L g x := by
  classical
  exact ⟨(K.weightedPinv L).toEuclideanLin g, mem_range_jointGram_and_isGLSSol_iff.mpr rfl,
    fun _ hx ↦ mem_range_jointGram_and_isGLSSol_iff.mp hx⟩

end GLSSolExistsUnique

section GLSSolReal

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]

/-- Real symmetric specialization of `Matrix.isGLSSol_iff_normal_and_jointGram_orthog`: over `ℝ`,
`K.IsGLSSol L g x` holds if and only if `Kᵀ (K x - g) = 0` and
`⟪x, (Kᵀ * K + Lᵀ * L) z⟫_ℝ = 0` for all `z ∈ ker K`. -/
theorem isGLSSol_iff_normal_and_jointGram_orthog_real {K : Matrix m n ℝ} {L : Matrix p n ℝ}
    {g : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    K.IsGLSSol L g x ↔
      Kᵀ.toEuclideanLin (K.toEuclideanLin x - g) = 0 ∧
        ∀ z ∈ LinearMap.ker K.toEuclideanLin, ⟪x, (Kᵀ * K + Lᵀ * L).toEuclideanLin z⟫_ℝ = 0 := by
  rw [isGLSSol_iff_normal_and_jointGram_orthog, conjTranspose_eq_transpose_of_trivial]
  refine and_congr_right' (forall₂_congr fun z _ ↦ ?_)
  have hadj : (K.jointGram L).toEuclideanLin.adjoint = (Kᵀ * K + Lᵀ * L).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_jointGram, jointGram_def,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  rw [← LinearMap.adjoint_inner_right, hadj]

end GLSSolReal

/-! ### 2. Joint Gram Range Space (`Matrix.GramRangeSpace`) and `Matrix.gramRangeOp` -/

section GramRangeSpaceCarrier

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- The **joint Gram range space** `(range(Kᵀ K + Lᵀ L), ⟪·, ·⟫_M)` equipped with the positive
definite inner product `⟪u, v⟫ = ⟪(Kᵀ K + Lᵀ L) u, v⟫_ℝ = ⟪K u, K v⟫_ℝ + ⟪L u, L v⟫_ℝ`. Wrapping
the range submodule in a dedicated structure avoids any typeclass diamond with the ambient
Euclidean `Subtype` norm. -/
@[ext]
structure GramRangeSpace (K : Matrix m n ℝ) (L : Matrix p n ℝ) where
  /-- Ambient vector in `EuclideanSpace ℝ n`. -/
  val : EuclideanSpace ℝ n
  /-- Membership of `val` in `LinearMap.range (K.jointGram L).toEuclideanLin`. -/
  property : val ∈ LinearMap.range (K.jointGram L).toEuclideanLin

namespace GramRangeSpace

section AlgebraicStructure

variable {K : Matrix m n ℝ} {L : Matrix p n ℝ}

/-- Zero vector in `Matrix.GramRangeSpace K L`. -/
instance instZero : Zero (GramRangeSpace K L) := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Vector addition in `Matrix.GramRangeSpace K L`. -/
instance instAdd : Add (GramRangeSpace K L) :=
  ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.property v.property⟩⟩

/-- Vector negation in `Matrix.GramRangeSpace K L`. -/
instance instNeg : Neg (GramRangeSpace K L) :=
  ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.property⟩⟩

/-- Vector subtraction in `Matrix.GramRangeSpace K L`. -/
instance instSub : Sub (GramRangeSpace K L) :=
  ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.property v.property⟩⟩

/-- Natural-number scalar multiplication on `Matrix.GramRangeSpace K L`. -/
instance instSMulNat : SMul ℕ (GramRangeSpace K L) :=
  ⟨fun k u ↦ ⟨k • u.val, by
    simpa only [Nat.cast_smul_eq_nsmul] using Submodule.smul_mem _ (k : ℝ) u.property⟩⟩

/-- Integer scalar multiplication on `Matrix.GramRangeSpace K L`. -/
instance instSMulInt : SMul ℤ (GramRangeSpace K L) :=
  ⟨fun k u ↦ ⟨k • u.val, by
    simpa only [Int.cast_smul_eq_zsmul] using Submodule.smul_mem _ (k : ℝ) u.property⟩⟩

/-- Real scalar multiplication on `Matrix.GramRangeSpace K L`. -/
instance instSMulReal : SMul ℝ (GramRangeSpace K L) :=
  ⟨fun r u ↦ ⟨r • u.val, Submodule.smul_mem _ r u.property⟩⟩

@[simp, grind =] theorem val_zero : (0 : GramRangeSpace K L).val = 0 := rfl

@[simp, grind =] theorem val_add (u v : GramRangeSpace K L) : (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg (u : GramRangeSpace K L) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub (u v : GramRangeSpace K L) : (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_nsmul (k : ℕ) (u : GramRangeSpace K L) :
    (k • u).val = k • u.val := rfl

@[simp, grind =] theorem val_zsmul (k : ℤ) (u : GramRangeSpace K L) :
    (k • u).val = k • u.val := rfl

@[simp, grind =] theorem val_smul (r : ℝ) (u : GramRangeSpace K L) :
    (r • u).val = r • u.val := rfl

/-- `Matrix.GramRangeSpace K L` is an additive commutative group under ambient operations. -/
instance instAddCommGroup : AddCommGroup (GramRangeSpace K L) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ GramRangeSpace.ext) val_zero val_add val_neg
    val_sub (fun u k ↦ val_nsmul k u) (fun u k ↦ val_zsmul k u)

/-- `Matrix.GramRangeSpace K L` is a real vector space under ambient scalar multiplication. -/
instance instModule : Module ℝ (GramRangeSpace K L) :=
  Function.Injective.module ℝ { toFun := val, map_zero' := val_zero, map_add' := val_add }
    (fun _ _ ↦ GramRangeSpace.ext) val_smul

end AlgebraicStructure

/-- Canonical `ℝ`-linear equivalence between `Matrix.GramRangeSpace K L` and the ambient submodule
`LinearMap.range (K.jointGram L).toEuclideanLin`. -/
def equivRange (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    GramRangeSpace K L ≃ₗ[ℝ] LinearMap.range (K.jointGram L).toEuclideanLin where
  toFun u := ⟨u.val, u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨w.val, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coe_equivRange_apply {K : Matrix m n ℝ} {L : Matrix p n ℝ}
    (u : GramRangeSpace K L) :
    ((equivRange K L u : LinearMap.range (K.jointGram L).toEuclideanLin) :
      EuclideanSpace ℝ n) = u.val := by rfl

@[simp, grind =] theorem val_equivRange_symm_apply {K : Matrix m n ℝ} {L : Matrix p n ℝ}
    (w : LinearMap.range (K.jointGram L).toEuclideanLin) :
    ((equivRange K L).symm w).val = (w : EuclideanSpace ℝ n) := by rfl

/-- `Matrix.GramRangeSpace K L` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    FiniteDimensional ℝ (GramRangeSpace K L) :=
  Module.Finite.equiv (equivRange K L).symm

/-- `InnerProductSpace.Core` structure on `Matrix.GramRangeSpace K L` induced by the joint Gram
quadratic form `⟪(K.jointGram L) u, v⟫_ℝ`. -/
@[expose, instance_reducible]
noncomputable def innerProductCore (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    InnerProductSpace.Core ℝ (GramRangeSpace K L) where
  inner u v := ⟪(K.jointGram L).toEuclideanLin u.val, v.val⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    rw [inner_jointGram_toEuclideanLin_left, inner_jointGram_toEuclideanLin_left,
      real_inner_comm (K.toEuclideanLin v.val), real_inner_comm (L.toEuclideanLin v.val)]
  re_inner_nonneg u := by
    have h := re_inner_jointGram_toEuclideanLin_self K L u.val
    simp only [RCLike.re_to_real] at h ⊢; rw [h]; positivity
  add_left u v w := by rw [val_add, map_add, inner_add_left]
  smul_left u v r := by simp only [val_smul, map_smul, inner_smul_left, RCLike.conj_to_real]
  definite u hu := by
    have hre := re_inner_jointGram_toEuclideanLin_self K L u.val
    simp only [RCLike.re_to_real] at hre; rw [hu] at hre
    have h1 := sq_nonneg ‖K.toEuclideanLin u.val‖
    have h2 := sq_nonneg ‖L.toEuclideanLin u.val‖
    have hker : u.val ∈ LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin :=
      ⟨LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
        LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))⟩
    have horth : u.val ∈ (LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)ᗮ := by
      rw [← range_toEuclideanLin_jointGram]; exact u.property
    have hbot : u.val ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ n)) := by
      rw [← Submodule.inf_orthogonal_eq_bot
        (LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)]
      exact ⟨hker, horth⟩
    rw [Submodule.mem_bot] at hbot; exact GramRangeSpace.ext hbot

/-- Normed additive commutative group structure on `Matrix.GramRangeSpace K L` induced by the
joint Gram inner product. -/
noncomputable instance instNormedAddCommGroup (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    NormedAddCommGroup (GramRangeSpace K L) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (GramRangeSpace K L) _ _ _ (innerProductCore K L)

/-- Real inner-product space structure on `Matrix.GramRangeSpace K L` with inner product
`⟪u, v⟫_ℝ = ⟪(K.jointGram L) u, v⟫_ℝ = ⟪K u, K v⟫_ℝ + ⟪L u, L v⟫_ℝ`. -/
noncomputable instance instInnerProductSpace (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    InnerProductSpace ℝ (GramRangeSpace K L) :=
  InnerProductSpace.ofCore (innerProductCore K L).toCore

/-- Joint-Gram formula for the inner product on `Matrix.GramRangeSpace K L`. -/
theorem inner_eq_jointGram {K : Matrix m n ℝ} {L : Matrix p n ℝ} (u v : GramRangeSpace K L) :
    ⟪u, v⟫_ℝ = ⟪(K.jointGram L).toEuclideanLin u.val, v.val⟫_ℝ := rfl

/-- Expanded bilinear formula for the inner product on `Matrix.GramRangeSpace K L`. -/
@[simp, grind =] theorem inner_apply {K : Matrix m n ℝ} {L : Matrix p n ℝ}
    (u v : GramRangeSpace K L) :
    ⟪u, v⟫_ℝ = ⟪K.toEuclideanLin u.val, K.toEuclideanLin v.val⟫_ℝ +
      ⟪L.toEuclideanLin u.val, L.toEuclideanLin v.val⟫_ℝ :=
  inner_jointGram_toEuclideanLin_left K L u.val v.val

/-- Squared norm formula on `Matrix.GramRangeSpace K L`. -/
@[simp, grind =] theorem norm_sq_eq {K : Matrix m n ℝ} {L : Matrix p n ℝ}
    (u : GramRangeSpace K L) :
    ‖u‖ ^ 2 = ‖K.toEuclideanLin u.val‖ ^ 2 + ‖L.toEuclideanLin u.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

end GramRangeSpace

/-- The restricted linear operator `gramRangeOp K L : GramRangeSpace K L →ₗ[ℝ] EuclideanSpace ℝ m`
sending `v ↦ K.toEuclideanLin v.val`. -/
noncomputable def gramRangeOp (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    GramRangeSpace K L →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun v := K.toEuclideanLin v.val
  map_add' u v := by rw [GramRangeSpace.val_add, map_add]
  map_smul' r u := by rw [GramRangeSpace.val_smul, map_smul, RingHom.id_apply]

/-- Definitional formula for `Matrix.gramRangeOp`. -/
theorem gramRangeOp_def (K : Matrix m n ℝ) (L : Matrix p n ℝ) (v : GramRangeSpace K L) :
    gramRangeOp K L v = K.toEuclideanLin v.val := by rfl

@[simp, grind =] theorem gramRangeOp_apply (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (v : GramRangeSpace K L) : gramRangeOp K L v = K.toEuclideanLin v.val := by rfl

/-- `Matrix.gramRangeOp K L` is a contraction with respect to the joint Gram norm:
`‖gramRangeOp K L v‖ ≤ ‖v‖`. -/
theorem norm_gramRangeOp_apply_le (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (v : GramRangeSpace K L) : ‖gramRangeOp K L v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [GramRangeSpace.norm_sq_eq, gramRangeOp_apply]
  exact le_add_of_nonneg_right (sq_nonneg _)

end GramRangeSpaceCarrier

/-! ### 3. Stacked Pseudoinverse, Adjoint, and Operator Moore–Penrose Realization -/

section StackedPinv

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype p] [DecidableEq p]

/-- **Stacked least-squares representation of `(K.jointGram L).pinv * Kᵀ`**: for every
`u : EuclideanSpace ℝ m`, the minimum 2-norm least-squares solution
`(Matrix.fromRows K L).pinv.toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp 0))` coincides with
`((K.jointGram L).pinv * Kᵀ).toEuclideanLin u`. -/
theorem pinv_fromRows_inl_eq_pinv_jointGram_mul_transpose (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (u : EuclideanSpace ℝ m) :
    (Matrix.fromRows K L).pinv.toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp 0)) =
      ((K.jointGram L).pinv * Kᵀ).toEuclideanLin u := by
  have hgram : (fromRows K L)ᵀ * fromRows K L = K.jointGram L := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using conjTranspose_fromRows_mul_self K L
  have hpinv : (fromRows K L).pinv = (K.jointGram L).pinv * fromCols Kᵀ Lᵀ := by
    rw [← pinv_transpose_mul_self_mul_transpose (fromRows K L), hgram, transpose_fromRows]
  refine (WithLp.ofLp_injective 2) ?_
  change (fromRows K L).pinv *ᵥ Sum.elim u.ofLp 0 = ((K.jointGram L).pinv * Kᵀ) *ᵥ u.ofLp
  rw [hpinv, ← mulVec_mulVec, fromCols_mulVec_sumElim, mulVec_zero, add_zero, mulVec_mulVec]

end StackedPinv

section GramRangeOpAdjointAndMP

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]

/-- **Adjoint of `Matrix.gramRangeOp` on `GramRangeSpace K L`**: for every
`y : EuclideanSpace ℝ m`, `((gramRangeOp K L).adjoint y).val = ((K.jointGram L).pinv * Kᵀ) y`. -/
theorem val_adjoint_gramRangeOp (K : Matrix m n ℝ) (L : Matrix p n ℝ) (y : EuclideanSpace ℝ m) :
    ((gramRangeOp K L).adjoint y).val = ((K.jointGram L).pinv * Kᵀ).toEuclideanLin y := by
  set G := K.jointGram L
  have hGpinv : G * (G.pinv * G.pinv) = G.pinv := by
    rw [← Matrix.mul_assoc, ← rangeProj_def, ← (isHermitian_jointGram K L).pinv_mul_eq_rangeProj,
      pinv_mul_self_mul_pinv]
  have hz_mem : (G.pinv * Kᵀ).toEuclideanLin y ∈ LinearMap.range G.toEuclideanLin := by
    refine ⟨(G.pinv * G.pinv * Kᵀ).toEuclideanLin y, ?_⟩
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← toEuclideanLin, ← Matrix.mul_assoc G,
      hGpinv]
  let w : GramRangeSpace K L := ⟨(G.pinv * Kᵀ).toEuclideanLin y, hz_mem⟩
  have hw : w = (gramRangeOp K L).adjoint y := by
    refine ext_inner_left ℝ fun u ↦ ?_
    have hGK : G * G.pinv * Kᵀ = Kᵀ := by
      simpa only [rangeProj_def, conjTranspose_eq_transpose_of_trivial] using
        rangeProj_jointGram_mul_conjTranspose_left K L
    calc ⟪u, w⟫_ℝ = ⟪G.toEuclideanLin u.val, (G.pinv * Kᵀ).toEuclideanLin y⟫_ℝ :=
          GramRangeSpace.inner_eq_jointGram u w
      _ = ⟪u.val, (Gᴴ * (G.pinv * Kᵀ)).toEuclideanLin y⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      _ = ⟪u.val, Kᵀ.toEuclideanLin y⟫_ℝ := by
          rw [conjTranspose_jointGram, ← Matrix.mul_assoc, hGK]
      _ = ⟪gramRangeOp K L u, y⟫_ℝ := by
          rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right, gramRangeOp_apply]
      _ = ⟪u, (gramRangeOp K L).adjoint y⟫_ℝ := (LinearMap.adjoint_inner_right _ u y).symm
  exact congrArg GramRangeSpace.val hw.symm

private noncomputable def weightedPinvToGramRange (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    EuclideanSpace ℝ m →ₗ[ℝ] GramRangeSpace K L where
  toFun g :=
    ⟨(K.weightedPinv L).toEuclideanLin g, range_toEuclideanLin_weightedPinv_le K L ⟨g, rfl⟩⟩
  map_add' g₁ g₂ := GramRangeSpace.ext (map_add _ g₁ g₂)
  map_smul' r g := GramRangeSpace.ext (map_smul _ r g)

private lemma isMoorePenroseInverse_gramRangeOp_weightedPinvToGramRange
    (K : Matrix m n ℝ) (L : Matrix p n ℝ) :
    (gramRangeOp K L).IsMoorePenroseInverse (weightedPinvToGramRange K L) where
  comp_comp_self := LinearMap.ext fun u ↦ by
    change K.toEuclideanLin ((K.weightedPinv L).toEuclideanLin (K.toEuclideanLin u.val)) =
      K.toEuclideanLin u.val
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
      mul_weightedPinv_mul_self]
  comp_comp_self' := LinearMap.ext fun g ↦ GramRangeSpace.ext <| by
    change (K.weightedPinv L).toEuclideanLin
        (K.toEuclideanLin ((K.weightedPinv L).toEuclideanLin g)) =
      (K.weightedPinv L).toEuclideanLin g
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
      weightedPinv_mul_mul_weightedPinv]
  isSymmetric_comp := fun y₁ y₂ ↦ by
    have hcomp : gramRangeOp K L ∘ₗ weightedPinvToGramRange K L =
        (K * K.pinv).toEuclideanLin := by
      refine LinearMap.ext fun y ↦ ?_
      change K.toEuclideanLin ((K.weightedPinv L).toEuclideanLin y) =
        (K * K.pinv).toEuclideanLin y
      rw [← mul_weightedPinv K L]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp]; exact (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_mul_pinv K)) y₁ y₂
  isSymmetric_comp' := fun u v ↦ by
    change ⟪(K.jointGram L).toEuclideanLin
        ((K.weightedPinv L).toEuclideanLin (K.toEuclideanLin u.val)), v.val⟫_ℝ =
      ⟪(K.jointGram L).toEuclideanLin u.val,
        (K.weightedPinv L).toEuclideanLin (K.toEuclideanLin v.val)⟫_ℝ
    have hsym := isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_jointGram_mul_weightedPinv_mul K L) u.val v.val
    have hlhs : (K.jointGram L).toEuclideanLin
        ((K.weightedPinv L).toEuclideanLin (K.toEuclideanLin u.val)) =
        (K.jointGram L * K.weightedPinv L * K).toEuclideanLin u.val := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
    have hrhs : ⟪(K.jointGram L).toEuclideanLin u.val,
        (K.weightedPinv L).toEuclideanLin (K.toEuclideanLin v.val)⟫_ℝ =
        ⟪u.val, (K.jointGram L * K.weightedPinv L * K).toEuclideanLin v.val⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_jointGram]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
    rw [hlhs, hrhs]; exact hsym

/-- **Operator Moore–Penrose realization of Eldén's weighted pseudoinverse**: for every
`g : EuclideanSpace ℝ m`, the ambient vector of `(gramRangeOp K L).moorePenroseInverse g` equals
`(K.weightedPinv L).toEuclideanLin g`. -/
theorem val_moorePenroseInverse_gramRangeOp (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) :
    ((gramRangeOp K L).moorePenroseInverse g).val = (K.weightedPinv L).toEuclideanLin g := by
  have heq : weightedPinvToGramRange K L = (gramRangeOp K L).moorePenroseInverse :=
    (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse (gramRangeOp K L)).mp
      (isMoorePenroseInverse_gramRangeOp_weightedPinvToGramRange K L)
  exact congrArg (fun T : EuclideanSpace ℝ m →ₗ[ℝ] GramRangeSpace K L ↦ (T g).val) heq.symm

end GramRangeOpAdjointAndMP

section GramRangeOpVariational

variable {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

private lemma eq_of_isMoorePenroseInverse_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : E →ₗ[ℝ] F} {B : F →ₗ[ℝ] E} (h : A.IsMoorePenroseInverse B) (g : F) (v : E) :
    v = B g ↔ (∀ w : E, ‖A v - g‖ ≤ ‖A w - g‖) ∧
      (∀ w : E, (∀ z : E, ‖A w - g‖ ≤ ‖A z - g‖) → ‖v‖ ≤ ‖w‖) := by
  set v₀ := B g
  have hres_orth (u : E) : ⟪A u, A v₀ - g⟫_ℝ = 0 := by
    rw [inner_sub_right]
    have hsym : ⟪A u, (A ∘ₗ B) g⟫_ℝ = ⟪A u, g⟫_ℝ := by
      rw [← h.isSymmetric_comp (A u) g, LinearMap.comp_apply, h.apply_apply_apply u]
    simpa only [LinearMap.comp_apply, v₀] using sub_eq_zero.mpr hsym
  have hres_pyth (w : E) : ‖A w - g‖ ^ 2 = ‖A (w - v₀)‖ ^ 2 + ‖A v₀ - g‖ ^ 2 := by
    have hsplit : A w - g = A (w - v₀) + (A v₀ - g) := by rw [map_sub]; abel
    rw [hsplit, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hres_orth (w - v₀)), ← sq, ← sq]
  have hv₀_ls (w : E) : ‖A v₀ - g‖ ≤ ‖A w - g‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hres_pyth w]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hnorm_pyth {w : E} (hw : ∀ z : E, ‖A w - g‖ ≤ ‖A z - g‖) :
      ‖w‖ ^ 2 = ‖v₀‖ ^ 2 + ‖w - v₀‖ ^ 2 := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hw v₀) 2
    rw [hres_pyth w] at hle
    have hAw : A (w - v₀) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖A (w - v₀)‖]))
    have horth : ⟪v₀, w - v₀⟫_ℝ = 0 := by
      have hv₀_eq : (B ∘ₗ A) v₀ = v₀ := h.apply_apply_apply' g
      calc ⟪v₀, w - v₀⟫_ℝ = ⟪(B ∘ₗ A) v₀, w - v₀⟫_ℝ := by rw [hv₀_eq]
        _ = ⟪v₀, (B ∘ₗ A) (w - v₀)⟫_ℝ := h.isSymmetric_comp' v₀ (w - v₀)
        _ = 0 := by rw [LinearMap.comp_apply, hAw, map_zero, inner_zero_right]
    conv_lhs => rw [(add_sub_cancel v₀ w).symm]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  refine ⟨?_, fun ⟨hls, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨hv₀_ls, fun w hw ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    rw [hnorm_pyth hw]; exact le_add_of_nonneg_right (sq_nonneg _)
  · have hle : ‖v‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmin v₀ hv₀_ls) 2
    have hsq := hnorm_pyth hls
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖v - v₀‖])))

/-- **Variational minimum-norm characterization of `(gramRangeOp K L).moorePenroseInverse g`**:
`v = (gramRangeOp K L).moorePenroseInverse g` if and only if `v` minimizes
`‖gramRangeOp K L · - g‖` over `GramRangeSpace K L` and has minimal `GramRangeSpace` norm among
all such minimizers. -/
theorem eq_moorePenroseInverse_gramRangeOp_iff (K : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (v : GramRangeSpace K L) :
    v = (gramRangeOp K L).moorePenroseInverse g ↔
      (∀ w : GramRangeSpace K L, ‖gramRangeOp K L v - g‖ ≤ ‖gramRangeOp K L w - g‖) ∧
        (∀ w : GramRangeSpace K L,
          (∀ z : GramRangeSpace K L, ‖gramRangeOp K L w - g‖ ≤ ‖gramRangeOp K L z - g‖) →
            ‖v‖ ≤ ‖w‖) :=
  eq_of_isMoorePenroseInverse_iff (gramRangeOp K L).isMoorePenroseInverse_moorePenroseInverse g v

end GramRangeOpVariational

/-! ### 4. Concrete `Fin 2` Separation Witnesses -/

section FinTwoWitnesses

private lemma not_isGLSSol_pinv_fin_two_proj_upper :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ¬ K.IsGLSSol L g (K.pinv.toEuclideanLin g) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  change ¬ K.IsGLSSol L g (K.pinv.toEuclideanLin g)
  intro hgls
  have hKy : K.toEuclideanLin y = g := by ext i; fin_cases i <;> simp [K, y, g, toLpLin_apply]
  have hy : K.IsLeastSquaresSol g y := isLeastSquaresSol_of_toEuclideanLin_eq hKy
  have hLy : L.toEuclideanLin y = 0 := by ext i; fin_cases i <;> simp [L, y, toLpLin_apply]
  have hKpinv : K.pinv = K := pinv_fin_two_proj
  have hKg : K.toEuclideanLin g = g := by ext i; fin_cases i <;> simp [K, g, toLpLin_apply]
  have hLKg_ne : L.toEuclideanLin (K.pinv.toEuclideanLin g) ≠ 0 := by
    rw [hKpinv, hKg]; intro h0
    simpa [L, g, toLpLin_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have hle := hgls.2 y hy
  rw [hLy, norm_zero] at hle
  exact hLKg_ne (norm_le_zero_iff.mp hle)

/-- Concrete `Fin 2` negative witness: there exist `2 × 2` real matrices `K, L` and a right-hand
side `g` such that the unweighted Moore–Penrose least-squares solution `K.pinv.toEuclideanLin g`
satisfies `K.IsLeastSquaresSol g` yet fails to solve `K.IsGLSSol L g`. -/
theorem exists_not_isGLSSol_pinv_fin_two :
    ∃ (K L : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      K.IsLeastSquaresSol g (K.pinv.toEuclideanLin g) ∧
        ¬ K.IsGLSSol L g (K.pinv.toEuclideanLin g) :=
  ⟨Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![1, 1], ![0, 0]], WithLp.toLp 2 ![1, 0],
    isLeastSquaresSol_pinv _ _, not_isGLSSol_pinv_fin_two_proj_upper⟩

/-- Non-degenerate `Fin 2` inhabitation witness for `Matrix.GramRangeSpace` and
`Matrix.gramRangeOp`: for `K = diag(1, 0)`, `L = ![![1, 1], ![0, 0]]`, and `g = (1, 0)`, the
operator Moore–Penrose solution `(gramRangeOp K L).moorePenroseInverse g` in
`GramRangeSpace K L` is nonzero and differs from `K.pinv.toEuclideanLin g`. -/
theorem exists_gramRangeOp_moorePenroseInverse_ne_zero_fin_two :
    ∃ (K L : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
      let v : GramRangeSpace K L := (gramRangeOp K L).moorePenroseInverse g
      v ≠ 0 ∧ v.val ≠ K.pinv.toEuclideanLin g := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨K, L, g, ?_⟩
  dsimp only
  have hv_gls : K.IsGLSSol L g (((gramRangeOp K L).moorePenroseInverse g).val) := by
    rw [val_moorePenroseInverse_gramRangeOp]; exact isGLSSol_weightedPinv K L g
  refine ⟨fun hv0 ↦ ?_, fun hveq ↦ ?_⟩
  · rw [hv0, GramRangeSpace.val_zero] at hv_gls
    have hKg : K.toEuclideanLin g = g := by ext i; fin_cases i <;> simp [K, g, toLpLin_apply]
    have hle := hv_gls.1 g
    rw [map_zero, zero_sub, norm_neg, hKg, sub_self, norm_zero] at hle
    have hg_ne : g ≠ 0 := fun h0 ↦ by
      simpa [g] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    exact hg_ne (norm_le_zero_iff.mp hle)
  · rw [hveq] at hv_gls; exact not_isGLSSol_pinv_fin_two_proj_upper hv_gls

end FinTwoWitnesses

end Matrix
