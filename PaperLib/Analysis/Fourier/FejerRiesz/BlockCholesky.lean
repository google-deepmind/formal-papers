module

public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.ContractiveExtension
public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Singular Block-Range Factorizations, Operator-Block UL Cholesky, and Wold Decomposition

This module develops three Hilbert-space operator factorization theorems over an arbitrary scalar
field `𝕜` (`[RCLike 𝕜]`):

1. **Singular `2 × 2` block-range inequality and rectangular Gram factorization**
: for bounded operators `A: H₁ →L[𝕜] H₁`,
   `W: H₂ →L[𝕜] K`, and `V: H₁ →L[𝕜] K` between complete Hilbert spaces such that the `2 × 2`
   block operator `blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)` is positive on `WithLp 2 (H₁ × H₂)`,
   letting `P_W:= W.range.topologicalClosure.starProjection`, one has `V† ∘L P_W ∘L V ≤ A`, and
   for any complete Hilbert space `K₁` every factorization `A - V† ∘L P_W ∘L V = U† ∘L U` with
   `U: H₁ →L[𝕜] K₁` yields the lower-triangular `2 × 2` block Gram factorization
   `(blockOp U 0 (P_W ∘L V) W)† ∘L blockOp U 0 (P_W ∘L V) W`.
2. **Finite `m × m` operator-block UL Cholesky factorization**
: on `PiLp 2 (fun _: Fin m ↦ H)`, a bounded
   operator `M` satisfies `0 ≤ M` if and only if `M = U† ∘L U` for some lower operator-block
   triangular operator `U` (`IsLowerOpBlockTriangular U`) with positive diagonal blocks
   `∀ i: Fin m, 0 ≤ U.piBlockEntry i i`.
3. **Wold decomposition for isometries and pure isometries**
: for any isometry `V: M →L[𝕜] M`, every power `V ^ k` is
   an isometry with closed range and orthogonal projection `(V ^ k) ∘L ((V†) ^ k)`, the wandering
   layers `woldLayerIsometry` are pairwise orthogonal and orthogonal to
   `⨅ m: ℕ, range (V ^ m)`, and Bessel's inequality holds; when `V` is a pure isometry
   (`IsPureIsometry V`), `woldEquiv` gives a unitary equivalence onto
   `lp (fun _: ℕ ↦ ↥(wanderingSubspace V)) 2` intertwining `V` and `V†` with
   `InnerProductSpace.lpRightShift` and `InnerProductSpace.lpLeftShift`, while surjective operators
   on nontrivial spaces satisfy `wanderingSubspace V = ⊥` and `¬ IsPureIsometry V`.

## Main declarations

* `PaperLib.ContinuousLinearMap.starProjection_closure_range_comp_self`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_starProjection_closure_range`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_starProjection_range_le_of_blockOp_nonneg`,
  `PaperLib.ContinuousLinearMap.sub_adjoint_comp_starProjection_range_nonneg_of_blockOp_nonneg`,
  `PaperLib.ContinuousLinearMap.blockOp_eq_adjoint_comp_self_of_sub_eq`,
  `PaperLib.ContinuousLinearMap.starProjection_range_le_and_blockOp_rect_factor_of_nonneg`,
  `PaperLib.ContinuousLinearMap.starProjection_range_le_and_blockOp_factor_of_nonneg`
* `PaperLib.ContinuousLinearMap.piBlockEntry_adjoint`,
  `PaperLib.ContinuousLinearMap.adjoint_piBlockOp`,
  `PaperLib.ContinuousLinearMap.IsLowerOpBlockTriangular`, and the operator-block UL Cholesky
  theorems (`pos_iff_exists_isLowerOpBlockTriangular_diag_nonneg_adjoint_comp_self`,
  `pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self`)
* `PaperLib.ContinuousLinearMap.IsPureIsometry`, `PaperLib.ContinuousLinearMap.wanderingSubspace`,
  `PaperLib.ContinuousLinearMap.isometry_pow`, `PaperLib.ContinuousLinearMap.norm_pow_apply_eq`,
  `PaperLib.ContinuousLinearMap.woldLayerIsometry`,
  `PaperLib.ContinuousLinearMap.inner_pow_wandering_eq_zero_of_ne`,
  `PaperLib.ContinuousLinearMap.orthogonalFamily_woldLayerIsometry`,
  `PaperLib.ContinuousLinearMap.inner_pow_wandering_mem_iInf_range_eq_zero`,
  `PaperLib.ContinuousLinearMap.wanderingProj`, `PaperLib.ContinuousLinearMap.isClosed_range_pow`,
  `PaperLib.ContinuousLinearMap.hasOrthogonalProjection_range_pow`,
  `PaperLib.ContinuousLinearMap.starProjection_range_pow`,
  `PaperLib.ContinuousLinearMap.summable_norm_wanderingProj_sq`,
  `PaperLib.ContinuousLinearMap.tsum_norm_wanderingProj_sq_le`,
  `PaperLib.ContinuousLinearMap.IsPureIsometry.hasSum_norm_wanderingProj_sq`,
  `PaperLib.ContinuousLinearMap.IsPureIsometry.hasSum_pow_wanderingProj`,
  `PaperLib.ContinuousLinearMap.woldEquiv`,
  `PaperLib.ContinuousLinearMap.woldEquiv_map_eq_lpRightShift`,
  `PaperLib.ContinuousLinearMap.woldEquiv_adjoint_eq_lpLeftShift`,
  `PaperLib.ContinuousLinearMap.isPureIsometry_lpRightShift`,
  `PaperLib.ContinuousLinearMap.isPureIsometry_unilateralShift`,
  `PaperLib.ContinuousLinearMap.wanderingSubspace_eq_bot_of_surjective`,
  `PaperLib.ContinuousLinearMap.iInf_range_pow_eq_top_of_surjective`,
  `PaperLib.ContinuousLinearMap.not_isPureIsometry_of_surjective`,
  `PaperLib.ContinuousLinearMap.not_isPureIsometry_id`,
  `PaperLib.ContinuousLinearMap.isometry_id_and_not_isPureIsometry_complex`

## References

* Yurii Savchuk, Konrad Schmüdgen, *A noncommutative version of the Fejér-Riesz theorem*,
  arXiv:0908.3805 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Singular `2 × 2` block-range inequality and Gram factorization -/

section RangeClosureProjection

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} {K : Type*}
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

section TopologicalDomain

variable [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The orthogonal projection onto the closure of `W.range` fixes every vector `W x`. -/
@[simp, grind =]
theorem starProjection_closure_range_apply (W : E →L[𝕜] K) (x : E) :
    W.range.topologicalClosure.starProjection (W x) = W x :=
  Submodule.starProjection_eq_self_iff.mpr
    (W.range.le_topologicalClosure (LinearMap.mem_range_self (W : E →ₗ[𝕜] K) x))

/-- Right-composing the orthogonal projection onto the closure of `W.range` with `W` recovers
`W`. -/
@[simp, grind =]
theorem starProjection_closure_range_comp_self (W : E →L[𝕜] K) :
    W.range.topologicalClosure.starProjection ∘L W = W := by
  ext x; exact starProjection_closure_range_apply W x

end TopologicalDomain

section HilbertDomain

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Left-composing `W†` with the orthogonal projection onto the closure of `W.range` recovers
`W†`. -/
@[simp, grind =]
theorem adjoint_comp_starProjection_closure_range (W : E →L[𝕜] K) :
    W† ∘L W.range.topologicalClosure.starProjection = W† := by
  have hadj : (W.range.topologicalClosure.starProjection)† =
      W.range.topologicalClosure.starProjection :=
    (isSelfAdjoint_starProjection W.range.topologicalClosure).adjoint_eq
  calc W† ∘L W.range.topologicalClosure.starProjection
      = W† ∘L (W.range.topologicalClosure.starProjection)† := by rw [hadj]
    _ = (W.range.topologicalClosure.starProjection ∘L W)† := (adjoint_comp _ _).symm
    _ = W† := by rw [starProjection_closure_range_comp_self]

end HilbertDomain

end RangeClosureProjection

section SingularBlockFactor

variable {𝕜 H₁ H₂ K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **Singular `2 × 2` block-range Loewner inequality.**
If `0 ≤ blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)` on `WithLp 2 (H₁ × H₂)` for `A : H₁ →L[𝕜] H₁`,
`W : H₂ →L[𝕜] K`, and `V : H₁ →L[𝕜] K`, then
`V† ∘L W.range.topologicalClosure.starProjection ∘L V ≤ A`. -/
theorem adjoint_comp_starProjection_range_le_of_blockOp_nonneg
    {A : H₁ →L[𝕜] H₁} {W : H₂ →L[𝕜] K} {V : H₁ →L[𝕜] K}
    (hpos : 0 ≤ blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)) :
    V† ∘L W.range.topologicalClosure.starProjection ∘L V ≤ A := by
  set S : Submodule 𝕜 K := W.range.topologicalClosure
  set P : K →L[𝕜] K := S.starProjection
  have hPsa : P† = P := (isSelfAdjoint_starProjection S).adjoint_eq
  have hPidem : P ∘L P = P := (isStarProjection_starProjection (U := S)).isIdempotentElem.eq
  have hblk : 0 ≤ blockOp A ((W† ∘L V)†) (W† ∘L V) (W† ∘L W) := by
    simpa only [adjoint_comp, adjoint_adjoint] using hpos
  have hA : 0 ≤ A := nonneg_left_of_blockOp_nonneg hblk
  have hWW : 0 ≤ W† ∘L W := nonneg_right_of_blockOp_nonneg hblk
  have hsq := (blockOp_nonneg_iff_norm_inner_sq_le hA hWW (W† ∘L V)).mp hblk
  have hrange (x : H₁) : (W.range : Set K) ⊆
      {z : K | ‖⟪V x, z⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 * ‖z‖ ^ 2} := by
    rintro _ ⟨y, rfl⟩
    have hxy := hsq x y
    rwa [comp_apply, adjoint_inner_left, comp_apply, adjoint_inner_left,
      inner_self_eq_norm_sq] at hxy
  have hclos (x : H₁) : (S : Set K) ⊆
      {z : K | ‖⟪V x, z⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 * ‖z‖ ^ 2} := by
    rw [show (S : Set K) = closure (W.range : Set K) from W.range.topologicalClosure_coe]
    exact closure_minimal (hrange x) (isClosed_le (by fun_prop) (by fun_prop))
  have hPV (x : H₁) : ‖P (V x)‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 := by
    have hz : ‖⟪V x, P (V x)⟫_𝕜‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 * ‖P (V x)‖ ^ 2 :=
      hclos x (Submodule.starProjection_apply_mem S (V x))
    have hPP : P (P (V x)) = P (V x) := DFunLike.congr_fun hPidem (V x)
    have hinner : ⟪V x, P (V x)⟫_𝕜 = ⟪P (V x), P (V x)⟫_𝕜 := by
      conv_lhs => rw [← hPP]
      rw [← adjoint_inner_left, hPsa]
    have hnorm_inner : ‖⟪V x, P (V x)⟫_𝕜‖ = ‖P (V x)‖ ^ 2 := by
      rw [hinner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
        abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_inner] at hz
    by_cases hp0 : ‖P (V x)‖ = 0
    · rw [hp0, zero_pow two_ne_zero]
      exact (nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x
    · nlinarith [sq_pos_of_ne_zero hp0]
  have hPV_eq : V† ∘L P ∘L V = (P ∘L V)† ∘L (P ∘L V) := by
    calc V† ∘L P ∘L V = V† ∘L (P ∘L P) ∘L V := by rw [hPidem]
      _ = (V† ∘L P†) ∘L (P ∘L V) := by rw [hPsa]; simp only [comp_assoc]
      _ = (P ∘L V)† ∘L (P ∘L V) := by rw [adjoint_comp]
  have hsa : IsSelfAdjoint (A - V† ∘L P ∘L V) :=
    (nonneg_iff_isPositive.mp hA).isSelfAdjoint.sub
      (hPV_eq ▸ (isPositive_adjoint_comp_self (P ∘L V)).isSelfAdjoint)
  rw [_root_.ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨hsa, fun x ↦ ?_⟩
  rw [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, hPV_eq, comp_apply,
    adjoint_inner_left, comp_apply, inner_self_eq_norm_sq, sub_nonneg]
  exact hPV x

/-- Subtraction form of `adjoint_comp_starProjection_range_le_of_blockOp_nonneg`:
`0 ≤ A - V† ∘L W.range.topologicalClosure.starProjection ∘L V`. -/
theorem sub_adjoint_comp_starProjection_range_nonneg_of_blockOp_nonneg
    {A : H₁ →L[𝕜] H₁} {W : H₂ →L[𝕜] K} {V : H₁ →L[𝕜] K}
    (hpos : 0 ≤ blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)) :
    0 ≤ A - V† ∘L W.range.topologicalClosure.starProjection ∘L V :=
  sub_nonneg.mpr (adjoint_comp_starProjection_range_le_of_blockOp_nonneg hpos)

end SingularBlockFactor

section SingularBlockRectGram

variable {𝕜 H₁ H₂ K K₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁]

/-- **Singular `2 × 2` rectangular block Gram factorization.**
Whenever `A - V† ∘L W.range.topologicalClosure.starProjection ∘L V = U† ∘L U` for
`U : H₁ →L[𝕜] K₁`, `W : H₂ →L[𝕜] K`, and `V : H₁ →L[𝕜] K`, the `2 × 2` block operator
`blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)` on `WithLp 2 (H₁ × H₂)` factors via
`WithLp 2 (K₁ × K)` as `(blockOp U 0 (P_W ∘L V) W)† ∘L blockOp U 0 (P_W ∘L V) W`. -/
theorem blockOp_eq_adjoint_comp_self_of_sub_eq
    {A : H₁ →L[𝕜] H₁} {U : H₁ →L[𝕜] K₁} {W : H₂ →L[𝕜] K} {V : H₁ →L[𝕜] K}
    (hU : A - V† ∘L W.range.topologicalClosure.starProjection ∘L V = U† ∘L U) :
    blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) =
      (blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W)† ∘L
        blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W := by
  set S : Submodule 𝕜 K := W.range.topologicalClosure
  set P : K →L[𝕜] K := S.starProjection
  have hPsa : P† = P := (isSelfAdjoint_starProjection S).adjoint_eq
  have hPidem : P ∘L P = P := (isStarProjection_starProjection (U := S)).isIdempotentElem.eq
  have hPW : P ∘L W = W := starProjection_closure_range_comp_self W
  have hWP : W† ∘L P = W† := adjoint_comp_starProjection_closure_range W
  have hA_eq : A = U† ∘L U + V† ∘L P ∘L V := eq_add_of_sub_eq hU
  rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h11 : (P ∘L V)† ∘L (P ∘L V) = V† ∘L P ∘L V := by
      rw [adjoint_comp, hPsa]
      calc (V† ∘L P) ∘L (P ∘L V) = V† ∘L (P ∘L P) ∘L V := by simp only [comp_assoc]
        _ = V† ∘L P ∘L V := by rw [hPidem]
    rw [h11, hA_eq]
  · rw [comp_zero, zero_add, adjoint_comp, hPsa, comp_assoc, hPW]
  · rw [map_zero adjoint, zero_comp, zero_add, ← comp_assoc, hWP]
  · rw [map_zero adjoint, zero_comp, zero_add]

end SingularBlockRectGram

section SingularBlockCombined

variable {𝕜 H₁ H₂ K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Combined singular `2 × 2` block-range Loewner inequality and four-space rectangular Gram
factorization across arbitrary complete Hilbert spaces `{H₁ H₂ K K₁ : Type*}`. -/
theorem starProjection_range_le_and_blockOp_rect_factor_of_nonneg
    {A : H₁ →L[𝕜] H₁} {W : H₂ →L[𝕜] K} {V : H₁ →L[𝕜] K}
    (hpos : 0 ≤ blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)) :
    (V† ∘L W.range.topologicalClosure.starProjection ∘L V ≤ A) ∧
      ∀ {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁]
        (U : H₁ →L[𝕜] K₁),
        A - V† ∘L W.range.topologicalClosure.starProjection ∘L V = U† ∘L U →
          blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) =
            (blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W)† ∘L
              blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W :=
  ⟨adjoint_comp_starProjection_range_le_of_blockOp_nonneg hpos,
    fun _ hU ↦ blockOp_eq_adjoint_comp_self_of_sub_eq hU⟩

/-- Combined singular `2 × 2` block-range Loewner inequality and Gram factorization with
`U : H₁ →L[𝕜] H₁`. -/
theorem starProjection_range_le_and_blockOp_factor_of_nonneg
    {A : H₁ →L[𝕜] H₁} {W : H₂ →L[𝕜] K} {V : H₁ →L[𝕜] K}
    (hpos : 0 ≤ blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W)) :
    (V† ∘L W.range.topologicalClosure.starProjection ∘L V ≤ A) ∧
      ∀ U : H₁ →L[𝕜] H₁,
        A - V† ∘L W.range.topologicalClosure.starProjection ∘L V = U† ∘L U →
          blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) =
            (blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W)† ∘L
              blockOp U 0 (W.range.topologicalClosure.starProjection ∘L V) W :=
  ⟨adjoint_comp_starProjection_range_le_of_blockOp_nonneg hpos,
    fun _ hU ↦ blockOp_eq_adjoint_comp_self_of_sub_eq hU⟩

end SingularBlockCombined

/-! ### 2. Finite `m × m` operator-block UL Cholesky factorization -/

section PiBlockAdjoint

variable {𝕜 ι κ E F : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma adjoint_piSingleCLM [DecidableEq κ] (j : κ) :
    (piSingleCLM (𝕜 := 𝕜) (E := E) j)† = PiLp.proj 2 (fun _ : κ ↦ E) j := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [piSingleCLM_apply, PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma adjoint_piLpProj [DecidableEq ι] (i : ι) :
    (PiLp.proj 2 (fun _ : ι ↦ F) i : PiLp 2 (fun _ : ι ↦ F) →L[𝕜] F)† =
      piSingleCLM (𝕜 := 𝕜) (E := F) i := by
  rw [← adjoint_piSingleCLM (𝕜 := 𝕜) (E := F) i, adjoint_adjoint]

/-- The `(j, i)` block entry of `T†` is the adjoint of the `(i, j)` block entry of `T`. -/
@[simp, grind =]
theorem piBlockEntry_adjoint [DecidableEq ι] [DecidableEq κ]
    (T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)) (j : κ) (i : ι) :
    piBlockEntry (T†) j i = (piBlockEntry T i j)† := by
  rw [piBlockEntry_def, piBlockEntry_def, adjoint_comp, adjoint_comp, adjoint_piSingleCLM,
    adjoint_piLpProj, comp_assoc]

/-- The adjoint of `piBlockOp A` is the conjugate-transposed block operator
`piBlockOp (fun j i ↦ (A i j)†)`. -/
@[simp, grind =]
theorem adjoint_piBlockOp (A : ι → κ → (E →L[𝕜] F)) :
    (piBlockOp A)† = piBlockOp (fun j i ↦ (A i j)†) := by
  classical
  conv_lhs => rw [← piBlockOp_piBlockEntry ((piBlockOp A)†)]
  congr 1; ext j i x
  rw [piBlockEntry_adjoint, piBlockEntry_piBlockOp]

end PiBlockAdjoint

section LowerOpBlockTriangular

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A bounded operator `U` on the `m`-fold Hilbert direct sum `PiLp 2 (fun _ : Fin m ↦ H)` is
**lower operator-block triangular** if its `(i, j)` block entry vanishes whenever `i < j`. -/
@[expose] def IsLowerOpBlockTriangular {m : ℕ}
    (U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) : Prop :=
  ∀ i j : Fin m, i < j → piBlockEntry U i j = 0

theorem isLowerOpBlockTriangular_def {m : ℕ}
    (U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) :
    IsLowerOpBlockTriangular U = (∀ i j : Fin m, i < j → piBlockEntry U i j = 0) := rfl

@[grind =] theorem isLowerOpBlockTriangular_iff {m : ℕ}
    {U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)} :
    IsLowerOpBlockTriangular U ↔ ∀ i j : Fin m, i < j → piBlockEntry U i j = 0 := Iff.rfl

@[simp] theorem isLowerOpBlockTriangular_zero (m : ℕ) :
    IsLowerOpBlockTriangular (0 : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) := by
  intro i j _; ext x; simp

@[simp] theorem isLowerOpBlockTriangular_id (m : ℕ) :
    IsLowerOpBlockTriangular (_root_.ContinuousLinearMap.id 𝕜 (PiLp 2 (fun _ : Fin m ↦ H))) := by
  intro i j hij; ext x; simp [hij.ne]

@[simp] theorem isLowerOpBlockTriangular_one (m : ℕ) :
    IsLowerOpBlockTriangular (1 : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) :=
  isLowerOpBlockTriangular_id m

/-- Lower operator-block triangularity is closed under addition. -/
theorem IsLowerOpBlockTriangular.add {m : ℕ}
    {U₁ U₂ : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)}
    (h₁ : IsLowerOpBlockTriangular U₁) (h₂ : IsLowerOpBlockTriangular U₂) :
    IsLowerOpBlockTriangular (U₁ + U₂) := by
  intro i j hij; ext x
  have hx1 := DFunLike.congr_fun (h₁ i j hij) x
  have hx2 := DFunLike.congr_fun (h₂ i j hij) x
  simp only [piBlockEntry_apply, zero_apply] at hx1 hx2 ⊢
  simp [hx1, hx2]

/-- Lower operator-block triangularity is closed under scalar multiplication. -/
theorem IsLowerOpBlockTriangular.smul {m : ℕ} (c : 𝕜)
    {U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)}
    (hU : IsLowerOpBlockTriangular U) : IsLowerOpBlockTriangular (c • U) := by
  intro i j hij; ext x
  have hx := DFunLike.congr_fun (hU i j hij) x
  simp only [piBlockEntry_apply, zero_apply] at hx ⊢
  simp [hx]

/-- Lower operator-block triangularity is closed under operator composition. -/
theorem IsLowerOpBlockTriangular.comp {m : ℕ}
    {U₁ U₂ : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)}
    (h₁ : IsLowerOpBlockTriangular U₁) (h₂ : IsLowerOpBlockTriangular U₂) :
    IsLowerOpBlockTriangular (U₁ ∘L U₂) := by
  intro i j hij
  rw [← piBlockOp_piBlockEntry U₁, ← piBlockOp_piBlockEntry U₂, piBlockOp_comp,
    piBlockEntry_piBlockOp]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge i k with hik | hki
  · rw [h₁ i k hik, zero_comp]
  · rw [h₂ k j (hki.trans_lt hij), comp_zero]

end LowerOpBlockTriangular

section OperatorBlockULCholesky

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private def finSnocEquiv (m : ℕ) :
    WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) ≃ₗᵢ[𝕜] PiLp 2 (fun _ : Fin (m + 1) ↦ H) where
  toFun p := WithLp.toLp 2 (Fin.snoc (fun i ↦ p.fst i) p.snd)
  map_add' p q := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c p := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ z i.castSucc), z (Fin.last m))
  left_inv p := WithLp.ofLp_injective 2 <| Prod.ext (by ext i; simp) (by simp)
  right_inv z := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp

@[simp]
private lemma finSnocEquiv_apply_castSucc (m : ℕ)
    (p : WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H)) (i : Fin m) :
    finSnocEquiv (𝕜 := 𝕜) m p i.castSucc = p.fst i := by
  simp [finSnocEquiv]

@[simp]
private lemma finSnocEquiv_apply_last (m : ℕ)
    (p : WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H)) :
    finSnocEquiv (𝕜 := 𝕜) m p (Fin.last m) = p.snd := by
  simp [finSnocEquiv]

@[simp]
private lemma finSnocEquiv_symm_fst (m : ℕ)
    (z : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) (i : Fin m) :
    ((finSnocEquiv (𝕜 := 𝕜) m).symm z).fst i = z i.castSucc := rfl

@[simp]
private lemma finSnocEquiv_symm_snd (m : ℕ)
    (z : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) :
    ((finSnocEquiv (𝕜 := 𝕜) m).symm z).snd = z (Fin.last m) := rfl

private lemma finSnocEquiv_symm_single_last (m : ℕ) (x : H) :
    (finSnocEquiv (𝕜 := 𝕜) m).symm
      (PiLp.single 2 (Fin.last m) x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) =
      WithLp.toLp 2 (0, x) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · ext k
    change (PiLp.single 2 (Fin.last m) x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) k.castSucc = 0
    simp [Fin.castSucc_ne_last]
  · change (PiLp.single 2 (Fin.last m) x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) (Fin.last m) = x
    simp

private lemma finSnocEquiv_symm_single_castSucc (m : ℕ) (j₀ : Fin m) (x : H) :
    (finSnocEquiv (𝕜 := 𝕜) m).symm
      (PiLp.single 2 j₀.castSucc x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) =
      WithLp.toLp 2 ((PiLp.single 2 j₀ x : PiLp 2 (fun _ : Fin m ↦ H)), (0 : H)) := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · ext k
    change (PiLp.single 2 j₀.castSucc x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) k.castSucc =
      (PiLp.single 2 j₀ x : PiLp 2 (fun _ : Fin m ↦ H)) k
    simp [PiLp.single_apply, Fin.castSucc_inj]
  · change (PiLp.single 2 j₀.castSucc x : PiLp 2 (fun _ : Fin (m + 1) ↦ H)) (Fin.last m) = 0
    simp [(Fin.castSucc_ne_last j₀).symm]

private lemma piBlockEntry_finSnocConj_castSucc_castSucc {m : ℕ}
    (U₀ : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H))
    (C : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] H) (W : H →L[𝕜] H) (i₀ j₀ : Fin m) :
    piBlockEntry
      ((finSnocEquiv (𝕜 := 𝕜) (H := H) m :
          WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) →L[𝕜] PiLp 2 (fun _ : Fin (m + 1) ↦ H)) ∘L
        blockOp U₀ 0 C W ∘L
        ((finSnocEquiv (𝕜 := 𝕜) (H := H) m).symm :
          PiLp 2 (fun _ : Fin (m + 1) ↦ H) →L[𝕜] WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H)))
      i₀.castSucc j₀.castSucc = U₀.piBlockEntry i₀ j₀ := by
  ext x
  rw [piBlockEntry_apply, piBlockEntry_apply]
  change finSnocEquiv (𝕜 := 𝕜) m (blockOp U₀ 0 C W
    ((finSnocEquiv (𝕜 := 𝕜) m).symm (PiLp.single 2 j₀.castSucc x))) i₀.castSucc = _
  rw [finSnocEquiv_symm_single_castSucc, finSnocEquiv_apply_castSucc]
  simp

private lemma piBlockEntry_finSnocConj_castSucc_last {m : ℕ}
    (U₀ : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H))
    (C : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] H) (W : H →L[𝕜] H) (i₀ : Fin m) :
    piBlockEntry
      ((finSnocEquiv (𝕜 := 𝕜) (H := H) m :
          WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) →L[𝕜] PiLp 2 (fun _ : Fin (m + 1) ↦ H)) ∘L
        blockOp U₀ 0 C W ∘L
        ((finSnocEquiv (𝕜 := 𝕜) (H := H) m).symm :
          PiLp 2 (fun _ : Fin (m + 1) ↦ H) →L[𝕜] WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H)))
      i₀.castSucc (Fin.last m) = 0 := by
  ext x
  rw [piBlockEntry_apply, zero_apply]
  change finSnocEquiv (𝕜 := 𝕜) m (blockOp U₀ 0 C W
    ((finSnocEquiv (𝕜 := 𝕜) m).symm (PiLp.single 2 (Fin.last m) x))) i₀.castSucc = 0
  rw [finSnocEquiv_symm_single_last, finSnocEquiv_apply_castSucc]
  simp

private lemma piBlockEntry_finSnocConj_last_last {m : ℕ}
    (U₀ : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H))
    (C : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] H) (W : H →L[𝕜] H) :
    piBlockEntry
      ((finSnocEquiv (𝕜 := 𝕜) (H := H) m :
          WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) →L[𝕜] PiLp 2 (fun _ : Fin (m + 1) ↦ H)) ∘L
        blockOp U₀ 0 C W ∘L
        ((finSnocEquiv (𝕜 := 𝕜) (H := H) m).symm :
          PiLp 2 (fun _ : Fin (m + 1) ↦ H) →L[𝕜] WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H)))
      (Fin.last m) (Fin.last m) = W := by
  ext x
  rw [piBlockEntry_apply]
  change finSnocEquiv (𝕜 := 𝕜) m (blockOp U₀ 0 C W
    ((finSnocEquiv (𝕜 := 𝕜) m).symm (PiLp.single 2 (Fin.last m) x))) (Fin.last m) = W x
  rw [finSnocEquiv_symm_single_last, finSnocEquiv_apply_last]
  simp

section SqrtBlockFactorHelper

attribute [local instance] realAlgebra realIsScalarTower

private lemma exists_adjoint_comp_of_blockOp_nonneg
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A : E₁ →L[𝕜] E₁} {D : E₂ →L[𝕜] E₂} {C : E₁ →L[𝕜] E₂}
    (h : 0 ≤ blockOp A (C†) C D) :
    ∃ (W : E₂ →L[𝕜] E₂) (V : E₁ →L[𝕜] E₂),
      0 ≤ W ∧ blockOp A (C†) C D = blockOp A (V† ∘L W) (W† ∘L V) (W† ∘L W) := by
  have hA : 0 ≤ A := nonneg_left_of_blockOp_nonneg h
  have hD : 0 ≤ D := nonneg_right_of_blockOp_nonneg h
  obtain ⟨K, -, hC⟩ := (blockOp_nonneg_iff_exists_contraction_comp_sqrt hA hD C).mp h
  set W : E₂ →L[𝕜] E₂ := CFC.sqrt D
  set V : E₁ →L[𝕜] E₂ := K ∘L CFC.sqrt A
  have hWsa : W† = W := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg D)).isSelfAdjoint.adjoint_eq
  have hWW : W† ∘L W = D := by rw [hWsa]; exact CFC.sqrt_mul_sqrt_self D hD
  have hWV : W† ∘L V = C := by rw [hWsa, hC]
  have hVW : V† ∘L W = C† := by
    simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint hWV
  exact ⟨W, V, CFC.sqrt_nonneg D, by rw [hVW, hWV, hWW]⟩

end SqrtBlockFactorHelper

variable [CompleteSpace H]

/-- **Finite `m × m` operator-block UL Cholesky factorization with positive diagonal blocks.**
On `PiLp 2 (fun _ : Fin m ↦ H)`, a bounded operator `M` satisfies `0 ≤ M` if and only if
`M = U† ∘L U` for some lower operator-block triangular operator `U` whose diagonal blocks satisfy
`0 ≤ U.piBlockEntry i i` for every `i : Fin m`. -/
theorem pos_iff_exists_isLowerOpBlockTriangular_diag_nonneg_adjoint_comp_self {m : ℕ}
    (M : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) :
    0 ≤ M ↔
      ∃ U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H),
        IsLowerOpBlockTriangular U ∧ (∀ i : Fin m, 0 ≤ U.piBlockEntry i i) ∧ M = U† ∘L U := by
  refine ⟨?_,
    fun ⟨U, _, _, hM⟩ ↦ hM ▸ nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self U)⟩
  induction m with
  | zero =>
    intro _
    exact ⟨0, isLowerOpBlockTriangular_zero 0, fun i ↦ Fin.elim0 i,
      by ext x i; exact Fin.elim0 i⟩
  | succ m ih =>
    intro hM
    set e := finSnocEquiv (𝕜 := 𝕜) (H := H) m
    let eL : WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) →L[𝕜]
        PiLp 2 (fun _ : Fin (m + 1) ↦ H) := e
    let eSymmL : PiLp 2 (fun _ : Fin (m + 1) ↦ H) →L[𝕜]
        WithLp 2 (PiLp 2 (fun _ : Fin m ↦ H) × H) := e.symm
    have he_adj : eL† = eSymmL := e.adjoint_eq_symm
    have heSymm_adj : eSymmL† = eL := e.symm.adjoint_eq_symm
    let M' := eSymmL ∘L M ∘L eL
    have hM' : 0 ≤ M' := nonneg_iff_isPositive.mpr
      (by dsimp [M']; rw [← he_adj]; exact (nonneg_iff_isPositive.mp hM).adjoint_conj eL)
    set A := M'.blockEntry11
    set B := M'.blockEntry12
    set C := M'.blockEntry21
    set D := M'.blockEntry22
    have hM'_eq : blockOp A B C D = M' := blockOp_blockEntries M'
    have hBC : B = C† :=
      (isSelfAdjoint_blockOp_iff.mp
        (hM'_eq.symm ▸ (nonneg_iff_isPositive.mp hM').isSelfAdjoint)).2.2
    have hblk0 : 0 ≤ blockOp A (C†) C D := by rwa [← hBC, hM'_eq]
    obtain ⟨W, V, hW_pos, hWV⟩ := exists_adjoint_comp_of_blockOp_nonneg hblk0
    have hSchur : 0 ≤ A - V† ∘L W.range.topologicalClosure.starProjection ∘L V :=
      sub_adjoint_comp_starProjection_range_nonneg_of_blockOp_nonneg (hWV ▸ hblk0)
    obtain ⟨U₀, hU₀_tri, hU₀_diag, hU₀_eq⟩ := ih _ hSchur
    let U' := blockOp U₀ 0 (W.range.topologicalClosure.starProjection ∘L V) W
    have hM'_fac : M' = U'† ∘L U' := by
      rw [← hM'_eq, hBC, hWV]
      exact blockOp_eq_adjoint_comp_self_of_sub_eq hU₀_eq
    let U : PiLp 2 (fun _ : Fin (m + 1) ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin (m + 1) ↦ H) :=
      eL ∘L U' ∘L eSymmL
    have hU_adj : U† = eL ∘L U'† ∘L eSymmL := by
      simp only [U, adjoint_comp, he_adj, heSymm_adj, comp_assoc]
    have hM_fac : M = U† ∘L U := by
      have he_id : eSymmL ∘L eL = 1 := by
        ext x; change e.symm (e x) = x; exact e.symm_apply_apply x
      have hU_sq : U† ∘L U = eL ∘L M' ∘L eSymmL := by
        calc U† ∘L U = (eL ∘L U'† ∘L eSymmL) ∘L (eL ∘L U' ∘L eSymmL) := by rw [hU_adj]
          _ = eL ∘L U'† ∘L (eSymmL ∘L eL) ∘L U' ∘L eSymmL := by simp only [comp_assoc]
          _ = eL ∘L (U'† ∘L U') ∘L eSymmL := by rw [he_id, one_def, id_comp]; simp only [comp_assoc]
          _ = eL ∘L M' ∘L eSymmL := by rw [hM'_fac]
      rw [hU_sq]
      ext z i
      change (M z) i = e (e.symm (M (e (e.symm z)))) i
      simp
    have hU_tri : IsLowerOpBlockTriangular U := by
      rw [isLowerOpBlockTriangular_iff]
      intro i j hij
      refine Fin.lastCases (fun hij' ↦ absurd hij' (not_lt_of_ge (Fin.le_last j)))
        (fun i₀ hij' ↦ ?_) i hij
      refine Fin.lastCases (fun _ ↦ piBlockEntry_finSnocConj_castSucc_last U₀ _ W i₀)
        (fun j₀ hij'' ↦ ?_) j hij'
      rw [piBlockEntry_finSnocConj_castSucc_castSucc]
      exact hU₀_tri i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij'')
    have hU_diag : ∀ i : Fin (m + 1), 0 ≤ U.piBlockEntry i i := fun i ↦ by
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · rw [piBlockEntry_finSnocConj_last_last]; exact hW_pos
      · rw [piBlockEntry_finSnocConj_castSucc_castSucc]; exact hU₀_diag i₀
    exact ⟨U, hU_tri, hU_diag, hM_fac⟩

/-- **Finite `m × m` operator-block UL Cholesky factorization.**
On `PiLp 2 (fun _ : Fin m ↦ H)`, a bounded operator `M` satisfies `0 ≤ M` if and only if
`M = U† ∘L U` for some lower operator-block triangular operator `U`. -/
theorem pos_iff_exists_isLowerOpBlockTriangular_adjoint_comp_self {m : ℕ}
    (M : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H)) :
    0 ≤ M ↔
      ∃ U : PiLp 2 (fun _ : Fin m ↦ H) →L[𝕜] PiLp 2 (fun _ : Fin m ↦ H),
        IsLowerOpBlockTriangular U ∧ M = U† ∘L U :=
  ⟨fun hM ↦ let ⟨U, htri, _, hfac⟩ :=
      (pos_iff_exists_isLowerOpBlockTriangular_diag_nonneg_adjoint_comp_self M).mp hM
    ⟨U, htri, hfac⟩,
   fun ⟨U, _, hM⟩ ↦ hM ▸ nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self U)⟩

end OperatorBlockULCholesky

/-! ### 3. Wold decomposition for pure isometries -/

section PureIsometryDefs

variable {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]

/-- A bounded operator `V : M →L[𝕜] M` on an inner product space is a **pure isometry** (or
shift-type / completely non-unitary isometry) if `V` is an isometry and
`⨅ k : ℕ, range (V ^ k) = ⊥`. -/
@[expose] def IsPureIsometry (V : M →L[𝕜] M) : Prop :=
  Isometry V ∧ (⨅ k : ℕ, LinearMap.range ((V ^ k).toLinearMap)) = ⊥

theorem isPureIsometry_def (V : M →L[𝕜] M) :
    IsPureIsometry V = (Isometry V ∧ (⨅ k : ℕ, LinearMap.range ((V ^ k).toLinearMap)) = ⊥) := rfl

@[simp, grind =]
theorem isPureIsometry_iff {V : M →L[𝕜] M} :
    IsPureIsometry V ↔ Isometry V ∧ (⨅ k : ℕ, LinearMap.range ((V ^ k).toLinearMap)) = ⊥ :=
  Iff.rfl

/-- Given `IsPureIsometry V`, `V` is an isometry. -/
theorem IsPureIsometry.isometry {V : M →L[𝕜] M} (hV : IsPureIsometry V) : Isometry V := hV.1

/-- Given `IsPureIsometry V`, the intersection of the ranges of all powers `V ^ k` is `⊥`. -/
theorem IsPureIsometry.iInf_range_pow_eq_bot {V : M →L[𝕜] M} (hV : IsPureIsometry V) :
    (⨅ k : ℕ, LinearMap.range ((V ^ k).toLinearMap)) = ⊥ := hV.2

/-- The **wandering subspace** `(range V)ᗮ` of a bounded operator `V : M →L[𝕜] M`. -/
@[expose] def wanderingSubspace (V : M →L[𝕜] M) : Submodule 𝕜 M :=
  (LinearMap.range V.toLinearMap)ᗮ

theorem wanderingSubspace_def (V : M →L[𝕜] M) :
    wanderingSubspace V = (LinearMap.range V.toLinearMap)ᗮ := rfl

@[grind =]
theorem mem_wanderingSubspace_iff {V : M →L[𝕜] M} {u : M} :
    u ∈ wanderingSubspace V ↔ ∀ x : M, ⟪V x, u⟫_𝕜 = 0 := by
  rw [wanderingSubspace_def, Submodule.mem_orthogonal]
  refine ⟨fun h x ↦ h (V x) ⟨x, rfl⟩, ?_⟩
  rintro h _ ⟨x, rfl⟩; exact h x

/-- Every natural-number power `V ^ k` of an isometry `V : M →L[𝕜] M` is an isometry. -/
theorem isometry_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    Isometry (V ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isometry_id
  | succ k ih => rw [pow_succ]; exact ih.comp hiso

/-- Every power `V ^ k` of an isometry `V : M →L[𝕜] M` preserves norms. -/
theorem norm_pow_apply_eq {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) (x : M) :
    ‖(V ^ k) x‖ = ‖x‖ :=
  (isometry_pow hiso k).norm_map_of_map_zero (map_zero _) x

/-- Isometric embedding `w ↦ (V ^ k) w` of the `k`-th Wold layer from `wanderingSubspace V` into
`M` for an isometry `V : M →L[𝕜] M`. -/
@[expose] def woldLayerIsometry {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    ↥(wanderingSubspace V) →ₗᵢ[𝕜] M where
  toLinearMap := (V ^ k).toLinearMap.comp (wanderingSubspace V).subtype
  norm_map' w := norm_pow_apply_eq hiso k (w : M)

theorem woldLayerIsometry_def {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    woldLayerIsometry hiso k =
      { toLinearMap := (V ^ k).toLinearMap.comp (wanderingSubspace V).subtype
        norm_map' := fun w ↦ norm_pow_apply_eq hiso k (w : M) } := rfl

@[simp, grind =]
theorem woldLayerIsometry_apply {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ)
    (w : ↥(wanderingSubspace V)) :
    woldLayerIsometry hiso k w = (V ^ k) (w : M) := rfl

/-- Distinct powers of an isometry `V : M →L[𝕜] M` map `wanderingSubspace V` to pairwise
orthogonal subspaces. -/
theorem inner_pow_wandering_eq_zero_of_ne {V : M →L[𝕜] M} (hiso : Isometry V)
    {j k : ℕ} {w₁ w₂ : M} (hjk : j ≠ k)
    (hw₁ : w₁ ∈ wanderingSubspace V) (hw₂ : w₂ ∈ wanderingSubspace V) :
    ⟪(V ^ j) w₁, (V ^ k) w₂⟫_𝕜 = 0 := by
  have hlt_aux : ∀ {a b : ℕ} (hab : a < b) {u₁ u₂ : M},
      u₁ ∈ wanderingSubspace V → ⟪(V ^ a) u₁, (V ^ b) u₂⟫_𝕜 = 0 := by
    intro a b hab u₁ u₂ hu₁
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hpow : (V ^ (a + d + 1)) u₂ = (V ^ a) (V ((V ^ d) u₂)) := by
      rw [show a + d + 1 = a + (d + 1) by omega, pow_add, mul_apply_eq_comp, pow_succ',
        mul_apply_eq_comp]
    rw [hpow]
    let LI : M →ₗᵢ[𝕜] M :=
      { toLinearMap := (V ^ a).toLinearMap
        norm_map' := norm_pow_apply_eq hiso a }
    change ⟪LI u₁, LI (V ((V ^ d) u₂))⟫_𝕜 = 0
    rw [LI.inner_map_map, ← inner_conj_symm, mem_wanderingSubspace_iff.mp hu₁ ((V ^ d) u₂),
      map_zero]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hlt_aux hlt hw₁
  · exact absurd rfl hjk
  · rw [← inner_conj_symm, hlt_aux hgt hw₂, map_zero]

/-- For any isometry `V : M →L[𝕜] M`, the Wold layers `woldLayerIsometry hiso` form an
`OrthogonalFamily` in `M`. -/
theorem orthogonalFamily_woldLayerIsometry {V : M →L[𝕜] M} (hiso : Isometry V) :
    OrthogonalFamily 𝕜 (fun _ : ℕ ↦ ↥(wanderingSubspace V)) (woldLayerIsometry hiso) :=
  fun _ _ hjk w₁ w₂ ↦ inner_pow_wandering_eq_zero_of_ne hiso hjk w₁.property w₂.property

/-- Every Wold layer `(V ^ k) (wanderingSubspace V)` of an isometry `V : M →L[𝕜] M` is orthogonal
to the residual intersection `⨅ m : ℕ, range (V ^ m)`. -/
theorem inner_pow_wandering_mem_iInf_range_eq_zero {V : M →L[𝕜] M} (hiso : Isometry V)
    (k : ℕ) {w u : M} (hw : w ∈ wanderingSubspace V)
    (hu : u ∈ ⨅ m : ℕ, LinearMap.range ((V ^ m).toLinearMap)) :
    ⟪(V ^ k) w, u⟫_𝕜 = 0 := by
  rcases (Submodule.mem_iInf _).mp hu (k + 1) with ⟨y, rfl⟩
  change ⟪(V ^ k) w, (V ^ (k + 1)) y⟫_𝕜 = 0
  rw [pow_succ, mul_apply_eq_comp]
  let LI : M →ₗᵢ[𝕜] M :=
    { toLinearMap := (V ^ k).toLinearMap
      norm_map' := norm_pow_apply_eq hiso k }
  change ⟪LI w, LI (V y)⟫_𝕜 = 0
  rw [LI.inner_map_map, ← inner_conj_symm, mem_wanderingSubspace_iff.mp hw y, map_zero]

end PureIsometryDefs

section WoldDecomposition

variable {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]

/-- `wanderingSubspace V` is complete as an orthogonal complement in a complete Hilbert space. -/
@[expose] instance instCompleteSpaceWanderingSubspace (V : M →L[𝕜] M) :
    CompleteSpace ↥(wanderingSubspace V) :=
  (Submodule.isClosed_orthogonal (LinearMap.range V.toLinearMap)).completeSpace_coe

/-- The orthogonal projection `M →L[𝕜] M` onto `wanderingSubspace V = (range V)ᗮ`. -/
@[expose] def wanderingProj (V : M →L[𝕜] M) : M →L[𝕜] M :=
  (wanderingSubspace V).starProjection

theorem wanderingProj_def (V : M →L[𝕜] M) :
    wanderingProj V = (wanderingSubspace V).starProjection := rfl

/-- Every value of `wanderingProj V` belongs to `wanderingSubspace V`. -/
@[simp]
theorem wanderingProj_apply_mem (V : M →L[𝕜] M) (u : M) :
    wanderingProj V u ∈ wanderingSubspace V :=
  Submodule.starProjection_apply_mem (wanderingSubspace V) u

/-- The wandering subspace `(range V)ᗮ` equals `ker (V†)`. -/
theorem wanderingSubspace_eq_ker_adjoint (V : M →L[𝕜] M) :
    wanderingSubspace V = V†.ker := by
  ext u
  rw [mem_wanderingSubspace_iff, LinearMap.mem_ker, coe_coe]
  refine ⟨fun h ↦ ext_inner_left 𝕜 fun x ↦ ?_, fun hu x ↦ ?_⟩
  · rw [inner_zero_right, adjoint_inner_right, h x]
  · rw [← adjoint_inner_right, hu, inner_zero_right]

/-- `V†` vanishes on `wanderingSubspace V`. -/
theorem adjoint_apply_eq_zero_of_mem_wanderingSubspace {V : M →L[𝕜] M} {w : M}
    (hw : w ∈ wanderingSubspace V) : (V†) w = 0 := by
  rwa [wanderingSubspace_eq_ker_adjoint, LinearMap.mem_ker, coe_coe] at hw

/-- `wanderingProj V` annihilates every vector in the range of `V`. -/
@[simp, grind =]
theorem wanderingProj_map_apply (V : M →L[𝕜] M) (x : M) :
    wanderingProj V (V x) = 0 := by
  rw [wanderingProj_def]
  exact Submodule.starProjection_orthogonal_apply_eq_zero
    (LinearMap.mem_range_self V.toLinearMap x)

/-- `wanderingProj V` fixes every vector in `wanderingSubspace V`. -/
theorem wanderingProj_eq_self_of_mem {V : M →L[𝕜] M} {w : M} (hw : w ∈ wanderingSubspace V) :
    wanderingProj V w = w := by
  rw [wanderingProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr hw

/-- For an isometry `V`, `wanderingProj V = 1 - V ∘L V†`. -/
theorem wanderingProj_eq_one_sub_comp_adjoint {V : M →L[𝕜] M} (hiso : Isometry V) :
    wanderingProj V = 1 - V ∘L V† := by
  have hVV : V† ∘L V = 1 := (isometry_iff_adjoint_comp_self V).mp hiso
  ext u; rw [wanderingProj_def, sub_apply, one_apply_eq_self, comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_wanderingSubspace_iff]; intro x
    have hx : (V†) (V x) = x := DFunLike.congr_fun hVV x
    have h2 : ⟪V x, V ((V†) u)⟫_𝕜 = ⟪V x, u⟫_𝕜 := by
      rw [← adjoint_inner_left, hx, adjoint_inner_right]
    rw [inner_sub_right, h2, sub_self]
  · intro w hw; rw [sub_sub_cancel]; exact hw (V ((V†) u)) ⟨(V†) u, rfl⟩

private lemma adjoint_pow_eq (T : M →L[𝕜] M) (k : ℕ) : (T ^ k)† = (T†) ^ k := by
  rw [← star_eq_adjoint, star_pow, star_eq_adjoint]

private lemma adjoint_pow_comp_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    ((V†) ^ k) ∘L (V ^ k) = 1 := by
  rw [← adjoint_pow_eq]; exact (isometry_iff_adjoint_comp_self (V ^ k)).mp (isometry_pow hiso k)

private lemma adjoint_pow_apply_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) (x : M) :
    ((V†) ^ k) ((V ^ k) x) = x :=
  DFunLike.congr_fun (adjoint_pow_comp_pow hiso k) x

private lemma pow_wanderingProj_eq_sub {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) (u : M) :
    (V ^ k) (wanderingProj V (((V†) ^ k) u)) =
      (V ^ k) (((V†) ^ k) u) - (V ^ (k + 1)) (((V†) ^ (k + 1)) u) := by
  rw [wanderingProj_eq_one_sub_comp_adjoint hiso, sub_apply, one_apply_eq_self, comp_apply,
    map_sub, pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]

private lemma sum_range_pow_wanderingProj {V : M →L[𝕜] M} (hiso : Isometry V) (n : ℕ) (u : M) :
    ∑ k ∈ Finset.range n, (V ^ k) (wanderingProj V (((V†) ^ k) u)) =
      u - (V ^ n) (((V†) ^ n) u) := by
  simp_rw [pow_wanderingProj_eq_sub hiso _ u]
  rw [Finset.sum_range_sub', pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]

private lemma norm_wanderingProj_sq_eq_sub {V : M →L[𝕜] M} (hiso : Isometry V) (w : M) :
    ‖wanderingProj V w‖ ^ 2 = ‖w‖ ^ 2 - ‖(V†) w‖ ^ 2 := by
  have h1 : wanderingProj V w ∈ wanderingSubspace V := wanderingProj_apply_mem V w
  have h2 : w - wanderingProj V w = V ((V†) w) := by
    rw [wanderingProj_eq_one_sub_comp_adjoint hiso, sub_apply, one_apply_eq_self, comp_apply,
      sub_sub_cancel]
  have horth : ⟪V ((V†) w), wanderingProj V w⟫_𝕜 = 0 :=
    mem_wanderingSubspace_iff.mp h1 ((V†) w)
  have hsplit : w = V ((V†) w) + wanderingProj V w := by rw [← h2, sub_add_cancel]
  have hpyth : ‖w‖ ^ 2 = ‖V ((V†) w)‖ ^ 2 + ‖wanderingProj V w‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, add_comm]
  have hiso_norm : ‖V ((V†) w)‖ = ‖(V†) w‖ := hiso.norm_map_of_map_zero (map_zero _) ((V†) w)
  rw [hiso_norm] at hpyth
  linarith

private lemma sum_range_norm_wanderingProj_sq {V : M →L[𝕜] M} (hiso : Isometry V) (n : ℕ)
    (u : M) :
    ∑ k ∈ Finset.range n, ‖wanderingProj V (((V†) ^ k) u)‖ ^ 2 =
      ‖u‖ ^ 2 - ‖((V†) ^ n) u‖ ^ 2 := by
  have hstep : ∀ k, ‖wanderingProj V (((V†) ^ k) u)‖ ^ 2 =
      ‖((V†) ^ k) u‖ ^ 2 - ‖((V†) ^ (k + 1)) u‖ ^ 2 := fun k ↦ by
    have hk : ((V†) ^ (k + 1)) u = (V†) (((V†) ^ k) u) := by rw [pow_succ', mul_apply_eq_comp]
    rw [hk, norm_wanderingProj_sq_eq_sub hiso]
  simp_rw [hstep]
  rw [Finset.sum_range_sub', pow_zero, one_apply_eq_self]

/-- On a complete Hilbert space `M`, the range of `V ^ k` is closed for every isometry
`V : M →L[𝕜] M` and `k : ℕ`. -/
theorem isClosed_range_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    IsClosed (LinearMap.range ((V ^ k).toLinearMap) : Set M) := by
  rw [LinearMap.coe_range]
  exact (isometry_pow hiso k).isClosedEmbedding.isClosed_range

/-- On a complete Hilbert space `M`, `range (V ^ k)` admits an orthogonal projection for every
isometry `V : M →L[𝕜] M` and `k : ℕ`. -/
theorem hasOrthogonalProjection_range_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ) :
    (LinearMap.range ((V ^ k).toLinearMap)).HasOrthogonalProjection := by
  have hcomp : CompleteSpace ↥(LinearMap.range ((V ^ k).toLinearMap)) :=
    (isClosed_range_pow hiso k).completeSpace_coe
  infer_instance

/-- For any isometry `V : M →L[𝕜] M` on a complete Hilbert space `M`, the orthogonal projection
onto `range (V ^ k)` equals `(V ^ k) ∘L ((V†) ^ k)`. -/
theorem starProjection_range_pow {V : M →L[𝕜] M} (hiso : Isometry V) (k : ℕ)
    [(LinearMap.range ((V ^ k).toLinearMap)).HasOrthogonalProjection] :
    (LinearMap.range ((V ^ k).toLinearMap)).starProjection = (V ^ k) ∘L ((V†) ^ k) := by
  ext u
  rw [comp_apply]
  have hmem : (V ^ k) (((V†) ^ k) u) ∈ LinearMap.range ((V ^ k).toLinearMap) :=
    ⟨((V†) ^ k) u, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
  rintro _ ⟨x, rfl⟩
  change ⟪u - (V ^ k) (((V†) ^ k) u), (V ^ k) x⟫_𝕜 = 0
  have hinner : ⟪(V ^ k) (((V†) ^ k) u), (V ^ k) x⟫_𝕜 = ⟪u, (V ^ k) x⟫_𝕜 := by
    rw [← adjoint_inner_right, adjoint_pow_eq, adjoint_pow_apply_pow hiso k,
      ← adjoint_pow_eq, adjoint_inner_left]
  rw [inner_sub_left, hinner, sub_self]

/-- For any isometry `V : M →L[𝕜] M` on a complete Hilbert space `M` and any `x : M`, the squared
wandering-projection norms `fun k ↦ ‖wanderingProj V (((V†) ^ k) x)‖ ^ 2` are summable. -/
theorem summable_norm_wanderingProj_sq {V : M →L[𝕜] M} (hiso : Isometry V) (x : M) :
    Summable (fun k : ℕ ↦ ‖wanderingProj V (((V†) ^ k) x)‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  rw [sum_range_norm_wanderingProj_sq hiso n x]
  linarith [sq_nonneg ‖((V†) ^ n) x‖]

/-- **Bessel's inequality for general isometries.**
For any isometry `V : M →L[𝕜] M` on a complete Hilbert space `M` and any `x : M`,
`∑' k, ‖wanderingProj V (((V†) ^ k) x)‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem tsum_norm_wanderingProj_sq_le {V : M →L[𝕜] M} (hiso : Isometry V) (x : M) :
    (∑' k : ℕ, ‖wanderingProj V (((V†) ^ k) x)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  refine le_of_tendsto (summable_norm_wanderingProj_sq hiso x).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ ?_)
  rw [sum_range_norm_wanderingProj_sq hiso n x]
  linarith [sq_nonneg ‖((V†) ^ n) x‖]

/-- Under `IsPureIsometry V`, the tail projections `(V ^ n) (((V†) ^ n) u)` converge strongly to
`0` as `n → ∞`. -/
theorem IsPureIsometry.tendsto_pow_adjoint_pow {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    Tendsto (fun n : ℕ ↦ (V ^ n) (((V†) ^ n) u)) atTop (𝓝 0) := by
  have hiso := hV.isometry
  let P : ℕ → M →L[𝕜] M := fun n ↦ (V ^ n) ∘L ((V†) ^ n)
  have hPsa (n : ℕ) : (P n)† = P n := by
    simp only [P, adjoint_comp, adjoint_pow_eq, adjoint_adjoint]
  have hP_absorb {m n : ℕ} (hmn : m ≤ n) (x : M) : P m (P n x) = P n x := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    simp only [P, comp_apply]
    rw [pow_add, mul_apply_eq_comp, adjoint_pow_apply_pow hiso m]
  have hP_inner {m n : ℕ} (hmn : m ≤ n) : ⟪P m u, P n u⟫_𝕜 = ⟪P n u, P n u⟫_𝕜 := by
    calc ⟪P m u, P n u⟫_𝕜 = ⟪u, ((P m)†) (P n u)⟫_𝕜 := by rw [adjoint_inner_right]
      _ = ⟪u, P n u⟫_𝕜 := by rw [hPsa m, hP_absorb hmn u]
      _ = ⟪u, ((P n)†) (P n u)⟫_𝕜 := by rw [hPsa n, hP_absorb le_rfl u]
      _ = ⟪P n u, P n u⟫_𝕜 := by rw [adjoint_inner_right]
  have hP_sub_sq {m n : ℕ} (hmn : m ≤ n) :
      ‖P m u - P n u‖ ^ 2 = ‖P m u‖ ^ 2 - ‖P n u‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hP_inner hmn, inner_self_eq_norm_sq]; ring
  have hP_norm (n : ℕ) : ‖P n u‖ = ‖((V†) ^ n) u‖ :=
    norm_pow_apply_eq hiso n (((V†) ^ n) u)
  let a : ℕ → ℝ := fun n ↦ ‖P n u‖ ^ 2
  have ha_anti : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    simp only [a, hP_norm]
    have hn : ((V†) ^ (n + 1)) u = (V†) (((V†) ^ n) u) := by rw [pow_succ', mul_apply_eq_comp]
    have hstep := norm_wanderingProj_sq_eq_sub hiso (((V†) ^ n) u)
    rw [hn]
    nlinarith [sq_nonneg ‖wanderingProj V (((V†) ^ n) u)‖]
  have ha_bdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciInf ha_anti ha_bdd).cauchySeq
  have hx_cauchy : CauchySeq (fun n ↦ P n u) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_sq : dist (P m u) (P n u) ^ 2 < ε ^ 2 := by
      rcases le_total m n with hmn | hnm
      · rw [dist_eq_norm, hP_sub_sq hmn]
        exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)
      · rw [dist_comm, dist_eq_norm, hP_sub_sq hnm]
        exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm)
    nlinarith [dist_nonneg (x := P m u) (y := P n u)]
  obtain ⟨x_inf, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hx_mem : x_inf ∈ ⨅ m : ℕ, LinearMap.range ((V ^ m).toLinearMap) := by
    rw [Submodule.mem_iInf]
    intro m
    have h1 : Tendsto (fun n ↦ P m (P n u)) atTop (𝓝 (P m x_inf)) :=
      ((P m).continuous.tendsto x_inf).comp hx_lim
    have h2 : Tendsto (fun n ↦ P m (P n u)) atTop (𝓝 x_inf) :=
      hx_lim.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ (hP_absorb hn u).symm⟩)
    have hfix : x_inf = P m x_inf := tendsto_nhds_unique h2 h1
    rw [hfix]
    exact ⟨((V†) ^ m) x_inf, rfl⟩
  rw [hV.iInf_range_pow_eq_bot, Submodule.mem_bot] at hx_mem
  simpa only [P, comp_apply, hx_mem] using hx_lim

/-- Under `IsPureIsometry V`, `‖((V†) ^ n) u‖ → 0` as `n → ∞`. -/
theorem IsPureIsometry.tendsto_norm_adjoint_pow {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    Tendsto (fun n : ℕ ↦ ‖((V†) ^ n) u‖) atTop (𝓝 0) := by
  simpa only [norm_pow_apply_eq hV.isometry, norm_zero] using (hV.tendsto_pow_adjoint_pow u).norm

/-- **Wold Parseval norm identity.**
For every pure isometry `V: M →L[𝕜] M` and every `u: M`,
`∑' k, ‖wanderingProj V (((V†) ^ k) u)‖ ^ 2 = ‖u‖ ^ 2` via `HasSum`. -/
theorem IsPureIsometry.hasSum_norm_wanderingProj_sq {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (u : M) :
    HasSum (fun k : ℕ ↦ ‖wanderingProj V (((V†) ^ k) u)‖ ^ 2) (‖u‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  simp_rw [sum_range_norm_wanderingProj_sq hV.isometry _ u]
  simpa using tendsto_const_nhds.sub ((hV.tendsto_norm_adjoint_pow u).pow 2)

/-- Membership in `ℓ²(ℕ, wanderingSubspace V)` for the Wold coordinate sequence of `u : M`. -/
theorem IsPureIsometry.memℓp_wanderingProj {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    Memℓp (fun k : ℕ ↦ (⟨wanderingProj V (((V†) ^ k) u),
      wanderingProj_apply_mem V _⟩ : ↥(wanderingSubspace V))) 2 := by
  refine memℓp_gen ⟨‖u‖ ^ 2, ?_⟩
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hnorm (k : ℕ) :
      ‖(⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩ :
        ↥(wanderingSubspace V))‖ = ‖wanderingProj V (((V†) ^ k) u)‖ :=
    (Submodule.norm_coe ⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩).symm
  rw [htwo]; simp_rw [Real.rpow_natCast, hnorm]
  exact hV.hasSum_norm_wanderingProj_sq u

/-- For any isometry `V : M →L[𝕜] M` and `w : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2`, the
orthogonal series `∑' k, (V ^ k) (w k)` is unconditionally summable in `M`. -/
theorem summable_pow_wanderingSubspace {V : M →L[𝕜] M} (hiso : Isometry V)
    (w : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2) :
    Summable (fun k : ℕ ↦ (V ^ k) (w k : M)) :=
  (orthogonalFamily_woldLayerIsometry hiso).summable_of_lp w

/-- **Wold orthogonal series expansion.**
For every pure isometry `V: M →L[𝕜] M` and every `u: M`, the orthogonal series
`∑' k, (V ^ k) (wanderingProj V (((V†) ^ k) u))` converges unconditionally (`HasSum`) to `u`. -/
theorem IsPureIsometry.hasSum_pow_wanderingProj {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (u : M) :
    HasSum (fun k : ℕ ↦ (V ^ k) (wanderingProj V (((V†) ^ k) u))) u := by
  let w : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2 :=
    ⟨fun k ↦ ⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩,
      hV.memℓp_wanderingProj u⟩
  have hsum : HasSum (fun k : ℕ ↦ (V ^ k) (wanderingProj V (((V†) ^ k) u)))
      (∑' k : ℕ, (V ^ k) (w k : M)) :=
    (summable_pow_wanderingSubspace hV.isometry w).hasSum
  have hnat_u : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
      (V ^ k) (wanderingProj V (((V†) ^ k) u))) atTop (𝓝 u) := by
    simp_rw [sum_range_pow_wanderingProj hV.isometry _ u]
    simpa only [sub_zero] using tendsto_const_nhds.sub (hV.tendsto_pow_adjoint_pow u)
  rwa [tendsto_nhds_unique hsum.tendsto_sum_nat hnat_u] at hsum

/-- Evaluation of `wanderingProj V (((V†) ^ k) ((V ^ j) w))` on `w ∈ wanderingSubspace V`. -/
theorem wanderingProj_adjoint_pow_pow_of_mem {V : M →L[𝕜] M} (hiso : Isometry V)
    (k j : ℕ) (w : ↥(wanderingSubspace V)) :
    wanderingProj V (((V†) ^ k) ((V ^ j) (w : M))) = if j = k then (w : M) else 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpow : ((V†) ^ (j + d + 1)) ((V ^ j) (w : M)) =
        ((V†) ^ d) ((V†) (((V†) ^ j) ((V ^ j) (w : M)))) := by
      rw [show j + d + 1 = d + (1 + j) by omega, pow_add, mul_apply_eq_comp, pow_add, pow_one,
        mul_apply_eq_comp]
    rw [hpow, adjoint_pow_apply_pow hiso j, adjoint_apply_eq_zero_of_mem_wanderingSubspace
        w.property,
      map_zero, map_zero]
  · simp [adjoint_pow_apply_pow hiso j, wanderingProj_eq_self_of_mem w.property]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hpow : (V ^ (k + d + 1)) (w : M) = (V ^ k) (V ((V ^ d) (w : M))) := by
      rw [show k + d + 1 = k + (d + 1) by omega, pow_add, mul_apply_eq_comp, pow_succ',
        mul_apply_eq_comp]
    rw [hpow, adjoint_pow_apply_pow hiso k, wanderingProj_map_apply]

/-- **Canonical Wold unitary equivalence.**
A pure isometry `V: M →L[𝕜] M` induces a linear isometric equivalence
`woldEquiv hV: M ≃ₗᵢ[𝕜] lp (fun _: ℕ ↦ ↥(wanderingSubspace V)) 2` with coordinates
`u ↦ fun k ↦ wanderingProj V (((V†) ^ k) u)` and inverse `w ↦ ∑' k, (V ^ k) (w k)`. -/
@[expose] def woldEquiv {V : M →L[𝕜] M} (hV : IsPureIsometry V) :
    M ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2 where
  toFun u := ⟨fun k ↦ ⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩,
    hV.memℓp_wanderingProj u⟩
  map_add' u₁ u₂ := lp.ext <| funext fun k ↦ Subtype.ext (by
    change wanderingProj V (((V†) ^ k) (u₁ + u₂)) =
      wanderingProj V (((V†) ^ k) u₁) + wanderingProj V (((V†) ^ k) u₂)
    rw [map_add, map_add])
  map_smul' c u := lp.ext <| funext fun k ↦ Subtype.ext (by
    change wanderingProj V (((V†) ^ k) (c • u)) = c • wanderingProj V (((V†) ^ k) u)
    rw [map_smul, map_smul])
  invFun w := ∑' k : ℕ, (V ^ k) (w k : M)
  left_inv u := (hV.hasSum_pow_wanderingProj u).tsum_eq
  right_inv w := by
    refine lp.ext <| funext fun k ↦ Subtype.ext ?_
    let L : M →L[𝕜] M := wanderingProj V ∘L ((V†) ^ k)
    have hmap : HasSum (fun j : ℕ ↦ L ((V ^ j) (w j : M))) (L (∑' j : ℕ, (V ^ j) (w j : M))) :=
      (summable_pow_wanderingSubspace hV.isometry w).hasSum.map L L.continuous
    have hite : (fun j : ℕ ↦ L ((V ^ j) (w j : M))) =
        fun j : ℕ ↦ if j = k then (w k : M) else 0 := by
      ext j; change wanderingProj V (((V†) ^ k) ((V ^ j) (w j : M))) = _
      rw [wanderingProj_adjoint_pow_pow_of_mem hV.isometry k j (w j)]
      split_ifs with hjk <;> [subst hjk; skip] <;> rfl
    rw [hite] at hmap
    exact hmap.unique (hasSum_ite_eq k (w k : M))
  norm_map' u := by
    let wu : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2 :=
      ⟨fun k ↦ ⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩,
        hV.memℓp_wanderingProj u⟩
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    have hnorm (k : ℕ) : ‖wu k‖ = ‖wanderingProj V (((V†) ^ k) u)‖ :=
      (Submodule.norm_coe (wu k)).symm
    have h1 := lp.hasSum_norm hp wu
    have h2 : HasSum (fun k : ℕ ↦ ‖wu k‖ ^ (2 : ℝ≥0∞).toReal) (‖u‖ ^ (2 : ℝ≥0∞).toReal) := by
      rw [htwo]; simp_rw [Real.rpow_natCast, hnorm]
      exact hV.hasSum_norm_wanderingProj_sq u
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp (h1.unique h2)

theorem woldEquiv_def {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) (k : ℕ) :
    woldEquiv hV u k = ⟨wanderingProj V (((V†) ^ k) u), wanderingProj_apply_mem V _⟩ := rfl

@[simp, grind =] theorem coe_woldEquiv_apply {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (u : M) (k : ℕ) : (woldEquiv hV u k : M) = wanderingProj V (((V†) ^ k) u) := rfl

theorem woldEquiv_symm_def {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (w : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2) :
    (woldEquiv hV).symm w = ∑' k : ℕ, (V ^ k) (w k : M) := rfl

/-- Inverse of `woldEquiv` evaluated as the unconditionally convergent orthogonal series
`∑' k, (V ^ k) (w k)`. -/
theorem hasSum_woldEquiv_symm {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (w : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2) :
    HasSum (fun k : ℕ ↦ (V ^ k) (w k : M)) ((woldEquiv hV).symm w) :=
  (summable_pow_wanderingSubspace hV.isometry w).hasSum

@[simp, grind =] theorem woldEquiv_symm_single {V : M →L[𝕜] M} (hV : IsPureIsometry V) (k : ℕ)
    (w : ↥(wanderingSubspace V)) :
    (woldEquiv hV).symm (lp.single 2 k w) = (V ^ k) (w : M) := by
  rw [woldEquiv_symm_def, ← tsum_ite_eq k (fun _ ↦ (V ^ k) (w : M))]
  congr 1; ext j; rw [lp.single_apply]
  split_ifs with hjk
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk]

@[simp, grind =] theorem woldEquiv_map_apply_zero {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    woldEquiv hV (V u) 0 = 0 := by
  apply Subtype.ext
  rw [coe_woldEquiv_apply, pow_zero, one_apply_eq_self, wanderingProj_map_apply,
    Submodule.coe_zero]

@[simp, grind =] theorem woldEquiv_map_apply_succ {V : M →L[𝕜] M} (hV : IsPureIsometry V)
    (u : M) (k : ℕ) : woldEquiv hV (V u) (k + 1) = woldEquiv hV u k := by
  apply Subtype.ext
  have hVV : (V†) (V u) = u := by simpa using adjoint_pow_apply_pow hV.isometry 1 u
  rw [coe_woldEquiv_apply, coe_woldEquiv_apply, pow_succ, mul_apply_eq_comp, hVV]

/-- **Wold right-shift intertwining.**
`woldEquiv hV` intertwines `V` with the unilateral right shift `InnerProductSpace.lpRightShift`
on `lp (fun _: ℕ ↦ ↥(wanderingSubspace V)) 2`. -/
@[grind =]
theorem woldEquiv_map_eq_lpRightShift {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    woldEquiv hV (V u) =
      InnerProductSpace.lpRightShift 𝕜 ↥(wanderingSubspace V) (woldEquiv hV u) := by
  ext (_ | k) <;> simp

/-- Operator-level conjugation form of `woldEquiv_map_eq_lpRightShift`. -/
theorem conj_woldEquiv_eq_lpRightShift {V : M →L[𝕜] M} (hV : IsPureIsometry V) :
    ((woldEquiv hV : M →L[𝕜] lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2) ∘L V ∘L
      ((woldEquiv hV).symm : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2 →L[𝕜] M)) =
      InnerProductSpace.lpRightShift 𝕜 ↥(wanderingSubspace V) := by
  ext w n; simp [comp_apply, woldEquiv_map_eq_lpRightShift]

@[simp, grind =]
theorem woldEquiv_adjoint_apply {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) (k : ℕ) :
    woldEquiv hV ((V†) u) k = woldEquiv hV u (k + 1) := by
  apply Subtype.ext
  rw [coe_woldEquiv_apply, coe_woldEquiv_apply, pow_succ, mul_apply_eq_comp]

/-- **Wold left-shift intertwining.**
`woldEquiv hV` intertwines `V†` with the unilateral left shift `InnerProductSpace.lpLeftShift`
on `lp (fun _: ℕ ↦ ↥(wanderingSubspace V)) 2`. -/
@[grind =]
theorem woldEquiv_adjoint_eq_lpLeftShift {V : M →L[𝕜] M} (hV : IsPureIsometry V) (u : M) :
    woldEquiv hV ((V†) u) =
      InnerProductSpace.lpLeftShift 𝕜 ↥(wanderingSubspace V) (woldEquiv hV u) := by
  ext k; simp

/-- Operator-level conjugation form of `woldEquiv_adjoint_eq_lpLeftShift`. -/
theorem conj_woldEquiv_adjoint_eq_lpLeftShift {V : M →L[𝕜] M} (hV : IsPureIsometry V) :
    ((woldEquiv hV : M →L[𝕜] lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2) ∘L V† ∘L
      ((woldEquiv hV).symm : lp (fun _ : ℕ ↦ ↥(wanderingSubspace V)) 2 →L[𝕜] M)) =
      InnerProductSpace.lpLeftShift 𝕜 ↥(wanderingSubspace V) := by
  ext w n; simp [comp_apply, woldEquiv_adjoint_eq_lpLeftShift]

end WoldDecomposition

/-! ### 4. Positive and negative witnesses -/

section Witnesses

/-- Every vector-valued unilateral right shift `InnerProductSpace.lpRightShift 𝕜 E` on
`lp (fun _ : ℕ ↦ E) 2` is a pure isometry. -/
theorem isPureIsometry_lpRightShift (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    IsPureIsometry (InnerProductSpace.lpRightShift 𝕜 E) := by
  refine ⟨AddMonoidHomClass.isometry_of_norm _
    (InnerProductSpace.norm_lpRightShift_apply (𝕜 := 𝕜) (E := E)), ?_⟩
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; ext n
  rcases (Submodule.mem_iInf _).mp hf (n + 1) with ⟨c, rfl⟩
  exact InnerProductSpace.lpRightShift_pow_apply_of_lt c (Nat.lt_succ_self n)

/-- **Positive witness.**
The scalar unilateral shift `lp.unilateralShift` on `lp (fun _: ℕ ↦ ℂ) 2` is a pure isometry. -/
theorem isPureIsometry_unilateralShift : IsPureIsometry lp.unilateralShift := by
  have heq : lp.unilateralShift = InnerProductSpace.lpRightShift ℂ ℂ := by
    ext f (_ | n) <;> simp
  exact heq ▸ isPureIsometry_lpRightShift ℂ ℂ

/-- For any surjective operator `V : M →L[𝕜] M` on an inner product space `M`, its wandering
subspace `(range V)ᗮ` equals `⊥`. -/
theorem wanderingSubspace_eq_bot_of_surjective {𝕜 M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] {V : M →L[𝕜] M}
    (hsurj : Function.Surjective V) :
    wanderingSubspace V = ⊥ := by
  have htop : LinearMap.range V.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [wanderingSubspace_def, htop, Submodule.top_orthogonal_eq_bot]

/-- For any surjective operator `V : M →L[𝕜] M` on an inner product space `M`, the residual
intersection `⨅ k : ℕ, range (V ^ k)` equals `⊤`. -/
theorem iInf_range_pow_eq_top_of_surjective {𝕜 M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] {V : M →L[𝕜] M}
    (hsurj : Function.Surjective V) :
    (⨅ k : ℕ, LinearMap.range ((V ^ k).toLinearMap)) = ⊤ := by
  have hpow_surj : ∀ k : ℕ, Function.Surjective (V ^ k) := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]
      exact Function.surjective_id
    | succ k ih =>
      rw [pow_succ]
      exact ih.comp hsurj
  exact iInf_eq_top.mpr fun k ↦ LinearMap.range_eq_top.mpr (hpow_surj k)

/-- On any nontrivial inner product space `M`, no surjective operator `V : M →L[𝕜] M` (in
particular, no unitary operator) is a pure isometry. -/
theorem not_isPureIsometry_of_surjective {𝕜 M : Type*} [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [Nontrivial M] {V : M →L[𝕜] M}
    (hsurj : Function.Surjective V) :
    ¬ IsPureIsometry V := by
  intro hV
  have htop := iInf_range_pow_eq_top_of_surjective hsurj
  rw [hV.iInf_range_pow_eq_bot] at htop
  exact bot_ne_top htop

/-- On any nontrivial inner product space `M`, the identity `ContinuousLinearMap.id 𝕜 M` is not a
pure isometry. -/
theorem not_isPureIsometry_id (𝕜 M : Type*) [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [Nontrivial M] :
    ¬ IsPureIsometry (_root_.ContinuousLinearMap.id 𝕜 M) :=
  not_isPureIsometry_of_surjective Function.surjective_id

/-- **Negative sharpness witness.**
On `ℂ`, `ContinuousLinearMap.id ℂ ℂ` is an isometry that is not a pure isometry, showing that the
purity condition `⨅ k, range (V ^ k) = ⊥` cannot be omitted in the Wold decomposition. -/
theorem isometry_id_and_not_isPureIsometry_complex :
    Isometry (_root_.ContinuousLinearMap.id ℂ ℂ) ∧
      ¬ IsPureIsometry (_root_.ContinuousLinearMap.id ℂ ℂ) :=
  ⟨isometry_id, not_isPureIsometry_id ℂ ℂ⟩

end Witnesses

end PaperLib.ContinuousLinearMap

end
