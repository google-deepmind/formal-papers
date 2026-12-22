module

public import PaperLib.Topology.Grassmannian.GapMetric
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.InnerProductSpace.SingularSubspace.Basic

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Chordal Metric, Orthonormal Frame Formulas, and Leading Singular Subspaces on Finite Grassmannians

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), this module develops the canonical **chordal metric**
`TauCeti.finiteGrassmannian.chordalDist` on the finite Grassmannian
`TauCeti.finiteGrassmannian 𝕜 r N`, together with its principal-angle, orthonormal-frame, and
projector Frobenius-norm characterizations, its `U(r)` frame-change and isometric/zero-padding
invariances, the compact metric carrier `WithChordal 𝕜 r N`, and the canonical leading
`ρ`-dimensional left singular subspace map `topLeftSingularSubspace` under a strict spectral gap.

## Main declarations

* `TauCeti.finiteGrassmannian.chordalDist`, `chordalDist_def`,
  `chordalDist_eq_sqrt_sum_sq_principalSines`, `sq_chordalDist_eq_sum_sq_principalSines`,
  `sq_chordalDist_eq_sum_sq_sin_arccos`: canonical chordal distance and principal-angle formulas.
* `TauCeti.finiteGrassmannian.sq_chordalDist_eq_rank_sub_sum_norm_inner_sq`,
  `TauCeti.finiteGrassmannian.ofOrthonormalCols`,
  `sq_chordalDist_ofOrthonormalCols`, `chordalDist_ofOrthonormalCols_eq_sqrt_frobenius`,
  `sq_chordalDist_eq_half_sq_frobenius_starProjectionMap`,
  `chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap`,
  `sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub`,
  `chordalDist_ofOrthonormalCols_eq_inv_sqrt_two_mul_frobenius_proj_sub`: orthonormal-frame,
  matrix-overlap, and projector Frobenius-norm identities.
* `TauCeti.finiteGrassmannian.ofOrthonormalCols_mul_unitary`,
  `proj_mul_unitary`, `chordalDist_frameSpan_smul_left`, `chordalDist_frameSpan_smul_right`:
  `O(r)` / `U(r)` frame-change invariance.
* `TauCeti.finiteGrassmannian.chordalDist_nonneg`, `chordalDist_self`, `chordalDist_comm`,
  `chordalDist_triangle`, `chordalDist_eq_zero_iff`, `chordalDist_pos_iff`,
  `chordalDist_le_sqrt_rank`, `chordalDist_eq_sqrt_rank_iff`,
  `chordalDist_eq_sqrt_rank_iff_forall_inner_eq_zero`,
  `gapDist_le_chordalDist`, `chordalDist_le_sqrt_rank_mul_gapDist`, `continuous_chordalDist`:
  metric axioms, sharp upper bound, comparison with `gapDist`, and continuity.
* `TauCeti.finiteGrassmannian.WithChordal`, `toWithChordal`, `ofWithChordal`,
  `instMetricSpaceWithChordal`, `dist_withChordal`, `dist_toWithChordal`, `withChordalHomeomorph`,
  `instCompactSpaceWithChordal`, `isOpen_iff_chordalDist`: compact metric carrier inducing the
  frame-quotient topology.
* `TauCeti.finiteGrassmannian.ofUnitVec`, `chordalDist_ofUnitVec_eq_sqrt_one_sub_sq`,
  `chordalDist_ofUnitVec_eq_sin_arccos`, `chordalDist_rankCongr`, `chordalDist_orthogonal`,
  `chordalDist_mapLinearIsometry`, `chordalDist_mapLinearIsometryEquiv`,
  `chordalDist_mapLinearIsometryEquiv_unitary`, `chordalDist_ambientInclusion`,
  `chordalDist_ambientStabilization`: rank-`1` specialization, orthogonal duality, and isometric /
  zero-padding invariance.
* `TauCeti.finiteGrassmannian.HasTopLeftSingularGap`,
  `TauCeti.finiteGrassmannian.topLeftSingularSubmodule`,
  `TauCeti.finiteGrassmannian.topLeftSingularSubspace`,
  `topLeftSingularSubspace_eq_of_orthonormal_eigenvectors`,
  `topLeftSingularSubspace_pos_smul`, `topLeftSingularSubspace_pos_smul_matrix`,
  `topLeftSingularSubspace_linearIsometry_comp`,
  `chordalDist_topLeftSingularSubspace_linearIsometry_comp`: canonical leading `ρ`-dimensional left
  singular subspace, uniqueness, positive-scaling invariance, and left-isometric / zero-row-padding
  invariance.
* Concrete `[Nontrivial]` witnesses on `finiteGrassmannian 𝕜 1 2`:
  `instNontrivialWithChordalOneTwo`, `chordalDist_e0_e1_eq_one`,
  `chordalDist_e0_diag_eq_inv_sqrt_two`, `hasTopLeftSingularGap_diag_witness`.
-/

@[expose] public section

open Module Set Topology
open scoped InnerProductSpace Matrix

namespace TauCeti.finiteGrassmannian

noncomputable section

/-! ### 1. Definition and Principal-Angle / Orthonormal-Frame / Projector Formulas -/

section ChordalFormulas

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

private theorem sinThetaFrobenius_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {U₁ U₂ W₁ W₂ : Submodule 𝕜 E}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hW : W₁ = W₂) :
    U₁.sinThetaFrobenius W₁ = U₂.sinThetaFrobenius W₂ := by
  subst hU; subst hW; rfl

/-- The canonical chordal distance `d_c(V, W) = ‖P_{W⊥} P_V‖_F` between equal-rank subspaces
`V, W : finiteGrassmannian 𝕜 r N`, defined via `Submodule.sinThetaFrobenius`. -/
def chordalDist (V W : finiteGrassmannian 𝕜 r N) : ℝ :=
  V.toEuclidean.sinThetaFrobenius W.toEuclidean

/-- Definitional formula `chordalDist V W = V.toEuclidean.sinThetaFrobenius W.toEuclidean`. -/
theorem chordalDist_def (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W = V.toEuclidean.sinThetaFrobenius W.toEuclidean := (rfl)

/-- Nonnegativity `0 ≤ chordalDist V W`. -/
theorem chordalDist_nonneg (V W : finiteGrassmannian 𝕜 r N) : 0 ≤ chordalDist V W :=
  Submodule.sinThetaFrobenius_nonneg _ _

/-- The chordal distance from any plane `V` to itself is zero. -/
@[simp, grind =] theorem chordalDist_self (V : finiteGrassmannian 𝕜 r N) : chordalDist V V = 0 :=
  Submodule.sinThetaFrobenius_self _

/-- Symmetry of the chordal distance on equal-rank subspaces. -/
theorem chordalDist_comm (V W : finiteGrassmannian 𝕜 r N) : chordalDist V W = chordalDist W V :=
  V.toEuclidean.sinThetaFrobenius_comm W.toEuclidean
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)

/-- Principal-sine formula `chordalDist V W = √(∑_i (sin θ_i)^2)`. -/
theorem chordalDist_eq_sqrt_sum_sq_principalSines (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W = √((V.toEuclidean.principalSines W.toEuclidean).sum fun _ s ↦ s ^ 2) :=
  V.toEuclidean.sinThetaFrobenius_eq_sqrt_sum_sq_principalSines W.toEuclidean

/-- Squared principal-sine formula `(chordalDist V W) ^ 2 = ∑_i (sin θ_i)^2`. -/
theorem sq_chordalDist_eq_sum_sq_principalSines (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ^ 2 = (V.toEuclidean.principalSines W.toEuclidean).sum fun _ s ↦ s ^ 2 :=
  V.toEuclidean.sq_sinThetaFrobenius W.toEuclidean

/-- Principal-angle `sin (arccos (cos θ_i))` formula for orthonormal spanning families
`u, v : Fin r → EuclideanSpace 𝕜 (Fin N)`. -/
theorem sq_chordalDist_eq_sum_sq_sin_arccos {V W : finiteGrassmannian 𝕜 r N}
    {u v : Fin r → EuclideanSpace 𝕜 (Fin N)} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hV : Submodule.span 𝕜 (Set.range u) = V.toEuclidean)
    (hW : Submodule.span 𝕜 (Set.range v) = W.toEuclidean) :
    chordalDist V W ^ 2 = ∑ i : Fin r, Real.sin (Real.arccos (cosPrincipalAngles hu hv i)) ^ 2 := by
  rw [chordalDist_comm, chordalDist_def,
    V.toEuclidean.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal W.toEuclidean hu hv hV hW,
    sinThetaSq_def, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sin_arccos, Real.sq_sqrt (sub_nonneg.2 (sq_cosPrincipalAngles_le_one hu hv i))]

/-- Orthonormal-frame overlap formula `(chordalDist V W) ^ 2 = r - ∑ i, ∑ j, ‖⟪u i, v j⟫‖ ^ 2`. -/
theorem sq_chordalDist_eq_rank_sub_sum_norm_inner_sq {V W : finiteGrassmannian 𝕜 r N}
    {u v : Fin r → EuclideanSpace 𝕜 (Fin N)} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v)
    (hV : Submodule.span 𝕜 (Set.range u) = V.toEuclidean)
    (hW : Submodule.span 𝕜 (Set.range v) = W.toEuclidean) :
    chordalDist V W ^ 2 = (r : ℝ) - ∑ i : Fin r, ∑ j : Fin r, ‖⟪u i, v j⟫_𝕜‖ ^ 2 := by
  rw [chordalDist_comm, chordalDist_def,
    V.toEuclidean.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal W.toEuclidean hu hv hV hW,
    sinThetaSq_eq_card_sub_sum_norm_inner_sq, Fintype.card_fin, Finset.sum_comm]

/-- Key algebraic identity: for any two subspaces `U, W` of equal finite dimension `r`,
`‖P_U - P_W‖_F ^ 2 = 2 * (U.sinThetaFrobenius W) ^ 2`. -/
private theorem sq_frobenius_sub_starProjection_eq_two_mul_sq_sinThetaFrobenius
    (V W : finiteGrassmannian 𝕜 r N) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
        ((starProjectionMap V - starProjectionMap W :
          EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
          EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ^ 2 =
      2 * chordalDist V W ^ 2 := by
  -- Express `‖P_V - P_W‖_F^2 = tr((P_V - P_W)^2) = tr(P_V) + tr(P_W) - 2 tr(P_V P_W)`
  -- and compare `tr(P_V P_W) = ∑ i, ∑ j, ‖⟪u i, v j⟫‖^2` using orthonormal frames for `V` and `W`.
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let v : Fin r → EuclideanSpace 𝕜 (Fin N) := fun j ↦ WithLp.toLp 2 (fW.val j)
  have hu : Orthonormal 𝕜 u := fV.property
  have hv : Orthonormal 𝕜 v := fW.property
  have hVspan : Submodule.span 𝕜 (Set.range u) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan : Submodule.span 𝕜 (Set.range v) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  set e := EuclideanSpace.basisFun (Fin N) 𝕜
  set PV : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) := starProjectionMap V
  set PW : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) := starProjectionMap W
  have hDiffSa : ((PV - PW : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
      EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)).IsSymmetric := by
    have hVsa : (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)).IsSymmetric := by
      simp only [PV, starProjectionMap_def]
      exact V.toEuclidean.starProjection_isSymmetric
    have hWsa : (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)).IsSymmetric := by
      simp only [PW, starProjectionMap_def]
      exact W.toEuclidean.starProjection_isSymmetric
    simpa [ContinuousLinearMap.toLinearMap_sub] using hVsa.sub hWsa
  have hPVidem : (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ∘ₗ
      (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) = PV :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_starProjectionMap V)).eq
  have hPWidem : (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ∘ₗ
      (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) = PW :=
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap (isIdempotentElem_starProjectionMap W)).eq
  have htrPV : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
      (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) = (r : 𝕜) :=
    trace_starProjectionMap V
  have htrPW : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
      (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) = (r : 𝕜) :=
    trace_starProjectionMap W
  -- Compute `tr(P_V P_W) = ∑ i, ∑ j, ‖⟪u i, v j⟫‖^2`.
  have htrProd : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
      ((PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ∘ₗ
        (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))) =
      ((∑ i : Fin r, ∑ j : Fin r, ‖⟪u i, v j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hPV_frame : (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
        frameOperator 𝕜 u := by
      simp only [PV, starProjectionMap_def]
      exact hu.toLinearMap_starProjection_eq_frameOperator hVspan
    have hPW_frame : (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
        frameOperator 𝕜 v := by
      simp only [PW, starProjectionMap_def]
      exact hv.toLinearMap_starProjection_eq_frameOperator hWspan
    have hadj_overlap : LinearMap.adjoint (overlapOperator 𝕜 u v) ∘ₗ overlapOperator 𝕜 u v =
        analysisMap 𝕜 v ∘ₗ frameOperator 𝕜 u ∘ₗ synthesisMap 𝕜 v := by
      rw [adjoint_overlapOperator, overlapOperator_def, overlapOperator_def, frameOperator_def]
      simp only [LinearMap.comp_assoc]
    have htr1 : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
        ((PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ∘ₗ
          (PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))) =
        LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin r))
          (LinearMap.adjoint (overlapOperator 𝕜 u v) ∘ₗ overlapOperator 𝕜 u v) := by
      rw [hPV_frame, hPW_frame, frameOperator_def v, ← LinearMap.comp_assoc,
        LinearMap.trace_comp_comm' (analysisMap 𝕜 v) (frameOperator 𝕜 u ∘ₗ synthesisMap 𝕜 v),
        hadj_overlap]
    rw [htr1, LinearMap.trace_adjoint_comp_self_eq_sum_sq_singularValues,
      sum_sq_singularValues_overlapOperator, Finset.sum_comm]
  have htrProdSymm : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin N))
      ((PW : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ∘ₗ
        (PV : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))) =
      ((∑ i : Fin r, ∑ j : Fin r, ‖⟪u i, v j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [LinearMap.trace_comp_comm', htrProd]
  have hfrob_K : ((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
        ((PV - PW : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
          EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ^ 2 : ℝ) : 𝕜) =
      ((2 * chordalDist V W ^ 2 : ℝ) : 𝕜) := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e,
      ← LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq _ e, hDiffSa.adjoint_eq,
      ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_comp, LinearMap.comp_sub,
      LinearMap.comp_sub, hPVidem, hPWidem, map_sub, map_sub, map_sub,
      htrPV, htrPW, htrProd, htrProdSymm,
      sq_chordalDist_eq_rank_sub_sum_norm_inner_sq hu hv hVspan hWspan]
    push_cast
    ring
  exact RCLike.ofReal_inj.mp hfrob_K

/-- Projector Frobenius-norm squared identity:
`(chordalDist V W) ^ 2 = (1 / 2) * ‖P_V - P_W‖_F ^ 2`. -/
theorem sq_chordalDist_eq_half_sq_frobenius_starProjectionMap (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ^ 2 =
      (1 / 2 : ℝ) *
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
          (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
          ((starProjectionMap V - starProjectionMap W :
            EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
            EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) ^ 2 := by
  linarith [sq_frobenius_sub_starProjection_eq_two_mul_sq_sinThetaFrobenius V W]

/-- Projector Frobenius-norm identity:
`chordalDist V W = (1 / √2) * ‖P_V - P_W‖_F`. -/
theorem chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap
    (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W =
      (1 / √2) *
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
          (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
          ((starProjectionMap V - starProjectionMap W :
            EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
            EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) := by
  have hsq := sq_chordalDist_eq_half_sq_frobenius_starProjectionMap V W
  have h1 : 0 ≤ chordalDist V W := chordalDist_nonneg V W
  have h2 : 0 ≤ (1 / √2) * TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
      (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
      ((starProjectionMap V - starProjectionMap W :
        EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
        EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  refine (sq_eq_sq₀ h1 h2).1 ?_
  rw [hsq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### 2. Orthonormal-Column Matrix Representation & `U(r)` Frame-Change Invariance -/

/-- Columns of an `N × r` matrix `U` with `Uᴴ * U = 1` form an orthonormal `r`-family in
`EuclideanSpace 𝕜 (Fin N)`. -/
theorem orthonormal_col_of_conjTranspose_mul_self {U : Matrix (Fin N) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) :
    Orthonormal 𝕜 fun j : Fin r ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 (Fin N)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij := congrFun (congrFun hU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] at hij
  rw [PiLp.inner_apply, ← hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.col_apply, mul_comm]

/-- Convert a matrix `U : Matrix (Fin N) (Fin r) 𝕜` with orthonormal columns (`Uᴴ * U = 1`) to the
`r`-dimensional subspace spanned by its columns in `finiteGrassmannian 𝕜 r N`. -/
def ofOrthonormalCols (U : Matrix (Fin N) (Fin r) 𝕜) (hU : Uᴴ * U = 1) :
    finiteGrassmannian 𝕜 r N :=
  frameSpan (finiteOrthonormalFrame.toFullRankFrame
    ⟨fun j ↦ U.col j, orthonormal_col_of_conjTranspose_mul_self hU⟩)

/-- Definitional formula for `ofOrthonormalCols`. -/
theorem ofOrthonormalCols_def (U : Matrix (Fin N) (Fin r) 𝕜) (hU : Uᴴ * U = 1) :
    ofOrthonormalCols U hU =
      frameSpan (finiteOrthonormalFrame.toFullRankFrame
        ⟨fun j ↦ U.col j, orthonormal_col_of_conjTranspose_mul_self hU⟩) := (rfl)

/-- The Euclidean subspace of `ofOrthonormalCols U hU` is the span of the columns of `U`. -/
@[simp] theorem toEuclidean_ofOrthonormalCols (U : Matrix (Fin N) (Fin r) 𝕜) (hU : Uᴴ * U = 1) :
    (ofOrthonormalCols U hU).toEuclidean =
      Submodule.span 𝕜 (Set.range fun j : Fin r ↦
        (WithLp.toLp 2 (U.col j) : EuclideanSpace 𝕜 (Fin N))) := by
  rw [ofOrthonormalCols_def, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]

/-- The orthogonal projection onto `ofOrthonormalCols U hU` is represented by `U * Uᴴ`. -/
theorem starProjectionMap_ofOrthonormalCols (U : Matrix (Fin N) (Fin r) 𝕜) (hU : Uᴴ * U = 1) :
    starProjectionMap (ofOrthonormalCols U hU) =
      Matrix.toEuclideanCLM (𝕜 := 𝕜) (U * Uᴴ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hon := orthonormal_col_of_conjTranspose_mul_self hU
  rw [starProjectionMap_def,
    hon.starProjection_apply_eq_sum (toEuclidean_ofOrthonormalCols U hU).symm]
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.toEuclideanCLM_apply_apply]
  have hL : (∑ k : Fin r, (⟪WithLp.toLp 2 (U.col k), x⟫_𝕜 •
        (WithLp.toLp 2 (U.col k) : EuclideanSpace 𝕜 (Fin N))).ofLp i) =
      ∑ k : Fin r, ∑ j : Fin N, U i k * (starRingEnd 𝕜) (U j k) * x j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.col_apply,
      PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, Matrix.col_apply]
    ring
  have hR : (∑ j : Fin N, (U * Uᴴ) i j * x j) =
      ∑ j : Fin N, ∑ k : Fin r, U i k * (starRingEnd 𝕜) (U j k) * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
  exact hL.trans (Finset.sum_comm.trans hR.symm)

/-- Right multiplication of `U` (with `Uᴴ * U = 1`) by a unitary matrix `Q ∈ U(r)` preserves
`Uᴴ * U = 1`. -/
theorem conjTranspose_mul_self_mul_unitary {U : Matrix (Fin N) (Fin r) 𝕜} (hU : Uᴴ * U = 1)
    (Q : Matrix.unitaryGroup (Fin r) 𝕜) :
    (U * (Q : Matrix (Fin r) (Fin r) 𝕜))ᴴ * (U * (Q : Matrix (Fin r) (Fin r) 𝕜)) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 Q.property

/-- Right multiplication by `Q ∈ U(r)` preserves the projector `U * Uᴴ`. -/
theorem proj_mul_unitary (U : Matrix (Fin N) (Fin r) 𝕜) (Q : Matrix.unitaryGroup (Fin r) 𝕜) :
    (U * (Q : Matrix (Fin r) (Fin r) 𝕜)) * (U * (Q : Matrix (Fin r) (Fin r) 𝕜))ᴴ = U * Uᴴ := by
  have hQ : (Q : Matrix (Fin r) (Fin r) 𝕜) * (Q : Matrix (Fin r) (Fin r) 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 Q.property
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Q : Matrix (Fin r) (Fin r) 𝕜),
    hQ, Matrix.one_mul]

/-- Right multiplication of an orthonormal-column matrix `U` by `Q ∈ U(r)` leaves the spanned
subspace `ofOrthonormalCols U hU` invariant. -/
@[simp] theorem ofOrthonormalCols_mul_unitary {U : Matrix (Fin N) (Fin r) 𝕜} (hU : Uᴴ * U = 1)
    (Q : Matrix.unitaryGroup (Fin r) 𝕜) :
    ofOrthonormalCols (U * (Q : Matrix (Fin r) (Fin r) 𝕜))
        (conjTranspose_mul_self_mul_unitary hU Q) =
      ofOrthonormalCols U hU := by
  apply starProjectionMap_injective
  rw [starProjectionMap_ofOrthonormalCols, starProjectionMap_ofOrthonormalCols, proj_mul_unitary]

/-- `U(r)` frame-change invariance of `chordalDist` in the left argument on
`finiteOrthonormalFrame 𝕜 r N`. -/
theorem chordalDist_frameSpan_smul_left (Q : Matrix.unitaryGroup (Fin r) 𝕜)
    (f g : finiteOrthonormalFrame 𝕜 r N) :
    chordalDist (frameSpan (Q • f).toFullRankFrame) (frameSpan g.toFullRankFrame) =
      chordalDist (frameSpan f.toFullRankFrame) (frameSpan g.toFullRankFrame) := by
  rw [frameSpan_toFullRankFrame_smul]

/-- `U(r)` frame-change invariance of `chordalDist` in the right argument on
`finiteOrthonormalFrame 𝕜 r N`. -/
theorem chordalDist_frameSpan_smul_right (Q : Matrix.unitaryGroup (Fin r) 𝕜)
    (f g : finiteOrthonormalFrame 𝕜 r N) :
    chordalDist (frameSpan f.toFullRankFrame) (frameSpan (Q • g).toFullRankFrame) =
      chordalDist (frameSpan f.toFullRankFrame) (frameSpan g.toFullRankFrame) := by
  rw [frameSpan_toFullRankFrame_smul]

/-- Matrix overlap formula for `chordalDist ^ 2`:
`chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) ^ 2` equals
`r - ∑ i, ∑ j, ‖(Uᴴ * V) i j‖ ^ 2`. -/
theorem sq_chordalDist_ofOrthonormalCols {U V : Matrix (Fin N) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) ^ 2 =
      (r : ℝ) - ∑ i : Fin r, ∑ j : Fin r, ‖(Uᴴ * V) i j‖ ^ 2 := by
  rw [sq_chordalDist_eq_rank_sub_sum_norm_inner_sq
    (orthonormal_col_of_conjTranspose_mul_self hU)
    (orthonormal_col_of_conjTranspose_mul_self hV)
    (toEuclidean_ofOrthonormalCols U hU).symm
    (toEuclidean_ofOrthonormalCols V hV).symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.conjTranspose_apply, Matrix.col_apply, RCLike.star_def, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- Matrix Frobenius-norm overlap formula:
`chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) = √(r - ‖Uᴴ * V‖ ^ 2)`. -/
theorem chordalDist_ofOrthonormalCols_eq_sqrt_frobenius {U V : Matrix (Fin N) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) =
      √((r : ℝ) - ‖Uᴴ * V‖ ^ 2) := by
  have hnorm : ‖Uᴴ * V‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin r, ‖(Uᴴ * V) i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  rw [hnorm, ← sq_chordalDist_ofOrthonormalCols hU hV, Real.sqrt_sq (chordalDist_nonneg _ _)]

/-- Matrix projector-difference squared formula:
`chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) ^ 2` equals
`(1 / 2) * ∑ i, ∑ j, ‖(U * Uᴴ - V * Vᴴ) i j‖ ^ 2`. -/
theorem sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub {U V : Matrix (Fin N) (Fin r) 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ‖(U * Uᴴ - V * Vᴴ) i j‖ ^ 2 := by
  rw [sq_chordalDist_eq_half_sq_frobenius_starProjectionMap]
  congr 1
  rw [starProjectionMap_ofOrthonormalCols U hU, starProjectionMap_ofOrthonormalCols V hV,
    ← map_sub]
  set e := EuclideanSpace.basisFun (Fin N) 𝕜
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  set A : Matrix (Fin N) (Fin N) 𝕜 := U * Uᴴ - V * Vᴴ
  have hcol : (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) (e j) = WithLp.toLp 2 (A.col j) := by
    ext k
    simp [e, EuclideanSpace.basisFun_apply, Matrix.col_apply]
  change ⟪e i, Matrix.toEuclideanCLM (𝕜 := 𝕜) A (e j)⟫_𝕜 = A i j
  rw [hcol]
  simp [e, EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.single_apply, Matrix.col_apply]

open scoped Matrix.Norms.Frobenius in
/-- Matrix projector-difference Frobenius-norm formula:
`chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) = (1 / √2) * ‖U * Uᴴ - V * Vᴴ‖`. -/
theorem chordalDist_ofOrthonormalCols_eq_inv_sqrt_two_mul_frobenius_proj_sub
    {U V : Matrix (Fin N) (Fin r) 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    chordalDist (ofOrthonormalCols U hU) (ofOrthonormalCols V hV) =
      (1 / √2) * ‖U * Uᴴ - V * Vᴴ‖ := by
  have hnorm : ‖U * Uᴴ - V * Vᴴ‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖(U * Uᴴ - V * Vᴴ) i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  refine (sq_eq_sq₀ (chordalDist_nonneg _ _) (by positivity)).1 ?_
  rw [sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub hU hV, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnorm]

end ChordalFormulas

/-! ### 3. Metric Space Axioms, Sharp Bounds, Comparison with `gapDist`, and `WithChordal` -/

section MetricAndTopology

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Triangle inequality for `chordalDist`, derived from the projector Frobenius-norm formula. -/
theorem chordalDist_triangle (U V W : finiteGrassmannian 𝕜 r N) :
    chordalDist U W ≤ chordalDist U V + chordalDist V W := by
  rw [chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap U W,
    chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap U V,
    chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap V W, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set F := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
    (EuclideanSpace 𝕜 (Fin N)) (EuclideanSpace 𝕜 (Fin N))
  have hsub : ((starProjectionMap U - starProjectionMap W :
      EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
      EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
      ((starProjectionMap U - starProjectionMap V :
        EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
        EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) +
      ((starProjectionMap V - starProjectionMap W :
        EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
        EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) := by
    ext x; simp
  rw [hsub]
  exact map_add_le_add F _ _

/-- `chordalDist V W` vanishes if and only if `V = W`. -/
@[simp, grind =] theorem chordalDist_eq_zero_iff {V W : finiteGrassmannian 𝕜 r N} :
    chordalDist V W = 0 ↔ V = W := by
  rw [chordalDist_def, Submodule.sinThetaFrobenius_eq_zero_iff]
  refine ⟨fun hle ↦ toEuclidean_injective ?_, fun h ↦ by subst h; exact le_rfl⟩
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)

/-- `chordalDist V W` is strictly positive if and only if `V ≠ W`. -/
theorem chordalDist_pos_iff {V W : finiteGrassmannian 𝕜 r N} : 0 < chordalDist V W ↔ V ≠ W := by
  rw [lt_iff_le_and_ne, and_iff_right (chordalDist_nonneg V W), ne_comm, ne_eq,
    chordalDist_eq_zero_iff]

/-- Sharp upper bound `chordalDist V W ≤ √r`. -/
theorem chordalDist_le_sqrt_rank (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ≤ √(r : ℝ) := by
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let v : Fin r → EuclideanSpace 𝕜 (Fin N) := fun j ↦ WithLp.toLp 2 (fW.val j)
  have hVspan : Submodule.span 𝕜 (Set.range u) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan : Submodule.span 𝕜 (Set.range v) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_chordalDist_eq_rank_sub_sum_norm_inner_sq fV.property fW.property hVspan hWspan]
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, ‖⟪u i, v j⟫_𝕜‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Sharp maximum characterization: `chordalDist V W = √r` if and only if
`V.toEuclidean ≤ W.toEuclideanᗮ` (equivalently `V` and `W` are orthogonal). -/
theorem chordalDist_eq_sqrt_rank_iff {V W : finiteGrassmannian 𝕜 r N} :
    chordalDist V W = √(r : ℝ) ↔ V.toEuclidean ≤ W.toEuclideanᗮ := by
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let v : Fin r → EuclideanSpace 𝕜 (Fin N) := fun j ↦ WithLp.toLp 2 (fW.val j)
  have hVspan : Submodule.span 𝕜 (Set.range u) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan : Submodule.span 𝕜 (Set.range v) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  rw [← sq_eq_sq₀ (chordalDist_nonneg V W) (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg r),
    sq_chordalDist_eq_rank_sub_sum_norm_inner_sq fV.property fW.property hVspan hWspan,
    sub_eq_self,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← hVspan, Submodule.mem_span_range_iff_exists_fun] at hx
    rw [← hWspan, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hij0 : ‖⟪u i, v j⟫_𝕜‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
        (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have huv : ⟪u i, v j⟫_𝕜 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hij0)
    have hvu : ⟪v j, u i⟫_𝕜 = 0 := by rw [← inner_conj_symm, huv, map_zero]
    rw [inner_smul_left, inner_smul_right, hvu, mul_zero, mul_zero]
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hui : u i ∈ V.toEuclidean := hVspan ▸ Submodule.subset_span ⟨i, rfl⟩
    have hvj : v j ∈ W.toEuclidean := hWspan ▸ Submodule.subset_span ⟨j, rfl⟩
    have hvu : ⟪v j, u i⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal W.toEuclidean (u i)).1 (h hui) (v j) hvj
    have huv : ⟪u i, v j⟫_𝕜 = 0 := by rw [← inner_conj_symm, hvu, map_zero]
    rw [show ⟪WithLp.toLp 2 (fV.val i), WithLp.toLp 2 (fW.val j)⟫_𝕜 = 0 from huv,
      norm_zero, zero_pow two_ne_zero]

/-- Elementwise orthogonal characterization of attaining the maximum chordal distance `√r`. -/
theorem chordalDist_eq_sqrt_rank_iff_forall_inner_eq_zero {V W : finiteGrassmannian 𝕜 r N} :
    chordalDist V W = √(r : ℝ) ↔
      ∀ v ∈ V.toEuclidean, ∀ w ∈ W.toEuclidean, ⟪v, w⟫_𝕜 = 0 := by
  rw [chordalDist_eq_sqrt_rank_iff]
  constructor
  · intro h v hv w hw
    have hwv := (Submodule.mem_orthogonal W.toEuclidean v).1 (h hv) w hw
    rw [← inner_conj_symm, hwv, map_zero]
  · intro h v hv
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← inner_conj_symm, h v hv w hw, map_zero]

/-- Comparison with the Kato projection gap: `gapDist V W ≤ chordalDist V W`. -/
theorem gapDist_le_chordalDist (V W : finiteGrassmannian 𝕜 r N) :
    gapDist V W ≤ chordalDist V W := by
  rw [gapDist_eq_directedProjectionGap, chordalDist_def]
  exact V.toEuclidean.directedProjectionGap_le_sinThetaFrobenius W.toEuclidean

/-- Rank-sharp upper comparison with the Kato projection gap:
`chordalDist V W ≤ √r * gapDist V W`. -/
theorem chordalDist_le_sqrt_rank_mul_gapDist (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ≤ √(r : ℝ) * gapDist V W := by
  refine (sq_le_sq₀ (chordalDist_nonneg V W)
    (mul_nonneg (Real.sqrt_nonneg _) (gapDist_nonneg V W))).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), sq_chordalDist_eq_sum_sq_principalSines]
  have hsupp : (V.toEuclidean.principalSines W.toEuclidean).support ⊆ Finset.range r := by
    intro i hi
    rw [Finset.mem_range]
    by_contra h
    exact Finsupp.mem_support_iff.1 hi
      (V.toEuclidean.principalSines_of_finrank_le W.toEuclidean
        (by rw [finrank_toEuclidean]; exact not_lt.1 h))
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)]
  calc ∑ i ∈ Finset.range r, V.toEuclidean.principalSines W.toEuclidean i ^ 2
      ≤ ∑ _i ∈ Finset.range r, gapDist V W ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : V.toEuclidean.principalSines W.toEuclidean i ≤ gapDist V W := by
          rw [gapDist_eq_directedProjectionGap, ← V.toEuclidean.principalSines_zero W.toEuclidean]
          exact V.toEuclidean.principalSines_antitone W.toEuclidean (Nat.zero_le i)
        exact pow_le_pow_left₀ (V.toEuclidean.principalSines_nonneg W.toEuclidean i) hle 2
    _ = (r : ℝ) * gapDist V W ^ 2 := by simp

/-- Joint continuity of `chordalDist` on `finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N`. -/
@[fun_prop] theorem continuous_chordalDist :
    Continuous fun p : finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N ↦
      chordalDist p.1 p.2 := by
  have hrew : (fun p : finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N ↦
      chordalDist p.1 p.2) = fun p ↦ (1 / √2) *
        √(∑ i : Fin N, ‖(starProjectionMap p.1 - starProjectionMap p.2)
          (EuclideanSpace.basisFun (Fin N) 𝕜 i)‖ ^ 2) := by
    funext p
    rw [chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap,
      TauCeti.UnitarilyInvariantSeminorm.frobenius_apply (EuclideanSpace.basisFun (Fin N) 𝕜)]
    rfl
  rw [hrew]
  refine continuous_const.mul (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦ ?_))
  have heval : Continuous fun T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) ↦
      T (EuclideanSpace.basisFun (Fin N) 𝕜 i) :=
    (ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 (Fin N))
      (EuclideanSpace.basisFun (Fin N) 𝕜 i)).continuous
  exact (heval.comp ((continuous_starProjectionMap.comp continuous_fst).sub
    (continuous_starProjectionMap.comp continuous_snd))).norm.pow 2

end MetricAndTopology

section WithChordal

/-- Type carrier equipping `finiteGrassmannian 𝕜 r N` with its chordal `MetricSpace` structure
(`dist x y = chordalDist (ofWithChordal x) (ofWithChordal y)`). -/
@[ext]
structure WithChordal (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ) where
  /-- Underlying `r`-plane in `finiteGrassmannian 𝕜 r N`. -/
  val : finiteGrassmannian 𝕜 r N

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- Canonical equivalence from `finiteGrassmannian 𝕜 r N` to `WithChordal 𝕜 r N`. -/
def toWithChordal : finiteGrassmannian 𝕜 r N ≃ WithChordal 𝕜 r N :=
  ⟨WithChordal.mk, WithChordal.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence from `WithChordal 𝕜 r N` to `finiteGrassmannian 𝕜 r N`, inverse to
`toWithChordal`. -/
def ofWithChordal : WithChordal 𝕜 r N ≃ finiteGrassmannian 𝕜 r N := toWithChordal.symm

/-- The inverse of `toWithChordal` is `ofWithChordal`. -/
@[simp] theorem toWithChordal_symm_eq :
    (toWithChordal (𝕜 := 𝕜) (r := r) (N := N)).symm = ofWithChordal := (rfl)

/-- The inverse of `ofWithChordal` is `toWithChordal`. -/
@[simp] theorem ofWithChordal_symm_eq :
    (ofWithChordal (𝕜 := 𝕜) (r := r) (N := N)).symm = toWithChordal := (rfl)

/-- Applying `ofWithChordal` after `toWithChordal` returns the original plane. -/
@[simp, grind =] theorem ofWithChordal_toWithChordal (V : finiteGrassmannian 𝕜 r N) :
    ofWithChordal (toWithChordal V) = V := (rfl)

/-- Applying `toWithChordal` after `ofWithChordal` returns the original element of
`WithChordal 𝕜 r N`. -/
@[simp, grind =] theorem toWithChordal_ofWithChordal (x : WithChordal 𝕜 r N) :
    toWithChordal (ofWithChordal x) = x := (rfl)

/-- Chordal `MetricSpace` structure on `WithChordal 𝕜 r N`. -/
instance instMetricSpaceWithChordal : MetricSpace (WithChordal 𝕜 r N) where
  dist x y := chordalDist (ofWithChordal x) (ofWithChordal y)
  dist_self x := chordalDist_self (ofWithChordal x)
  dist_comm x y := chordalDist_comm (ofWithChordal x) (ofWithChordal y)
  dist_triangle x y z := chordalDist_triangle (ofWithChordal x) (ofWithChordal y) (ofWithChordal z)
  eq_of_dist_eq_zero h := ofWithChordal.injective (chordalDist_eq_zero_iff.1 h)

/-- Distance on `WithChordal 𝕜 r N` equals `chordalDist` on underlying planes. -/
@[simp, grind =] theorem dist_withChordal (x y : WithChordal 𝕜 r N) :
    dist x y = chordalDist (ofWithChordal x) (ofWithChordal y) := (rfl)

/-- Distance between `toWithChordal V` and `toWithChordal W` equals `chordalDist V W`. -/
@[grind =] theorem dist_toWithChordal (V W : finiteGrassmannian 𝕜 r N) :
    dist (toWithChordal V) (toWithChordal W) = chordalDist V W := (rfl)

/-- Canonical homeomorphism `WithChordal 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N`, witnessing that the
chordal metric induces the frame-quotient topology on `finiteGrassmannian 𝕜 r N`. -/
def withChordalHomeomorph : WithChordal 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N where
  toEquiv := ofWithChordal
  continuous_toFun := by
    have hlip : LipschitzWith 1 (fun x : WithChordal 𝕜 r N ↦ toWithGap (ofWithChordal x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_toWithGap, dist_withChordal] using
          gapDist_le_chordalDist (ofWithChordal x) (ofWithChordal y)
    exact (withGapHomeomorph.continuous.comp hlip.continuous).congr fun x ↦ by
      rw [Function.comp_apply, withGapHomeomorph_apply, ofWithGap_toWithGap]; rfl
  continuous_invFun := by
    have hlip : LipschitzWith ⟨√(r : ℝ), Real.sqrt_nonneg _⟩
        (fun x : WithGap 𝕜 r N ↦ toWithChordal (ofWithGap x)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_toWithChordal, dist_withGap]
        exact chordalDist_le_sqrt_rank_mul_gapDist (ofWithGap x) (ofWithGap y)
    exact (hlip.continuous.comp withGapHomeomorph.symm.continuous).congr fun V ↦ by
      rw [Function.comp_apply, withGapHomeomorph_symm_apply, ofWithGap_toWithGap]; rfl

/-- The underlying equivalence of `withChordalHomeomorph` is `ofWithChordal`. -/
theorem withChordalHomeomorph_def :
    (withChordalHomeomorph : WithChordal 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N).toEquiv =
      ofWithChordal := (rfl)

/-- Evaluation of `withChordalHomeomorph` is `ofWithChordal`. -/
@[simp, grind =] theorem withChordalHomeomorph_apply (x : WithChordal 𝕜 r N) :
    withChordalHomeomorph x = ofWithChordal x := (rfl)

/-- Evaluation of `withChordalHomeomorph.symm` is `toWithChordal`. -/
@[simp, grind =] theorem withChordalHomeomorph_symm_apply (V : finiteGrassmannian 𝕜 r N) :
    withChordalHomeomorph.symm V = toWithChordal V := (rfl)

/-- `WithChordal 𝕜 r N` is a compact metric space. -/
instance instCompactSpaceWithChordal : CompactSpace (WithChordal 𝕜 r N) :=
  withChordalHomeomorph.symm.compactSpace

/-- Open sets in `finiteGrassmannian 𝕜 r N` are characterized by `chordalDist`-balls. -/
theorem isOpen_iff_chordalDist {U : Set (finiteGrassmannian 𝕜 r N)} :
    IsOpen U ↔ ∀ V ∈ U, ∃ ε > 0, ∀ W, chordalDist V W < ε → W ∈ U := by
  rw [← withChordalHomeomorph.isOpen_preimage, Metric.isOpen_iff]
  refine ⟨fun h V hV ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := h (toWithChordal V) (by simpa using hV)
    refine ⟨ε, hε, fun W hW ↦ ?_⟩
    have hmem : toWithChordal W ∈ Metric.ball (toWithChordal V) ε := by
      rwa [Metric.mem_ball, dist_toWithChordal, chordalDist_comm]
    simpa using hball hmem
  · obtain ⟨ε, hε, hball⟩ := h (ofWithChordal x) hx
    refine ⟨ε, hε, fun y hy ↦ hball (ofWithChordal y) ?_⟩
    rw [Metric.mem_ball, dist_withChordal, chordalDist_comm] at hy; exact hy

end WithChordal

/-! ### 4. Rank-1 Specialization, Orthogonal Duality, and Isometric / Zero-Padding Invariance -/

section RankOneAndInvariance

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

/-- The rank-`1` subspace in `finiteGrassmannian 𝕜 1 N` spanned by a unit vector
`u : EuclideanSpace 𝕜 (Fin N)`. -/
def ofUnitVec (u : EuclideanSpace 𝕜 (Fin N)) (hu : ‖u‖ = 1) : finiteGrassmannian 𝕜 1 N :=
  frameSpan (finiteOrthonormalFrame.toFullRankFrame
    ⟨fun _ ↦ u.ofLp, by
      rw [orthonormal_subsingleton_iff]
      intro _
      simpa using hu⟩)

/-- Definitional formula for `ofUnitVec`. -/
theorem ofUnitVec_def (u : EuclideanSpace 𝕜 (Fin N)) (hu : ‖u‖ = 1) :
    ofUnitVec u hu =
      frameSpan (finiteOrthonormalFrame.toFullRankFrame
        ⟨fun _ ↦ u.ofLp, by
          rw [orthonormal_subsingleton_iff]; intro _; simpa using hu⟩) := (rfl)

/-- The Euclidean subspace of `ofUnitVec u hu` is the line `𝕜 ∙ u`. -/
@[simp] theorem toEuclidean_ofUnitVec (u : EuclideanSpace 𝕜 (Fin N)) (hu : ‖u‖ = 1) :
    (ofUnitVec u hu).toEuclidean = Submodule.span 𝕜 {u} := by
  rw [ofUnitVec_def, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  simp [Set.range_const]

/-- Rank-`1` chordal distance formula:
`chordalDist (ofUnitVec u hu) (ofUnitVec v hv) = √(1 - ‖⟪u, v⟫‖ ^ 2)`. -/
theorem chordalDist_ofUnitVec_eq_sqrt_one_sub_sq {u v : EuclideanSpace 𝕜 (Fin N)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    chordalDist (ofUnitVec u hu) (ofUnitVec v hv) = √(1 - ‖⟪u, v⟫_𝕜‖ ^ 2) := by
  have hu' : Orthonormal 𝕜 fun _ : Fin 1 ↦ u := orthonormal_subsingleton_iff.2 fun _ ↦ hu
  have hv' : Orthonormal 𝕜 fun _ : Fin 1 ↦ v := orthonormal_subsingleton_iff.2 fun _ ↦ hv
  have hsq := sq_chordalDist_eq_rank_sub_sum_norm_inner_sq
    (V := ofUnitVec u hu) (W := ofUnitVec v hv) hu' hv'
    (by simp [Set.range_const]) (by simp [Set.range_const])
  simp only [Nat.cast_one, Fin.sum_univ_one] at hsq
  rw [← Real.sqrt_sq (chordalDist_nonneg _ _), hsq]

/-- Rank-`1` trigonometric chordal distance formula:
`chordalDist (ofUnitVec u hu) (ofUnitVec v hv) = Real.sin (Real.arccos ‖⟪u, v⟫‖)`. -/
theorem chordalDist_ofUnitVec_eq_sin_arccos {u v : EuclideanSpace 𝕜 (Fin N)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    chordalDist (ofUnitVec u hu) (ofUnitVec v hv) = Real.sin (Real.arccos ‖⟪u, v⟫_𝕜‖) := by
  rw [chordalDist_ofUnitVec_eq_sqrt_one_sub_sq hu hv, Real.sin_arccos]

/-- `rankCongr h` preserves `chordalDist`. -/
@[simp, grind =] theorem chordalDist_rankCongr {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (V W : finiteGrassmannian 𝕜 r₁ N) :
    chordalDist (rankCongr h V) (rankCongr h W) = chordalDist V W :=
  sinThetaFrobenius_congr (toEuclidean_rankCongr h V) (toEuclidean_rankCongr h W)

/-- Passing to orthogonal complements preserves `chordalDist`. -/
@[simp, grind =] theorem chordalDist_orthogonal (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V.orthogonal W.orthogonal = chordalDist V W := by
  rw [chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap V.orthogonal W.orthogonal,
    chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap V W]
  congr 1
  have hsub : ((starProjectionMap V.orthogonal - starProjectionMap W.orthogonal :
      EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
      EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
      -(((starProjectionMap V - starProjectionMap W :
        EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) :
        EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))) := by
    rw [starProjectionMap_orthogonal, starProjectionMap_orthogonal]
    ext x
    simp [sub_sub_sub_cancel_left]
  rw [hsub, map_neg_eq_map]

/-- Every Euclidean linear isometry `L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`
preserves `chordalDist` on `finiteGrassmannian 𝕜 r N`. -/
@[simp, grind =] theorem chordalDist_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist (mapLinearIsometry L V) (mapLinearIsometry L W) = chordalDist V W := by
  obtain ⟨fV, hfV⟩ := frameSpan_toFullRankFrame_surjective V
  obtain ⟨fW, hfW⟩ := frameSpan_toFullRankFrame_surjective W
  let u : Fin r → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fV.val i)
  let v : Fin r → EuclideanSpace 𝕜 (Fin N) := fun j ↦ WithLp.toLp 2 (fW.val j)
  have hu : Orthonormal 𝕜 u := fV.property
  have hv : Orthonormal 𝕜 v := fW.property
  have hLu : Orthonormal 𝕜 (L ∘ u) := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [L.inner_map_map] using orthonormal_iff_ite.1 hu i j
  have hLv : Orthonormal 𝕜 (L ∘ v) := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [L.inner_map_map] using orthonormal_iff_ite.1 hv i j
  have hVspan : Submodule.span 𝕜 (Set.range u) = V.toEuclidean := by
    rw [← hfV, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hWspan : Submodule.span 𝕜 (Set.range v) = W.toEuclidean := by
    rw [← hfW, toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hLVspan : Submodule.span 𝕜 (Set.range (L ∘ u)) = (mapLinearIsometry L V).toEuclidean := by
    rw [toEuclidean_mapLinearIsometry, ← hVspan, Submodule.map_span, Set.range_comp]; rfl
  have hLWspan : Submodule.span 𝕜 (Set.range (L ∘ v)) = (mapLinearIsometry L W).toEuclidean := by
    rw [toEuclidean_mapLinearIsometry, ← hWspan, Submodule.map_span, Set.range_comp]; rfl
  refine (sq_eq_sq₀ (chordalDist_nonneg _ _) (chordalDist_nonneg _ _)).1 ?_
  rw [sq_chordalDist_eq_rank_sub_sum_norm_inner_sq hLu hLv hLVspan hLWspan,
    sq_chordalDist_eq_rank_sub_sum_norm_inner_sq hu hv hVspan hWspan]
  simp only [Function.comp_apply, L.inner_map_map]

/-- Every linear isometry equivalence `L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)`
preserves `chordalDist`. -/
theorem chordalDist_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist (mapLinearIsometryEquiv L V) (mapLinearIsometryEquiv L W) = chordalDist V W := by
  rw [mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply, chordalDist_mapLinearIsometry]

/-- Ambient unitary transformations `A : Matrix.unitaryGroup (Fin N) 𝕜` preserve `chordalDist`. -/
theorem chordalDist_mapLinearIsometryEquiv_unitary
    (A : Matrix.unitaryGroup (Fin N) 𝕜) (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V)
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) W) =
      chordalDist V W :=
  chordalDist_mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv A) V W

/-- Coordinate `ambientInclusion` (zero-row padding) is chordal-isometric. -/
@[simp, grind =] theorem chordalDist_ambientInclusion (h : N ≤ M)
    (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist (ambientInclusion h V) (ambientInclusion h W) = chordalDist V W := by
  rw [ambientInclusion_eq_mapLinearIsometry, ambientInclusion_eq_mapLinearIsometry,
    chordalDist_mapLinearIsometry]

/-- One-step `ambientStabilization` is chordal-isometric. -/
@[simp, grind =] theorem chordalDist_ambientStabilization (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist (ambientStabilization V) (ambientStabilization W) = chordalDist V W := by
  rw [← ambientInclusion_succ, ← ambientInclusion_succ, chordalDist_ambientInclusion]

end RankOneAndInvariance

/-! ### 5. Leading `ρ`-Dimensional Left Singular Subspace under a Strict Spectral Gap -/

section TopLeftSingularSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {ρ T N M : ℕ}

/-- Strict spectral-gap condition at rank `ρ` for a linear map
`Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)`: `ρ ≤ N`, and whenever
`0 < ρ` and `ρ < N`, the `ρ`-th largest singular value strictly exceeds the `(ρ + 1)`-th
singular value (`Z.singularValues ρ < Z.singularValues (ρ - 1)`). When `ρ = 0` or `ρ = N`,
the leading `ρ`-dimensional left singular subspace is canonically `⊥` or `⊤` with no gap needed. -/
def HasTopLeftSingularGap (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) (ρ : ℕ) :
    Prop :=
  ρ ≤ N ∧ (0 < ρ → ρ < N → Z.singularValues ρ < Z.singularValues (ρ - 1))

/-- Characterization of `HasTopLeftSingularGap Z ρ`. -/
@[simp, grind =] theorem hasTopLeftSingularGap_iff
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) (ρ : ℕ) :
    HasTopLeftSingularGap Z ρ ↔
      ρ ≤ N ∧ (0 < ρ → ρ < N → Z.singularValues ρ < Z.singularValues (ρ - 1)) := Iff.rfl

/-- Underlying Euclidean submodule of the leading `ρ`-dimensional left singular subspace of `Z`. -/
def topLeftSingularSubmodule
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) (ρ : ℕ) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
  if ρ = 0 then ⊥
  else if ρ = N then ⊤
  else Z.leftSingularSubspace (Set.Ici (Z.singularValues (ρ - 1) ^ 2))

/-- Definitional formula for `topLeftSingularSubmodule`. -/
theorem topLeftSingularSubmodule_def
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) (ρ : ℕ) :
    topLeftSingularSubmodule Z ρ =
      if ρ = 0 then ⊥
      else if ρ = N then ⊤
      else Z.leftSingularSubspace (Set.Ici (Z.singularValues (ρ - 1) ^ 2)) := (rfl)

private theorem finrank_topLeftSingularSubmodule
    {Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)}
    (hgap : HasTopLeftSingularGap Z ρ) :
    Module.finrank 𝕜 (topLeftSingularSubmodule Z ρ) = ρ := by
  by_cases h0 : ρ = 0
  · have hsub : topLeftSingularSubmodule Z ρ = ⊥ := by simp [topLeftSingularSubmodule, h0]
    rw [hsub, finrank_bot, h0]
  · by_cases hN : ρ = N
    · have hsub : topLeftSingularSubmodule Z ρ = ⊤ := by
        unfold topLeftSingularSubmodule; split_ifs; rfl
      rw [hsub, finrank_top, finrank_euclideanSpace_fin, hN]
    · have hsub : topLeftSingularSubmodule Z ρ =
          Z.leftSingularSubspace (Set.Ici (Z.singularValues (ρ - 1) ^ 2)) := by
        simp [topLeftSingularSubmodule, h0, hN]
      rw [hsub]
      have hρpos : 0 < ρ := Nat.pos_of_ne_zero h0
      have hρlt : ρ < N := lt_of_le_of_ne hgap.1 hN
      have hstrict : Z.singularValues ρ < Z.singularValues (ρ - 1) := hgap.2 hρpos hρlt
      have hdimN : finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
      rw [LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        Z.isSymmetric_self_comp_adjoint.finrank_pointSpectralSubspace hdimN]
      have hset : {i : Fin N | Z.isSymmetric_self_comp_adjoint.eigenvalues hdimN i ∈
          Set.Ici (Z.singularValues (ρ - 1) ^ 2)} = {i : Fin N | (i : ℕ) < ρ} := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_Ici,
          ← Z.sq_singularValues_eq_eigenvalues_self_comp_adjoint hdimN i.isLt]
        constructor
        · intro hi
          by_contra hge
          have hle : Z.singularValues (i : ℕ) ≤ Z.singularValues ρ :=
            Z.singularValues_antitone (not_lt.1 hge)
          have hlt : Z.singularValues (i : ℕ) ^ 2 < Z.singularValues (ρ - 1) ^ 2 :=
            lt_of_le_of_lt (pow_le_pow_left₀ (Z.singularValues_nonneg _) hle 2)
              (pow_lt_pow_left₀ hstrict (Z.singularValues_nonneg _) two_ne_zero)
          exact hlt.not_ge hi
        · intro hi
          exact pow_le_pow_left₀ (Z.singularValues_nonneg _)
            (Z.singularValues_antitone (Nat.le_sub_one_of_lt hi)) 2
      rw [hset]
      have hcard : ({i : Fin N | (i : ℕ) < ρ}).ncard =
          (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < ρ).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
      rw [hcard, Fin.card_filter_val_lt, min_eq_right hgap.1]

/-- The canonical leading `ρ`-dimensional left singular subspace of
`Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)` as a point of
`finiteGrassmannian 𝕜 ρ N`, defined under the strict spectral gap `HasTopLeftSingularGap Z ρ`. -/
def topLeftSingularSubspace (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) : finiteGrassmannian 𝕜 ρ N :=
  ⟨(topLeftSingularSubmodule Z ρ).comap
      (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap, by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
    exact ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).finrank_map_eq _).trans
      (finrank_topLeftSingularSubmodule hgap)⟩

private theorem toEuclidean_topLeftSingularSubspace_eq_submodule
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) :
    (topLeftSingularSubspace Z hgap).toEuclidean = topLeftSingularSubmodule Z ρ := by
  ext x; rw [mem_toEuclidean]; exact Iff.rfl

/-- Euclidean subspace formula for `topLeftSingularSubspace Z hgap` in the interior regime
`0 < ρ < N`: it is the left singular subspace `Z.leftSingularSubspace [σ_{ρ-1}^2, ∞)`. -/
theorem toEuclidean_topLeftSingularSubspace_of_pos_of_lt
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) (h0 : 0 < ρ) (hN : ρ < N) :
    (topLeftSingularSubspace Z hgap).toEuclidean =
      Z.leftSingularSubspace (Set.Ici (Z.singularValues (ρ - 1) ^ 2)) := by
  rw [toEuclidean_topLeftSingularSubspace_eq_submodule, topLeftSingularSubmodule]
  simp [h0.ne', hN.ne]

/-- General Euclidean subspace formula for `topLeftSingularSubspace Z hgap`: it equals the span of
the first `ρ` eigenvectors of any ordered eigenbasis of `Z ∘ₗ Z†`. -/
theorem toEuclidean_topLeftSingularSubspace
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) :
    (topLeftSingularSubspace Z hgap).toEuclidean =
      Z.isSymmetric_self_comp_adjoint.eigenvectorSpan
        (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := N)) {i : Fin N | (i : ℕ) < ρ} := by
  have hdimN : finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
  by_cases h0 : ρ = 0
  · subst h0
    rw [toEuclidean_topLeftSingularSubspace_eq_submodule]
    have hbot : topLeftSingularSubmodule Z 0 = ⊥ := by simp [topLeftSingularSubmodule]
    rw [hbot]
    have hempty : {i : Fin N | (i : ℕ) < 0} = ∅ := by ext i; simp
    rw [hempty]
    symm
    exact Submodule.finrank_eq_zero.1 <| by
      rw [LinearMap.IsSymmetric.finrank_eigenvectorSpan, Set.ncard_empty]
  · by_cases hN : ρ = N
    · subst hN
      rw [toEuclidean_topLeftSingularSubspace_eq_submodule]
      have htop : topLeftSingularSubmodule Z ρ = ⊤ := by simp [topLeftSingularSubmodule, h0]
      rw [htop]
      have huniv : {i : Fin ρ | (i : ℕ) < ρ} = Set.univ := by ext i; simp
      rw [huniv, Z.isSymmetric_self_comp_adjoint.eigenvectorSpan_univ]
    · have hρpos : 0 < ρ := Nat.pos_of_ne_zero h0
      have hρlt : ρ < N := lt_of_le_of_ne hgap.1 hN
      rw [toEuclidean_topLeftSingularSubspace_of_pos_of_lt Z hgap hρpos hρlt,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        Z.isSymmetric_self_comp_adjoint.pointSpectralSubspace_eq_eigenvectorSpan hdimN]
      congr 1
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_Ici,
        ← Z.sq_singularValues_eq_eigenvalues_self_comp_adjoint hdimN i.isLt]
      have hstrict : Z.singularValues ρ < Z.singularValues (ρ - 1) := hgap.2 hρpos hρlt
      constructor
      · intro hi
        by_contra hge
        have hle : Z.singularValues (i : ℕ) ≤ Z.singularValues ρ :=
          Z.singularValues_antitone (not_lt.1 hge)
        have hlt : Z.singularValues (i : ℕ) ^ 2 < Z.singularValues (ρ - 1) ^ 2 :=
          lt_of_le_of_lt (pow_le_pow_left₀ (Z.singularValues_nonneg _) hle 2)
            (pow_lt_pow_left₀ hstrict (Z.singularValues_nonneg _) two_ne_zero)
        exact hlt.not_ge hi
      · intro hi
        exact pow_le_pow_left₀ (Z.singularValues_nonneg _)
          (Z.singularValues_antitone (Nat.le_sub_one_of_lt hi)) 2

/-- Uniqueness of the leading `ρ`-dimensional left singular subspace: any `ρ`-plane spanned by `ρ`
eigenvectors of `Z ∘ₗ Z†` whose eigenvalues are the top `ρ` squared singular values
(`σ_0^2, ..., σ_{ρ-1}^2`) equals `topLeftSingularSubspace Z hgap`. -/
theorem topLeftSingularSubspace_eq_of_orthonormal_eigenvectors
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ)
    {V : finiteGrassmannian 𝕜 ρ N} {u : Fin ρ → EuclideanSpace 𝕜 (Fin N)}
    (hV : Submodule.span 𝕜 (Set.range u) = V.toEuclidean)
    (heig : ∀ i : Fin ρ, (Z ∘ₗ Z.adjoint) (u i) = ((Z.singularValues i ^ 2 : ℝ) : 𝕜) • u i) :
    V = topLeftSingularSubspace Z hgap := by
  apply toEuclidean_injective
  by_cases h0 : ρ = 0
  · subst h0
    have hV0 : V.toEuclidean = ⊥ := Submodule.finrank_eq_zero.1 (finrank_toEuclidean V)
    have hT0 : (topLeftSingularSubspace Z hgap).toEuclidean = ⊥ :=
      Submodule.finrank_eq_zero.1 (finrank_toEuclidean _)
    exact hV0.trans hT0.symm
  · by_cases hN : ρ = N
    · subst hN
      have hVt : V.toEuclidean = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_toEuclidean V).trans finrank_euclideanSpace_fin.symm)
      have hTt : (topLeftSingularSubspace Z hgap).toEuclidean = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_toEuclidean _).trans finrank_euclideanSpace_fin.symm)
      exact hVt.trans hTt.symm
    · have hρpos : 0 < ρ := Nat.pos_of_ne_zero h0
      have hρlt : ρ < N := lt_of_le_of_ne hgap.1 hN
      rw [toEuclidean_topLeftSingularSubspace_of_pos_of_lt Z hgap hρpos hρlt]
      refine Submodule.eq_of_le_of_finrank_eq ?_
        ((finrank_toEuclidean V).trans (by
          rw [← toEuclidean_topLeftSingularSubspace_of_pos_of_lt Z hgap hρpos hρlt,
            finrank_toEuclidean]))
      rw [← hV, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hle : Z.singularValues (ρ - 1) ^ 2 ≤ Z.singularValues i ^ 2 :=
        pow_le_pow_left₀ (Z.singularValues_nonneg _)
          (Z.singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)) 2
      rw [LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
      exact Module.End.eigenspace_le_pointSpectralSubspace hle
        (Module.End.mem_eigenspace_iff.2 (heig i))

/-- Positive uniform scaling preserves the strict spectral gap `HasTopLeftSingularGap`. -/
theorem hasTopLeftSingularGap_pos_smul
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) {c : ℝ} (hc : 0 < c) :
    HasTopLeftSingularGap (((c : 𝕜)) • Z) ρ := by
  refine ⟨hgap.1, fun h0 hN ↦ ?_⟩
  rw [LinearMap.singularValues_smul, smul_apply, smul_apply,
    RCLike.norm_ofReal, abs_of_pos hc, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hgap.2 h0 hN) hc

/-- Positive uniform-scaling invariance: for any `c > 0`, `c • Z` has the exact same leading
`ρ`-dimensional left singular subspace as `Z`. -/
theorem topLeftSingularSubspace_pos_smul
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ) {c : ℝ} (hc : 0 < c) :
    topLeftSingularSubspace (((c : 𝕜)) • Z) (hasTopLeftSingularGap_pos_smul Z hgap hc) =
      topLeftSingularSubspace Z hgap := by
  by_cases h0 : ρ = 0
  · subst h0; exact Subsingleton.elim _ _
  · by_cases hN : ρ = N
    · subst hN; exact Subsingleton.elim _ _
    · apply toEuclidean_injective
      have hρpos : 0 < ρ := Nat.pos_of_ne_zero h0
      have hρlt : ρ < N := lt_of_le_of_ne hgap.1 hN
      rw [toEuclidean_topLeftSingularSubspace_of_pos_of_lt _ _ hρpos hρlt,
        toEuclidean_topLeftSingularSubspace_of_pos_of_lt _ _ hρpos hρlt,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
      have hgram : (((c : 𝕜)) • Z) ∘ₗ (((c : 𝕜)) • Z).adjoint =
          ((c ^ 2 : ℝ) : 𝕜) • (Z ∘ₗ Z.adjoint) := by
        have hadj : (((c : 𝕜)) • Z).adjoint = ((c : 𝕜)) • Z.adjoint := by
          rw [map_smulₛₗ LinearMap.adjoint, RCLike.conj_ofReal]
        rw [hadj]
        ext x
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, sq,
          RCLike.ofReal_mul]
      have hsv : (((c : 𝕜)) • Z).singularValues (ρ - 1) ^ 2 =
          c ^ 2 * Z.singularValues (ρ - 1) ^ 2 := by
        rw [LinearMap.singularValues_smul, smul_apply, RCLike.norm_ofReal,
          abs_of_pos hc, smul_eq_mul, mul_pow]
      rw [hgram, hsv]
      have hc2 : (0 : ℝ) < c ^ 2 := pow_pos hc 2
      have hc2k : ((c ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hc2.ne'
      have heig (μ : ℝ) :
          Module.End.eigenspace (((c ^ 2 : ℝ) : 𝕜) • (Z ∘ₗ Z.adjoint)) (μ : 𝕜) =
            Module.End.eigenspace (Z ∘ₗ Z.adjoint) ((μ / c ^ 2 : ℝ) : 𝕜) := by
        ext x
        simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
        constructor
        · intro hx
          have hx' := congrArg (((c ^ 2 : ℝ) : 𝕜)⁻¹ • ·) hx
          simp only [inv_smul_smul₀ hc2k, smul_smul] at hx'
          rw [hx', RCLike.ofReal_div, div_eq_inv_mul]
        · intro hx
          rw [hx, smul_smul, RCLike.ofReal_div, mul_div_cancel₀ _ hc2k]
      refine le_antisymm ?_ ?_
      · rw [Module.End.pointSpectralSubspace_le_iff]
        intro μ hμ
        rw [heig μ]
        refine Module.End.eigenspace_le_pointSpectralSubspace ?_
        rw [Set.mem_Ici, le_div_iff₀ hc2, mul_comm]
        exact hμ
      · rw [Module.End.pointSpectralSubspace_le_iff]
        intro ν hν
        have hmem : c ^ 2 * ν ∈ Set.Ici (c ^ 2 * Z.singularValues (ρ - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hν hc2.le
        have hdiv : c ^ 2 * ν / c ^ 2 = ν := mul_div_cancel_left₀ ν hc2.ne'
        have hstep := Module.End.eigenspace_le_pointSpectralSubspace
          (A := ((c ^ 2 : ℝ) : 𝕜) • (Z ∘ₗ Z.adjoint)) hmem
        rwa [heig, hdiv] at hstep

/-- Left composition with a linear isometry
`ι : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)` preserves `HasTopLeftSingularGap`
when `ρ ≤ N` and (if `ρ = N < M`) `0 < Z.singularValues (N - 1)`. -/
theorem hasTopLeftSingularGap_linearIsometry_comp
    (ι : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ)
    (hpos : ρ = N → N < M → 0 < ρ → 0 < Z.singularValues (ρ - 1)) :
    HasTopLeftSingularGap (ι.toLinearMap ∘ₗ Z) ρ := by
  have hNM : N ≤ M := by
    have h := LinearMap.finrank_le_finrank_of_injective ι.injective
    simpa only [finrank_euclideanSpace_fin] using h
  refine ⟨hgap.1.trans hNM, fun h0 hM ↦ ?_⟩
  rw [LinearMap.singularValues_linearIsometry_comp]
  by_cases hρN : ρ < N
  · exact hgap.2 h0 hρN
  · have hEq : ρ = N := le_antisymm hgap.1 (not_lt.1 hρN)
    have hzero : Z.singularValues ρ = 0 :=
      Z.singularValues_of_finrank_le_right (by rw [finrank_euclideanSpace_fin, hEq])
    rw [hzero]
    exact hpos hEq (hEq ▸ hM) h0

/-- Left-isometric / zero-row-padding covariance: composing `Z` on the left with a linear isometry
`ι : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M)` pushes the leading `ρ`-dimensional
left singular subspace forward by `mapLinearIsometry ι`. -/
theorem topLeftSingularSubspace_linearIsometry_comp
    (ι : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (Z : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap : HasTopLeftSingularGap Z ρ)
    (hpos : ρ = N → N < M → 0 < ρ → 0 < Z.singularValues (ρ - 1)) :
    topLeftSingularSubspace (ι.toLinearMap ∘ₗ Z)
        (hasTopLeftSingularGap_linearIsometry_comp ι Z hgap hpos) =
      mapLinearIsometry ι (topLeftSingularSubspace Z hgap) := by
  have hNM : N ≤ M := by
    have h := LinearMap.finrank_le_finrank_of_injective ι.injective
    simpa only [finrank_euclideanSpace_fin] using h
  by_cases h0 : ρ = 0
  · subst h0; exact Subsingleton.elim _ _
  · by_cases hM : ρ = M
    · subst hM; exact Subsingleton.elim _ _
    · apply toEuclidean_injective
      have hρpos : 0 < ρ := Nat.pos_of_ne_zero h0
      have hρltM : ρ < M := lt_of_le_of_ne (hgap.1.trans hNM) hM
      have hgap' := hasTopLeftSingularGap_linearIsometry_comp ι Z hgap hpos
      symm
      refine Submodule.eq_of_le_of_finrank_eq ?_
        ((finrank_toEuclidean _).trans (finrank_toEuclidean _).symm)
      rw [toEuclidean_topLeftSingularSubspace_of_pos_of_lt _ hgap' hρpos hρltM,
        toEuclidean_mapLinearIsometry, LinearMap.singularValues_linearIsometry_comp,
        LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
      have hintertwine :
          ((ι.toLinearMap ∘ₗ Z) ∘ₗ (ι.toLinearMap ∘ₗ Z).adjoint) ∘ₗ ι.toLinearMap =
            ι.toLinearMap ∘ₗ (Z ∘ₗ Z.adjoint) := by
        rw [LinearMap.adjoint_comp]
        ext x
        have hcomp' : ι.toLinearMap.adjoint (ι.toLinearMap x) = x := by
          apply ext_inner_left 𝕜
          intro y
          rw [LinearMap.adjoint_inner_right]
          exact ι.inner_map_map y x
        simp only [LinearMap.comp_apply, hcomp']
      by_cases hρN : ρ < N
      · rw [toEuclidean_topLeftSingularSubspace_of_pos_of_lt Z hgap hρpos hρN,
          LinearMap.leftSingularSubspace_eq_pointSpectralSubspace]
        exact Module.End.map_pointSpectralSubspace_le_of_comp_eq ι.toLinearMap hintertwine _
      · have hEq : ρ = N := le_antisymm hgap.1 (not_lt.1 hρN)
        have hdimN : finrank 𝕜 (EuclideanSpace 𝕜 (Fin N)) = N := finrank_euclideanSpace_fin
        have htopN : (topLeftSingularSubspace Z hgap).toEuclidean = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            ((finrank_toEuclidean _).trans (hEq.trans hdimN.symm))
        rw [htopN]
        have htop_eq : (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))) =
            Module.End.pointSpectralSubspace (Z ∘ₗ Z.adjoint)
              (Set.Ici (Z.singularValues (ρ - 1) ^ 2)) := by
          symm
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [Z.isSymmetric_self_comp_adjoint.finrank_pointSpectralSubspace hdimN]
          have hall : {i : Fin N | Z.isSymmetric_self_comp_adjoint.eigenvalues hdimN i ∈
              Set.Ici (Z.singularValues (ρ - 1) ^ 2)} = Set.univ := by
            ext i
            simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_univ, iff_true,
              ← Z.sq_singularValues_eq_eigenvalues_self_comp_adjoint hdimN i.isLt]
            exact pow_le_pow_left₀ (Z.singularValues_nonneg _)
              (Z.singularValues_antitone (Nat.le_sub_one_of_lt (hEq.symm ▸ i.isLt))) 2
          rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hdimN]
        rw [htop_eq]
        exact Module.End.map_pointSpectralSubspace_le_of_comp_eq ι.toLinearMap hintertwine _

/-- Left-isometric / zero-row-padding invariance of `chordalDist` between leading `ρ`-dimensional
left singular subspaces of two operators `Z₁, Z₂`. -/
theorem chordalDist_topLeftSingularSubspace_linearIsometry_comp
    (ι : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (Z₁ Z₂ : EuclideanSpace 𝕜 (Fin T) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N))
    (hgap₁ : HasTopLeftSingularGap Z₁ ρ) (hgap₂ : HasTopLeftSingularGap Z₂ ρ)
    (hpos₁ : ρ = N → N < M → 0 < ρ → 0 < Z₁.singularValues (ρ - 1))
    (hpos₂ : ρ = N → N < M → 0 < ρ → 0 < Z₂.singularValues (ρ - 1)) :
    chordalDist
        (topLeftSingularSubspace (ι.toLinearMap ∘ₗ Z₁)
          (hasTopLeftSingularGap_linearIsometry_comp ι Z₁ hgap₁ hpos₁))
        (topLeftSingularSubspace (ι.toLinearMap ∘ₗ Z₂)
          (hasTopLeftSingularGap_linearIsometry_comp ι Z₂ hgap₂ hpos₂)) =
      chordalDist (topLeftSingularSubspace Z₁ hgap₁) (topLeftSingularSubspace Z₂ hgap₂) := by
  rw [topLeftSingularSubspace_linearIsometry_comp ι Z₁ hgap₁ hpos₁,
    topLeftSingularSubspace_linearIsometry_comp ι Z₂ hgap₂ hpos₂,
    chordalDist_mapLinearIsometry]

/-- Matrix Frobenius-norm invariance corollary: for a matrix `Z : Matrix (Fin N) (Fin T) 𝕜`
identified with `Z.toEuclideanLin`, positive uniform scaling `c • Z` (`0 < c`) preserves
`topLeftSingularSubspace`. -/
theorem topLeftSingularSubspace_pos_smul_matrix (Z : Matrix (Fin N) (Fin T) 𝕜)
    (hgap : HasTopLeftSingularGap Z.toEuclideanLin ρ) {c : ℝ} (hc : 0 < c) :
    topLeftSingularSubspace (((c : 𝕜) • Z).toEuclideanLin)
        (by
          have heq : (((c : 𝕜) • Z).toEuclideanLin) = (c : 𝕜) • Z.toEuclideanLin := map_smul _ _ _
          rw [heq]
          exact hasTopLeftSingularGap_pos_smul Z.toEuclideanLin hgap hc) =
      topLeftSingularSubspace Z.toEuclideanLin hgap := by
  have heq : (((c : 𝕜) • Z).toEuclideanLin) = (c : 𝕜) • Z.toEuclideanLin := map_smul _ _ _
  simp_rw [heq]
  exact topLeftSingularSubspace_pos_smul Z.toEuclideanLin hgap hc

end TopLeftSingularSubspace

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `finiteGrassmannian 𝕜 1 2` -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `WithChordal 𝕜 1 2` is nontrivial. -/
instance instNontrivialWithChordalOneTwo : Nontrivial (WithChordal 𝕜 1 2) :=
  let : Nontrivial (finiteGrassmannian 𝕜 1 2) := nontrivial_of_lt zero_lt_one one_lt_two
  toWithChordal.symm.nontrivial

/-- Concrete witness on `finiteGrassmannian 𝕜 1 2`: the two coordinate axes have chordal distance
`1 = √1`. -/
theorem chordalDist_e0_e1_eq_one :
    chordalDist
        (ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) (by simp))
        (ofUnitVec (EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)) (by simp)) = 1 := by
  rw [chordalDist_ofUnitVec_eq_sqrt_one_sub_sq]
  have hinner : ⟪EuclideanSpace.single (0 : Fin 2) (1 : 𝕜),
      EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)⟫_𝕜 = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  simp [hinner]

/-- Concrete witness on `finiteGrassmannian 𝕜 1 2`: the chordal distance between `e₀` and the
diagonal unit vector `(e₀ + e₁) / √2` equals `1 / √2` (strictly between `0` and `1`). -/
theorem chordalDist_e0_diag_eq_inv_sqrt_two :
    let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    let d : EuclideanSpace 𝕜 (Fin 2) :=
      (((1 / √(2 : ℝ) : ℝ) : 𝕜)) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    have hd : ‖d‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) +
          EuclideanSpace.single (1 : Fin 2) (1 : 𝕜) : EuclideanSpace 𝕜 (Fin 2))‖ = √2 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
        norm_num
      rw [hnorm, one_div_mul_cancel (by positivity)]
    chordalDist (ofUnitVec e0 (by simp [e0])) (ofUnitVec d hd) = 1 / √2 := by
  intro e0 d hd
  rw [chordalDist_ofUnitVec_eq_sqrt_one_sub_sq]
  have hinner : ‖⟪e0, d⟫_𝕜‖ = 1 / √2 := by
    have hval : ⟪e0, d⟫_𝕜 = ((1 / √(2 : ℝ) : ℝ) : 𝕜) := by
      simp [e0, d, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_left]
    rw [hval, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  rw [hinner, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, ← one_div]

/-- Non-vacuity witness for `HasTopLeftSingularGap`: the rank-`1` diagonal operator `diag(2, 0)` on
`EuclideanSpace 𝕜 (Fin 2)` satisfies `HasTopLeftSingularGap` at `ρ = 1`, while the identity
operator does not. -/
theorem hasTopLeftSingularGap_diag_witness :
    HasTopLeftSingularGap
      (Matrix.toEuclideanLin (Matrix.diagonal ![(2 : 𝕜), 0])) 1 ∧
    ¬ HasTopLeftSingularGap
      (LinearMap.id : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)) 1 := by
  constructor
  · refine ⟨by norm_num, fun _ _ ↦ ?_⟩
    have hdiag : ∀ i : Fin 2,
        (Matrix.toEuclideanLin (Matrix.diagonal ![(2 : 𝕜), 0])).singularValues i =
          ‖![(2 : 𝕜), 0] i‖ := by
      intro i
      have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) 𝕜)
        ![(2 : 𝕜), 0] (Equiv.refl (Fin 2))
        (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢) i
      simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using h
    have h0 := hdiag 0
    have h1 := hdiag 1
    simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.norm_ofNat, norm_zero] at h0 h1
    rw [Nat.sub_self, h0, h1]
    norm_num
  · rw [hasTopLeftSingularGap_iff]
    rintro ⟨-, hstrict⟩
    have hlt := hstrict zero_lt_one one_lt_two
    have hid : ∀ i : Fin 2,
        (LinearMap.id : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)).singularValues i =
          1 := by
      intro i
      have h1 : (LinearMap.id : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)) =
          Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : 𝕜))) := by
        ext x j; simp
      rw [h1]
      have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) 𝕜)
        (fun _ : Fin 2 ↦ (1 : 𝕜)) (Equiv.refl (Fin 2))
        (by intro a b _; simp) i
      simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using h
    have h0 := hid 0
    have h1 := hid 1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    rw [Nat.sub_self, h0, h1] at hlt
    exact lt_irrefl 1 hlt

end Witnesses

end

end TauCeti.finiteGrassmannian
