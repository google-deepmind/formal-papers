module

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.InnerProductSpace.Projection.GraphSubspace

/-!
# Principal-Angle Orbits, Ye–Lim Factorization, and Graph-Subspace Gap Bounds

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), this module develops three pillars of Grassmannian
invariant theory and operator-graph perturbation theory:

1. **Subspace cosine–sine index reversal and ascending principal angles**:
   In `TauCeti`, both `Submodule.principalCosines U V` and `Submodule.principalAngles U V` are
   listed in nonincreasing (`Antitone`) order. Because `cos` is strictly decreasing on `[0, π / 2]`,
   for any finite-dimensional subspaces `U, V ≤ E` and `i < finrank 𝕜 U` we prove the index-reversed
   Pythagorean and inverse-cosine identities
   `(U.principalCosines V i) ^ 2 + (U.principalSines V (finrank 𝕜 U - 1 - i)) ^ 2 = 1`,
   `Real.cos (U.principalAngles V (finrank 𝕜 U - 1 - i)) = U.principalCosines V i`, and
   `U.principalAngles V (finrank 𝕜 U - 1 - i) = Real.arccos (U.principalCosines V i)`, together with
   isometric invariance of principal cosines, sines, and angles. On
   `TauCeti.finiteGrassmannian 𝕜 r N`, we define `ascendingPrincipalAngles V W : Fin r → ℝ` and
   establish its monotonicity, `[0, π / 2]` range, symmetry, isometric/unitary/zero-padding
   invariance, and exact links to `principalCosines`, `gapDist`, and `chordalDist`.
2. **Diagonal `U(N)` / `O(N)` two-subspace orbit classification and Ye–Lim factorization**:
   Constructing canonical Halmos–Jordan orthonormal configurations in any finite-dimensional inner
   product space, we prove that two equal-rank subspace pairs `(V, W)` and `(V', W')` in
   `TauCeti.finiteGrassmannian 𝕜 r N` lie in the same diagonal `Matrix.unitaryGroup (Fin N) 𝕜`-orbit
   (and, over `ℝ`, the same `Matrix.orthogonalGroup (Fin N) ℝ`-orbit) if and only if their principal
   angles agree (`exists_unitaryGroup_smul_eq_iff_principalAngles_eq`). As a corollary we obtain
   **Ye–Lim's theorem** (`exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant`,
   Ye–Lim 2016, Theorem 2): every diagonally `U(N)`- or `O(N)`-invariant function on pairs of
   `r`-planes factors through `ascendingPrincipalAngles`.
3. **Qiu–Davison two-sided gap bounds for operator and matrix graph subspaces**:
   For bounded linear operators `F, G : E₁ →L[𝕜] E₂` between inner product spaces with `E₁`
   complete, we define the closed complete graph subspace `F.graphSubmodule` in `WithLp 2 (E₁ × E₂)`
   and prove Qiu–Davison's sharp two-sided projection-gap inequalities
   `‖F - G‖ / (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) ≤ F.graphSubmodule.projectionGap G.graphSubmodule`
   and `F.graphSubmodule.projectionGap G.graphSubmodule ≤ ‖F - G‖` (Qiu–Davison 1992,
   Proposition 7), along with finite-dimensional corollaries for block-column range subspaces
   `LinearMap.range (Matrix.toEuclideanLin (Matrix.fromRows 1 F))` and Grassmannian coordinate
   graphs `TauCeti.finiteGrassmannian.graph A`, plus concrete sharpness and orbit-separation
   witnesses on `finiteGrassmannian ℝ 1 2` and `Matrix (Fin 1) (Fin 1) ℝ`.

## Main declarations

* `Submodule.sq_principalCosines_add_sq_principalSines_sub`,
  `Submodule.cos_principalAngles_sub`,
  `Submodule.principalAngles_sub_eq_arccos_principalCosines`,
  `Submodule.sin_arccos_principalCosines`,
  `Submodule.principalCosines_map_linearIsometry`,
  `Submodule.principalSines_map_linearIsometry`,
  `Submodule.principalAngles_map_linearIsometry`: subspace cosine–sine reversal and isometric
  invariance.
* `TauCeti.finiteGrassmannian.ascendingPrincipalAngles`,
  `ascendingPrincipalAngles_monotone`, `ascendingPrincipalAngles_comm`,
  `ascendingPrincipalAngles_unitaryGroup_smul`, `cos_ascendingPrincipalAngles`,
  `ascendingPrincipalAngles_eq_arccos_principalCosines`,
  `sin_ascendingPrincipalAngles_sub_one`, `sin_ascendingPrincipalAngles_last`,
  `sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles`: ascending principal angles API.
* `Submodule.exists_linearIsometryEquiv_map_eq_iff_principalAngles_eq`,
  `TauCeti.finiteGrassmannian.exists_unitaryGroup_smul_eq_iff_principalAngles_eq`,
  `exists_unitaryGroup_smul_eq_iff_ascendingPrincipalAngles_eq`,
  `exists_orthogonalGroup_smul_eq_iff_principalAngles_eq`,
  `exists_orthogonalGroup_smul_eq_iff_ascendingPrincipalAngles_eq`,
  `exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant`,
  `exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant_of_le`,
  `exists_eq_comp_ascendingPrincipalAngles_of_orthogonalGroup_invariant`:
  Halmos–Jordan two-subspace orbit theorem and Ye–Lim factorization.
* `ContinuousLinearMap.graphSubmodule`, `ContinuousLinearMap.instCompleteSpaceGraphSubmodule`,
  `ContinuousLinearMap.projectionGap_graphSubmodule_zero`,
  `ContinuousLinearMap.projectionGap_graphSubmodule_le`,
  `ContinuousLinearMap.div_sqrt_le_projectionGap_graphSubmodule`,
  `Matrix.projectionGap_range_toEuclideanLin_fromRows_one_le`,
  `Matrix.div_sqrt_le_projectionGap_range_toEuclideanLin_fromRows_one`,
  `TauCeti.finiteGrassmannian.gapDist_ofOrthonormalCols_eq_l2_opNorm_proj_sub`,
  `TauCeti.finiteGrassmannian.gapDist_eq_l2_opNorm_conjTranspose_mul`,
  `TauCeti.finiteGrassmannian.gapDist_ofOrthonormalCols_eq_l2_opNorm_conjTranspose_mul`,
  `TauCeti.finiteGrassmannian.gapDist_graph_zero_right`,
  `TauCeti.finiteGrassmannian.gapDist_graph_le`,
  `TauCeti.finiteGrassmannian.div_sqrt_le_gapDist_graph`: `ℓ²`-operator-norm orthonormal-frame
  identities and Qiu–Davison graph-subspace gap bounds.
* Concrete `ℝ`-witnesses on `finiteGrassmannian ℝ 1 2` and `Matrix (Fin 1) (Fin 1) ℝ`:
  `gapDist_graph_one_zero_real`, `ascendingPrincipalAngles_graph_zero_one_real`,
  `gapDist_graph_one_neg_one_real`, `gapDist_graph_one_neg_one_eq_qiu_davison_lower`,
  `ascendingPrincipalAngles_graph_one_neg_one_real`,
  `exists_orthogonalGroup_smul_graph_one_neg_one`,
  `not_exists_orthogonalGroup_smul_graph_zero_one_orthogonal`,
  `not_exists_lt_one_gapDist_graph_le_mul_norm_sub`.

## References

* Alberto Padoan, Jeremy Coulson, Henk J. van Waarde, John Lygeros, Florian Dörfler, *Behavioral
  uncertainty quantification for data-driven control*, arXiv:2204.02671 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Module Set Topology
open scoped InnerProductSpace Matrix

noncomputable section

/-! ### 1. Subspace Cosine–Sine Reversal Identity, Isometric Invariance, and Halmos–Jordan Orbits -/

namespace Submodule

section CosineSineReversal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Cosine–sine reversal identity**: for any subspaces `U, V` of a finite-dimensional inner
product space `E` and any index `i < finrank 𝕜 U`, the `i`-th principal cosine and the
`(finrank 𝕜 U - 1 - i)`-th directed principal sine satisfy `c_i^2 + s_{m - 1 - i}^2 = 1`. -/
theorem sq_principalCosines_add_sq_principalSines_sub (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 U) :
    U.principalCosines V i ^ 2 + U.principalSines V (finrank 𝕜 U - 1 - i) ^ 2 = 1 := by
  let C : U →ₗ[𝕜] E := (V.starProjection ∘L U.subtypeL : U →L[𝕜] E)
  let S : U →ₗ[𝕜] E := U.sinThetaEmbedding V
  have hC : U.principalCosines V = C.singularValues := by
    simpa only [C, toLinearMap_subtypeL, range_subtype] using
      V.principalCosines_range_eq_singularValues (X := U.subtypeL) U.subtypeₗᵢ.isometry
  have hS : U.principalSines V = S.singularValues :=
    (U.singularValues_sinThetaEmbedding V).symm
  have hGram (x : U) :
      (LinearMap.adjoint S ∘ₗ S) x = x - (LinearMap.adjoint C ∘ₗ C) x := by
    refine ext_inner_right 𝕜 fun y ↦ ?_
    have hSy : ⟪(LinearMap.adjoint S ∘ₗ S) x, y⟫_𝕜 = ⟪Vᗮ.starProjection x, (y : E)⟫_𝕜 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, ContinuousLinearMap.coe_coe,
        sinThetaEmbedding_apply, sinThetaEmbedding_apply,
        ← Vᗮ.inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem _)]
    have hCy : ⟪(LinearMap.adjoint C ∘ₗ C) x, y⟫_𝕜 = ⟪V.starProjection x, (y : E)⟫_𝕜 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      change ⟪V.starProjection x, V.starProjection y⟫_𝕜 = _
      rw [← V.inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]
    rw [inner_sub_left, hSy, hCy, Submodule.coe_inner, ← inner_sub_left,
      starProjection_orthogonal_val]
  set m := finrank 𝕜 U
  let e' : OrthonormalBasis (Fin m) 𝕜 U := C.rightSingularBasis.reindex Fin.revPerm
  let μ : Fin m → ℝ := fun j ↦ 1 - C.singularValues j.rev ^ 2
  have hμ : Antitone μ := fun j₁ j₂ hj ↦
    sub_le_sub_left (C.sq_singularValues_antitone (Fin.rev_le_rev.2 hj)) 1
  have he' (j : Fin m) : (LinearMap.adjoint S ∘ₗ S) (e' j) = (μ j : 𝕜) • e' j := by
    have hrev : e' j = C.rightSingularBasis j.rev := by
      simp [e']
    rw [hGram, hrev, C.adjoint_comp_self_rightSingularBasis j.rev]
    simp only [μ, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  let k : Fin m := ⟨m - 1 - i, by omega⟩
  have hkrev : (k.rev : ℕ) = i := by
    simp only [k, Fin.val_rev]
    omega
  have hsq := S.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e' hμ he' k
  simp only [μ, k, hkrev] at hsq
  rw [hC, hS]
  linarith

/-- For `i < finrank 𝕜 U`, the cosine of the `(finrank 𝕜 U - 1 - i)`-th nonincreasing principal
angle equals the `i`-th principal cosine. -/
theorem cos_principalAngles_sub (U V : Submodule 𝕜 E) {i : ℕ} (hi : i < finrank 𝕜 U) :
    Real.cos (U.principalAngles V (finrank 𝕜 U - 1 - i)) = U.principalCosines V i := by
  set θ := U.principalAngles V (finrank 𝕜 U - 1 - i)
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [U.principalAngles_nonneg V (finrank 𝕜 U - 1 - i), Real.pi_pos],
        U.principalAngles_le_pi_div_two V (finrank 𝕜 U - 1 - i)⟩
  refine (sq_eq_sq₀ hcos_nn (U.principalCosines_nonneg V i)).1 ?_
  have hpyth := U.sq_principalCosines_add_sq_principalSines_sub V hi
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [U.sin_principalAngles V (finrank 𝕜 U - 1 - i)] at htrig
  linarith

/-- For `i < finrank 𝕜 U`, the `(finrank 𝕜 U - 1 - i)`-th nonincreasing principal angle equals
`Real.arccos (U.principalCosines V i)`. -/
theorem principalAngles_sub_eq_arccos_principalCosines (U V : Submodule 𝕜 E) {i : ℕ}
    (hi : i < finrank 𝕜 U) :
    U.principalAngles V (finrank 𝕜 U - 1 - i) = Real.arccos (U.principalCosines V i) := by
  rw [← U.cos_principalAngles_sub V hi]
  exact (Real.arccos_cos (U.principalAngles_nonneg V _)
    ((U.principalAngles_le_pi_div_two V _).trans (by linarith [Real.pi_pos]))).symm

/-- For `i < finrank 𝕜 U`, `Real.sin (Real.arccos (U.principalCosines V i))` equals the
`(finrank 𝕜 U - 1 - i)`-th directed principal sine. -/
theorem sin_arccos_principalCosines (U V : Submodule 𝕜 E) {i : ℕ} (hi : i < finrank 𝕜 U) :
    Real.sin (Real.arccos (U.principalCosines V i)) =
      U.principalSines V (finrank 𝕜 U - 1 - i) := by
  rw [← U.principalAngles_sub_eq_arccos_principalCosines V hi, U.sin_principalAngles V]

/-- Every linear isometry `L : E →ₗᵢ[𝕜] F` preserves `Submodule.principalCosines`. -/
theorem principalCosines_map_linearIsometry (L : E →ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E) :
    (U.map L.toLinearMap).principalCosines (V.map L.toLinearMap) = U.principalCosines V := by
  let X : U →L[𝕜] F := L.toContinuousLinearMap ∘L U.subtypeL
  have hrange : LinearMap.range X.toLinearMap = U.map L.toLinearMap := by ext y; simp [X]
  have h2 : U.principalCosines V =
      ((V.starProjection ∘L U.subtypeL : U →L[𝕜] E) : U →ₗ[𝕜] E).singularValues := by
    simpa only [toLinearMap_subtypeL, range_subtype] using
      V.principalCosines_range_eq_singularValues (X := U.subtypeL) U.subtypeₗᵢ.isometry
  rw [← hrange, (V.map L.toLinearMap).principalCosines_range_eq_singularValues
      (L.isometry.comp U.subtypeₗᵢ.isometry), h2]
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun u ↦ ?_
  change ‖(V.map L.toLinearMap).starProjection (L u.val)‖ = ‖V.starProjection u.val‖
  rw [← L.map_starProjection, L.norm_map]

/-- Every linear isometry `L : E →ₗᵢ[𝕜] F` preserves `Submodule.principalSines`. -/
theorem principalSines_map_linearIsometry (L : E →ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E) :
    (U.map L.toLinearMap).principalSines (V.map L.toLinearMap) = U.principalSines V := by
  let X : U →L[𝕜] F := L.toContinuousLinearMap ∘L U.subtypeL
  have hrange : LinearMap.range X.toLinearMap = U.map L.toLinearMap := by ext y; simp [X]
  rw [← hrange, (V.map L.toLinearMap).principalSines_range_eq_singularValues
      (L.isometry.comp U.subtypeₗᵢ.isometry), ← U.singularValues_sinThetaEmbedding V]
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun u ↦ ?_
  simp only [X, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    sinThetaEmbedding_apply, subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val, ← L.map_starProjection,
    ← map_sub, L.norm_map]

/-- Every linear isometry `L : E →ₗᵢ[𝕜] F` preserves `Submodule.principalAngles`. -/
theorem principalAngles_map_linearIsometry (L : E →ₗᵢ[𝕜] F) (U V : Submodule 𝕜 E) :
    (U.map L.toLinearMap).principalAngles (V.map L.toLinearMap) = U.principalAngles V := by
  rw [principalAngles_def, principalAngles_def, principalSines_map_linearIsometry]

end CosineSineReversal

section HalmosJordan

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Any two finite orthonormal families in `E` indexed by the same type are intertwined by a linear
isometric automorphism of `E`. -/
private theorem exists_linearIsometryEquiv_apply_eq {ι : Type*} [Finite ι]
    {f f' : ι → E} (hf : Orthonormal 𝕜 f) (hf' : Orthonormal 𝕜 f') :
    ∃ L : E ≃ₗᵢ[𝕜] E, ∀ x : ι, L (f x) = f' x := by
  classical
  cases nonempty_fintype ι
  have hle : Fintype.card ι ≤ finrank 𝕜 E := hf.linearIndependent.fintype_card_le_finrank
  let emb : ι ↪ Fin (finrank 𝕜 E) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hle)
  let s : Set (Fin (finrank 𝕜 E)) := Set.range emb
  have hs_on {f₀ : ι → E} (hf₀ : Orthonormal 𝕜 f₀) :
      Orthonormal 𝕜 (s.domRestrict (Function.extend emb f₀ 0)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    have hxy : (⟨emb x, x, rfl⟩ : s) = ⟨emb y, y, rfl⟩ ↔ x = y := by
      simp [Subtype.ext_iff, emb.injective.eq_iff]
    simp only [Set.domRestrict, emb.injective.extend_apply, hxy, orthonormal_iff_ite.1 hf₀ x y]
  obtain ⟨b, hb⟩ :=
    (hs_on hf).exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  obtain ⟨b', hb'⟩ :=
    (hs_on hf').exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  refine ⟨b.equiv b' (Equiv.refl _), fun x ↦ ?_⟩
  have hmem : emb x ∈ s := ⟨x, rfl⟩
  rw [← emb.injective.extend_apply f 0 x, ← hb (emb x) hmem,
    OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb' (emb x) hmem,
    emb.injective.extend_apply f' 0 x]

/-- Canonical Halmos–Jordan orthonormal configuration for equal-rank subspaces `(U, W)` with
principal sines `σ`: builds an orthonormal family `Sum.elim w u` in `E` such that `w` spans `W`
and `v_i = √(1 - σ_i^2) • w_i + (if 0 < σ_i then σ_i • u_i else 0)` spans `U`. -/
private theorem exists_halmosJordan_orthonormal {U W : Submodule 𝕜 E} {r : ℕ}
    (hU : finrank 𝕜 U = r) (hW : finrank 𝕜 W = r) (σ : Fin r → ℝ)
    (hσ : ∀ i : Fin r, U.principalSines W i = σ i) :
    ∃ (w : Fin r → E) (u : {i : Fin r // 0 < σ i} → E),
      Orthonormal 𝕜 (Sum.elim w u) ∧
      Submodule.span 𝕜 (Set.range w) = W ∧
      Submodule.span 𝕜 (Set.range fun i : Fin r ↦
        ((√(1 - σ i ^ 2) : ℝ) : 𝕜) • w i +
          if h : 0 < σ i then ((σ i : ℝ) : 𝕜) • u ⟨i, h⟩ else 0) = U := by
  classical
  let S : U →ₗ[𝕜] E := U.sinThetaEmbedding W
  have hS_sv : S.singularValues = U.principalSines W := U.singularValues_sinThetaEmbedding W
  let e : Fin r ≃ Fin (finrank 𝕜 U) := finCongr hU.symm
  have hσ_sv (i : Fin r) : S.singularValues (e i) = σ i := by
    rw [show (e i : ℕ) = i from rfl, hS_sv, hσ]
  have hσ_nn (i : Fin r) : 0 ≤ σ i := hσ i ▸ U.principalSines_nonneg W i
  have hσ_le (i : Fin r) : σ i ≤ 1 := hσ i ▸ U.principalSines_le_one W i
  let v : Fin r → E := fun i ↦ (S.rightSingularBasis (e i) : E)
  have hv_proj (i : Fin r) : Wᗮ.starProjection (v i) = S (S.rightSingularBasis (e i)) := by
    simp [v, S]
  have hv_span : Submodule.span 𝕜 (Set.range v) = U := by
    have h1 : Set.range (⇑S.rightSingularBasis ∘ e) = Set.range S.rightSingularBasis := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    rw [show Set.range v = U.subtype '' Set.range S.rightSingularBasis by
        rw [← h1, ← Set.range_comp]; rfl,
      Submodule.span_image, ← S.rightSingularBasis.coe_toBasis,
      S.rightSingularBasis.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- Pairwise inner products of `W.starProjection (v i)` equal `(1 - σ_i^2) δ_{i j}`.
  have hPW_inner (i j : Fin r) :
      ⟪W.starProjection (v i), W.starProjection (v j)⟫_𝕜 =
        if i = j then ((1 - σ i ^ 2 : ℝ) : 𝕜) else 0 := by
    have hdecomp (x y : E) :
        ⟪W.starProjection x, W.starProjection y⟫_𝕜 =
          ⟪x, y⟫_𝕜 - ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫_𝕜 := by
      have hxy : ⟪x, y⟫_𝕜 =
          ⟪W.starProjection x, W.starProjection y⟫_𝕜 +
            ⟪Wᗮ.starProjection x, Wᗮ.starProjection y⟫_𝕜 := by
        conv_lhs =>
          rw [← W.starProjection_add_starProjection_orthogonal x,
            ← W.starProjection_add_starProjection_orthogonal y]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
            (Wᗮ.starProjection_apply_mem y),
          inner_left_of_mem_orthogonal (W.starProjection_apply_mem y)
            (Wᗮ.starProjection_apply_mem x), add_zero, zero_add]
      rw [hxy, add_sub_cancel_right]
    rw [hdecomp]
    have hvv : ⟪v i, v j⟫_𝕜 = if i = j then 1 else 0 := by
      change ⟪S.rightSingularBasis (e i), S.rightSingularBasis (e j)⟫_𝕜 = _
      simp [orthonormal_iff_ite.1 S.rightSingularBasis.orthonormal, e.injective.eq_iff]
    have hSS : ⟪Wᗮ.starProjection (v i), Wᗮ.starProjection (v j)⟫_𝕜 =
        if i = j then ((σ i ^ 2 : ℝ) : 𝕜) else 0 := by
      rw [hv_proj, hv_proj, S.inner_apply_rightSingularBasis, hσ_sv]
      simp [orthonormal_iff_ite.1 S.rightSingularBasis.orthonormal, e.injective.eq_iff]
    rw [hvv, hSS]
    split_ifs <;> simp
  -- Orthonormal family `w₀` in `W` for `{i : Fin r // σ i < 1}`.
  let w₀ : {i : Fin r // σ i < 1} → W := fun ⟨i, _⟩ ↦
    ⟨((√(1 - σ i ^ 2) : ℝ) : 𝕜)⁻¹ • W.starProjection (v i),
      W.smul_mem _ (W.starProjection_apply_mem _)⟩
  have hw₀ : Orthonormal 𝕜 w₀ := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hpos_i : 0 < 1 - σ i ^ 2 := by nlinarith [hσ_nn i]
    have hsqrt_ne : ((√(1 - σ i ^ 2) : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos_i).ne'
    change ⟪((√(1 - σ i ^ 2) : ℝ) : 𝕜)⁻¹ • W.starProjection (v i),
      ((√(1 - σ j ^ 2) : ℝ) : 𝕜)⁻¹ • W.starProjection (v j)⟫_𝕜 = _
    rw [inner_smul_left, inner_smul_right, hPW_inner i j, map_inv₀, RCLike.conj_ofReal]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
      have hsq : ((√(1 - σ i ^ 2) : ℝ) : 𝕜) ^ 2 = ((1 - σ i ^ 2 : ℝ) : 𝕜) := by
        exact_mod_cast Real.sq_sqrt hpos_i.le
      field_simp [hsqrt_ne]
      exact hsq.symm
    · have hsub_ne : (⟨i, hi⟩ : {k : Fin r // σ k < 1}) ≠ ⟨j, hj⟩ :=
        fun h ↦ hij (congrArg Subtype.val h)
      simp [hij, hsub_ne]
  -- Complete `w₀` in `W` on the orthogonal complement `W₀ᗮ ≤ W` for `{i : Fin r // ¬ σ i < 1}`.
  let W₀ : Submodule 𝕜 W := Submodule.span 𝕜 (Set.range w₀)
  have hfinW₀ : finrank 𝕜 W₀ = Fintype.card {i : Fin r // σ i < 1} :=
    finrank_span_eq_card hw₀.linearIndependent
  have hfinW₁ : finrank 𝕜 ↥W₀ᗮ = Fintype.card {i : Fin r // ¬ σ i < 1} := by
    have hsum := W₀.finrank_add_finrank_orthogonal
    have hcard := Fintype.card_subtype_compl (fun i : Fin r ↦ σ i < 1)
    rw [Fintype.card_fin] at hcard
    omega
  let bW₁ : OrthonormalBasis {i : Fin r // ¬ σ i < 1} 𝕜 ↥W₀ᗮ :=
    (stdOrthonormalBasis 𝕜 ↥W₀ᗮ).reindex (Fintype.equivOfCardEq (by simp [hfinW₁]))
  let wW : Fin r → W := fun i ↦
    if h : σ i < 1 then w₀ ⟨i, h⟩ else (bW₁ ⟨i, h⟩ : W)
  have hwW : Orthonormal 𝕜 wW := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases eq_or_ne i j with rfl | hne
    · simp only [↓reduceIte, wW]
      by_cases hi : σ i < 1
      · simp only [hi, ↓reduceDIte]
        simpa using orthonormal_iff_ite.1 hw₀ ⟨i, hi⟩ ⟨i, hi⟩
      · simp only [hi, ↓reduceDIte]
        change ⟪(bW₁ ⟨i, hi⟩ : ↥W₀ᗮ), (bW₁ ⟨i, hi⟩ : ↥W₀ᗮ)⟫_𝕜 = 1
        simp
    · simp only [hne, ↓reduceIte, wW]
      by_cases hi : σ i < 1 <;> by_cases hj : σ j < 1
      · simp only [hi, hj, ↓reduceDIte]
        have hsub : (⟨i, hi⟩ : {k : Fin r // σ k < 1}) ≠ ⟨j, hj⟩ :=
          fun h ↦ hne (congrArg Subtype.val h)
        simpa [hsub] using orthonormal_iff_ite.1 hw₀ ⟨i, hi⟩ ⟨j, hj⟩
      · simp only [hi, hj, ↓reduceDIte]
        have hmem : w₀ ⟨i, hi⟩ ∈ W₀ := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        exact inner_right_of_mem_orthogonal hmem (bW₁ ⟨j, hj⟩).property
      · simp only [hi, hj, ↓reduceDIte]
        have hmem : w₀ ⟨j, hj⟩ ∈ W₀ := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        exact inner_left_of_mem_orthogonal hmem (bW₁ ⟨i, hi⟩).property
      · simp only [hi, hj, ↓reduceDIte]
        have hsub : (⟨i, hi⟩ : {k : Fin r // ¬ σ k < 1}) ≠ ⟨j, hj⟩ :=
          fun h ↦ hne (congrArg Subtype.val h)
        change ⟪(bW₁ ⟨i, hi⟩ : ↥W₀ᗮ), (bW₁ ⟨j, hj⟩ : ↥W₀ᗮ)⟫_𝕜 = 0
        simp [hsub]
  let w : Fin r → E := fun i ↦ (wW i : E)
  have hw : Orthonormal 𝕜 w := hwW.comp_linearIsometry W.subtypeₗᵢ
  have hw_span : Submodule.span 𝕜 (Set.range w) = W :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 <| by rintro _ ⟨i, rfl⟩; exact
        (wW i).property)
      (by rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin, hW])
  -- Orthonormal family `u` in `Wᗮ` for `{i : Fin r // 0 < σ i}`.
  let u : {i : Fin r // 0 < σ i} → E := fun ⟨i, _⟩ ↦ S.leftSingularVector (e i)
  have hu_mem (k : {i : Fin r // 0 < σ i}) : u k ∈ Wᗮ := by
    dsimp only [u]; rw [S.leftSingularVector_def, ← hv_proj k.val]
    exact Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem _)
  have hu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩; dsimp only [u]
    rw [S.inner_leftSingularVector]; simp [e.injective.eq_iff, hσ_sv, hi.ne', Subtype.ext_iff]
  -- Combined family `Sum.elim w u` is orthonormal because `w i ∈ W` and `u k ∈ Wᗮ`.
  have hwu : Orthonormal 𝕜 (Sum.elim w u) := by
    rw [orthonormal_iff_ite]
    rintro (i | k) (j | l)
    · simpa using orthonormal_iff_ite.1 hw i j
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact inner_right_of_mem_orthogonal (wW i).property (hu_mem l)
    · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact inner_left_of_mem_orthogonal (wW j).property (hu_mem k)
    · simpa using orthonormal_iff_ite.1 hu k l
  -- Every `v i` equals the uniform combination of `w i` and `u`.
  have hv_eq (i : Fin r) :
      ((√(1 - σ i ^ 2) : ℝ) : 𝕜) • w i +
          (if h : 0 < σ i then ((σ i : ℝ) : 𝕜) • u ⟨i, h⟩ else 0) = v i := by
    have h1 : ((√(1 - σ i ^ 2) : ℝ) : 𝕜) • w i = W.starProjection (v i) := by
      by_cases hlt : σ i < 1
      · have hpos : 0 < 1 - σ i ^ 2 := by nlinarith [hσ_nn i]
        have hsqrt_ne : ((√(1 - σ i ^ 2) : ℝ) : 𝕜) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
        simp only [w, wW, hlt, ↓reduceDIte]
        change ((√(1 - σ i ^ 2) : ℝ) : 𝕜) •
          (((√(1 - σ i ^ 2) : ℝ) : 𝕜)⁻¹ • W.starProjection (v i)) = _
        rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
      · have hσ1 : σ i = 1 := le_antisymm (hσ_le i) (not_lt.1 hlt)
        have hPW0 : W.starProjection (v i) = 0 :=
          (inner_self_eq_zero (𝕜 := 𝕜)).1 (by simpa [hσ1] using hPW_inner i i)
        simp [hσ1, hPW0]
    have h2 : (if h : 0 < σ i then ((σ i : ℝ) : 𝕜) • u ⟨i, h⟩ else 0) =
        Wᗮ.starProjection (v i) := by
      rw [hv_proj i, S.apply_rightSingularBasis (e i), hσ_sv]
      dsimp only [u]
      split_ifs with hpos
      · rfl
      · simp [le_antisymm (not_lt.1 hpos) (hσ_nn i)]
    rw [h1, h2, W.starProjection_add_starProjection_orthogonal]
  refine ⟨w, u, hwu, hw_span, ?_⟩
  simpa only [hv_eq] using hv_span

/-- **Halmos–Jordan Two-Subspace Orbit Theorem**: in a finite-dimensional inner product space `E`,
two pairs `(U, W)` and `(U', W')` of subspaces of the same finite dimension `r` lie in the same
diagonal orbit of `E ≃ₗᵢ[𝕜] E` if and only if their principal angles coincide. -/
theorem exists_linearIsometryEquiv_map_eq_iff_principalAngles_eq
    {U W U' W' : Submodule 𝕜 E}
    (hUW : finrank 𝕜 U = finrank 𝕜 W) (hU'W' : finrank 𝕜 U' = finrank 𝕜 W')
    (hUU' : finrank 𝕜 U = finrank 𝕜 U') :
    (∃ L : E ≃ₗᵢ[𝕜] E, U.map L.toLinearMap = U' ∧ W.map L.toLinearMap = W') ↔
      U.principalAngles W = U'.principalAngles W' := by
  refine ⟨?_, fun hθ ↦ ?_⟩
  · rintro ⟨L, rfl, rfl⟩
    exact (principalAngles_map_linearIsometry L.toLinearIsometry U W).symm
  · set r := finrank 𝕜 U
    let σ : Fin r → ℝ := fun i ↦ U.principalSines W i
    have hσ' (i : Fin r) : U'.principalSines W' i = σ i := by
      rw [← U'.sin_principalAngles W' i, ← hθ, U.sin_principalAngles W i]
    obtain ⟨w, u, hwu, hw_span, hv_span⟩ :=
      exists_halmosJordan_orthonormal rfl hUW.symm σ (fun _ ↦ rfl)
    obtain ⟨w', u', hwu', hw'_span, hv'_span⟩ :=
      exists_halmosJordan_orthonormal hUU'.symm (hUU'.trans hU'W').symm σ hσ'
    obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_apply_eq hwu hwu'
    have hLw (i : Fin r) : L (w i) = w' i := hL (Sum.inl i)
    have hLu (k : {i : Fin r // 0 < σ i}) : L (u k) = u' k := hL (Sum.inr k)
    have hLcoe (z : E) : L.toLinearMap z = L z := rfl
    refine ⟨L, ?_, ?_⟩
    · rw [← hv_span, ← hv'_span, Submodule.map_span, ← Set.range_comp]
      refine congrArg (Submodule.span 𝕜) (congrArg Set.range (funext fun i ↦ ?_))
      simp only [Function.comp_apply, hLcoe, map_add, map_smul, hLw]
      congr 1
      split_ifs with hpos
      · rw [map_smul, hLu]
      · exact map_zero L
    · rw [← hw_span, ← hw'_span, Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span 𝕜) (congrArg Set.range (funext fun i ↦ hLw i))

end HalmosJordan

end Submodule

/-! ### 2. Ascending Principal Angles, Diagonal `U(N)` / `O(N)` Orbits, and Ye–Lim Factorization -/

namespace TauCeti.finiteGrassmannian

section AscendingPrincipalAngles

variable {𝕜 : Type*} [RCLike 𝕜] {r N M : ℕ}

/-- The tuple of **ascending principal angles** `0 ≤ θ_0 ≤ ⋯ ≤ θ_{r - 1} ≤ π / 2` between two
`r`-planes `V, W : finiteGrassmannian 𝕜 r N`, defined by reversing the first `r` entries of
`V.toEuclidean.principalAngles W.toEuclidean`. -/
def ascendingPrincipalAngles (V W : finiteGrassmannian 𝕜 r N) (i : Fin r) : ℝ :=
  V.toEuclidean.principalAngles W.toEuclidean (r - 1 - i.val)

/-- Definitional formula for the function `ascendingPrincipalAngles V W`. -/
theorem ascendingPrincipalAngles_def (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles V W =
      fun i : Fin r ↦ V.toEuclidean.principalAngles W.toEuclidean (r - 1 - i.val) := (rfl)

/-- Pointwise evaluation of `ascendingPrincipalAngles V W i`. -/
@[simp, grind =] theorem ascendingPrincipalAngles_apply (V W : finiteGrassmannian 𝕜 r N)
    (i : Fin r) :
    ascendingPrincipalAngles V W i =
      V.toEuclidean.principalAngles W.toEuclidean (r - 1 - i.val) := (rfl)

/-- `ascendingPrincipalAngles V W` is `Monotone` (nondecreasing) on `Fin r`. -/
theorem ascendingPrincipalAngles_monotone (V W : finiteGrassmannian 𝕜 r N) :
    Monotone (ascendingPrincipalAngles V W) := fun _ _ _ ↦
  V.toEuclidean.principalAngles_antitone W.toEuclidean (by omega)

/-- Every ascending principal angle is nonnegative. -/
theorem ascendingPrincipalAngles_nonneg (V W : finiteGrassmannian 𝕜 r N) (i : Fin r) :
    0 ≤ ascendingPrincipalAngles V W i :=
  V.toEuclidean.principalAngles_nonneg W.toEuclidean _

/-- Every ascending principal angle is at most `π / 2`. -/
theorem ascendingPrincipalAngles_le_pi_div_two (V W : finiteGrassmannian 𝕜 r N) (i : Fin r) :
    ascendingPrincipalAngles V W i ≤ Real.pi / 2 :=
  V.toEuclidean.principalAngles_le_pi_div_two W.toEuclidean _

/-- Every ascending principal angle belongs to `Set.Icc 0 (Real.pi / 2)`. -/
theorem ascendingPrincipalAngles_mem_Icc (V W : finiteGrassmannian 𝕜 r N) (i : Fin r) :
    ascendingPrincipalAngles V W i ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨ascendingPrincipalAngles_nonneg V W i, ascendingPrincipalAngles_le_pi_div_two V W i⟩

/-- The ascending principal angles from any plane `V` to itself vanish. -/
@[simp] theorem ascendingPrincipalAngles_self (V : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles V V = 0 := by ext; simp

/-- Equality of `ascendingPrincipalAngles` is equivalent to equality of the full `Finsupp`
`principalAngles`. -/
theorem ascendingPrincipalAngles_eq_iff_principalAngles_eq
    {V W V' W' : finiteGrassmannian 𝕜 r N} :
    ascendingPrincipalAngles V W = ascendingPrincipalAngles V' W' ↔
      V.toEuclidean.principalAngles W.toEuclidean =
        V'.toEuclidean.principalAngles W'.toEuclidean := by
  refine ⟨fun h ↦ Finsupp.ext fun k ↦ ?_, fun h ↦ funext fun i ↦ by simp [h]⟩
  by_cases hk : k < r
  · simpa only [ascendingPrincipalAngles_apply, show r - 1 - (r - 1 - k) = k by omega] using
      congrFun h ⟨r - 1 - k, by omega⟩
  · rw [V.toEuclidean.principalAngles_of_finrank_le W.toEuclidean
        (by rw [finrank_toEuclidean]; omega),
      V'.toEuclidean.principalAngles_of_finrank_le W'.toEuclidean
        (by rw [finrank_toEuclidean]; omega)]

/-- `ascendingPrincipalAngles V W = 0` if and only if `V = W`. -/
theorem ascendingPrincipalAngles_eq_zero_iff {V W : finiteGrassmannian 𝕜 r N} :
    ascendingPrincipalAngles V W = 0 ↔ V = W := by
  rw [← ascendingPrincipalAngles_self W, ascendingPrincipalAngles_eq_iff_principalAngles_eq,
    Submodule.principalAngles_self, Submodule.principalAngles_eq_zero_iff]
  refine ⟨fun hle ↦ toEuclidean_injective ?_, fun h ↦ by subst h; exact le_rfl⟩
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)

/-- Symmetry of `ascendingPrincipalAngles` in `(V, W)`. -/
theorem ascendingPrincipalAngles_comm (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles V W = ascendingPrincipalAngles W V := by
  ext i
  simp [V.toEuclidean.principalAngles_comm W.toEuclidean
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)]

/-- Every Euclidean linear isometry preserves `ascendingPrincipalAngles`. -/
theorem ascendingPrincipalAngles_mapLinearIsometry
    (L : EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles (mapLinearIsometry L V) (mapLinearIsometry L W) =
      ascendingPrincipalAngles V W := by
  ext i; simp [Submodule.principalAngles_map_linearIsometry]

/-- Every Euclidean linear isometric equivalence preserves `ascendingPrincipalAngles`. -/
theorem ascendingPrincipalAngles_mapLinearIsometryEquiv
    (L : EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin M))
    (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles (mapLinearIsometryEquiv L V) (mapLinearIsometryEquiv L W) =
      ascendingPrincipalAngles V W := by
  rw [mapLinearIsometryEquiv_apply, mapLinearIsometryEquiv_apply,
    ascendingPrincipalAngles_mapLinearIsometry]

/-- Diagonal invariance of `ascendingPrincipalAngles` under `Matrix.unitaryGroup (Fin N) 𝕜`. -/
theorem ascendingPrincipalAngles_unitaryGroup_smul (Q : Matrix.unitaryGroup (Fin N) 𝕜)
    (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles (Q • V) (Q • W) = ascendingPrincipalAngles V W := by
  rw [← mapLinearIsometryEquiv_unitary, ← mapLinearIsometryEquiv_unitary,
    ascendingPrincipalAngles_mapLinearIsometryEquiv]

/-- Zero-padding coordinate `ambientInclusion` preserves `ascendingPrincipalAngles`. -/
theorem ascendingPrincipalAngles_ambientInclusion (h : N ≤ M)
    (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles (ambientInclusion h V) (ambientInclusion h W) =
      ascendingPrincipalAngles V W := by
  rw [ambientInclusion_eq_mapLinearIsometry, ambientInclusion_eq_mapLinearIsometry,
    ascendingPrincipalAngles_mapLinearIsometry]

/-- One-step `ambientStabilization` preserves `ascendingPrincipalAngles`. -/
theorem ascendingPrincipalAngles_ambientStabilization (V W : finiteGrassmannian 𝕜 r N) :
    ascendingPrincipalAngles (ambientStabilization V) (ambientStabilization W) =
      ascendingPrincipalAngles V W := by
  rw [← ambientInclusion_succ, ← ambientInclusion_succ, ascendingPrincipalAngles_ambientInclusion]

/-- The cosine of the `i`-th ascending principal angle equals the `i`-th principal cosine
`V.toEuclidean.principalCosines W.toEuclidean i.1`. -/
theorem cos_ascendingPrincipalAngles (V W : finiteGrassmannian 𝕜 r N) (i : Fin r) :
    Real.cos (ascendingPrincipalAngles V W i) =
      V.toEuclidean.principalCosines W.toEuclidean i.val := by
  have hfin : finrank 𝕜 V.toEuclidean = r := finrank_toEuclidean V
  have hi : (i : ℕ) < finrank 𝕜 V.toEuclidean := by rw [hfin]; exact i.isLt
  simpa only [ascendingPrincipalAngles_apply, hfin] using
    V.toEuclidean.cos_principalAngles_sub W.toEuclidean hi

/-- Direct `arccos` formula without index reversal: `ascendingPrincipalAngles V W i` equals
`Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i.1)`. -/
theorem ascendingPrincipalAngles_eq_arccos_principalCosines (V W : finiteGrassmannian 𝕜 r N)
    (i : Fin r) :
    ascendingPrincipalAngles V W i =
      Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i.val) := by
  have hfin : finrank 𝕜 V.toEuclidean = r := finrank_toEuclidean V
  have hi : (i : ℕ) < finrank 𝕜 V.toEuclidean := by rw [hfin]; exact i.isLt
  simpa only [ascendingPrincipalAngles_apply, hfin] using
    V.toEuclidean.principalAngles_sub_eq_arccos_principalCosines W.toEuclidean hi

/-- For `0 < r`, the sine of the largest ascending principal angle `θ_{r - 1}` equals the Kato
projection gap `gapDist V W`. -/
theorem sin_ascendingPrincipalAngles_sub_one (hr : 0 < r) (V W : finiteGrassmannian 𝕜 r N) :
    Real.sin (ascendingPrincipalAngles V W ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) = gapDist V W := by
  rw [ascendingPrincipalAngles_apply, show r - 1 - (r - 1) = 0 by omega,
    Submodule.sin_principalAngles, Submodule.principalSines_zero, gapDist_eq_directedProjectionGap]

/-- On `finiteGrassmannian 𝕜 (r + 1) N`, `Real.sin (ascendingPrincipalAngles V W (Fin.last r))`
equals `gapDist V W`. -/
theorem sin_ascendingPrincipalAngles_last (V W : finiteGrassmannian 𝕜 (r + 1) N) :
    Real.sin (ascendingPrincipalAngles V W (Fin.last r)) = gapDist V W :=
  sin_ascendingPrincipalAngles_sub_one (Nat.succ_pos r) V W

/-- Squared chordal distance in terms of ascending principal angles:
`chordalDist V W ^ 2 = ∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i) ^ 2`. -/
theorem sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles (V W : finiteGrassmannian 𝕜 r N) :
    chordalDist V W ^ 2 = ∑ i : Fin r, Real.sin (ascendingPrincipalAngles V W i) ^ 2 := by
  rw [sq_chordalDist_eq_sum_sq_principalSines]
  have hsupp : (V.toEuclidean.principalSines W.toEuclidean).support ⊆ Finset.range r := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    exact Finsupp.mem_support_iff.1 hk
      (V.toEuclidean.principalSines_of_finrank_le W.toEuclidean
        (by rw [finrank_toEuclidean]; exact not_lt.1 hge))
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp),
    ← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (Fin.revPerm : Fin r ≃ Fin r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ascendingPrincipalAngles_apply, Submodule.sin_principalAngles]
  congr 2
  rw [Fin.revPerm_apply, Fin.val_rev]
  omega

end AscendingPrincipalAngles

section OrbitAndYeLim

variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}

/-- **Diagonal `U(N)` Two-Subspace Orbit Theorem** (in terms of `Submodule.principalAngles`):
two pairs `(V, W)` and `(V', W')` in `finiteGrassmannian 𝕜 r N` lie in the same diagonal
`Matrix.unitaryGroup (Fin N) 𝕜`-orbit if and only if their Euclidean principal angles agree. -/
theorem exists_unitaryGroup_smul_eq_iff_principalAngles_eq
    {V W V' W' : finiteGrassmannian 𝕜 r N} :
    (∃ Q : Matrix.unitaryGroup (Fin N) 𝕜, Q • V = V' ∧ Q • W = W') ↔
      V.toEuclidean.principalAngles W.toEuclidean =
        V'.toEuclidean.principalAngles W'.toEuclidean := by
  rw [← Submodule.exists_linearIsometryEquiv_map_eq_iff_principalAngles_eq
    ((finrank_toEuclidean V).trans (finrank_toEuclidean W).symm)
    ((finrank_toEuclidean V').trans (finrank_toEuclidean W').symm)
    ((finrank_toEuclidean V).trans (finrank_toEuclidean V').symm)]
  have hmap (Q : Matrix.unitaryGroup (Fin N) 𝕜) (U : finiteGrassmannian 𝕜 r N) :
      (Q • U).toEuclidean =
        U.toEuclidean.map (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).toLinearMap := by
    rw [← mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_apply,
      toEuclidean_mapLinearIsometry]
    rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, rfl, rfl⟩
    exact ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv Q, (hmap Q V).symm, (hmap Q W).symm⟩
  · rintro ⟨L, hV, hW⟩
    obtain ⟨Q, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective L
    exact ⟨Q, toEuclidean_injective ((hmap Q V).trans hV),
      toEuclidean_injective ((hmap Q W).trans hW)⟩

/-- **Diagonal `U(N)` Two-Subspace Orbit Theorem** (in terms of `ascendingPrincipalAngles`):
two pairs `(V, W)` and `(V', W')` in `finiteGrassmannian 𝕜 r N` lie in the same diagonal
`Matrix.unitaryGroup (Fin N) 𝕜`-orbit if and only if their ascending principal angles agree. -/
theorem exists_unitaryGroup_smul_eq_iff_ascendingPrincipalAngles_eq
    {V W V' W' : finiteGrassmannian 𝕜 r N} :
    (∃ Q : Matrix.unitaryGroup (Fin N) 𝕜, Q • V = V' ∧ Q • W = W') ↔
      ascendingPrincipalAngles V W = ascendingPrincipalAngles V' W' := by
  rw [exists_unitaryGroup_smul_eq_iff_principalAngles_eq,
    ascendingPrincipalAngles_eq_iff_principalAngles_eq]

/-- **Diagonal `O(N)` Two-Subspace Orbit Theorem** on `finiteGrassmannian ℝ r N` (in terms of
`Submodule.principalAngles`). -/
theorem exists_orthogonalGroup_smul_eq_iff_principalAngles_eq
    {V W V' W' : finiteGrassmannian ℝ r N} :
    (∃ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q • V = V' ∧ Q • W = W') ↔
      V.toEuclidean.principalAngles W.toEuclidean =
        V'.toEuclidean.principalAngles W'.toEuclidean :=
  exists_unitaryGroup_smul_eq_iff_principalAngles_eq

/-- **Diagonal `O(N)` Two-Subspace Orbit Theorem** on `finiteGrassmannian ℝ r N` (in terms of
`ascendingPrincipalAngles`). -/
theorem exists_orthogonalGroup_smul_eq_iff_ascendingPrincipalAngles_eq
    {V W V' W' : finiteGrassmannian ℝ r N} :
    (∃ Q : Matrix.orthogonalGroup (Fin N) ℝ, Q • V = V' ∧ Q • W = W') ↔
      ascendingPrincipalAngles V W = ascendingPrincipalAngles V' W' :=
  exists_unitaryGroup_smul_eq_iff_ascendingPrincipalAngles_eq

/-- **Ye–Lim Factorization Theorem** (`[YeLim2016, Theorem 2]`): every diagonally
`Matrix.unitaryGroup (Fin N) 𝕜`-invariant function
`d : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N → α` into a nonempty type `α` factors
through `ascendingPrincipalAngles`. -/
theorem exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant
    {α : Type*} [Nonempty α] (d : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N → α)
    (hd : ∀ (Q : Matrix.unitaryGroup (Fin N) 𝕜) (V W : finiteGrassmannian 𝕜 r N),
      d (Q • V) (Q • W) = d V W) :
    ∃ f : (Fin r → ℝ) → α, ∀ V W : finiteGrassmannian 𝕜 r N,
      d V W = f (ascendingPrincipalAngles V W) := by
  classical
  let a₀ : α := Classical.arbitrary α
  let f : (Fin r → ℝ) → α := fun θ ↦
    if h : ∃ p : finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N,
        ascendingPrincipalAngles p.1 p.2 = θ then
      d (Classical.choose h).1 (Classical.choose h).2
    else a₀
  refine ⟨f, fun V W ↦ ?_⟩
  have hex : ∃ p : finiteGrassmannian 𝕜 r N × finiteGrassmannian 𝕜 r N,
      ascendingPrincipalAngles p.1 p.2 = ascendingPrincipalAngles V W := ⟨(V, W), rfl⟩
  simp only [f, hex, ↓reduceDIte]
  obtain ⟨Q, hQV, hQW⟩ :=
    exists_unitaryGroup_smul_eq_iff_ascendingPrincipalAngles_eq.2 (Classical.choose_spec hex)
  have h1 := hd Q (Classical.choose hex).1 (Classical.choose hex).2
  rwa [hQV, hQW] at h1

/-- **Ye–Lim Factorization Theorem** under `r ≤ N` (for an arbitrary, possibly a priori unpopulated
target type `α`): since `finiteGrassmannian 𝕜 r N` is nonempty when `r ≤ N`, every diagonally
`U(N)`-invariant `d` factors through `ascendingPrincipalAngles`. -/
theorem exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant_of_le
    {α : Type*} (hr : r ≤ N) (d : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N → α)
    (hd : ∀ (Q : Matrix.unitaryGroup (Fin N) 𝕜) (V W : finiteGrassmannian 𝕜 r N),
      d (Q • V) (Q • W) = d V W) :
    ∃ f : (Fin r → ℝ) → α, ∀ V W : finiteGrassmannian 𝕜 r N,
      d V W = f (ascendingPrincipalAngles V W) := by
  have : Nonempty α := ⟨d (basePlane 𝕜 hr) (basePlane 𝕜 hr)⟩
  exact exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant d hd

/-- Real `O(N)` specialization of **Ye–Lim's Theorem**: every diagonally
`Matrix.orthogonalGroup (Fin N) ℝ`-invariant function on `finiteGrassmannian ℝ r N` into a nonempty
type `α` factors through `ascendingPrincipalAngles`. -/
theorem exists_eq_comp_ascendingPrincipalAngles_of_orthogonalGroup_invariant
    {α : Type*} [Nonempty α] (d : finiteGrassmannian ℝ r N → finiteGrassmannian ℝ r N → α)
    (hd : ∀ (Q : Matrix.orthogonalGroup (Fin N) ℝ) (V W : finiteGrassmannian ℝ r N),
      d (Q • V) (Q • W) = d V W) :
    ∃ f : (Fin r → ℝ) → α, ∀ V W : finiteGrassmannian ℝ r N,
      d V W = f (ascendingPrincipalAngles V W) :=
  exists_eq_comp_ascendingPrincipalAngles_of_unitaryGroup_invariant d hd

end OrbitAndYeLim

end TauCeti.finiteGrassmannian

/-! ### 3. Qiu–Davison Two-Sided Projection-Gap Bounds for Operator & Matrix Graph Subspaces -/

namespace ContinuousLinearMap

section GraphSubmodule

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]

/-- The closed `L²`-graph submodule `Γ(F) = {z | z.ofLp.2 = F z.ofLp.1}` of a continuous linear
operator `F : E₁ →L[𝕜] E₂` inside `WithLp 2 (E₁ × E₂)`. -/
def graphSubmodule (F : E₁ →L[𝕜] E₂) : Submodule 𝕜 (WithLp 2 (E₁ × E₂)) where
  carrier := {z | (WithLp.ofLp z).2 = F (WithLp.ofLp z).1}
  add_mem' {a b} ha hb := by
    have ha' : a.snd = F a.fst := ha
    have hb' : b.snd = F b.fst := hb
    change (a + b).snd = F (a + b).fst
    simp [ha', hb']
  zero_mem' := by
    change (0 : WithLp 2 (E₁ × E₂)).snd = F (0 : WithLp 2 (E₁ × E₂)).fst
    simp
  smul_mem' c {a} ha := by
    have ha' : a.snd = F a.fst := ha
    change (c • a).snd = F (c • a).fst
    simp [ha']

/-- Definitional carrier formula for `F.graphSubmodule`. -/
theorem graphSubmodule_def (F : E₁ →L[𝕜] E₂) :
    (F.graphSubmodule : Set (WithLp 2 (E₁ × E₂))) =
      {z | (WithLp.ofLp z).2 = F (WithLp.ofLp z).1} := (rfl)

/-- Membership criterion `z ∈ F.graphSubmodule ↔ (WithLp.ofLp z).2 = F (WithLp.ofLp z).1`. -/
@[simp, grind =] theorem mem_graphSubmodule_iff (F : E₁ →L[𝕜] E₂)
    {z : WithLp 2 (E₁ × E₂)} :
    z ∈ F.graphSubmodule ↔ (WithLp.ofLp z).2 = F (WithLp.ofLp z).1 := (Iff.rfl)

/-- For every `x : E₁`, `WithLp.toLp 2 (x, F x)` belongs to `F.graphSubmodule`. -/
theorem toLp_mem_graphSubmodule (F : E₁ →L[𝕜] E₂) (x : E₁) :
    WithLp.toLp 2 (x, F x) ∈ F.graphSubmodule := (rfl)

/-- `F.graphSubmodule` is a closed subset of `WithLp 2 (E₁ × E₂)`. -/
theorem isClosed_graphSubmodule (F : E₁ →L[𝕜] E₂) :
    IsClosed (F.graphSubmodule : Set (WithLp 2 (E₁ × E₂))) :=
  isClosed_eq (WithLp.sndL 2 𝕜 E₁ E₂).continuous (F.comp (WithLp.fstL 2 𝕜 E₁ E₂)).continuous

private def inlL2 : E₁ →L[𝕜] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl 𝕜 E₁ E₂

private def inrL2 : E₂ →L[𝕜] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr 𝕜 E₁ E₂

/-- When the domain `E₁` is complete, `F.graphSubmodule` is a `CompleteSpace` (and hence admits an
orthogonal projection in `WithLp 2 (E₁ × E₂)`). -/
instance instCompleteSpaceGraphSubmodule [CompleteSpace E₁] (F : E₁ →L[𝕜] E₂) :
    CompleteSpace F.graphSubmodule := by
  let Φ : E₁ →L[𝕜] WithLp 2 (E₁ × E₂) := inlL2 + inrL2 ∘L F
  have hΦx (x : E₁) : Φ x = WithLp.toLp 2 (x, F x) :=
    WithLp.ofLp_injective 2 <| Prod.ext (add_zero x) (zero_add (F x))
  have hanti : AntilipschitzWith 1 Φ :=
    AddMonoidHomClass.antilipschitz_of_bound Φ fun x ↦ by
      rw [NNReal.coe_one, one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg x) (norm_nonneg (Φ x)) two_ne_zero).1 ?_
      rw [hΦx, WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hrange : Set.range Φ = (F.graphSubmodule : Set (WithLp 2 (E₁ × E₂))) := by
    ext z
    simp only [Set.mem_range, SetLike.mem_coe, mem_graphSubmodule_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hz ↦ ⟨(WithLp.ofLp z).1, ?_⟩⟩
    · rw [← hx, hΦx]
    · rw [hΦx]
      exact WithLp.ofLp_injective 2 <| Prod.ext rfl hz.symm
  exact (hrange ▸ hanti.isComplete_range Φ.uniformContinuous).completeSpace_coe

section CompleteDomain

variable [CompleteSpace E₁]

private theorem directedProjectionGap_graphSubmodule_le (F G : E₁ →L[𝕜] E₂) :
    F.graphSubmodule.directedProjectionGap G.graphSubmodule ≤ ‖F - G‖ := by
  refine (Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg (F - G))).2 fun v hv ↦ ?_
  set x : E₁ := (WithLp.ofLp v).1
  have hv_eq : v = WithLp.toLp 2 (x, F x) :=
    WithLp.ofLp_injective 2 <| Prod.ext rfl (mem_graphSubmodule_iff F |>.1 hv)
  let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, G x)
  have hw_proj : G.graphSubmoduleᗮ.starProjection w = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff G.graphSubmoduleᗮ).2
      (G.graphSubmodule.le_orthogonal_orthogonal (G.toLp_mem_graphSubmodule x))
  have hvw_norm : ‖v - w‖ = ‖(F - G) x‖ := by
    have hdiff : v - w = WithLp.toLp 2 ((0 : E₁), (F - G) x) :=
      WithLp.ofLp_injective 2 <| Prod.ext (by simp [hv_eq, w]) (by simp [hv_eq, w])
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hx_le : ‖x‖ ≤ ‖v‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg x) (norm_nonneg v) two_ne_zero).1 ?_
    rw [hv_eq, WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc ‖G.graphSubmoduleᗮ.starProjection v‖
      = ‖G.graphSubmoduleᗮ.starProjection (v - w)‖ := by rw [map_sub, hw_proj, sub_zero]
    _ ≤ ‖v - w‖ := G.graphSubmoduleᗮ.norm_starProjection_apply_le (v - w)
    _ = ‖(F - G) x‖ := hvw_norm
    _ ≤ ‖F - G‖ * ‖x‖ := le_opNorm (F - G) x
    _ ≤ ‖F - G‖ * ‖v‖ := by gcongr

/-- **Qiu–Davison Upper Graph-Gap Bound** (`[QiuDavison1992, Prop. 7]`):
`F.graphSubmodule.projectionGap G.graphSubmodule ≤ ‖F - G‖`. -/
theorem projectionGap_graphSubmodule_le (F G : E₁ →L[𝕜] E₂) :
    F.graphSubmodule.projectionGap G.graphSubmodule ≤ ‖F - G‖ := by
  rw [Submodule.projectionGap_eq_max]
  exact max_le (directedProjectionGap_graphSubmodule_le F G)
    (norm_sub_rev G F ▸ directedProjectionGap_graphSubmodule_le G F)

/-- **Qiu–Davison Lower Graph-Gap Bound** (`[QiuDavison1992, Prop. 7]`):
`‖F - G‖ / (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) ≤ F.graphSubmodule.projectionGap G.graphSubmodule`. -/
theorem div_sqrt_le_projectionGap_graphSubmodule (F G : E₁ →L[𝕜] E₂) :
    ‖F - G‖ / (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) ≤
      F.graphSubmodule.projectionGap G.graphSubmodule := by
  have hFpos : 0 < √(1 + ‖F‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hGpos : 0 < √(1 + ‖G‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hgap_nn : 0 ≤ F.graphSubmodule.projectionGap G.graphSubmodule :=
    Submodule.projectionGap_nonneg _ _
  rw [div_le_iff₀ (mul_pos hFpos hGpos)]
  refine (F - G).opNorm_le_bound (mul_nonneg hgap_nn (mul_pos hFpos hGpos).le) fun x ↦ ?_
  let v : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, F x)
  let w : WithLp 2 (E₁ × E₂) := G.graphSubmodule.starProjection v
  have hwG : w ∈ G.graphSubmodule := G.graphSubmodule.starProjection_apply_mem v
  set z : E₁ := w.fst
  have hw_snd : w.snd = G z := (mem_graphSubmodule_iff G).1 hwG
  have hv_le : ‖v‖ ≤ √(1 + ‖F‖ ^ 2) * ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [v, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [mul_self_le_mul_self (norm_nonneg _) (le_opNorm F x)]
  have hvw_le : ‖v - w‖ ≤ F.graphSubmodule.projectionGap G.graphSubmodule * ‖v‖ := by
    have horth : v - w = G.graphSubmoduleᗮ.starProjection v :=
      (Submodule.starProjection_orthogonal_val (K := G.graphSubmodule) v).symm
    rw [horth]
    exact ((Submodule.directedProjectionGap_le_iff _ _
      (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl v
        (F.toLp_mem_graphSubmodule x)).trans
      (mul_le_mul_of_nonneg_right (Submodule.directedProjectionGap_le_projectionGap _ _)
        (norm_nonneg v))
  set u : E₁ := x - z
  have hy_tri : ‖(F - G) x‖ ≤ ‖F x - G z‖ + ‖G‖ * ‖u‖ := by
    rw [show (F - G) x = (F x - G z) - G u by simp only [sub_apply, u, map_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right (le_opNorm G u) _)
  have hy_le : ‖(F - G) x‖ ≤ √(1 + ‖G‖ ^ 2) * ‖v - w‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hdiff_sq : ‖v - w‖ ^ 2 = ‖u‖ ^ 2 + ‖F x - G z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v, z, hw_snd, u]
    rw [hdiff_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hy_tri 2, sq_nonneg (‖G‖ * ‖F x - G z‖ - ‖u‖)]
  calc ‖(F - G) x‖
      ≤ √(1 + ‖G‖ ^ 2) * ‖v - w‖ := hy_le
    _ ≤ √(1 + ‖G‖ ^ 2) * (F.graphSubmodule.projectionGap G.graphSubmodule * ‖v‖) := by gcongr
    _ ≤ √(1 + ‖G‖ ^ 2) *
          (F.graphSubmodule.projectionGap G.graphSubmodule * (√(1 + ‖F‖ ^ 2) * ‖x‖)) := by gcongr
    _ = F.graphSubmodule.projectionGap G.graphSubmodule *
          (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) * ‖x‖ := by ring

/-- Exact formula for the projection gap between `F.graphSubmodule` and the zero graph
`(0 : E₁ →L[𝕜] E₂).graphSubmodule`:
`F.graphSubmodule.projectionGap (0 : E₁ →L[𝕜] E₂).graphSubmodule = ‖F‖ / √(1 + ‖F‖ ^ 2)`. -/
theorem projectionGap_graphSubmodule_zero (F : E₁ →L[𝕜] E₂) :
    F.graphSubmodule.projectionGap (0 : E₁ →L[𝕜] E₂).graphSubmodule =
      ‖F‖ / √(1 + ‖F‖ ^ 2) := by
  let U₀ : Submodule 𝕜 (WithLp 2 (E₁ × E₂)) := (0 : E₁ →L[𝕜] E₂).graphSubmodule
  let X : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) :=
    inrL2 ∘L F ∘L WithLp.fstL 2 𝕜 E₁ E₂
  have hX_apply (z : WithLp 2 (E₁ × E₂)) : X z = WithLp.toLp 2 (0, F z.fst) := rfl
  have hU₀_orth (z : WithLp 2 (E₁ × E₂)) : z ∈ U₀ᗮ ↔ z.fst = 0 := by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hz ↦ (inner_self_eq_zero (𝕜 := 𝕜)).1 ?_, fun hz w hw ↦ ?_⟩
    · simpa using hz _ (show WithLp.toLp 2 (z.fst, (0 : E₂)) ∈ U₀ by simp [U₀])
    · have hw2 : w.snd = 0 := by simpa [U₀] using hw
      change ⟪w.fst, z.fst⟫_𝕜 + ⟪w.snd, z.snd⟫_𝕜 = 0; simp [hz, hw2]
  have hAng : U₀.IsAngularOperator X :=
    Submodule.isAngularOperator_iff.2 ⟨fun z hz ↦ by simp [hX_apply, (hU₀_orth z).1 hz],
      fun z ↦ (hU₀_orth _).2 (by simp [hX_apply])⟩
  have hgraph : U₀.graphSubspace X = F.graphSubmodule := by
    ext z; rw [Submodule.mem_graphSubspace, mem_graphSubmodule_iff]
    refine ⟨?_, fun hz ↦ ⟨WithLp.toLp 2 (z.fst, 0), by simp [U₀], ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      have hu2 : u.snd = 0 := by simpa [U₀] using hu
      change (u + X u).snd = F (u + X u).fst; simp [hX_apply, hu2]
    · have hz' : z.snd = F z.fst := hz
      exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [hX_apply]) (by simp [hX_apply, hz'])
  have hXnorm : ‖X‖ = ‖F‖ := by
    refine le_antisymm (X.opNorm_le_bound (norm_nonneg F) fun z ↦ ?_)
      (F.opNorm_le_bound (norm_nonneg X) fun x ↦ ?_)
    · have hXz : ‖X z‖ = ‖F z.fst‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp [hX_apply]
      have hz1 : ‖z.fst‖ ≤ ‖z‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
        two_ne_zero).1 (by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
      exact hXz.trans_le ((le_opNorm F _).trans (by gcongr))
    · have hFx : ‖F x‖ = ‖X (WithLp.toLp 2 (x, 0))‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2 (X (WithLp.toLp 2 (x, 0)))]; simp [hX_apply]
      have hx_norm : ‖(WithLp.toLp 2 (x, (0 : E₂)) : WithLp 2 (E₁ × E₂))‖ = ‖x‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [hFx]; simpa [hx_norm] using le_opNorm X (WithLp.toLp 2 (x, 0))
  have : CompleteSpace (U₀.graphSubspace X) := hAng.completeSpace_graphSubspace
  have hcongr {A B : Submodule 𝕜 (WithLp 2 (E₁ × E₂))}
      [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (hAB : A = B) :
      U₀.projectionGap A = B.projectionGap U₀ := by
    subst hAB; exact Submodule.projectionGap_comm U₀ A
  rw [← hcongr hgraph, hAng.projectionGap_graphSubspace, hXnorm]

end CompleteDomain

end GraphSubmodule

end ContinuousLinearMap

/-! ### 4. Finite-Dimensional Matrix Block-Column and Grassmannian Graph Corollaries -/

section MatrixAndGrassmannianGraph

private def prodEuclideanEquivSum (𝕜 : Type*) [RCLike 𝕜] (ι κ : Type*) [Fintype ι] [Fintype κ] :
    WithLp 2 (EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 κ) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (ι ⊕ κ) where
  toFun z := WithLp.toLp 2 (Sum.elim (WithLp.ofLp z).1.ofLp (WithLp.ofLp z).2.ofLp)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i)), WithLp.toLp 2 (fun j ↦ w.ofLp (Sum.inr j)))
  map_add' a b := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  map_smul' c a := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  left_inv z := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  right_inv w := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl

private theorem projectionGap_congr {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {U₁ U₂ V₁ V₂ : Submodule 𝕜 H}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.projectionGap V₁ = U₂.projectionGap V₂ := by
  subst hU; subst hV; rfl

private theorem projectionGap_map_linearIsometryEquiv {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (L : H₁ ≃ₗᵢ[𝕜] H₂) (U V : Submodule 𝕜 H₁)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    (U.map L.toLinearMap).projectionGap (V.map L.toLinearMap) = U.projectionGap V := by
  rw [Submodule.projectionGap_def, Submodule.projectionGap_def]
  set P := U.starProjection - V.starProjection
  set Q := (U.map L.toLinearMap).starProjection - (V.map L.toLinearMap).starProjection
  have hQL (x : H₁) : Q (L x) = L (P x) := by
    simp only [P, Q, sub_apply, map_sub, Submodule.starProjection_map_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine le_antisymm (Q.opNorm_le_bound (norm_nonneg P) fun y ↦ ?_)
    (P.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_)
  · obtain ⟨x, rfl⟩ := L.surjective y
    rw [hQL, L.norm_map]
    simpa only [L.norm_map] using P.le_opNorm x
  · rw [← L.norm_map (P x), ← hQL]
    simpa only [L.norm_map] using Q.le_opNorm (L x)

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {k p : ℕ}

private theorem map_prodEuclideanEquivSum_graphSubmodule (F : Matrix (Fin p) (Fin k) 𝕜) :
    (((Matrix.toEuclideanLin F).toContinuousLinearMap).graphSubmodule).map
        (prodEuclideanEquivSum 𝕜 (Fin k) (Fin p)).toLinearMap =
      LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) F)) := by
  ext w
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(WithLp.ofLp z).1, WithLp.ofLp_injective 2 <| funext fun s ↦ ?_⟩
    cases s with
    | inl i =>
      change (1 *ᵥ (WithLp.ofLp z).1.ofLp) i = (WithLp.ofLp z).1.ofLp i
      rw [Matrix.one_mulVec]
    | inr j =>
      have hz2 := (ContinuousLinearMap.mem_graphSubmodule_iff _).1 hz
      exact (congrFun (congrArg WithLp.ofLp hz2) j).symm
  · rintro ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 (x, (Matrix.toEuclideanLin F).toContinuousLinearMap x),
      ContinuousLinearMap.toLp_mem_graphSubmodule _ x,
      WithLp.ofLp_injective 2 <| funext fun s ↦ ?_⟩
    cases s with
    | inl i =>
      change x.ofLp i = (1 *ᵥ x.ofLp) i
      rw [Matrix.one_mulVec]
    | inr j => rfl

/-- **Qiu–Davison Upper Bound for Matrix Block-Column Ranges**: for
`F, G : Matrix (Fin p) (Fin k) 𝕜` equipped with the `ℓ²` operator norm, the Euclidean ranges of
`fromRows 1 F` and `fromRows 1 G` in `EuclideanSpace 𝕜 (Fin k ⊕ Fin p)` satisfy
`projectionGap ≤ ‖F - G‖`. -/
theorem projectionGap_range_toEuclideanLin_fromRows_one_le (F G : Matrix (Fin p) (Fin k) 𝕜) :
    (LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) F))).projectionGap
      (LinearMap.range
        (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) G))) ≤
      ‖F - G‖ := by
  rw [projectionGap_congr (map_prodEuclideanEquivSum_graphSubmodule F).symm
      (map_prodEuclideanEquivSum_graphSubmodule G).symm,
    projectionGap_map_linearIsometryEquiv]
  simpa only [map_sub, Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
    ContinuousLinearMap.projectionGap_graphSubmodule_le
      (Matrix.toEuclideanLin F).toContinuousLinearMap
      (Matrix.toEuclideanLin G).toContinuousLinearMap

/-- **Qiu–Davison Lower Bound for Matrix Block-Column Ranges**: for
`F, G : Matrix (Fin p) (Fin k) 𝕜` equipped with the `ℓ²` operator norm,
`‖F - G‖ / (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) ≤ projectionGap`. -/
theorem div_sqrt_le_projectionGap_range_toEuclideanLin_fromRows_one
    (F G : Matrix (Fin p) (Fin k) 𝕜) :
    ‖F - G‖ / (√(1 + ‖F‖ ^ 2) * √(1 + ‖G‖ ^ 2)) ≤
      (LinearMap.range
          (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) F))).projectionGap
        (LinearMap.range
          (Matrix.toEuclideanLin (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) G))) := by
  rw [projectionGap_congr (map_prodEuclideanEquivSum_graphSubmodule F).symm
      (map_prodEuclideanEquivSum_graphSubmodule G).symm,
    projectionGap_map_linearIsometryEquiv]
  simpa only [map_sub, Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
    ContinuousLinearMap.div_sqrt_le_projectionGap_graphSubmodule
      (Matrix.toEuclideanLin F).toContinuousLinearMap
      (Matrix.toEuclideanLin G).toContinuousLinearMap

end Matrix

namespace TauCeti.finiteGrassmannian

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {r q : ℕ}

private theorem l2_opNorm_le_one_of_conjTranspose_mul_self {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) 𝕜} (hM : Mᴴ * M = 1) : ‖M‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg M) zero_le_one).1 <| by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hM, one_pow]
    exact Matrix.l2_opNorm_one_le

/-- Orthonormal-frame projector-difference formula in the `ℓ²` operator norm:
`gapDist (ofOrthonormalCols U₁ hU₁) (ofOrthonormalCols W₁ hW₁) = ‖U₁ * U₁ᴴ - W₁ * W₁ᴴ‖`. -/
theorem gapDist_ofOrthonormalCols_eq_l2_opNorm_proj_sub {N : ℕ}
    {U₁ W₁ : Matrix (Fin N) (Fin r) 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) (hW₁ : W₁ᴴ * W₁ = 1) :
    gapDist (ofOrthonormalCols U₁ hU₁) (ofOrthonormalCols W₁ hW₁) = ‖U₁ * U₁ᴴ - W₁ * W₁ᴴ‖ := by
  rw [gapDist_eq_norm_sub, starProjectionMap_ofOrthonormalCols U₁ hU₁,
    starProjectionMap_ofOrthonormalCols W₁ hW₁, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]

/-- Complementary orthonormal-frame cross-Gram formula in the `ℓ²` operator norm: if `U₁` has
orthonormal columns spanning `V` and `W₂` has orthonormal columns spanning `Wᗮ`, then
`gapDist V W = ‖W₂ᴴ * U₁‖`. -/
theorem gapDist_eq_l2_opNorm_conjTranspose_mul {N : ℕ} {V W : finiteGrassmannian 𝕜 r N}
    {U₁ : Matrix (Fin N) (Fin r) 𝕜} {W₂ : Matrix (Fin N) (Fin q) 𝕜}
    (hU₁ : U₁ᴴ * U₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    (hV : ofOrthonormalCols U₁ hU₁ = V)
    (hW₂_orth : (ofOrthonormalCols W₂ hW₂).toEuclidean = W.toEuclideanᗮ) :
    gapDist V W = ‖W₂ᴴ * U₁‖ := by
  have hPW : starProjectionMap W.orthogonal = Matrix.toEuclideanCLM (𝕜 := 𝕜) (W₂ * W₂ᴴ) := by
    have hsp {A B : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N))}
        [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (h : A = B) :
        A.starProjection = B.starProjection := by subst h; rfl
    exact (starProjectionMap_def W.orthogonal).trans
      ((hsp ((toEuclidean_orthogonal W).trans hW₂_orth.symm)).trans
        ((starProjectionMap_def (ofOrthonormalCols W₂ hW₂)).symm.trans
          (starProjectionMap_ofOrthonormalCols W₂ hW₂)))
  rw [gapDist_eq_norm_comp_orthogonal, hPW, ← hV, starProjectionMap_ofOrthonormalCols U₁ hU₁,
    ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.l2_opNorm_toEuclideanCLM]
  have hUn : ‖U₁‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hU₁
  have hWn : ‖W₂‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self hW₂
  refine le_antisymm ?_ ?_
  · rw [show (W₂ * W₂ᴴ) * (U₁ * U₁ᴴ) = W₂ * ((W₂ᴴ * U₁) * U₁ᴴ) by simp [Matrix.mul_assoc]]
    calc ‖W₂ * ((W₂ᴴ * U₁) * U₁ᴴ)‖
        ≤ ‖W₂‖ * ‖(W₂ᴴ * U₁) * U₁ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (‖W₂ᴴ * U₁‖ * ‖U₁ᴴ‖) :=
          mul_le_mul hWn (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖W₂ᴴ * U₁‖ * 1) := by gcongr; rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
      _ = ‖W₂ᴴ * U₁‖ := by ring
  · have h2 : W₂ᴴ * U₁ = W₂ᴴ * (((W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)) * U₁) := by
      calc W₂ᴴ * U₁ = (W₂ᴴ * W₂) * (W₂ᴴ * U₁) * (U₁ᴴ * U₁) := by
              rw [hW₂, hU₁, Matrix.one_mul, Matrix.mul_one]
        _ = W₂ᴴ * (((W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)) * U₁) := by simp [Matrix.mul_assoc]
    conv_lhs => rw [h2]
    calc ‖W₂ᴴ * (((W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)) * U₁)‖
        ≤ ‖W₂ᴴ‖ * ‖((W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)) * U₁‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (‖(W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)‖ * ‖U₁‖) := by
          refine mul_le_mul ?_ (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) zero_le_one
          rw [Matrix.l2_opNorm_conjTranspose]; exact hWn
      _ ≤ 1 * (‖(W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)‖ * 1) := by gcongr
      _ = ‖(W₂ * W₂ᴴ) * (U₁ * U₁ᴴ)‖ := by ring

/-- Specialization of `gapDist_eq_l2_opNorm_conjTranspose_mul` when `W₂` spans `W.orthogonal`. -/
theorem gapDist_ofOrthonormalCols_eq_l2_opNorm_conjTranspose_mul {N : ℕ}
    {W : finiteGrassmannian 𝕜 r N} {U₁ : Matrix (Fin N) (Fin r) 𝕜}
    {W₂ : Matrix (Fin N) (Fin (N - r)) 𝕜} (hU₁ : U₁ᴴ * U₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    (hW₂_orth : ofOrthonormalCols W₂ hW₂ = W.orthogonal) :
    gapDist (ofOrthonormalCols U₁ hU₁) W = ‖W₂ᴴ * U₁‖ :=
  gapDist_eq_l2_opNorm_conjTranspose_mul hU₁ hW₂ rfl
    ((congrArg toEuclidean hW₂_orth).trans (toEuclidean_orthogonal W))

variable (𝕜) in
private def prodEuclideanEquivFinAdd (r q : ℕ) :
    WithLp 2 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin q)) ≃ₗᵢ[𝕜]
      EuclideanSpace 𝕜 (Fin (r + q)) :=
  (prodEuclideanEquivSum 𝕜 (Fin r) (Fin q)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv)

private theorem map_prodEuclideanEquivFinAdd_graphSubmodule (A : Matrix (Fin r) (Fin q) 𝕜) :
    (((Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap).graphSubmodule).map
        (prodEuclideanEquivFinAdd 𝕜 r q).toLinearMap =
      (graph A).toEuclidean := by
  let L := prodEuclideanEquivFinAdd 𝕜 r q
  have hL_cast (z : WithLp 2 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin q))) (i : Fin r) :
      (L z).ofLp (Fin.castAdd q i) = z.fst.ofLp i := by
    change (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv
      (prodEuclideanEquivSum 𝕜 (Fin r) (Fin q) z)).ofLp (finSumFinEquiv (Sum.inl i)) = _
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
    rfl
  have hL_nat (z : WithLp 2 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin q))) (j : Fin q) :
      (L z).ofLp (Fin.natAdd r j) = z.snd.ofLp j := by
    change (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv
      (prodEuclideanEquivSum 𝕜 (Fin r) (Fin q) z)).ofLp (finSumFinEquiv (Sum.inr j)) = _
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
    rfl
  ext w
  rw [Submodule.mem_map, mem_toEuclidean, mem_graph_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz2 : z.snd.ofLp = Aᵀ *ᵥ z.fst.ofLp :=
      congrArg WithLp.ofLp ((ContinuousLinearMap.mem_graphSubmodule_iff _).1 hz)
    change (fun j ↦ (L z).ofLp (Fin.natAdd r j)) = (fun i ↦ (L z).ofLp (Fin.castAdd q i)) ᵥ* A
    simp only [hL_cast, hL_nat, hz2, Matrix.mulVec_transpose]
  · intro hw
    let x : EuclideanSpace 𝕜 (Fin r) := WithLp.toLp 2 fun i ↦ w.ofLp (Fin.castAdd q i)
    let y : EuclideanSpace 𝕜 (Fin q) := WithLp.toLp 2 fun j ↦ w.ofLp (Fin.natAdd r j)
    refine ⟨WithLp.toLp 2 (x, y), ?_, WithLp.ofLp_injective 2 <| funext fun s ↦ ?_⟩
    · rw [ContinuousLinearMap.mem_graphSubmodule_iff]
      exact WithLp.ofLp_injective 2 (hw.trans (Matrix.mulVec_transpose A x.ofLp).symm)
    · change (L (WithLp.toLp 2 (x, y))).ofLp s = w.ofLp s
      exact Fin.addCases (fun i ↦ by rw [hL_cast]; rfl) (fun j ↦ by rw [hL_nat]; rfl) s

private theorem norm_toCLM_toEuclideanLin_transpose (M : Matrix (Fin r) (Fin q) 𝕜) :
    ‖(Matrix.toEuclideanLin Mᵀ).toContinuousLinearMap‖ = ‖M‖ := by
  rw [← Matrix.l2_opNorm_transpose M, Matrix.l2_opNorm_def]
  rfl

private theorem norm_sub_toCLM_toEuclideanLin_transpose (A B : Matrix (Fin r) (Fin q) 𝕜) :
    ‖(Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap -
        (Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap‖ = ‖A - B‖ := by
  rw [← map_sub, ← map_sub, ← Matrix.transpose_sub, norm_toCLM_toEuclideanLin_transpose]

/-- Exact Kato gap formula for a Grassmannian coordinate graph plane relative to `graph 0`:
`gapDist (graph A) (graph 0) = ‖A‖ / √(1 + ‖A‖ ^ 2)`. -/
theorem gapDist_graph_zero_right (A : Matrix (Fin r) (Fin q) 𝕜) :
    gapDist (graph A) (graph (0 : Matrix (Fin r) (Fin q) 𝕜)) =
      ‖A‖ / √(1 + ‖A‖ ^ 2) := by
  rw [gapDist_def, ← map_prodEuclideanEquivFinAdd_graphSubmodule A,
    ← map_prodEuclideanEquivFinAdd_graphSubmodule (0 : Matrix (Fin r) (Fin q) 𝕜),
    projectionGap_map_linearIsometryEquiv]
  have h := ContinuousLinearMap.projectionGap_graphSubmodule_zero
    (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
  have h0 : ((Matrix.toEuclideanLin (0 : Matrix (Fin r) (Fin q) 𝕜)ᵀ).toContinuousLinearMap) =
      0 := by simp
  rwa [← h0, norm_toCLM_toEuclideanLin_transpose] at h

/-- **Qiu–Davison Upper Bound for Grassmannian Coordinate Graphs**:
`gapDist (graph A) (graph B) ≤ ‖A - B‖` in the `ℓ²` operator norm. -/
theorem gapDist_graph_le (A B : Matrix (Fin r) (Fin q) 𝕜) :
    gapDist (graph A) (graph B) ≤ ‖A - B‖ := by
  rw [gapDist_def, ← map_prodEuclideanEquivFinAdd_graphSubmodule A,
    ← map_prodEuclideanEquivFinAdd_graphSubmodule B, projectionGap_map_linearIsometryEquiv]
  simpa only [norm_sub_toCLM_toEuclideanLin_transpose] using
    ContinuousLinearMap.projectionGap_graphSubmodule_le
      (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
      (Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap

/-- **Qiu–Davison Lower Bound for Grassmannian Coordinate Graphs**:
`‖A - B‖ / (√(1 + ‖A‖ ^ 2) * √(1 + ‖B‖ ^ 2)) ≤ gapDist (graph A) (graph B)`. -/
theorem div_sqrt_le_gapDist_graph (A B : Matrix (Fin r) (Fin q) 𝕜) :
    ‖A - B‖ / (√(1 + ‖A‖ ^ 2) * √(1 + ‖B‖ ^ 2)) ≤ gapDist (graph A) (graph B) := by
  rw [gapDist_def, ← map_prodEuclideanEquivFinAdd_graphSubmodule A,
    ← map_prodEuclideanEquivFinAdd_graphSubmodule B, projectionGap_map_linearIsometryEquiv]
  simpa only [norm_sub_toCLM_toEuclideanLin_transpose, norm_toCLM_toEuclideanLin_transpose] using
    ContinuousLinearMap.div_sqrt_le_projectionGap_graphSubmodule
      (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
      (Matrix.toEuclideanLin Bᵀ).toContinuousLinearMap

/-! ### 5. Concrete Sharpness and Orbit-Separation Benchmarks on `finiteGrassmannian ℝ 1 2` -/

section ConcreteWitnesses

private theorem l2_opNorm_one_fin_one_real : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

private theorem eq_of_sin_ascendingPrincipalAngles_eq {V W : finiteGrassmannian ℝ 1 2} {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hsin : Real.sin (ascendingPrincipalAngles V W 0) = Real.sin θ) :
    ascendingPrincipalAngles V W 0 = θ := by
  have hmem := ascendingPrincipalAngles_mem_Icc V W 0
  exact Real.injOn_sin ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hsin

/-- Exact Kato gap `gapDist (graph 1) (graph 0) = 1 / √2` on `finiteGrassmannian ℝ 1 2`. -/
theorem gapDist_graph_one_zero_real :
    gapDist (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)) =
      1 / √2 := by
  rw [gapDist_graph_zero_right, l2_opNorm_one_fin_one_real]
  norm_num

private theorem l2_opNorm_one_sub_neg_one_real :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) - (-1)‖ = 2 := by
  rw [(sub_neg_eq_add _ _).trans (two_smul ℝ _).symm, norm_smul,
    Real.norm_of_nonneg zero_le_two, l2_opNorm_one_fin_one_real, mul_one]

private theorem sin_ascendingPrincipalAngles_zero_real (V W : finiteGrassmannian ℝ 1 2) :
    Real.sin (ascendingPrincipalAngles V W 0) = gapDist V W :=
  sin_ascendingPrincipalAngles_last (r := 0) V W

/-- Non-degenerate intermediate ascending principal angle `π / 4` on `finiteGrassmannian ℝ 1 2`:
`ascendingPrincipalAngles (graph 0) (graph 1) 0 = Real.pi / 4`. -/
theorem ascendingPrincipalAngles_graph_zero_one_real :
    ascendingPrincipalAngles (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 =
      Real.pi / 4 := by
  refine eq_of_sin_ascendingPrincipalAngles_eq ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [sin_ascendingPrincipalAngles_zero_real, gapDist_comm, gapDist_graph_one_zero_real,
    Real.sin_pi_div_four, div_eq_div_iff (Real.sqrt_ne_zero'.2 two_pos) two_ne_zero, one_mul,
    Real.mul_self_sqrt zero_le_two]

/-- Exact Kato gap `gapDist (graph 1) (graph (-1)) = 1` on `finiteGrassmannian ℝ 1 2`. -/
theorem gapDist_graph_one_neg_one_real :
    gapDist (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) (graph (-1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
  refine le_antisymm (gapDist_le_one _ _) ?_
  have hlow := div_sqrt_le_gapDist_graph (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1)
  rw [l2_opNorm_one_sub_neg_one_real, norm_neg, l2_opNorm_one_fin_one_real] at hlow
  have hval : (2 : ℝ) / (√(1 + 1 ^ 2) * √(1 + 1 ^ 2)) = 1 := by
    norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Sharpness witness for the Qiu–Davison lower bound at two nonzero unit-norm matrices `(1, -1)`
in `Matrix (Fin 1) (Fin 1) ℝ`: the lower bound `2 / (√2 * √2) = 1` is attained with equality. -/
theorem gapDist_graph_one_neg_one_eq_qiu_davison_lower :
    gapDist (graph (1 : Matrix (Fin 1) (Fin 1) ℝ)) (graph (-1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) - (-1)‖ /
        (√(1 + ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2) *
          √(1 + ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2)) := by
  refine le_antisymm ?_ (div_sqrt_le_gapDist_graph 1 (-1))
  rw [gapDist_graph_one_neg_one_real, l2_opNorm_one_sub_neg_one_real, norm_neg,
    l2_opNorm_one_fin_one_real]
  norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Right principal angle `π / 2` between `graph 1` and `graph (-1)` in `finiteGrassmannian ℝ 1 2`.
-/
theorem ascendingPrincipalAngles_graph_one_neg_one_real :
    ascendingPrincipalAngles (graph (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (graph (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 =
      Real.pi / 2 := by
  refine eq_of_sin_ascendingPrincipalAngles_eq ⟨by positivity, le_rfl⟩ ?_
  rw [sin_ascendingPrincipalAngles_zero_real, gapDist_graph_one_neg_one_real, Real.sin_pi_div_two]

/-- Right principal angle `π / 2` between `graph 0` and its orthogonal coordinate line in
`finiteGrassmannian ℝ 1 2`. -/
theorem ascendingPrincipalAngles_graph_zero_orthogonal_real :
    ascendingPrincipalAngles (graph (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (rankCongr (Nat.add_sub_cancel 1 1 : 2 - 1 = 1)
          (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)).orthogonal) 0 =
      Real.pi / 2 := by
  refine eq_of_sin_ascendingPrincipalAngles_eq ⟨by positivity, le_rfl⟩ ?_
  rw [sin_ascendingPrincipalAngles_zero_real, gapDist_graph_zero_orthogonal_eq_one,
    Real.sin_pi_div_two]

/-- Concrete diagonal `O(2)`-orbit coincidence: `(graph 1, graph (-1))` and
`(graph 0, (graph 0)ᗮ)` lie in the same diagonal `Matrix.orthogonalGroup (Fin 2) ℝ`-orbit. -/
theorem exists_orthogonalGroup_smul_graph_one_neg_one :
    ∃ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
      Q • graph (1 : Matrix (Fin 1) (Fin 1) ℝ) = graph (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Q • graph (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
        rankCongr (Nat.add_sub_cancel 1 1 : 2 - 1 = 1)
          (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)).orthogonal := by
  rw [exists_orthogonalGroup_smul_eq_iff_ascendingPrincipalAngles_eq]
  ext i
  rw [Subsingleton.elim i 0, ascendingPrincipalAngles_graph_one_neg_one_real,
    ascendingPrincipalAngles_graph_zero_orthogonal_real]

/-- Concrete diagonal `O(2)`-orbit separation: no `Q ∈ O(2)` simultaneously sends
`(graph 0, graph 1)` to `(graph 0, (graph 0)ᗮ)`. -/
theorem not_exists_orthogonalGroup_smul_graph_zero_one_orthogonal :
    ¬ ∃ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
      Q • graph (0 : Matrix (Fin 1) (Fin 1) ℝ) = graph (0 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      Q • graph (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        rankCongr (Nat.add_sub_cancel 1 1 : 2 - 1 = 1)
          (graph (0 : Matrix (Fin 1) (Fin 1) ℝ)).orthogonal := by
  rw [exists_orthogonalGroup_smul_eq_iff_ascendingPrincipalAngles_eq]
  intro h
  have h0 := congrFun h 0
  rw [ascendingPrincipalAngles_graph_zero_one_real,
    ascendingPrincipalAngles_graph_zero_orthogonal_real] at h0
  linarith [Real.pi_pos]

/-- Sharpness of the leading constant `1` in Qiu–Davison's upper bound `gapDist (graph A) (graph B)
≤ ‖A - B‖`: no constant `C < 1` satisfies the bound for all `A, B : Matrix (Fin 1) (Fin 1) ℝ`. -/
theorem not_exists_lt_one_gapDist_graph_le_mul_norm_sub :
    ¬ ∃ C < (1 : ℝ), ∀ A B : Matrix (Fin 1) (Fin 1) ℝ,
      gapDist (graph A) (graph B) ≤ C * ‖A - B‖ := by
  rintro ⟨C, hC1, hbound⟩
  rcases le_or_gt C 0 with hC0 | hCpos
  · have h1 := hbound 1 0
    rw [sub_zero, l2_opNorm_one_fin_one_real, mul_one, gapDist_graph_one_zero_real] at h1
    have hpos : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  · have hCsq : C ^ 2 < 1 := by nlinarith
    set c : ℝ := √((1 - C ^ 2) / (2 * C ^ 2))
    have hc_pos : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hc_sq : c ^ 2 = (1 - C ^ 2) / (2 * C ^ 2) := Real.sq_sqrt (by positivity)
    let A : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    have hAnorm : ‖A‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, l2_opNorm_one_fin_one_real, mul_one]
    have h := hbound A 0
    rw [sub_zero, gapDist_graph_zero_right, hAnorm, div_le_iff₀ (Real.sqrt_pos.2 (by positivity)),
      mul_right_comm] at h
    have hle : 1 ≤ C * √(1 + c ^ 2) := by nlinarith
    have hsq := pow_le_pow_left₀ zero_le_one hle 2
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity), hc_sq] at hsq
    have hlt : C ^ 2 * (1 + (1 - C ^ 2) / (2 * C ^ 2)) < 1 := by
      have hC2_ne : C ^ 2 ≠ 0 := pow_ne_zero 2 hCpos.ne'
      field_simp [hC2_ne]
      linarith
    linarith

end ConcreteWitnesses

end TauCeti.finiteGrassmannian

end MatrixAndGrassmannianGraph

end
