module

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.ComplexReal
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Projection.RestrictScalars

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Subspace disjointness factor and angle between subspaces

Given a finite-dimensional subspace `U` and a subspace `V` admitting an orthogonal projection in
a real or complex inner product space `E`, the **disjointness factor** `U.sinDisjointness V` is
the geometric Jacobian `LinearMap.normDet` of the directed sine embedding
`U.sinThetaEmbedding V = Vᗮ.starProjection ∘L U.subtypeL : U →L[𝕜] E`, and the
**disjointness angle** `U.disjointnessAngle V` is `Real.arcsin (U.sinDisjointness V) ∈ [0, π/2]`.

Unlike the gap `‖P_U - P_V‖`, `U.sinDisjointness V` equals the product of the sines of the
principal angles `∏ᵢ √(1 - cos² θᵢ)` (equivalently `∏ᵢ sin θᵢ` over the `dim U` directed principal
sines), vanishes if and only if `U ⊓ V ≠ ⊥`, equals `1` if and only if `U ⟂ V`, and is
symmetric in `U` and `V` for all finite-dimensional subspaces `U, V` (even of different ranks and
in an infinite-dimensional ambient space). Geometrically, it is the ratio by which `P_{Vᗮ}` scales
the norm of any full-rank blade of `U`, and for blades `A = u₀ ∧ ⋯ ∧ uₚ₋₁`, `B = v₀ ∧ ⋯ ∧ v_q₋₁`
of `[u]` and `[v]`,

`‖A ∧ B‖ = ‖A‖ * ‖B‖ * ([u].sinDisjointness [v])`.

For complex subspaces `U, V ≤ E`, passing to underlying real subspaces squares the disjointness
factor: `(U.restrictScalars ℝ).sinDisjointness (V.restrictScalars ℝ) = U.sinDisjointness V ^ 2`.

## Main declarations

* `Submodule.sinDisjointness`, `Submodule.disjointnessAngle`: the disjointness factor
  `sin Υ(U, V)` and disjointness angle `Υ(U, V) ∈ [0, π/2]`.
* `Submodule.sinDisjointness_le_one`, `Submodule.sinDisjointness_eq_zero_iff`,
  `Submodule.sinDisjointness_eq_one_iff`, `Submodule.sinDisjointness_le_directedProjectionGap`:
  bounds and boundary characterizations without ambient finite dimensionality.
* `Submodule.sinDisjointness_comm`, `Submodule.disjointnessAngle_comm`: symmetry for arbitrary
  finite-dimensional `U, V` without equal-rank or ambient finite-dimensional assumptions.
* `Submodule.sinDisjointness_eq_prod_principalCosines`,
  `Submodule.sinDisjointness_eq_prod_principalSines`: principal-angle product formulas.
* `exteriorPower.norm_map_starProjection_orthogonal_ιMulti`,
  `exteriorPower.norm_map_starProjection_orthogonal_ιMulti_complex`: `P_{Vᗮ}` scales full-rank
  blades of `U` by `U.sinDisjointness V`.
* `exteriorPower.norm_ιMulti_append`, `exteriorPower.norm_ιMulti_append_complex`,
  `Submodule.sinDisjointness_eq_div`, `Submodule.sinDisjointness_eq_div_complex`,
  `exteriorPower.norm_ιMulti_snoc`, `exteriorPower.norm_ιMulti_snoc_complex`: norm of wedge
  products via the disjointness factor.
* `Submodule.sinDisjointness_map_linearIsometry`, `Submodule.sinDisjointness_restrictScalars`,
  `Submodule.sinDisjointness_map_realIsometry_complex`: isometric invariance and complex-to-real
  squaring law.

## References

* André L. G. Mandolesi, *Hermitian Geometry of Complex Multivectors, Determinants and
  Orientations*, arXiv:2403.17022 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Module Matrix
open scoped InnerProductSpace

namespace Submodule

section Core

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [V.HasOrthogonalProjection]

/-- The **disjointness factor** `sin Υ(U, V)` between a finite-dimensional subspace `U` and a
subspace `V` with orthogonal projection: the geometric Jacobian `(U.sinThetaEmbedding V).normDet`
of `P_{Vᗮ}|_U : U → E`. -/
def sinDisjointness : ℝ :=
  (U.sinThetaEmbedding V : U →ₗ[𝕜] E).normDet

/-- Definitional expansion of `Submodule.sinDisjointness`. -/
theorem sinDisjointness_def :
    U.sinDisjointness V = (U.sinThetaEmbedding V : U →ₗ[𝕜] E).normDet :=
  rfl

/-- The **disjointness angle** `Υ(U, V) = arcsin (U.sinDisjointness V) ∈ [0, π/2]`. -/
def disjointnessAngle : ℝ :=
  Real.arcsin (U.sinDisjointness V)

/-- Definitional expansion of `Submodule.disjointnessAngle`. -/
theorem disjointnessAngle_def :
    U.disjointnessAngle V = Real.arcsin (U.sinDisjointness V) :=
  rfl

/-- The disjointness factor is nonnegative. -/
theorem sinDisjointness_nonneg : 0 ≤ U.sinDisjointness V :=
  LinearMap.normDet_nonneg _

/-- The disjointness angle is nonnegative. -/
theorem disjointnessAngle_nonneg : 0 ≤ U.disjointnessAngle V :=
  Real.arcsin_nonneg.2 (U.sinDisjointness_nonneg V)

/-- The disjointness angle is at most `π / 2`. -/
theorem disjointnessAngle_le_pi_div_two : U.disjointnessAngle V ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

private lemma finset_prod_eq_one_of_nonneg_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) (hprod : ∏ i ∈ s, f i = 1) :
    ∀ i ∈ s, f i = 1 := by
  classical
  intro i hi
  have hmul : f i * ∏ j ∈ s.erase i, f j = 1 := by
    rw [Finset.mul_prod_erase s f hi, hprod]
  have hp0 : 0 ≤ ∏ j ∈ s.erase i, f j :=
    Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_of_mem_erase hj)
  have hp1 : ∏ j ∈ s.erase i, f j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ hf0 j (Finset.mem_of_mem_erase hj))
      fun j hj ↦ hf1 j (Finset.mem_of_mem_erase hj)
  have hi0 := hf0 i hi
  have hi1 := hf1 i hi
  nlinarith

private lemma sinDisjointness_sq_eq_re_det_gram (b : OrthonormalBasis (Fin (finrank 𝕜 U)) 𝕜 U) :
    U.sinDisjointness V ^ 2 =
      RCLike.re (Matrix.gram 𝕜 (fun i ↦ Vᗮ.starProjection (b i : E))).det := by
  have hsq := (U.sinThetaEmbedding V : U →ₗ[𝕜] E).normDet_sq_eq_det_gram b
  have hfun : (fun i ↦ (U.sinThetaEmbedding V : U →ₗ[𝕜] E) (b i)) =
      fun i ↦ Vᗮ.starProjection (b i : E) := by
    funext i
    simp
  rw [hfun] at hsq
  simpa [sinDisjointness_def] using congrArg RCLike.re hsq

/-- The disjointness factor is at most `1`. -/
theorem sinDisjointness_le_one : U.sinDisjointness V ≤ 1 := by
  let b := stdOrthonormalBasis 𝕜 U
  have hsq : U.sinDisjointness V ^ 2 ≤ 1 := by
    rw [U.sinDisjointness_sq_eq_re_det_gram V b]
    refine (Matrix.re_det_gram_le_prod_norm_sq _).trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
    have hle : ‖Vᗮ.starProjection (b i : E)‖ ≤ 1 :=
      (Vᗮ.norm_starProjection_apply_le (b i : E)).trans_eq
        ((Submodule.norm_coe _).trans (b.norm_eq_one i))
    nlinarith [norm_nonneg (Vᗮ.starProjection (b i : E))]
  exact (pow_le_one_iff_of_nonneg (U.sinDisjointness_nonneg V) two_ne_zero).1 hsq

/-- The sine of the disjointness angle is the disjointness factor. -/
@[simp, grind =]
theorem sin_disjointnessAngle : Real.sin (U.disjointnessAngle V) = U.sinDisjointness V :=
  Real.sin_arcsin (by linarith [U.sinDisjointness_nonneg V]) (U.sinDisjointness_le_one V)

/-- The cosine of the disjointness angle is `√(1 - sinDisjointness ^ 2)`. -/
theorem cos_disjointnessAngle :
    Real.cos (U.disjointnessAngle V) = √(1 - U.sinDisjointness V ^ 2) :=
  Real.cos_arcsin _

/-- The disjointness factor of the trivial subspace `⊥` with any `V` is `1`. -/
@[simp]
theorem sinDisjointness_bot_left : (⊥ : Submodule 𝕜 E).sinDisjointness V = 1 :=
  LinearMap.normDet_of_subsingleton _

omit [V.HasOrthogonalProjection] in
/-- The disjointness factor of `U` with `⊥` is `1`. -/
@[simp]
theorem sinDisjointness_bot_right : U.sinDisjointness ⊥ = 1 := by
  have heq : (U.sinThetaEmbedding ⊥ : U →ₗ[𝕜] E) = U.subtypeₗᵢ.toLinearMap := by
    ext x
    simp [starProjection_top]
  rw [sinDisjointness_def, heq, LinearIsometry.normDet_eq_one]

/-- The disjointness angle of `⊥` with `V` is `π / 2`. -/
@[simp]
theorem disjointnessAngle_bot_left : (⊥ : Submodule 𝕜 E).disjointnessAngle V = Real.pi / 2 := by
  simp [disjointnessAngle]

omit [V.HasOrthogonalProjection] in
/-- The disjointness angle of `U` with `⊥` is `π / 2`. -/
@[simp]
theorem disjointnessAngle_bot_right : U.disjointnessAngle ⊥ = Real.pi / 2 := by
  simp [disjointnessAngle]

/-- The disjointness factor vanishes if and only if `U` and `V` meet nontrivially. -/
@[simp]
theorem sinDisjointness_eq_zero_iff : U.sinDisjointness V = 0 ↔ U ⊓ V ≠ ⊥ := by
  rw [sinDisjointness_def, LinearMap.normDet_eq_zero_iff_ker_ne_bot, Ne, Ne,
    eq_bot_iff, eq_bot_iff, not_iff_not]
  constructor
  · intro h x ⟨hxU, hxV⟩
    have hmem : (⟨x, hxU⟩ : U) ∈ LinearMap.ker (U.sinThetaEmbedding V : U →ₗ[𝕜] E) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sinThetaEmbedding_apply,
        starProjection_apply_eq_zero_iff, orthogonal_orthogonal]
      exact hxV
    simpa [Subtype.ext_iff] using h hmem
  · intro h x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sinThetaEmbedding_apply,
      starProjection_apply_eq_zero_iff, orthogonal_orthogonal] at hx
    exact Subtype.ext (h ⟨x.property, hx⟩)

/-- The disjointness factor is strictly positive if and only if `U` and `V` are disjoint. -/
theorem sinDisjointness_pos_iff : 0 < U.sinDisjointness V ↔ Disjoint U V := by
  rw [lt_iff_le_and_ne, and_iff_right (U.sinDisjointness_nonneg V), Ne, eq_comm,
    sinDisjointness_eq_zero_iff, not_not, disjoint_iff]

/-- The disjointness factor of a nontrivial finite-dimensional subspace with itself vanishes. -/
theorem sinDisjointness_self_of_finrank_pos (hU : 0 < finrank 𝕜 U) : U.sinDisjointness U = 0 := by
  rw [sinDisjointness_eq_zero_iff, inf_idem]
  intro h
  rw [h, finrank_bot] at hU
  exact Nat.lt_irrefl 0 hU

/-- The disjointness factor equals `1` if and only if `U` and `V` are orthogonal. -/
@[simp]
theorem sinDisjointness_eq_one_iff : U.sinDisjointness V = 1 ↔ U ⟂ V := by
  constructor
  · intro h1
    let b := stdOrthonormalBasis 𝕜 U
    have hsq1 : 1 = RCLike.re (Matrix.gram 𝕜 (fun i ↦ Vᗮ.starProjection (b i : E))).det := by
      rw [← U.sinDisjointness_sq_eq_re_det_gram V b, h1, one_pow]
    have hle_prod : ∏ i, ‖Vᗮ.starProjection (b i : E)‖ ^ 2 ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
      have hle : ‖Vᗮ.starProjection (b i : E)‖ ≤ 1 :=
        (Vᗮ.norm_starProjection_apply_le (b i : E)).trans_eq
          ((Submodule.norm_coe _).trans (b.norm_eq_one i))
      nlinarith [norm_nonneg (Vᗮ.starProjection (b i : E))]
    have hge_prod : 1 ≤ ∏ i, ‖Vᗮ.starProjection (b i : E)‖ ^ 2 :=
      hsq1 ▸ Matrix.re_det_gram_le_prod_norm_sq _
    have hprod1 : ∏ i, ‖Vᗮ.starProjection (b i : E)‖ ^ 2 = 1 :=
      le_antisymm hle_prod hge_prod
    have heach : ∀ i, ‖Vᗮ.starProjection (b i : E)‖ ^ 2 = 1 := fun i ↦
      finset_prod_eq_one_of_nonneg_le_one (fun _ _ ↦ sq_nonneg _)
        (fun j _ ↦ by
          have hj : ‖Vᗮ.starProjection (b j : E)‖ ≤ 1 :=
            (Vᗮ.norm_starProjection_apply_le (b j : E)).trans_eq
              ((Submodule.norm_coe _).trans (b.norm_eq_one j))
          nlinarith [norm_nonneg (Vᗮ.starProjection (b j : E))])
        hprod1 i (Finset.mem_univ i)
    have hmem : ∀ i, (b i : E) ∈ Vᗮ := fun i ↦ by
      have hpy := norm_sq_eq_add_norm_sq_starProjection (b i : E) V
      have hb1 : ‖(b i : E)‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, b.norm_eq_one i, one_pow]
      have hV0 : ‖V.starProjection (b i : E)‖ ^ 2 = 0 := by
        linarith [heach i]
      rw [sq_eq_zero_iff, norm_eq_zero, starProjection_apply_eq_zero_iff] at hV0
      exact hV0
    rw [isOrtho_iff_le]
    intro x hx
    have hx' : (⟨x, hx⟩ : U) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
    have hxE : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
      simpa using congrArg Subtype.val hx'
    rw [hxE]
    exact Vᗮ.sum_mem fun i _ ↦ Vᗮ.smul_mem _ (hmem i)
  · intro horth
    have hle : U ≤ Vᗮ := isOrtho_iff_le.mp horth
    let f : U →ₗᵢ[𝕜] E :=
      { toLinearMap := (U.sinThetaEmbedding V : U →ₗ[𝕜] E)
        norm_map' := fun x ↦ by
          rw [ContinuousLinearMap.coe_coe, sinThetaEmbedding_apply,
            starProjection_eq_self_iff.mpr (hle x.property), Submodule.norm_coe] }
    rw [sinDisjointness_def, show (U.sinThetaEmbedding V : U →ₗ[𝕜] E) = f.toLinearMap from rfl]
    exact f.normDet_eq_one

/-- The disjointness angle vanishes if and only if `U ⊓ V ≠ ⊥`. -/
@[simp]
theorem disjointnessAngle_eq_zero_iff : U.disjointnessAngle V = 0 ↔ U ⊓ V ≠ ⊥ := by
  rw [disjointnessAngle_def, Real.arcsin_eq_zero_iff, sinDisjointness_eq_zero_iff]

/-- The disjointness angle equals `π / 2` if and only if `U ⟂ V`. -/
@[simp]
theorem disjointnessAngle_eq_pi_div_two_iff : U.disjointnessAngle V = Real.pi / 2 ↔ U ⟂ V := by
  rw [disjointnessAngle_def, Real.arcsin_eq_pi_div_two, ← sinDisjointness_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm (U.sinDisjointness_le_one V) h, fun h ↦ h.ge⟩

/-- The disjointness factor is bounded above by the `dim U`-th power of the directed gap. -/
theorem sinDisjointness_le_directedProjectionGap_pow :
    U.sinDisjointness V ≤ U.directedProjectionGap V ^ finrank 𝕜 U := by
  let b := stdOrthonormalBasis 𝕜 U
  have hnorm : ‖U.sinThetaEmbedding V‖ = U.directedProjectionGap V := by
    have heq : U.sinThetaEmbedding V = Vᗮ.starProjection ∘L U.subtypeL :=
      ContinuousLinearMap.ext fun x ↦ U.sinThetaEmbedding_apply V x
    have hcomp := V.norm_starProjection_orthogonal_comp (X := U.subtypeL) U.subtypeₗᵢ.isometry
    simp only [toLinearMap_subtypeL, range_subtype] at hcomp
    simpa [heq] using hcomp
  have hsq : U.sinDisjointness V ^ 2 ≤ (U.directedProjectionGap V ^ finrank 𝕜 U) ^ 2 := by
    rw [U.sinDisjointness_sq_eq_re_det_gram V b]
    refine (Matrix.re_det_gram_le_prod_norm_sq _).trans ?_
    calc ∏ i : Fin (finrank 𝕜 U), ‖Vᗮ.starProjection (b i : E)‖ ^ 2
        ≤ ∏ _i : Fin (finrank 𝕜 U), U.directedProjectionGap V ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
          have hle : ‖Vᗮ.starProjection (b i : E)‖ ≤ U.directedProjectionGap V := by
            have hbi := (U.sinThetaEmbedding V).le_opNorm (b i)
            simpa [hnorm, b.norm_eq_one i] using hbi
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (U.directedProjectionGap V ^ finrank 𝕜 U) ^ 2 := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_mul, mul_comm]
  exact (pow_le_pow_iff_left₀ (U.sinDisjointness_nonneg V)
    (pow_nonneg (U.directedProjectionGap_nonneg V) _) two_ne_zero).1 hsq

/-- For a nonzero finite-dimensional subspace `U`, `sinDisjointness U V` is at most
`directedProjectionGap U V`. -/
theorem sinDisjointness_le_directedProjectionGap (hU : 0 < finrank 𝕜 U) :
    U.sinDisjointness V ≤ U.directedProjectionGap V :=
  (U.sinDisjointness_le_directedProjectionGap_pow V).trans <|
    pow_le_of_le_one (U.directedProjectionGap_nonneg V)
      (U.directedProjectionGap_le_one V) hU.ne'

end Core

section Symmetry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]

private lemma sinDisjointness_eq_prod_singularValues_proj :
    U.sinDisjointness V =
      ∏ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
        √(1 - (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype).singularValues i ^ 2) := by
  let C : U →ₗ[𝕜] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  let b : OrthonormalBasis (Fin (finrank 𝕜 U)) 𝕜 U := C.rightSingularBasis
  have hCnorm : ∀ i : ℕ, C.singularValues i ≤ 1 := by
    refine LinearMap.singularValues_le_of_norm_apply_le (A := C) zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (V.norm_orthogonalProjectionOnto_apply_le (x : E)).trans_eq (Submodule.norm_coe x)
  have hsq : U.sinDisjointness V ^ 2 =
      ∏ i : Fin (finrank 𝕜 U), (1 - C.singularValues i ^ 2) := by
    have hgram : Matrix.gram 𝕜 (fun i ↦ Vᗮ.starProjection (b i : E)) =
        Matrix.diagonal fun i : Fin (finrank 𝕜 U) ↦
          ((1 - C.singularValues i ^ 2 : ℝ) : 𝕜) := by
      ext i j
      rw [Matrix.gram_apply, Matrix.diagonal_apply]
      have horth (x y : E) : ⟪V.starProjection x, Vᗮ.starProjection y⟫_𝕜 = 0 :=
        inner_right_of_mem_orthogonal (V.starProjection_apply_mem x) (Vᗮ.starProjection_apply_mem y)
      have horth' (x y : E) : ⟪Vᗮ.starProjection x, V.starProjection y⟫_𝕜 = 0 :=
        inner_left_of_mem_orthogonal (V.starProjection_apply_mem y)
          (Vᗮ.starProjection_apply_mem x)
      have hsplit : ⟪(b j : E), (b i : E)⟫_𝕜 =
          ⟪V.starProjection (b j : E), V.starProjection (b i : E)⟫_𝕜 +
            ⟪Vᗮ.starProjection (b j : E), Vᗮ.starProjection (b i : E)⟫_𝕜 := by
        calc ⟪(b j : E), (b i : E)⟫_𝕜
            = ⟪V.starProjection (b j : E) + Vᗮ.starProjection (b j : E),
                V.starProjection (b i : E) + Vᗮ.starProjection (b i : E)⟫_𝕜 := by
              rw [V.starProjection_add_starProjection_orthogonal,
                V.starProjection_add_starProjection_orthogonal]
          _ = ⟪V.starProjection (b j : E), V.starProjection (b i : E)⟫_𝕜 +
                ⟪Vᗮ.starProjection (b j : E), Vᗮ.starProjection (b i : E)⟫_𝕜 := by
              simp only [inner_add_left, inner_add_right, horth, horth', add_zero, zero_add]
      have hCeq : ⟪C (b j), C (b i)⟫_𝕜 =
          ⟪V.starProjection (b j : E), V.starProjection (b i : E)⟫_𝕜 :=
        rfl
      have hCapply := C.inner_apply_rightSingularBasis j (b i)
      have hb : ⟪b j, b i⟫_𝕜 = if j = i then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal j i
      rw [← hCeq, hCapply, hb] at hsplit
      have hbE : ⟪(b j : E), (b i : E)⟫_𝕜 = if j = i then 1 else 0 := hb
      rw [hbE] at hsplit
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_pow]
          at hsplit ⊢
        exact eq_sub_of_add_eq' hsplit.symm
      · simp only [hij, Ne.symm hij, ↓reduceIte, mul_zero, zero_add] at hsplit ⊢
        exact inner_eq_zero_symm.mp hsplit.symm
    have hdet := U.sinDisjointness_sq_eq_re_det_gram V b
    rw [hgram, Matrix.det_diagonal] at hdet
    rw [hdet, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hprod_eq : (∏ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
        √(1 - C.singularValues i ^ 2)) ^ 2 =
      ∏ i : Fin (finrank 𝕜 U), (1 - C.singularValues i ^ 2) := by
    rw [← Finset.prod_pow]
    have hsq_term : ∀ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
        √(1 - C.singularValues i ^ 2) ^ 2 = 1 - C.singularValues i ^ 2 := fun i _ ↦ by
      refine Real.sq_sqrt ?_
      have h1 := hCnorm i
      have h0 := C.singularValues_nonneg i
      nlinarith
    rw [Finset.prod_congr rfl hsq_term,
      Fin.prod_univ_eq_prod_range (fun i ↦ 1 - C.singularValues i ^ 2) (finrank 𝕜 U)]
    refine Finset.prod_subset (Finset.range_mono (min_le_left _ _)) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_range] at hi1 hi2
    have hVle : finrank 𝕜 V ≤ i := by omega
    rw [C.singularValues_of_finrank_le_right hVle, zero_pow two_ne_zero, sub_zero]
  exact (sq_eq_sq₀ (U.sinDisjointness_nonneg V)
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).1 (hsq.trans hprod_eq.symm)

/-- **Symmetry of the disjointness factor** for arbitrary finite-dimensional subspaces `U` and `V`,
without equal-rank or ambient finite-dimensional assumptions. -/
theorem sinDisjointness_comm : U.sinDisjointness V = V.sinDisjointness U := by
  rw [U.sinDisjointness_eq_prod_singularValues_proj V,
    V.sinDisjointness_eq_prod_singularValues_proj U, min_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hadj : (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype).adjoint =
      U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype :=
    ((LinearMap.eq_adjoint_iff _ _).2 fun v u ↦ by
      simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
        coe_subtype, V.inner_orthogonalProjectionOnto_eq_of_mem_left,
        U.inner_orthogonalProjectionOnto_eq_of_mem_right]).symm
  rw [← hadj, LinearMap.singularValues_adjoint]

/-- **Symmetry of the disjointness angle** for arbitrary finite-dimensional subspaces `U` and
`V`. -/
theorem disjointnessAngle_comm : U.disjointnessAngle V = V.disjointnessAngle U := by
  rw [disjointnessAngle_def, disjointnessAngle_def, U.sinDisjointness_comm V]

end Symmetry

section FiniteDimSpectral

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E)

/-- In finite ambient dimension, `U.sinDisjointness V` equals the product
`∏_{i < min(dim U, dim V)} √(1 - cos² θᵢ)` over the principal cosines. -/
theorem sinDisjointness_eq_prod_principalCosines :
    U.sinDisjointness V =
      ∏ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
        √(1 - U.principalCosines V i ^ 2) := by
  rw [U.sinDisjointness_eq_prod_singularValues_proj V]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcos : U.principalCosines V =
      (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype).singularValues := by
    have h1 := principalCosines_range_eq_singularValues V (X := U.subtypeL)
      U.subtypeₗᵢ.isometry
    simp only [toLinearMap_subtypeL, range_subtype] at h1
    have hcomp : ((V.starProjection ∘L U.subtypeL : U →L[𝕜] E) : U →ₗ[𝕜] E) =
        V.subtypeₗᵢ.toLinearMap ∘ₗ (V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype) := by
      ext x
      rfl
    rw [h1, hcomp, LinearMap.singularValues_linearIsometry_comp]
  rw [hcos]

/-- In finite ambient dimension, `U.sinDisjointness V` equals the product
`∏_{i < dim U} sin θᵢ` over the `dim U` directed principal sines. -/
theorem sinDisjointness_eq_prod_principalSines :
    U.sinDisjointness V = ∏ i ∈ Finset.range (finrank 𝕜 U), U.principalSines V i := by
  rw [sinDisjointness_def, LinearMap.normDet_eq_prod_singularValues,
    U.singularValues_sinThetaEmbedding V]

end FiniteDimSpectral

section GramAndWedge

/-- Orthogonally projecting any full-rank family of vectors in `U` onto `Vᗮ` scales the Gram
determinant by `(U.sinDisjointness V)^2`, with no linear independence hypothesis needed. -/
theorem _root_.Matrix.det_gram_starProjection_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (U V : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 U] [V.HasOrthogonalProjection] {p : ℕ} (hp : p = finrank 𝕜 U)
    {u : Fin p → E} (hu : ∀ i, u i ∈ U) :
    (Matrix.gram 𝕜 (Vᗮ.starProjection ∘ u)).det =
      ((U.sinDisjointness V ^ 2 : ℝ) : 𝕜) * (Matrix.gram 𝕜 u).det := by
  let bu : OrthonormalBasis (Fin p) 𝕜 U := (stdOrthonormalBasis 𝕜 U).reindex (finCongr hp).symm
  let L : U →ₗ[𝕜] U := bu.toBasis.constr 𝕜 (fun i ↦ ⟨u i, hu i⟩)
  have hUL : (fun i ↦ (U.subtype ∘ₗ L) (bu i)) = u := by
    funext i
    simp [L, bu]
  have hVL : (fun i ↦ ((U.sinThetaEmbedding V : U →ₗ[𝕜] E) ∘ₗ L) (bu i)) =
      Vᗮ.starProjection ∘ u := by
    funext i
    simp [L, bu]
  have hgramU := (U.subtype ∘ₗ L).normDet_sq_eq_det_gram bu
  have hgramV := ((U.sinThetaEmbedding V : U →ₗ[𝕜] E) ∘ₗ L).normDet_sq_eq_det_gram bu
  rw [hUL] at hgramU
  rw [hVL] at hgramV
  have hdU : (U.subtype ∘ₗ L).normDet = L.normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq L U.subtype rfl,
      show U.subtype = U.subtypeₗᵢ.toLinearMap from rfl, U.subtypeₗᵢ.normDet_eq_one, one_mul]
  have hdV : ((U.sinThetaEmbedding V : U →ₗ[𝕜] E) ∘ₗ L).normDet =
      U.sinDisjointness V * L.normDet := by
    rw [LinearMap.normDet_comp_of_finrank_eq L (U.sinThetaEmbedding V : U →ₗ[𝕜] E) rfl,
      sinDisjointness_def]
  rw [← hgramV, ← hgramU, hdV, hdU, mul_pow]
  push_cast
  ring

end GramAndWedge

end Submodule

namespace exteriorPower

section BladeProjectionAndWedge

open Submodule

private lemma norm_ιMulti_of_det_gram_eq {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u w : Fin p → E) (c : ℝ) (hc : 0 ≤ c)
    (hdet : (Matrix.gram ℝ w).det = c ^ 2 * (Matrix.gram ℝ u).det) :
    ‖ιMulti ℝ p w‖ = c * ‖ιMulti ℝ p u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [norm_ιMulti_sq, hdet, mul_pow, norm_ιMulti_sq]

private lemma norm_ιMulti_complex_of_det_gram_eq {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (u w : Fin p → E) (c : ℝ) (hc : 0 ≤ c)
    (hdet : (Matrix.gram ℂ w).det = ((c ^ 2 : ℝ) : ℂ) * (Matrix.gram ℂ u).det) :
    ‖ιMulti ℂ p w‖ = c * ‖ιMulti ℂ p u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [norm_ιMulti_sq_complex, hdet, Complex.re_ofReal_mul, mul_pow, norm_ιMulti_sq_complex]

/-- Orthogonally projecting any full-rank real blade of `U` onto `Vᗮ` multiplies its norm by
`U.sinDisjointness V` (no linear independence hypothesis needed). -/
theorem norm_map_starProjection_orthogonal_ιMulti {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E) {p : ℕ} (hp : p = finrank ℝ U) {u : Fin p → E}
    (hu : ∀ i, u i ∈ U) :
    ‖map p Vᗮ.starProjection.toLinearMap (ιMulti ℝ p u)‖ =
      U.sinDisjointness V * ‖ιMulti ℝ p u‖ := by
  rw [map_apply_ιMulti]
  exact norm_ιMulti_of_det_gram_eq u (Vᗮ.starProjection ∘ u) (U.sinDisjointness V)
    (U.sinDisjointness_nonneg V) (Matrix.det_gram_starProjection_orthogonal U V hp hu)

/-- Orthogonally projecting any full-rank complex blade of `U` onto `Vᗮ` multiplies its norm by
`U.sinDisjointness V` (no linear independence hypothesis needed). -/
theorem norm_map_starProjection_orthogonal_ιMulti_complex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U V : Submodule ℂ E) {p : ℕ} (hp : p = finrank ℂ U) {u : Fin p → E}
    (hu : ∀ i, u i ∈ U) :
    ‖map p Vᗮ.starProjection.toLinearMap (ιMulti ℂ p u)‖ =
      U.sinDisjointness V * ‖ιMulti ℂ p u‖ := by
  rw [map_apply_ιMulti]
  exact norm_ιMulti_complex_of_det_gram_eq u (Vᗮ.starProjection ∘ u) (U.sinDisjointness V)
    (U.sinDisjointness_nonneg V)
    (by simpa [Complex.coe_algebraMap] using Matrix.det_gram_starProjection_orthogonal U V hp hu)

private lemma ιMulti_append_eq_starProjection_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {p q : ℕ} (u : Fin p → E) {v : Fin q → E} (hv : LinearIndependent 𝕜 v) :
    let V := Submodule.span 𝕜 (Set.range v)
    ιMulti 𝕜 (p + q) (Fin.append u v) =
      ιMulti 𝕜 (p + q) (Fin.append (Vᗮ.starProjection ∘ u) v) := by
  let V := Submodule.span 𝕜 (Set.range v)
  let s : Finset (Fin (p + q)) := Finset.univ.image (Fin.natAdd p)
  have hcard : s.card = q := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective q p), Finset.card_fin]
  have hrank : finrank 𝕜 V ≤ s.card := by
    rw [hcard, finrank_span_eq_card hv, Fintype.card_fin]
  refine V.ιMulti_eq_of_sub_mem s hrank ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_image.1 hi with ⟨j, _, rfl⟩
    simpa [Fin.append_right] using Submodule.subset_span (Set.mem_range_self j)
  · intro i hi
    rcases Finset.mem_image.1 hi with ⟨j, _, rfl⟩
    simp
  · refine Fin.addCases (fun k _ ↦ ?_) (fun j hj ↦ ?_)
    · simp only [V, Fin.append_left, Function.comp_apply, starProjection_orthogonal_val,
        sub_sub_cancel]
      exact V.starProjection_apply_mem (u k)
    · exfalso
      exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private lemma det_gram_append_starProjection_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {p q : ℕ} {u : Fin p → E} (v : Fin q → E) (hu : LinearIndependent 𝕜 u) :
    let U := Submodule.span 𝕜 (Set.range u)
    let V := Submodule.span 𝕜 (Set.range v)
    (Matrix.gram 𝕜 (Fin.append (Vᗮ.starProjection ∘ u) v)).det =
      ((U.sinDisjointness V ^ 2 : ℝ) : 𝕜) * (Matrix.gram 𝕜 u).det * (Matrix.gram 𝕜 v).det := by
  let U := Submodule.span 𝕜 (Set.range u)
  let V := Submodule.span 𝕜 (Set.range v)
  let w : Fin (p + q) → E := Fin.append (Vᗮ.starProjection ∘ u) v
  let G := (Matrix.gram 𝕜 w).submatrix finSumFinEquiv finSumFinEquiv
  have hL (k : Fin p) : w (Fin.castAdd q k) = Vᗮ.starProjection (u k) :=
    Fin.append_left _ _ k
  have hR (k : Fin q) : w (Fin.natAdd p k) = v k :=
    Fin.append_right _ _ k
  have hsub : G = Matrix.fromBlocks (Matrix.gram 𝕜 (Vᗮ.starProjection ∘ u))
      (Matrix.of fun i j ↦ ⟪Vᗮ.starProjection (u i), v j⟫_𝕜) 0 (Matrix.gram 𝕜 v) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp [G, hL]
    · simp [G, hL, hR]
    · simp only [G, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, Matrix.gram_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        hL, hR]
      exact inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
        (Vᗮ.starProjection_apply_mem (u j))
    · simp [G, hR]
  have hdet : (Matrix.gram 𝕜 w).det =
      (Matrix.gram 𝕜 (Vᗮ.starProjection ∘ u)).det * (Matrix.gram 𝕜 v).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (Matrix.gram 𝕜 w)]
    change G.det = _
    rw [hsub, Matrix.det_fromBlocks_zero₂₁]
  have hp : p = finrank 𝕜 U := by rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hgram := Matrix.det_gram_starProjection_orthogonal U V hp fun i ↦
    Submodule.subset_span (Set.mem_range_self i)
  change (Matrix.gram 𝕜 w).det = _
  rw [hdet, hgram]

/-- **Norm of a real exterior product**: for all `u : Fin p → E` and `v : Fin q → E`,
`‖(u₀ ∧ ⋯ ∧ uₚ₋₁) ∧ (v₀ ∧ ⋯ ∧ v_{q-1})‖ =
‖u₀ ∧ ⋯ ∧ uₚ₋₁‖ * ‖v₀ ∧ ⋯ ∧ v_{q-1}‖ * sin Υ([u], [v])`. -/
theorem norm_ιMulti_append {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : Fin p → E) (v : Fin q → E) :
    ‖ιMulti ℝ (p + q) (Fin.append u v)‖ =
      ‖ιMulti ℝ p u‖ * ‖ιMulti ℝ q v‖ *
        (Submodule.span ℝ (Set.range u)).sinDisjointness (Submodule.span ℝ (Set.range v)) := by
  by_cases hu : LinearIndependent ℝ u
  · by_cases hv : LinearIndependent ℝ v
    · rw [ιMulti_append_eq_starProjection_orthogonal u hv]
      refine (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Submodule.sinDisjointness_nonneg _ _))).1 ?_
      rw [norm_ιMulti_sq, det_gram_append_starProjection_orthogonal v hu]
      simp only [RCLike.ofReal_real_eq_id, id_eq, ← norm_ιMulti_sq]
      ring
    · have hdep : ¬ LinearIndependent ℝ (Fin.append u v) := fun h ↦
        hv (by simpa [Function.comp_def] using h.comp (Fin.natAdd p) (Fin.natAdd_injective q p))
      have hv0 : ιMulti ℝ q v = 0 := not_not.mp ((ιMulti_ne_zero_iff v).not.mpr hv)
      have huv0 : ιMulti ℝ (p + q) (Fin.append u v) = 0 :=
        not_not.mp ((ιMulti_ne_zero_iff (Fin.append u v)).not.mpr hdep)
      simp [hv0, huv0]
  · have hdep : ¬ LinearIndependent ℝ (Fin.append u v) := fun h ↦
      hu (by simpa [Function.comp_def] using h.comp (Fin.castAdd q) (Fin.castAdd_injective p q))
    have hu0 : ιMulti ℝ p u = 0 := not_not.mp ((ιMulti_ne_zero_iff u).not.mpr hu)
    have huv0 : ιMulti ℝ (p + q) (Fin.append u v) = 0 :=
      not_not.mp ((ιMulti_ne_zero_iff (Fin.append u v)).not.mpr hdep)
    simp [hu0, huv0]

/-- **Norm of a complex exterior product**: for all `u : Fin p → E` and `v : Fin q → E`,
`‖(u₀ ∧ ⋯ ∧ uₚ₋₁) ∧ (v₀ ∧ ⋯ ∧ v_{q-1})‖ =
‖u₀ ∧ ⋯ ∧ uₚ₋₁‖ * ‖v₀ ∧ ⋯ ∧ v_{q-1}‖ * sin Υ([u], [v])`. -/
theorem norm_ιMulti_append_complex {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (u : Fin p → E) (v : Fin q → E) :
    ‖ιMulti ℂ (p + q) (Fin.append u v)‖ =
      ‖ιMulti ℂ p u‖ * ‖ιMulti ℂ q v‖ *
        (Submodule.span ℂ (Set.range u)).sinDisjointness (Submodule.span ℂ (Set.range v)) := by
  by_cases hu : LinearIndependent ℂ u
  · by_cases hv : LinearIndependent ℂ v
    · rw [ιMulti_append_eq_starProjection_orthogonal u hv]
      refine (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Submodule.sinDisjointness_nonneg _ _))).1 ?_
      rw [norm_ιMulti_sq_complex, det_gram_append_starProjection_orthogonal v hu, mul_assoc,
        show (algebraMap ℝ ℂ ((Submodule.span ℂ (Set.range u)).sinDisjointness
            (Submodule.span ℂ (Set.range v)) ^ 2) *
            ((Matrix.gram ℂ u).det * (Matrix.gram ℂ v).det)).re =
            (Submodule.span ℂ (Set.range u)).sinDisjointness
              (Submodule.span ℂ (Set.range v)) ^ 2 *
            ((Matrix.gram ℂ u).det * (Matrix.gram ℂ v).det).re from
          Complex.re_ofReal_mul _ _,
        ← ofReal_norm_ιMulti_sq_complex u, ← ofReal_norm_ιMulti_sq_complex v,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · have hdep : ¬ LinearIndependent ℂ (Fin.append u v) := fun h ↦
        hv (by simpa [Function.comp_def] using h.comp (Fin.natAdd p) (Fin.natAdd_injective q p))
      have hv0 : ιMulti ℂ q v = 0 := not_not.mp ((ιMulti_ne_zero_iff v).not.mpr hv)
      have huv0 : ιMulti ℂ (p + q) (Fin.append u v) = 0 :=
        not_not.mp ((ιMulti_ne_zero_iff (Fin.append u v)).not.mpr hdep)
      simp [hv0, huv0]
  · have hdep : ¬ LinearIndependent ℂ (Fin.append u v) := fun h ↦
      hu (by simpa [Function.comp_def] using h.comp (Fin.castAdd q) (Fin.castAdd_injective p q))
    have hu0 : ιMulti ℂ p u = 0 := not_not.mp ((ιMulti_ne_zero_iff u).not.mpr hu)
    have huv0 : ιMulti ℂ (p + q) (Fin.append u v) = 0 :=
      not_not.mp ((ιMulti_ne_zero_iff (Fin.append u v)).not.mpr hdep)
    simp [hu0, huv0]

/-- Real blade ratio formula for the disjointness factor of two spans of independent families. -/
theorem _root_.Submodule.sinDisjointness_eq_div {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Fin p → E} {v : Fin q → E} (hu : ιMulti ℝ p u ≠ 0) (hv : ιMulti ℝ q v ≠ 0) :
    (Submodule.span ℝ (Set.range u)).sinDisjointness (Submodule.span ℝ (Set.range v)) =
      ‖ιMulti ℝ (p + q) (Fin.append u v)‖ / (‖ιMulti ℝ p u‖ * ‖ιMulti ℝ q v‖) := by
  rw [norm_ιMulti_append, mul_div_cancel_left₀]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)

/-- Complex blade ratio formula for the disjointness factor of two spans of independent families. -/
theorem _root_.Submodule.sinDisjointness_eq_div_complex {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {u : Fin p → E} {v : Fin q → E} (hu : ιMulti ℂ p u ≠ 0) (hv : ιMulti ℂ q v ≠ 0) :
    (Submodule.span ℂ (Set.range u)).sinDisjointness (Submodule.span ℂ (Set.range v)) =
      ‖ιMulti ℂ (p + q) (Fin.append u v)‖ / (‖ιMulti ℂ p u‖ * ‖ιMulti ℂ q v‖) := by
  rw [norm_ιMulti_append_complex, mul_div_cancel_left₀]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)

private lemma ιMulti_snoc_eq_starProjection_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {p : ℕ} {u : Fin p → E} (hu : LinearIndependent 𝕜 u) (x : E) :
    let U := Submodule.span 𝕜 (Set.range u)
    ιMulti 𝕜 (p + 1) (Fin.snoc u x) =
      ιMulti 𝕜 (p + 1) (Fin.snoc u (Uᗮ.starProjection x)) := by
  let U := Submodule.span 𝕜 (Set.range u)
  let s : Finset (Fin (p + 1)) := Finset.univ.image Fin.castSucc
  have hcard : s.card = p := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective p), Finset.card_fin]
  have hrank : finrank 𝕜 U ≤ s.card := by
    rw [hcard, finrank_span_eq_card hu, Fintype.card_fin]
  refine U.ιMulti_eq_of_sub_mem s hrank ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_image.1 hi with ⟨j, _, rfl⟩
    simpa using Submodule.subset_span (Set.mem_range_self j)
  · intro i hi
    rcases Finset.mem_image.1 hi with ⟨j, _, rfl⟩
    simp
  · refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_)
    · rw [Fin.snoc_last, Fin.snoc_last, starProjection_orthogonal_val, sub_sub_cancel]
      exact U.starProjection_apply_mem x
    · exfalso
      exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private lemma det_gram_snoc_starProjection_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {p : ℕ} (u : Fin p → E) (x : E) :
    let U := Submodule.span 𝕜 (Set.range u)
    (Matrix.gram 𝕜 (Fin.snoc u (Uᗮ.starProjection x))).det =
      (Matrix.gram 𝕜 u).det * ((‖Uᗮ.starProjection x‖ ^ 2 : ℝ) : 𝕜) := by
  let U := Submodule.span 𝕜 (Set.range u)
  let w : Fin (p + 1) → E := Fin.snoc u (Uᗮ.starProjection x)
  let G := (Matrix.gram 𝕜 w).submatrix finSumFinEquiv finSumFinEquiv
  have hcast (k : Fin p) : w (Fin.castAdd 1 k) = u k := by
    simp [w, show Fin.castAdd 1 k = k.castSucc from rfl]
  have hlast (j : Fin 1) : w (Fin.natAdd p j) = Uᗮ.starProjection x := by
    have hj : Fin.natAdd p j = Fin.last p := Fin.ext (by simp)
    simp only [w, hj, Fin.snoc_last]
  have hsub : G = Matrix.fromBlocks (Matrix.gram 𝕜 u)
      (Matrix.of fun i _ ↦ ⟪u i, Uᗮ.starProjection x⟫_𝕜) 0
      (Matrix.of fun _ _ ↦ ((‖Uᗮ.starProjection x‖ ^ 2 : ℝ) : 𝕜)) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp [G, hcast]
    · simp [G, hcast, hlast]
    · simp only [G, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, Matrix.gram_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        hcast, hlast]
      exact inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j))
        (Uᗮ.starProjection_apply_mem x)
    · simp [G, hlast, inner_self_eq_norm_sq_to_K]
  change (Matrix.gram 𝕜 w).det = _
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (Matrix.gram 𝕜 w)]
  change G.det = _
  rw [hsub, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  simp [Matrix.det_unique]
  rfl

/-- Base-times-height formula for real blades:
`‖u₀ ∧ ⋯ ∧ uₚ₋₁ ∧ x‖ = ‖u₀ ∧ ⋯ ∧ uₚ₋₁‖ * ‖P_{[u]ᗮ} x‖`. -/
theorem norm_ιMulti_snoc {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : Fin p → E) (x : E) :
    ‖ιMulti ℝ (p + 1) (Fin.snoc u x)‖ =
      ‖ιMulti ℝ p u‖ * ‖(Submodule.span ℝ (Set.range u))ᗮ.starProjection x‖ := by
  by_cases hu : LinearIndependent ℝ u
  · rw [ιMulti_snoc_eq_starProjection_orthogonal hu x]
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
    rw [norm_ιMulti_sq, det_gram_snoc_starProjection_orthogonal u x,
      RCLike.ofReal_real_eq_id, id_eq, ← norm_ιMulti_sq u, mul_pow]
  · have hdep : ¬ LinearIndependent ℝ (Fin.snoc u x) := fun h ↦
      hu (by simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective p))
    have hu0 : ιMulti ℝ p u = 0 := not_not.mp ((ιMulti_ne_zero_iff u).not.mpr hu)
    have hux0 : ιMulti ℝ (p + 1) (Fin.snoc u x) = 0 :=
      not_not.mp ((ιMulti_ne_zero_iff (Fin.snoc u x)).not.mpr hdep)
    simp [hu0, hux0]

/-- Base-times-height formula for complex blades:
`‖u₀ ∧ ⋯ ∧ uₚ₋₁ ∧ x‖ = ‖u₀ ∧ ⋯ ∧ uₚ₋₁‖ * ‖P_{[u]ᗮ} x‖`. -/
theorem norm_ιMulti_snoc_complex {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (u : Fin p → E) (x : E) :
    ‖ιMulti ℂ (p + 1) (Fin.snoc u x)‖ =
      ‖ιMulti ℂ p u‖ * ‖(Submodule.span ℂ (Set.range u))ᗮ.starProjection x‖ := by
  by_cases hu : LinearIndependent ℂ u
  · rw [ιMulti_snoc_eq_starProjection_orthogonal hu x]
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
    rw [norm_ιMulti_sq_complex, det_gram_snoc_starProjection_orthogonal u x,
      mul_comm (Matrix.gram ℂ u).det,
      show (algebraMap ℝ ℂ (‖(Submodule.span ℂ (Set.range u))ᗮ.starProjection x‖ ^ 2) *
          (Matrix.gram ℂ u).det).re =
          ‖(Submodule.span ℂ (Set.range u))ᗮ.starProjection x‖ ^ 2 *
            (Matrix.gram ℂ u).det.re from Complex.re_ofReal_mul _ _,
      ← norm_ιMulti_sq_complex u, mul_pow]
    ring
  · have hdep : ¬ LinearIndependent ℂ (Fin.snoc u x) := fun h ↦
      hu (by simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective p))
    have hu0 : ιMulti ℂ p u = 0 := not_not.mp ((ιMulti_ne_zero_iff u).not.mpr hu)
    have hux0 : ιMulti ℂ (p + 1) (Fin.snoc u x) = 0 :=
      not_not.mp ((ιMulti_ne_zero_iff (Fin.snoc u x)).not.mpr hdep)
    simp [hu0, hux0]

end BladeProjectionAndWedge

end exteriorPower

namespace Submodule

section IsometryAndComplexReal

private lemma starProjection_map_linearIsometry {𝕜 E E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    (e : E →ₗᵢ[𝕜] E') (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    [(V.map e.toLinearMap).HasOrthogonalProjection] (x : E) :
    (V.map e.toLinearMap).starProjection (e x) = e (V.starProjection x) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (V.starProjection_apply_mem x)) fun w hw ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
  rw [LinearIsometry.coe_toLinearMap, ← map_sub, e.inner_map_map,
    V.starProjection_inner_eq_zero x v hv]

private lemma starProjection_orthogonal_map_linearIsometry {𝕜 E E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    (e : E →ₗᵢ[𝕜] E') (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    [(V.map e.toLinearMap).HasOrthogonalProjection] (x : E) :
    (V.map e.toLinearMap)ᗮ.starProjection (e x) = e (Vᗮ.starProjection x) := by
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val, map_sub,
    starProjection_map_linearIsometry]

/-- A linear isometry `e : E →ₗᵢ[𝕜] E'` preserves `Submodule.sinDisjointness`. -/
theorem sinDisjointness_map_linearIsometry {𝕜 E E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    (e : E →ₗᵢ[𝕜] E') (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] :
    (U.map e.toLinearMap).sinDisjointness (V.map e.toLinearMap) = U.sinDisjointness V := by
  let f : U ≃ₗ[𝕜] ↥(U.map e.toLinearMap) :=
    LinearEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨e (x : E), Submodule.mem_map_of_mem x.property⟩
         map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
         map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _) } :
        U →ₗ[𝕜] ↥(U.map e.toLinearMap))
      ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let eU : U ≃ₗᵢ[𝕜] ↥(U.map e.toLinearMap) :=
    { toLinearEquiv := f
      norm_map' := fun x ↦ e.norm_map x }
  have hcomp : ((U.map e.toLinearMap).sinThetaEmbedding (V.map e.toLinearMap) :
        ↥(U.map e.toLinearMap) →ₗ[𝕜] E') ∘ₗ eU.toLinearMap =
      e.toLinearMap ∘ₗ (U.sinThetaEmbedding V : U →ₗ[𝕜] E) := by
    ext x
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
      sinThetaEmbedding_apply]
    exact starProjection_orthogonal_map_linearIsometry e V (x : E)
  have hl := LinearMap.normDet_comp_of_finrank_eq eU.toLinearMap
    ((U.map e.toLinearMap).sinThetaEmbedding (V.map e.toLinearMap) :
      ↥(U.map e.toLinearMap) →ₗ[𝕜] E') eU.toLinearEquiv.finrank_eq
  have hr := LinearMap.normDet_comp (U.sinThetaEmbedding V : U →ₗ[𝕜] E) e.toLinearMap
  have hdom : (e.toLinearMap.domRestrict (U.sinThetaEmbedding V : U →ₗ[𝕜] E).range).normDet = 1 :=
    (e.comp (U.sinThetaEmbedding V : U →ₗ[𝕜] E).range.subtypeₗᵢ).normDet_eq_one
  rw [hcomp, hr, hdom, one_mul] at hl
  rw [show (eU.toLinearEquiv : U →ₗ[𝕜] ↥(U.map e.toLinearMap)) = eU.toLinearIsometry.toLinearMap
      from rfl,
    eU.toLinearIsometry.normDet_eq_one, mul_one] at hl
  simpa [sinDisjointness_def] using hl.symm

/-- A linear isometry `e : E →ₗᵢ[𝕜] E'` preserves `Submodule.disjointnessAngle`. -/
theorem disjointnessAngle_map_linearIsometry {𝕜 E E' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    (e : E →ₗᵢ[𝕜] E') (U V : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] :
    (U.map e.toLinearMap).disjointnessAngle (V.map e.toLinearMap) = U.disjointnessAngle V := by
  rw [disjointnessAngle_def, disjointnessAngle_def, sinDisjointness_map_linearIsometry]

/-- Restricting scalars of a finite-dimensional complex submodule to `ℝ` preserves finite
dimensionality. -/
instance (priority := 500) finiteDimensional_restrictScalars {E : Type*} [AddCommGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] (U : Submodule ℂ E) [FiniteDimensional ℂ U] :
    FiniteDimensional ℝ ↥(U.restrictScalars ℝ) := by
  have hfinU : FiniteDimensional ℝ ↥U := FiniteDimensional.trans ℝ ℂ ↥U
  let e : ↥U ≃ₗ[ℝ] ↥(U.restrictScalars ℝ) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finiteDimensional

section LocalComplexToReal

attribute [local instance] InnerProductSpace.complexToReal

/-- Under `InnerProductSpace.complexToReal`, restricting scalars from `ℂ` to `ℝ` squares
`Submodule.sinDisjointness`. -/
theorem sinDisjointness_restrictScalars {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : Submodule ℂ E) [FiniteDimensional ℂ U] [V.HasOrthogonalProjection] :
    (U.restrictScalars ℝ).sinDisjointness (V.restrictScalars ℝ) = U.sinDisjointness V ^ 2 := by
  let eU : ↥U ≃ₗᵢ[ℝ] ↥(U.restrictScalars ℝ) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hmap : ((U.restrictScalars ℝ).sinThetaEmbedding (V.restrictScalars ℝ) :
        ↥(U.restrictScalars ℝ) →ₗ[ℝ] E) =
      (LinearIsometry.id : E →ₗᵢ[ℝ] E).toLinearMap ∘ₗ
        (U.sinThetaEmbedding V : U →ₗ[ℂ] E).restrictScalars ℝ ∘ₗ eU.symm.toLinearMap := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      sinThetaEmbedding_apply, Submodule.orthogonal_restrictScalars,
      Submodule.starProjection_restrictScalars_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.id_apply, LinearMap.restrictScalars_apply]
    rfl
  have hd := LinearMap.normDet_comp_realLinearIsometryEquiv eU
    (LinearIsometry.id : E →ₗᵢ[ℝ] E) (U.sinThetaEmbedding V : U →ₗ[ℂ] E)
  rw [← hmap] at hd
  simpa [sinDisjointness_def] using hd

end LocalComplexToReal

/-- Any `ℝ`-linear isometry `e : E →ₗᵢ[ℝ] E'` from a complex inner product space into a real one
squares `U.sinDisjointness V` on the realified images of `U` and `V` (stated without
`InnerProductSpace.complexToReal` in the signature). -/
theorem sinDisjointness_map_realIsometry_complex {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (e : E →ₗᵢ[ℝ] E') (U V : Submodule ℂ E) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] :
    ((U.restrictScalars ℝ).map e.toLinearMap).sinDisjointness
        ((V.restrictScalars ℝ).map e.toLinearMap) = U.sinDisjointness V ^ 2 := by
  let instE : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [sinDisjointness_map_linearIsometry e (U.restrictScalars ℝ) (V.restrictScalars ℝ),
    sinDisjointness_restrictScalars U V]

end IsometryAndComplexReal

section Witnesses

/-- Coinciding lines in `EuclideanSpace 𝕜 (Fin 2)` have `sinDisjointness = 0` and
`disjointnessAngle = 0`. -/
theorem sinDisjointness_finTwo_zero_witness (𝕜 : Type*) [RCLike 𝕜] :
    let e0 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
    (Submodule.span 𝕜 {e0}).sinDisjointness (Submodule.span 𝕜 {e0}) = 0 ∧
      (Submodule.span 𝕜 {e0}).disjointnessAngle (Submodule.span 𝕜 {e0}) = 0 := by
  dsimp only
  have hne : (WithLp.toLp 2 (![1, 0] : Fin 2 → 𝕜)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) h
    simp at h0
  have hfin : 0 < finrank 𝕜 (Submodule.span 𝕜 {(WithLp.toLp 2 (![1, 0] : Fin 2 → 𝕜))}) := by
    rw [finrank_span_singleton hne]
    exact one_pos
  have hs := sinDisjointness_self_of_finrank_pos _ hfin
  refine ⟨hs, ?_⟩
  rw [disjointnessAngle_def, hs, Real.arcsin_zero]

/-- Orthogonal lines in `EuclideanSpace 𝕜 (Fin 2)` have `sinDisjointness = 1` and
`disjointnessAngle = π / 2`. -/
theorem sinDisjointness_finTwo_pi_div_two_witness (𝕜 : Type*) [RCLike 𝕜] :
    let e0 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
    (Submodule.span 𝕜 {e0}).sinDisjointness (Submodule.span 𝕜 {e1}) = 1 ∧
      (Submodule.span 𝕜 {e0}).disjointnessAngle (Submodule.span 𝕜 {e1}) = Real.pi / 2 := by
  dsimp only
  have horth : Submodule.span 𝕜 {(WithLp.toLp 2 (![1, 0] : Fin 2 → 𝕜))} ⟂
      Submodule.span 𝕜 {(WithLp.toLp 2 (![0, 1] : Fin 2 → 𝕜))} := by
    rw [Submodule.isOrtho_span]
    intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  refine ⟨(sinDisjointness_eq_one_iff _ _).2 horth, ?_⟩
  rw [disjointnessAngle_eq_pi_div_two_iff]
  exact horth

/-- Lines at `45°` (`(1, 0)` and `(1, 1)`) in `EuclideanSpace ℝ (Fin 2)` have
`sinDisjointness = √2 / 2` and `disjointnessAngle = π / 4`. -/
theorem sinDisjointness_finTwo_pi_div_four_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (Submodule.span ℝ {e0}).sinDisjointness (Submodule.span ℝ {w}) = √2 / 2 ∧
      (Submodule.span ℝ {e0}).disjointnessAngle (Submodule.span ℝ {w}) = Real.pi / 4 := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have he0 : exteriorPower.ιMulti ℝ 1 ![e0] ≠ 0 := by
    rw [exteriorPower.ιMulti_ne_zero_iff, linearIndependent_unique_iff]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e0] at h0
  have hw : exteriorPower.ιMulti ℝ 1 ![w] ≠ 0 := by
    rw [exteriorPower.ιMulti_ne_zero_iff, linearIndependent_unique_iff]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [w] at h0
  have hset : ∀ x : EuclideanSpace ℝ (Fin 2), Set.range ![x] = {x} := fun x ↦ by
    ext y
    simp
  have hdiv : (Submodule.span ℝ {e0}).sinDisjointness (Submodule.span ℝ {w}) =
      ‖exteriorPower.ιMulti ℝ (1 + 1) (Fin.append ![e0] ![w])‖ /
        (‖exteriorPower.ιMulti ℝ 1 ![e0]‖ * ‖exteriorPower.ιMulti ℝ 1 ![w]‖) := by
    simpa [hset] using Submodule.sinDisjointness_eq_div he0 hw
  have hn1 : ‖exteriorPower.ιMulti ℝ 1 ![e0]‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_unique, Matrix.gram_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [e0]
  have hn2 : ‖exteriorPower.ιMulti ℝ 1 ![w]‖ = √2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).1 ?_
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_unique, Matrix.gram_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Real.sq_sqrt zero_le_two]
    norm_num [w]
  have hn12 : ‖exteriorPower.ιMulti ℝ (1 + 1) (Fin.append ![e0] ![w])‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    have h0 : Fin.append ![e0] ![w] 0 = e0 := Fin.append_left ![e0] ![w] 0
    have h1 : Fin.append ![e0] ![w] 1 = w := Fin.append_right ![e0] ![w] 0
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, h0, h1, PiLp.inner_apply, Fin.sum_univ_two, e0, w]
    norm_num
  have hsin : (Submodule.span ℝ {e0}).sinDisjointness (Submodule.span ℝ {w}) = √2 / 2 := by
    rw [hdiv, hn1, hn2, hn12, one_mul,
      div_eq_div_iff (Real.sqrt_ne_zero'.2 zero_lt_two) two_ne_zero]
    nlinarith [Real.sq_sqrt zero_le_two]
  refine ⟨hsin, ?_⟩
  rw [disjointnessAngle_def, hsin, ← Real.sin_pi_div_four, Real.arcsin_sin]
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

end Witnesses

end Submodule
