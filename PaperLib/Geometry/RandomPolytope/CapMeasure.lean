module

public import PaperLib.Geometry.RandomPolytope.BoundaryCap

import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tangent Ellipsoids and Asymptotic Measure of `C²_+` Boundary Caps

Exact volume of tangent Hessian ellipsoids `ConvexBody.tangentEllipsoid`, uniform two-sided
tangent-ellipsoid sandwich for projected boundary caps, and uniform `(dim E - 1)`-dimensional
Euclidean Hausdorff and weighted-density measure asymptotics for small boundary caps of `C²_+`
convex bodies.

## Main declarations

- **Tangent ellipsoids & exact volume** (`ConvexBody`): `ConvexBody.tangentEllipsoid`,
  `ConvexBody.tangentEllipsoid_def`, `ConvexBody.volume_tangentEllipsoid`.
- **Ellipsoid sandwich & cap measure asymptotics** (`ConvexBody`):
  `ConvexBody.IsC2Plus.exists_boundaryCap_proj_sandwich`,
  `ConvexBody.IsC2Plus.exists_boundaryCap_hausdorffMeasure_bounds`,
  `ConvexBody.IsC2Plus.exists_boundaryCap_withDensity_bounds`.
- **Non-vacuity witness** (`ConvexBody`): `ConvexBody.tangentEllipsoid_unitBall_two_witness`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

private lemma sphere_val_ne_zero''' {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

section CapMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. Tangent Quadratic Ellipsoid and Exact Volume -/

/-- The **tangent quadratic ellipsoid** in `(ℝ ∙ u)ᗮ` of level `ρ` associated with the tangential
Hessian `T = tangentialHessian K.innerSupportFun u`:
`{z : (ℝ ∙ u)ᗮ | ∃ w : (ℝ ∙ u)ᗮ, T w = z ∧ ⟪w, z⟫ ≤ ρ}`. -/
def tangentEllipsoid (K : ConvexBody E) (u : E) (ρ : ℝ) : Set (ℝ ∙ u)ᗮ :=
  {z | ∃ w : (ℝ ∙ u)ᗮ, tangentialHessian K.innerSupportFun u w = z ∧ ⟪w, z⟫ ≤ ρ}

/-- Definitional unfolding of `ConvexBody.tangentEllipsoid`. -/
theorem tangentEllipsoid_def (K : ConvexBody E) (u : E) (ρ : ℝ) :
    K.tangentEllipsoid u ρ =
      {z : (ℝ ∙ u)ᗮ | ∃ w : (ℝ ∙ u)ᗮ, tangentialHessian K.innerSupportFun u w = z ∧ ⟪w, z⟫ ≤ ρ} :=
  (rfl)

/-- Exact volume of `K.tangentEllipsoid u ρ` in `(ℝ ∙ u)ᗮ`:
`unitBallVol (dim E - 1) * √(det T_u) * ρ ^ ((dim E - 1) / 2)`. -/
theorem volume_tangentEllipsoid [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E)
    (u : Metric.sphere (0 : E) 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.tangentEllipsoid (u : E) ρ) =
      ENNReal.ofReal (ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
        Real.sqrt (LinearMap.det (tangentialHessian K.innerSupportFun (u : E))) *
        ρ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  let H : Submodule ℝ E := (ℝ ∙ (u : E))ᗮ
  set m := Module.finrank ℝ E - 1
  have hm_eq : Module.finrank ℝ H = m := by
    change Module.finrank ℝ (ℝ ∙ (u : E))ᗮ = m
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
    rw [finrank_span_singleton (sphere_val_ne_zero''' u)] at hsum; omega
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  let T : H →ₗ[ℝ] H := tangentialHessian K.innerSupportFun (u : E)
  have hsym : T.IsSymmetric := tangentialHessian_isSymmetric hKdiff (sphere_val_ne_zero''' u)
  let b := hsym.eigenvectorBasis hm_eq
  let lam := hsym.eigenvalues hm_eq
  have hlam_pos : ∀ i : Fin m, 0 < lam i := fun i ↦ by
    have hbi_ne : b i ≠ 0 := fun h0 ↦ by
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hpos := hK.tangentialHessian_pos u hbi_ne
    change 0 < ⟪T (b i), b i⟫ at hpos
    rwa [hsym.apply_eigenvectorBasis hm_eq i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at hpos
  let S : H →ₗ[ℝ] H := b.toBasis.constr ℝ fun i ↦ Real.sqrt (lam i) • b i
  let Sinv : H →ₗ[ℝ] H := b.toBasis.constr ℝ fun i ↦ (Real.sqrt (lam i))⁻¹ • b i
  have hSb : ∀ i : Fin m, S (b i) = Real.sqrt (lam i) • b i :=
    fun i ↦ b.toBasis.constr_basis ℝ _ i
  have hSinvb : ∀ i : Fin m, Sinv (b i) = (Real.sqrt (lam i))⁻¹ • b i :=
    fun i ↦ b.toBasis.constr_basis ℝ _ i
  have hS_sq : ∀ w : H, S (S w) = T w := fun w ↦ by
    rw [← b.sum_repr' w]
    dsimp only [T]
    simp only [map_sum, map_smul, hSb, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Real.mul_self_sqrt (hlam_pos i).le]
    have hTbi : tangentialHessian K.innerSupportFun (u : E) (b i) = lam i • b i := by
      rw [hsym.apply_eigenvectorBasis hm_eq i]; simp [b, lam]
    rw [hTbi, smul_smul]
  have hS_sym : S.IsSymmetric := fun x y ↦ by
    rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [map_sum, map_smul, hSb, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; ring
    · simp [b.orthonormal.2 (Ne.symm hij)]
  have hS_Sinv : ∀ y : H, S (Sinv y) = y := fun y ↦ by
    conv_lhs => rw [← b.sum_repr' y]
    conv_rhs => rw [← b.sum_repr' y]
    simp only [map_sum, map_smul, hSinvb, hSb, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne', mul_one]
  have himg_ell : K.tangentEllipsoid (u : E) ρ = S '' Metric.closedBall (0 : H) (Real.sqrt ρ) := by
    ext z; rw [tangentEllipsoid_def]; constructor
    · rintro ⟨w, hTw, hwz⟩
      refine ⟨S w, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (S w))]
        refine Real.sqrt_le_sqrt ?_
        rw [← real_inner_self_eq_norm_sq, hS_sym w (S w), hS_sq w, hTw]
        exact hwz
      · exact (hS_sq w).trans hTw
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Sinv y, by rw [← hS_sq, hS_Sinv], ?_⟩
      have hy_sq : ‖y‖ ^ 2 ≤ ρ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        exact (pow_le_pow_left₀ (norm_nonneg y) hy 2).trans_eq (Real.sq_sqrt hρ)
      have heq_in : ⟪Sinv y, S y⟫ = ⟪y, y⟫ := by
        rw [← hS_sym (Sinv y) y, hS_Sinv y]
      rwa [heq_in, real_inner_self_eq_norm_sq]
  have hdet_S : LinearMap.det S = Real.sqrt (LinearMap.det T) := by
    have hdiag_S : S.toMatrix b.toBasis b.toBasis =
        Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) := by
      ext i j; simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hSb, map_smul,
        Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij]
    have hdetT : LinearMap.det T = ∏ i : Fin m, lam i := by
      rw [← LinearMap.det_toMatrix b.toBasis, hsym.toMatrix_eigenvectorBasis hm_eq,
        Matrix.det_diagonal]
      simp [lam]
    rw [← LinearMap.det_toMatrix b.toBasis, hdiag_S, Matrix.det_diagonal, hdetT]
    clear hdiag_S hdetT
    have hprod : (∏ i : Fin m, Real.sqrt (lam i)) ^ 2 = ∏ i : Fin m, lam i := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hlam_pos i).le
    rw [← hprod, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _)]
  have hvol_ball : (volume : Measure H) (Metric.closedBall (0 : H) (Real.sqrt ρ)) =
      ENNReal.ofReal (ConvexBody.unitBallVol m * (Real.sqrt ρ) ^ m) := by
    have hunit : (volume : Measure H).real (Metric.ball (0 : H) 1) = ConvexBody.unitBallVol m := by
      rw [TauCeti.volume_real_unitBall, ConvexBody.unitBallVol_def, TauCeti.volume_real_unitBall,
        finrank_euclideanSpace_fin, hm_eq]
    rw [Measure.addHaar_closedBall (volume : Measure H) 0 (Real.sqrt_nonneg ρ), hm_eq,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← Measure.real_def, hunit,
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg ρ) m), mul_comm]
  have hrpow : (Real.sqrt ρ) ^ m = ρ ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul hρ,
      show (m : ℝ) = (Module.finrank ℝ E : ℝ) - 1 by
        dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one],
      one_div_mul_eq_div]
  rw [himg_ell, Measure.addHaar_image_linearMap, hdet_S, abs_of_nonneg (Real.sqrt_nonneg _),
    hvol_ball, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hrpow]
  congr 1; ring

/-! ### 2. Uniform Ellipsoid Sandwich for Projected Boundary Caps -/

private lemma tangentialHessian_surjective {K : ConvexBody E} (hK : K.IsC2Plus)
    (u : Metric.sphere (0 : E) 1) :
    Function.Surjective (tangentialHessian K.innerSupportFun (u : E)) := by
  rw [← LinearMap.injective_iff_surjective]
  intro v₁ v₂ heq
  rw [← sub_eq_zero]
  by_contra hne
  have hpos := hK.tangentialHessian_pos u hne
  change 0 < ⟪tangentialHessian K.innerSupportFun (u : E) (v₁ - v₂), v₁ - v₂⟫ at hpos
  rw [map_sub, heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

private lemma boundaryCap_taylor_ellipsoid_compare {K : ConvexBody E} (hK : K.IsC2Plus)
    {lam_min c₀ : ℝ} (hlam : 0 < lam_min) (hc₀ : 0 < c₀)
    (hspec_low : ∀ (u : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (u : E))ᗮ),
      lam_min * ‖(v : E)‖ ^ 2 ≤ ⟪tangentialHessian K.innerSupportFun (u : E) v, v⟫) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ {u v : E}, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ ≤ δ →
      ∀ w : (ℝ ∙ u)ᗮ, tangentialHessian K.innerSupportFun u w =
          K.capProj u (gradient K.innerSupportFun v) →
        ∃ q : ℝ, 0 ≤ q ∧
          |⟪w, tangentialHessian K.innerSupportFun u w⟫ - q| ≤ c₀ * q ∧
          |2 * (K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) - q| ≤ c₀ * q := by
  have hKdiff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E) := (isC2Plus_iff.mp hK).1
  let ε : ℝ := min (lam_min / 2) (c₀ * lam_min / 6)
  have hε_pos : 0 < ε := lt_min (half_pos hlam) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_half, htaylor⟩ := hK.boundaryCap_tangent_taylor hε_pos
  refine ⟨δ, hδ_pos, hδ_half, fun {u v} hu hv hvu w hw ↦ ?_⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let u_sph : Metric.sphere (0 : E) 1 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let T := tangentialHessian K.innerSupportFun u
  let w_perp : (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v
  let z₀ : (ℝ ∙ u)ᗮ := T w_perp
  let e : (ℝ ∙ u)ᗮ := T w - z₀
  let w_e : (ℝ ∙ u)ᗮ := w - w_perp
  have hTe : T w_e = e := by simp [w_e, e, z₀, map_sub]
  have ⟨ht1, ht2⟩ := htaylor hu hv hvu
  have he_eq : (e : E) = ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto (gradient K.innerSupportFun v -
      gradient K.innerSupportFun u) - T w_perp : E) := by
    dsimp only [e, z₀]
    rw [Submodule.coe_sub]; congr 1
    change ((T w : (ℝ ∙ u)ᗮ) : E) = _; rw [hw, capProj_def]
  have he_norm : ‖(e : E)‖ ≤ ε * ‖(w_perp : E)‖ := he_eq ▸ ht1
  have hwe_low : lam_min * ‖(w_e : E)‖ ^ 2 ≤ ⟪e, w_e⟫ := by
    rw [← hTe]; exact hspec_low u_sph w_e
  have hwe_norm : ‖(w_e : E)‖ ≤ (ε / lam_min) * ‖(w_perp : E)‖ := by
    by_cases h0 : ‖(w_e : E)‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖(w_e : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : lam_min * ‖(w_e : E)‖ ^ 2 ≤ ‖(e : E)‖ * ‖(w_e : E)‖ :=
        hwe_low.trans (real_inner_le_norm (e : E) (w_e : E))
      have h2 : lam_min * ‖(w_e : E)‖ ≤ ‖(e : E)‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; exact h2.trans he_norm
  have hsym : T.IsSymmetric := tangentialHessian_isSymmetric hKdiff hu_ne
  have hquad_diff : ⟪w, T w⟫ - ⟪w_perp, z₀⟫ = 2 * ⟪w_perp, e⟫ + ⟪w_e, e⟫ := by
    have hsplit : w = w_perp + w_e := by dsimp [w_e]; abel
    have hTsplit : T w = z₀ + e := by dsimp [e, z₀]; abel
    have hinner_sym : ⟪w_e, z₀⟫ = ⟪w_perp, e⟫ := by
      dsimp only [z₀]
      rw [← hTe, ← hsym w_perp w_e, real_inner_comm]
    conv_lhs => rw [hTsplit, hsplit]
    rw [inner_add_left, inner_add_right, inner_add_right, hinner_sym]; ring
  have hquad_abs : |⟪w, T w⟫ - ⟪w_perp, z₀⟫| ≤
      (2 * ε + ε ^ 2 / lam_min) * ‖(w_perp : E)‖ ^ 2 := by
    rw [hquad_diff]
    calc |2 * ⟪w_perp, e⟫ + ⟪w_e, e⟫|
        ≤ |2 * ⟪w_perp, e⟫| + |⟪w_e, e⟫| := abs_add_le _ _
      _ = 2 * |⟪(w_perp : E), (e : E)⟫| + |⟪(w_e : E), (e : E)⟫| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; rfl
      _ ≤ 2 * (‖(w_perp : E)‖ * ‖(e : E)‖) + (‖(w_e : E)‖ * ‖(e : E)‖) := by
          gcongr; exacts [abs_real_inner_le_norm _ _, abs_real_inner_le_norm _ _]
      _ ≤ 2 * (‖(w_perp : E)‖ * (ε * ‖(w_perp : E)‖)) +
            (((ε / lam_min) * ‖(w_perp : E)‖) * (ε * ‖(w_perp : E)‖)) := by gcongr
      _ = (2 * ε + ε ^ 2 / lam_min) * ‖(w_perp : E)‖ ^ 2 := by ring
  let q : ℝ := ⟪w_perp, z₀⟫
  have hq_ge : lam_min * ‖(w_perp : E)‖ ^ 2 ≤ q := by
    change _ ≤ ⟪w_perp, T w_perp⟫; rw [real_inner_comm]; exact hspec_low u_sph w_perp
  have hq_nn : 0 ≤ q := (mul_nonneg hlam.le (sq_nonneg _)).trans hq_ge
  have hwperp_sq : ‖(w_perp : E)‖ ^ 2 ≤ q / lam_min := (le_div_iff₀' hlam).mpr hq_ge
  have hε_lam : 2 * ε + ε ^ 2 / lam_min ≤ c₀ * lam_min := by
    have hε1 : ε ≤ lam_min / 2 := min_le_left _ _
    have hε2 : ε ≤ c₀ * lam_min / 6 := min_le_right _ _
    have hsq_le : ε ^ 2 / lam_min ≤ ε / 2 := by
      rw [div_le_iff₀ hlam]; nlinarith [hε_pos]
    linarith
  have hcoeff1 : (2 * ε + ε ^ 2 / lam_min) / lam_min ≤ c₀ := (div_le_iff₀ hlam).mpr hε_lam
  have hsq_nn : 0 ≤ ε ^ 2 / lam_min := by positivity
  have hcoeff2 : (2 * ε) / lam_min ≤ c₀ :=
    (div_le_div_of_nonneg_right (by linarith) hlam.le).trans hcoeff1
  refine ⟨q, hq_nn, ?_, ?_⟩
  · calc |⟪w, T w⟫ - q|
        ≤ (2 * ε + ε ^ 2 / lam_min) * ‖(w_perp : E)‖ ^ 2 := hquad_abs
      _ ≤ (2 * ε + ε ^ 2 / lam_min) * (q / lam_min) :=
          mul_le_mul_of_nonneg_left hwperp_sq (by positivity)
      _ = ((2 * ε + ε ^ 2 / lam_min) / lam_min) * q := by ring
      _ ≤ c₀ * q := mul_le_mul_of_nonneg_right hcoeff1 hq_nn
  · have h2 : |2 * (K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) - q| ≤
        2 * ε * ‖(w_perp : E)‖ ^ 2 := by
      have hq_sym : q = ⟪T w_perp, w_perp⟫ := by dsimp [q, z₀]; exact real_inner_comm _ _
      rw [hq_sym, show 2 * (K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) -
          ⟪T w_perp, w_perp⟫ =
          2 * ((K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) -
            (1 / 2 : ℝ) * ⟪T w_perp, w_perp⟫) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    calc |2 * (K.innerSupportFun u - ⟪gradient K.innerSupportFun v, u⟫) - q|
        ≤ 2 * ε * ‖(w_perp : E)‖ ^ 2 := h2
      _ ≤ 2 * ε * (q / lam_min) := mul_le_mul_of_nonneg_left hwperp_sq (by positivity)
      _ = ((2 * ε) / lam_min) * q := by ring
      _ ≤ c₀ * q := mul_le_mul_of_nonneg_right hcoeff2 hq_nn

/-- **Uniform tangent-ellipsoid sandwich for projected boundary caps**: for any `η ∈ (0, 1/2)`,
there exists `r₁ > 0` independent of `u` such that for all `u : Metric.sphere (0 : E) 1` and
`0 < r ≤ r₁`,
`K.tangentEllipsoid u (2 * r / (1 + η)) ⊆ K.capProj u '' K.boundaryCap u r` and
`K.capProj u '' K.boundaryCap u r ⊆ K.tangentEllipsoid u (2 * r / (1 - η))`. -/
theorem IsC2Plus.exists_boundaryCap_proj_sandwich {K : ConvexBody E} (hK : K.IsC2Plus)
    (hdim : 2 ≤ Module.finrank ℝ E) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ (u : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r → r ≤ r₁ →
      K.tangentEllipsoid (u : E) (2 * r / (1 + η)) ⊆
          K.capProj (u : E) '' K.boundaryCap (u : E) r ∧
      K.capProj (u : E) '' K.boundaryCap (u : E) r ⊆
          K.tangentEllipsoid (u : E) (2 * r / (1 - η)) := by
  have hSmooth := hK.isSmooth hdim
  let c₀ : ℝ := η / 3
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_lt1 : c₀ < 1 := by dsimp [c₀]; linarith
  obtain ⟨lam_min, lam_max, hlam_min, hlam_le, hspec⟩ :=
    hK.exists_tangentialHessian_spectral_bounds hdim
  have hlam_max : 0 < lam_max := hlam_min.trans_le hlam_le
  obtain ⟨δ, hδ_pos, -, hcmp⟩ := boundaryCap_taylor_ellipsoid_compare hK hlam_min hc₀_pos
    fun u v ↦ (hspec u v).1
  obtain ⟨M, hM_pos, houter⟩ := hK.exists_subset_closedBall_outer hdim
  obtain ⟨ℓ, hℓ_pos, hlip⟩ := hK.exists_lipschitz_outerNormal hdim
  obtain ⟨R, hR_pos, hroll⟩ := hK.exists_rolling_closedBall hdim
  let r₁ : ℝ := min ((δ / ℓ) ^ 2 / (2 * M))
    (min ((lam_min / 2) * (R / (2 * lam_max)) ^ 2)
      ((lam_min / 2) * (δ / (2 * ℓ * lam_max)) ^ 2))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨r₁, hr₁_pos, fun u {r} hr0 hr₁ ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    rw [tangentEllipsoid_def] at hz
    obtain ⟨w, hwT, hwz⟩ := hz
    have hw_sq : ‖(w : E)‖ ^ 2 ≤ 2 * r / lam_min := by
      have h1 : lam_min * ‖(w : E)‖ ^ 2 ≤ ⟪tangentialHessian K.innerSupportFun (u : E) w, w⟫ :=
        (hspec u w).1
      rw [hwT, real_inner_comm] at h1
      have h2 : ⟪w, z⟫ ≤ 2 * r := hwz.trans (div_le_self (by positivity) (by linarith))
      rw [le_div_iff₀' hlam_min]; exact h1.trans h2
    have hw_norm : ‖(w : E)‖ ≤ Real.sqrt (2 * r / lam_min) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hw_sq
    have hz_norm : ‖(z : E)‖ ≤ lam_max * Real.sqrt (2 * r / lam_min) := by
      rw [← hwT]; exact (hspec u w).2.2.trans (mul_le_mul_of_nonneg_left hw_norm hlam_max.le)
    have hz_halfR : ‖(z : E)‖ ≤ R / 2 := by
      have hr_b : 2 * r / lam_min ≤ (R / (2 * lam_max)) ^ 2 := by
        have := hr₁.trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [div_le_iff₀' hlam_min]; linarith
      calc ‖(z : E)‖ ≤ lam_max * Real.sqrt (2 * r / lam_min) := hz_norm
        _ ≤ lam_max * Real.sqrt ((R / (2 * lam_max)) ^ 2) := by gcongr
        _ = R / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp [hlam_max.ne']
    have hz_δ : 2 * ℓ * ‖(z : E)‖ ≤ δ := by
      have hr_b : 2 * r / lam_min ≤ (δ / (2 * ℓ * lam_max)) ^ 2 := by
        have := hr₁.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [div_le_iff₀' hlam_min]; linarith
      calc 2 * ℓ * ‖(z : E)‖ ≤ 2 * ℓ * (lam_max * Real.sqrt (2 * r / lam_min)) := by gcongr
        _ ≤ 2 * ℓ * (lam_max * Real.sqrt ((δ / (2 * ℓ * lam_max)) ^ 2)) := by gcongr
        _ = δ := by rw [Real.sqrt_sq (by positivity)]; field_simp [hℓ_pos.ne', hlam_max.ne']
    let x_u : E := gradient K.innerSupportFun (u : E)
    have hx_u_fr : x_u ∈ frontier (K : Set E) := hK.mem_frontier_gradient hu
    have hNx_u : K.outerNormal hSmooth x_u = (u : E) := hK.outerNormal_gradient hdim hu
    have hzu : ⟪(z : E), (u : E)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    let γ : ℝ → E := fun t ↦ x_u + (z : E) + t • (u : E)
    have hγ_cont : Continuous γ := by fun_prop
    let t_in : ℝ := -(2 * ‖(z : E)‖ ^ 2 / R)
    have ht_in_neg : t_in ≤ 0 := neg_nonpos.mpr (by positivity)
    have ht_in_ge : -R ≤ t_in := by
      have hsq : ‖(z : E)‖ ^ 2 ≤ R ^ 2 / 4 := by nlinarith [norm_nonneg (z : E)]
      dsimp [t_in]; rw [neg_le_neg_iff, div_le_iff₀ hR_pos]; nlinarith
    have hγ_in : γ t_in ∈ (K : Set E) := by
      refine hroll x_u hx_u_fr ?_
      rw [hNx_u, Metric.mem_closedBall, dist_eq_norm]
      have hvec : γ t_in - (x_u - R • (u : E)) = (z : E) + (R + t_in) • (u : E) := by
        dsimp [γ]; module
      have hsq : ‖γ t_in - (x_u - R • (u : E))‖ ^ 2 ≤ R ^ 2 := by
        rw [hvec, norm_add_sq_real, real_inner_smul_right, hzu, mul_zero, mul_zero, add_zero,
          norm_smul, mul_pow, Real.norm_eq_abs, hu, one_pow, mul_one, sq_abs]
        have h1 : (R + t_in) ^ 2 = R ^ 2 - 4 * ‖(z : E)‖ ^ 2 + 4 * ‖(z : E)‖ ^ 4 / R ^ 2 := by
          dsimp [t_in]; field_simp [hR_pos.ne']; ring
        have h2 : 4 * ‖(z : E)‖ ^ 4 / R ^ 2 ≤ ‖(z : E)‖ ^ 2 := by
          rw [div_le_iff₀ (pow_pos hR_pos 2)]
          have hsq4 : 4 * ‖(z : E)‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z : E)]
          nlinarith [sq_nonneg ‖(z : E)‖]
        linarith [sq_nonneg ‖(z : E)‖]
      nlinarith [norm_nonneg (γ t_in - (x_u - R • (u : E)))]
    have hγ_out : ∀ t : ℝ, 0 < t → γ t ∉ (K : Set E) := fun t ht hmem ↦ by
      have hle := K.inner_le_outerNormal hSmooth hx_u_fr hmem
      rw [hNx_u] at hle
      dsimp [γ] at hle
      rw [inner_add_right, inner_add_right, real_inner_comm (z : E) (u : E), hzu, add_zero,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
      have hself : ⟪(u : E), x_u⟫ = K.innerSupportFun (u : E) := by
        rw [real_inner_comm]
        exact inner_gradient_self_eq (isC2Plus_iff.mp hK).1
          (fun y _ hc ↦ K.innerSupportFun_smul_of_nonneg y hc) (sphere_val_ne_zero''' u)
      linarith
    let A : Set ℝ := Icc (-R) 1 ∩ γ ⁻¹' (K : Set E)
    have hA_cpt : IsCompact A := isCompact_Icc.inter_right (K.isClosed.preimage hγ_cont)
    set t₀ : ℝ := sSup A
    have ht₀_mem : t₀ ∈ A := hA_cpt.sSup_mem ⟨t_in, ⟨ht_in_ge, ht_in_neg.trans zero_le_one⟩, hγ_in⟩
    have ht₀_ub : t₀ ≤ 0 := by by_contra hgt; push Not at hgt; exact hγ_out t₀ hgt ht₀_mem.2
    have ht₀_lb : t_in ≤ t₀ := le_csSup hA_cpt.bddAbove
      ⟨⟨ht_in_ge, ht_in_neg.trans zero_le_one⟩, hγ_in⟩
    let x : E := γ t₀
    have hx_fr : x ∈ frontier (K : Set E) := ⟨subset_closure ht₀_mem.2, fun hx_int ↦ by
      obtain ⟨r_nhd, hr_nhd, hr_sub⟩ := Metric.mem_nhds_iff.mp
        (hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hx_int))
      set s : ℝ := t₀ + min (r_nhd / 2) (1 / 2)
      have hs_gt : t₀ < s := lt_add_of_pos_right t₀ (lt_min (half_pos hr_nhd) (by norm_num))
      have hs_in : γ s ∈ (K : Set E) := interior_subset <| hr_sub <| by
        rw [mem_ball, Real.dist_eq, show s - t₀ = min (r_nhd / 2) (1 / 2) by dsimp [s]; ring,
          abs_of_pos (lt_min (half_pos hr_nhd) (by norm_num))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_nhd)
      exact hs_gt.not_ge (le_csSup hA_cpt.bddAbove ⟨⟨ht₀_mem.1.1.trans hs_gt.le, by
        dsimp [s]; linarith [min_le_right (r_nhd / 2) (1 / 2)]⟩, hs_in⟩)⟩
    have hproj_x : K.capProj (u : E) x = z := Subtype.ext <| by
      rw [capProj_def]
      change (ℝ ∙ (u : E))ᗮ.starProjection (x - x_u) = (z : E)
      have horth : (u : E) ∈ (ℝ ∙ (u : E))ᗮᗮ :=
        Submodule.le_orthogonal_orthogonal (ℝ ∙ (u : E)) (Submodule.mem_span_singleton_self _)
      rw [show x - x_u = (z : E) + t₀ • (u : E) by dsimp [x, γ]; abel, map_add, map_smul,
        (ℝ ∙ (u : E))ᗮ.starProjection_eq_self_iff.mpr z.property,
        (ℝ ∙ (u : E))ᗮ.starProjection_apply_eq_zero_iff.mpr horth, smul_zero, add_zero]
    have hx_dist : ‖x - x_u‖ ≤ 2 * ‖(z : E)‖ := by
      have ht₀_abs : |t₀| ≤ ‖(z : E)‖ := by
        rw [abs_of_nonpos ht₀_ub]
        have hneg : -t₀ ≤ 2 * ‖(z : E)‖ ^ 2 / R := by linarith only [ht₀_lb]
        have h2z : 2 * ‖(z : E)‖ ^ 2 / R ≤ ‖(z : E)‖ := by
          rw [div_le_iff₀ hR_pos]; nlinarith only [hz_halfR, hR_pos, norm_nonneg (z : E)]
        exact hneg.trans h2z
      have hsq : ‖x - x_u‖ ^ 2 ≤ (2 * ‖(z : E)‖) ^ 2 := by
        rw [show x - x_u = (z : E) + t₀ • (u : E) by dsimp [x, γ]; abel,
          norm_add_sq_real, real_inner_smul_right, hzu, mul_zero, mul_zero, add_zero,
          norm_smul, mul_pow, Real.norm_eq_abs, hu, one_pow, mul_one, sq_abs]
        have ht0_sq : t₀ ^ 2 ≤ ‖(z : E)‖ ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t₀) ht₀_abs 2
        linarith only [ht0_sq, sq_nonneg ‖(z : E)‖]
      calc ‖x - x_u‖ = Real.sqrt (‖x - x_u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((2 * ‖(z : E)‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * ‖(z : E)‖ := Real.sqrt_sq (by positivity)
    let v : E := K.outerNormal hSmooth x
    have hv : ‖v‖ = 1 := K.norm_outerNormal hSmooth hx_fr
    have hgv : gradient K.innerSupportFun v = x := hK.gradient_outerNormal hdim hx_fr
    have hvu : ‖v - (u : E)‖ ≤ δ := by
      have h1 := (hlip x hx_fr x_u hx_u_fr).1
      rw [hNx_u] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hx_dist hℓ_pos.le).trans (by linarith only [hz_δ]))
    have hTw_proj : tangentialHessian K.innerSupportFun (u : E) w =
        K.capProj (u : E) (gradient K.innerSupportFun v) := by
      rw [hwT, hgv, hproj_x]
    obtain ⟨q, hq_nn, hq1, hq2⟩ := hcmp hu hv hvu w hTw_proj
    have hqz : ⟪w, tangentialHessian K.innerSupportFun (u : E) w⟫ ≤ 2 * r / (1 + η) := by
      rw [hwT]; exact hwz
    have hq_le : (1 - c₀) * q ≤ 2 * r / (1 + η) := by
      have h1 := (abs_le.mp hq1).1; linarith only [h1, hqz]
    set d_cap : ℝ := 2 * (K.innerSupportFun (u : E) - ⟪x, (u : E)⟫)
    have h2cap : d_cap ≤ (1 + c₀) * q := by
      have h2 := (abs_le.mp hq2).2; rw [hgv] at h2; linarith only [h2]
    have hcap : d_cap ≤ 2 * r := by
      have hratio : (1 + c₀) / (1 + η) ≤ 1 - c₀ :=
        (div_le_iff₀ (by linarith only [hη0])).mpr (by dsimp [c₀]; nlinarith only [hη0, hη1])
      have hmul : (1 - c₀) * d_cap ≤ (1 - c₀) * (2 * r) := by
        have hc1 : 0 ≤ 1 - c₀ := by linarith only [hc₀_lt1]
        have hc2 : 0 ≤ 1 + c₀ := by linarith only [hc₀_pos]
        calc (1 - c₀) * d_cap
            ≤ (1 - c₀) * ((1 + c₀) * q) := mul_le_mul_of_nonneg_left h2cap hc1
          _ = (1 + c₀) * ((1 - c₀) * q) := by ring
          _ ≤ (1 + c₀) * (2 * r / (1 + η)) := mul_le_mul_of_nonneg_left hq_le hc2
          _ = ((1 + c₀) / (1 + η)) * (2 * r) := by ring
          _ ≤ (1 - c₀) * (2 * r) := mul_le_mul_of_nonneg_right hratio (by positivity)
      exact le_of_mul_le_mul_left hmul (by linarith only [hc₀_lt1])
    exact ⟨x, mem_boundaryCap_iff.mpr ⟨hx_fr, by dsimp [d_cap] at hcap; linarith only [hcap]⟩,
      hproj_x⟩
  · have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨hx_fr, hx_cap⟩ := mem_boundaryCap_iff.mp hx
    let v : E := K.outerNormal hSmooth x
    have hv : ‖v‖ = 1 := K.norm_outerNormal hSmooth hx_fr
    have hgv : gradient K.innerSupportFun v = x := hK.gradient_outerNormal hdim hx_fr
    have hxu_sq : ‖x - gradient K.innerSupportFun (u : E)‖ ^ 2 ≤ 2 * M * r :=
      hK.norm_sub_gradient_le_of_mem_boundaryCap houter hu hx
    have hvu : ‖v - (u : E)‖ ≤ δ := by
      have h1 := (hlip x hx_fr (gradient K.innerSupportFun (u : E))
        (hK.mem_frontier_gradient hu)).1
      rw [hK.outerNormal_gradient hdim hu] at h1
      have hr_d : 2 * M * r ≤ (δ / ℓ) ^ 2 := by
        have := hr₁.trans (min_le_left _ _)
        rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
      have hx_len : ‖x - gradient K.innerSupportFun (u : E)‖ ≤ δ / ℓ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (div_nonneg hδ_pos.le hℓ_pos.le)]
        exact Real.sqrt_le_sqrt (hxu_sq.trans hr_d)
      exact h1.trans ((mul_le_mul_of_nonneg_left hx_len hℓ_pos.le).trans_eq
        (mul_div_cancel₀ δ hℓ_pos.ne'))
    obtain ⟨w, hwT⟩ := tangentialHessian_surjective hK u (K.capProj (u : E) x)
    obtain ⟨q, hq_nn, hq1, hq2⟩ := hcmp hu hv hvu w (hgv.symm ▸ hwT)
    have hq_le : (1 - c₀) * q ≤ 2 * r := by
      have h2 := (abs_le.mp hq2).1; rw [hgv] at h2; linarith only [h2, hx_cap]
    have hw_le : ⟪w, K.capProj (u : E) x⟫ ≤ (1 + c₀) * q := by
      have h1 := (abs_le.mp hq1).2; rw [← hwT]; linarith only [h1]
    have hratio : (1 + c₀) * (1 - η) ≤ 1 - c₀ := by
      dsimp [c₀]; nlinarith
    have hwz : ⟪w, K.capProj (u : E) x⟫ ≤ 2 * r / (1 - η) := by
      have hmul : (1 - c₀) * ⟪w, K.capProj (u : E) x⟫ ≤ (1 - c₀) * (2 * r / (1 - η)) := by
        calc (1 - c₀) * ⟪w, K.capProj (u : E) x⟫
            ≤ (1 - c₀) * ((1 + c₀) * q) := mul_le_mul_of_nonneg_left hw_le (by linarith)
          _ = (1 + c₀) * ((1 - c₀) * q) := by ring
          _ ≤ (1 + c₀) * (2 * r) := mul_le_mul_of_nonneg_left hq_le (by linarith)
          _ ≤ ((1 - c₀) / (1 - η)) * (2 * r) := by
              gcongr; exact (le_div_iff₀ (by linarith)).mpr hratio
          _ = (1 - c₀) * (2 * r / (1 - η)) := by ring
      exact le_of_mul_le_mul_left hmul (by linarith)
    exact ⟨w, hwT, hwz⟩

/-! ### 3. Uniform Hausdorff and Weighted-Density Cap Measure Asymptotics -/

/-- **Uniform `(dim E - 1)`-dimensional Euclidean Hausdorff measure asymptotic for boundary caps**
of a `C²_+` convex body `K` (`2 ≤ dim E`): for every `η ∈ (0, 1)` there exists `r₀ > 0` such that
for all `u ∈ S(0, 1)` and `0 < r ≤ r₀`, `μHE[d - 1] (K.boundaryCap u r)` lies between
`(1 - η) * κ_{d-1} * κ_K(∇h_K u)^(-1/2) * (2 * r)^((d-1)/2)` and `(1 + η)` times the same
quantity. -/
theorem IsC2Plus.exists_boundaryCap_hausdorffMeasure_bounds
    [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (u : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r → r ≤ r₀ →
      let C_u : ℝ := ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
        (Real.sqrt (K.gaussKroneckerCurvature (hK.isSmooth hdim)
          (gradient K.innerSupportFun (u : E))))⁻¹ *
        (2 * r) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)
      ENNReal.ofReal ((1 - η) * C_u) ≤ μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) ∧
      μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) ≤ ENNReal.ofReal ((1 + η) * C_u) := by
  have hSmooth := hK.isSmooth hdim
  let β : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
  have hdim_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hβ_pos : 0 < β := div_pos (by linarith) two_pos
  have hf1 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (-β)) 0 :=
    (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
  have hf2 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (-β)) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (1 + η) := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨ηc₁, hηc₁_pos, hηc₁⟩ :=
    Metric.tendsto_nhds_nhds.mp hf1.tendsto (η / 2) (half_pos hη0)
  obtain ⟨ηc₂, hηc₂_pos, hηc₂⟩ :=
    Metric.tendsto_nhds_nhds.mp hf2.tendsto ((Real.sqrt (1 + η) - 1) / 2) (by linarith)
  let ηc : ℝ := min ηc₁ ηc₂
  have hηc_pos : 0 < ηc := lt_min hηc₁_pos hηc₂_pos
  let η' : ℝ := min (ηc / 2) (1 / 4)
  have hη'_pos : 0 < η' := lt_min (half_pos hηc_pos) (by norm_num)
  have hη'_half : η' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hη'_mem : |η'| < ηc := by
    rw [abs_of_pos hη'_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hηc_pos)
  obtain ⟨r₁, hr₁_pos, hsand⟩ := hK.exists_boundaryCap_proj_sandwich hdim hη'_pos hη'_half
  obtain ⟨M, hM_pos, houter⟩ := hK.exists_subset_closedBall_outer hdim
  obtain ⟨ℓ, hℓ_pos, hlip⟩ := hK.exists_lipschitz_outerNormal hdim
  let δsq_max : ℝ := min (ηc / 2) (1 / 4)
  have hδsq_pos : 0 < δsq_max := lt_min (half_pos hηc_pos) (by norm_num)
  let r₀ : ℝ := min r₁ (δsq_max / (2 * M * ℓ ^ 2))
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by positivity)
  refine ⟨r₀, hr₀_pos, fun u {r} hr0 hr_le ↦ ?_⟩
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  let C_u : ℝ := ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
    (Real.sqrt (K.gaussKroneckerCurvature hSmooth
      (gradient K.innerSupportFun (u : E))))⁻¹ * (2 * r) ^ β
  have hdet_eq : (Real.sqrt (K.gaussKroneckerCurvature hSmooth
      (gradient K.innerSupportFun (u : E))))⁻¹ =
      Real.sqrt (LinearMap.det (tangentialHessian K.innerSupportFun (u : E))) := by
    rw [gaussKroneckerCurvature_def, hK.outerNormal_gradient hdim hu, Real.sqrt_inv, inv_inv]
  obtain ⟨hsand_lo, hsand_hi⟩ := hsand u hr0 (hr_le.trans (min_le_left _ _))
  set δ : ℝ := ℓ * Real.sqrt (2 * M * r)
  have hδ_nn : 0 ≤ δ := mul_nonneg hℓ_pos.le (Real.sqrt_nonneg _)
  have hδ_sq_le : δ ^ 2 ≤ δsq_max := by
    have h1 : 2 * M * r * ℓ ^ 2 ≤ δsq_max := by
      have := hr_le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
    dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm (ℓ ^ 2)]
    exact h1
  have hδ_lt1 : δ < 1 := by
    have hsq : δ ^ 2 < 1 := hδ_sq_le.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    nlinarith
  obtain ⟨-, hmeas_lo, hmeas_hi⟩ := hK.boundaryCap_biLipschitz_proj hdim houter
    (fun x hx y hy ↦ (hlip x hx y hy).1) hu hδ_lt1 hℓ_pos.le
  have hbound_η' : 1 - η ≤ (1 + η') ^ (-β) ∧ (1 - η') ^ (-β) ≤ Real.sqrt (1 + η) := by
    have hd1 := hηc₁ (x := η') (by
      simpa [Real.dist_eq] using hη'_mem.trans_le (min_le_left _ _))
    have hd2 := hηc₂ (x := η') (by
      simpa [Real.dist_eq] using hη'_mem.trans_le (min_le_right _ _))
    simp only [Real.dist_eq, add_zero, sub_zero, Real.one_rpow] at hd1 hd2
    rw [abs_lt] at hd1 hd2
    exact ⟨by linarith, by linarith⟩
  have hbound_δ : (1 - δ ^ 2) ^ (-β) ≤ Real.sqrt (1 + η) := by
    have hmem : |δ ^ 2| < ηc₂ := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hδ_sq_le.trans_lt
        (((min_le_left _ _).trans_lt (half_lt_self hηc_pos)).trans_le (min_le_right _ _))
    have hd2 := hηc₂ (x := δ ^ 2) (by simpa [Real.dist_eq] using hmem)
    simp only [Real.dist_eq, sub_zero, Real.one_rpow] at hd2
    rw [abs_lt] at hd2; linarith
  have hV_lo : (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.tangentEllipsoid (u : E) (2 * r / (1 + η'))) =
      ENNReal.ofReal ((1 + η') ^ (-β) * C_u) := by
    rw [volume_tangentEllipsoid hK hdim u (div_nonneg (by positivity) (by linarith)), ← hdet_eq,
      Real.div_rpow (by positivity) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : 0 ≤ 1 + η')]
    dsimp [C_u, β]; congr 1; ring
  have hV_hi : (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.tangentEllipsoid (u : E) (2 * r / (1 - η'))) =
      ENNReal.ofReal ((1 - η') ^ (-β) * C_u) := by
    rw [volume_tangentEllipsoid hK hdim u (div_nonneg (by positivity) (by linarith)), ← hdet_eq,
      Real.div_rpow (by positivity) (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : 0 ≤ 1 - η')]
    dsimp [C_u, β]; congr 1; ring
  have hCu_nn : 0 ≤ C_u :=
    mul_nonneg (mul_nonneg (ConvexBody.unitBallVol_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg (by positivity) _)
  have hL_rpow : ((Real.sqrt (1 - δ ^ 2))⁻¹) ^ (Module.finrank ℝ E - 1) = (1 - δ ^ 2) ^ (-β) := by
    have hsub_pos : 0 < 1 - δ ^ 2 := by nlinarith
    rw [← Real.rpow_natCast _ (Module.finrank ℝ E - 1), Real.sqrt_eq_rpow,
      ← Real.rpow_neg hsub_pos.le, ← Real.rpow_mul hsub_pos.le,
      show (Module.finrank ℝ E - 1 : ℕ) = (Module.finrank ℝ E : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]]
    congr 1; dsimp [β]; ring
  dsimp only
  change ENNReal.ofReal ((1 - η) * C_u) ≤ _ ∧ _ ≤ ENNReal.ofReal ((1 + η) * C_u)
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((1 - η) * C_u)
        ≤ ENNReal.ofReal ((1 + η') ^ (-β) * C_u) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbound_η'.1 hCu_nn)
      _ = (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.tangentEllipsoid (u : E) (2 * r / (1 + η'))) :=
          hV_lo.symm
      _ ≤ (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.capProj (u : E) '' K.boundaryCap (u : E) r) :=
          measure_mono hsand_lo
      _ ≤ μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) := hmeas_lo
  · calc μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r)
        ≤ ENNReal.ofReal (((Real.sqrt (1 - δ ^ 2))⁻¹) ^ (Module.finrank ℝ E - 1)) *
            (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.capProj (u : E) '' K.boundaryCap (u : E) r) :=
          hmeas_hi
      _ ≤ ENNReal.ofReal ((1 - δ ^ 2) ^ (-β)) *
            (volume : Measure (ℝ ∙ (u : E))ᗮ) (K.tangentEllipsoid (u : E) (2 * r / (1 - η'))) := by
          rw [hL_rpow]; gcongr
      _ = ENNReal.ofReal (((1 - δ ^ 2) ^ (-β) * (1 - η') ^ (-β)) * C_u) := by
          rw [hV_hi, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith) _), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 + η) * C_u) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hCu_nn)
          have h1 := mul_le_mul hbound_δ hbound_η'.2 (Real.rpow_nonneg (by linarith) _)
            (Real.sqrt_nonneg _)
          exact h1.trans_eq (Real.mul_self_sqrt (by linarith))

/-- **Uniform weighted-density boundary cap measure asymptotic** for `C²_+` convex bodies `K`
(`2 ≤ dim E`) and any continuous strictly positive density `h : E → ℝ` on `∂K`: for any
`η ∈ (0, 1)` there exists `r₀ > 0` such that for all `u ∈ S(0, 1)` and `0 < r ≤ r₀`,
`((μHE[d-1].restrict (frontier K)).withDensity (ofReal ∘ h)) (K.boundaryCap u r)` lies between
`(1 - η)` and `(1 + η)` times
`unitBallVol (d-1) * (h (∇h_K u) / √(κ_K (∇h_K u))) * (2*r)^((d-1)/2)`. -/
theorem IsC2Plus.exists_boundaryCap_withDensity_bounds
    [MeasurableSpace E] [BorelSpace E]
    {K : ConvexBody E} (hK : K.IsC2Plus) (hdim : 2 ≤ Module.finrank ℝ E)
    {h : E → ℝ} (hh_cont : ContinuousOn h (frontier (K : Set E)))
    (hh_pos : ∀ x ∈ frontier (K : Set E), 0 < h x)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (u : Metric.sphere (0 : E) 1) {r : ℝ}, 0 < r → r ≤ r₀ →
      let ν_h : Measure E :=
        ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (frontier (K : Set E))).withDensity
          (fun x ↦ ENNReal.ofReal (h x))
      let C_u : ℝ := ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
        (h (gradient K.innerSupportFun (u : E)) /
          Real.sqrt (K.gaussKroneckerCurvature (hK.isSmooth hdim)
            (gradient K.innerSupportFun (u : E)))) *
        (2 * r) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)
      ENNReal.ofReal ((1 - η) * C_u) ≤ ν_h (K.boundaryCap (u : E) r) ∧
      ν_h (K.boundaryCap (u : E) r) ≤ ENNReal.ofReal ((1 + η) * C_u) := by
  let η₀ : ℝ := η / 3
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_lt1 : η₀ < 1 := by dsimp [η₀]; linarith
  have hfr_cpt : IsCompact (frontier (K : Set E)) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans_eq K.isClosed.closure_eq)
  let b := stdOrthonormalBasis ℝ E
  have hfr_ne : (frontier (K : Set E)).Nonempty :=
    ⟨gradient K.innerSupportFun (b ⟨0, by omega⟩), hK.mem_frontier_gradient (b.orthonormal.1 _)⟩
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hfr_cpt.exists_isMinOn hfr_ne hh_cont
  have hmin_pos : 0 < h x_min := hh_pos x_min hx_min_mem
  have huc := Metric.uniformContinuousOn_iff.mp
    (hfr_cpt.uniformContinuousOn_of_continuous hh_cont)
  obtain ⟨ρ_h, hρ_pos, hρ⟩ := huc (η₀ * h x_min) (by positivity)
  obtain ⟨M, hM_pos, houter⟩ := hK.exists_subset_closedBall_outer hdim
  obtain ⟨r₁, hr₁_pos, hhaus⟩ := hK.exists_boundaryCap_hausdorffMeasure_bounds hdim hη₀_pos hη₀_lt1
  let r₀ : ℝ := min r₁ ((ρ_h / 2) ^ 2 / (2 * M))
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by positivity)
  refine ⟨r₀, hr₀_pos, fun u {r} hr0 hr_le ↦ ?_⟩
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  let x_u : E := gradient K.innerSupportFun (u : E)
  have hx_u_fr : x_u ∈ frontier (K : Set E) := hK.mem_frontier_gradient hu
  have hh_xu_pos : 0 < h x_u := hh_pos x_u hx_u_fr
  let C_base : ℝ := ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
    (Real.sqrt (K.gaussKroneckerCurvature (hK.isSmooth hdim) x_u))⁻¹ *
    (2 * r) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)
  let C_u : ℝ := ConvexBody.unitBallVol (Module.finrank ℝ E - 1) *
    (h x_u / Real.sqrt (K.gaussKroneckerCurvature (hK.isSmooth hdim) x_u)) *
    (2 * r) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)
  have hCu_eq : h x_u * C_base = C_u := by dsimp [C_base, C_u]; ring
  have h_close : ∀ x ∈ K.boundaryCap (u : E) r,
      (1 - η₀) * h x_u ≤ h x ∧ h x ≤ (1 + η₀) * h x_u := fun x hx ↦ by
    have hsq := hK.norm_sub_gradient_le_of_mem_boundaryCap houter hu hx
    have hr_b : 2 * M * r ≤ (ρ_h / 2) ^ 2 := by
      have := hr_le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have hdist : dist x x_u < ρ_h := by
      rw [dist_eq_norm]
      have : ‖x - x_u‖ ≤ ρ_h / 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (half_pos hρ_pos).le]
        exact Real.sqrt_le_sqrt (hsq.trans hr_b)
      exact this.trans_lt (half_lt_self hρ_pos)
    have hdiff := hρ x (mem_boundaryCap_iff.mp hx).1 x_u hx_u_fr hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hle : h x_min ≤ h x_u := isMinOn_iff.mp hx_min x_u hx_u_fr
    exact ⟨by nlinarith, by nlinarith⟩
  have hcap_inter : K.boundaryCap (u : E) r ∩ frontier (K : Set E) = K.boundaryCap (u : E) r :=
    Set.inter_eq_left.mpr fun _ hx ↦ (mem_boundaryCap_iff.mp hx).1
  have hmeas_cap := K.measurableSet_boundaryCap (u : E) r
  have hν_eq : (((μHE[Module.finrank ℝ E - 1] : Measure E).restrict
      (frontier (K : Set E))).withDensity (fun x ↦ ENNReal.ofReal (h x)))
      (K.boundaryCap (u : E) r) =
      ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1] := by
    rw [withDensity_apply _ hmeas_cap, Measure.restrict_restrict hmeas_cap, hcap_inter]
  obtain ⟨hh_lo, hh_hi⟩ := hhaus u hr0 (hr_le.trans (min_le_left _ _))
  change ENNReal.ofReal ((1 - η₀) * C_base) ≤ _ at hh_lo
  change _ ≤ ENNReal.ofReal ((1 + η₀) * C_base) at hh_hi
  have h_lo_int : ENNReal.ofReal ((1 - η₀) * h x_u) *
      μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) ≤
      ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1] := by
    calc ENNReal.ofReal ((1 - η₀) * h x_u) *
          μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r)
        = ∫⁻ _ in K.boundaryCap (u : E) r, ENNReal.ofReal ((1 - η₀) * h x_u)
            ∂μHE[Module.finrank ℝ E - 1] := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1] :=
          setLIntegral_mono_ae' hmeas_cap
            (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal (h_close x hx).1)
  have h_hi_int : ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x)
      ∂μHE[Module.finrank ℝ E - 1] ≤
      ENNReal.ofReal ((1 + η₀) * h x_u) *
        μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) := by
    calc ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1]
        ≤ ∫⁻ _ in K.boundaryCap (u : E) r, ENNReal.ofReal ((1 + η₀) * h x_u)
            ∂μHE[Module.finrank ℝ E - 1] :=
          setLIntegral_mono_ae' hmeas_cap
            (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal (h_close x hx).2)
      _ = ENNReal.ofReal ((1 + η₀) * h x_u) *
            μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) := setLIntegral_const _ _
  have hCu_nn : 0 ≤ C_u :=
    mul_nonneg (mul_nonneg (ConvexBody.unitBallVol_pos _).le
      (div_nonneg hh_xu_pos.le (Real.sqrt_nonneg _))) (Real.rpow_nonneg (by positivity) _)
  have hsq1 : 1 - η ≤ (1 - η₀) * (1 - η₀) := by dsimp [η₀]; nlinarith
  have hsq2 : (1 + η₀) * (1 + η₀) ≤ 1 + η := by dsimp [η₀]; nlinarith
  dsimp only
  change ENNReal.ofReal ((1 - η) * C_u) ≤ _ ∧ _ ≤ ENNReal.ofReal ((1 + η) * C_u)
  rw [hν_eq]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((1 - η) * C_u)
        ≤ ENNReal.ofReal (((1 - η₀) * (1 - η₀)) * C_u) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq1 hCu_nn)
      _ = ENNReal.ofReal ((1 - η₀) * h x_u) * ENNReal.ofReal ((1 - η₀) * C_base) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) hh_xu_pos.le), ← hCu_eq]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((1 - η₀) * h x_u) *
            μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) := by gcongr
      _ ≤ ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1] :=
          h_lo_int
  · calc ∫⁻ x in K.boundaryCap (u : E) r, ENNReal.ofReal (h x) ∂μHE[Module.finrank ℝ E - 1]
        ≤ ENNReal.ofReal ((1 + η₀) * h x_u) *
            μHE[Module.finrank ℝ E - 1] (K.boundaryCap (u : E) r) := h_hi_int
      _ ≤ ENNReal.ofReal ((1 + η₀) * h x_u) * ENNReal.ofReal ((1 + η₀) * C_base) := by gcongr
      _ = ENNReal.ofReal (((1 + η₀) * (1 + η₀)) * C_u) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) hh_xu_pos.le), ← hCu_eq]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((1 + η) * C_u) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq2 hCu_nn)

end CapMeasure

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Active witness on `ConvexBody.closedUnitBall (EuclideanSpace ℝ (Fin 2))`: for `u = e₀` and
`ρ ≥ 0`, the tangent ellipsoid `(closedUnitBall (EuclideanSpace ℝ (Fin 2))).tangentEllipsoid u ρ`
has 1-dimensional volume `2 * √ρ`. -/
theorem tangentEllipsoid_unitBall_two_witness {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (volume : Measure (ℝ ∙ u)ᗮ)
      ((closedUnitBall (EuclideanSpace ℝ (Fin 2))).tangentEllipsoid u ρ) =
      ENNReal.ofReal (2 * Real.sqrt ρ) := by
  dsimp only
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  rw [volume_tangentEllipsoid (isC2Plus_closedUnitBall 2) (by simp) u hρ,
    tangentialHessian_closedUnitBall, LinearMap.det_id, Real.sqrt_one, mul_one,
    finrank_euclideanSpace_fin, show 2 - 1 = 1 from rfl, unitBallVol_one, Nat.cast_ofNat,
    show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

end Witnesses

end ConvexBody
