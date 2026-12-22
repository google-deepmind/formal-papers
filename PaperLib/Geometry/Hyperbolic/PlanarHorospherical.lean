module

public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.Hyperbolic.HorosphericalSupport

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Horospherical Support Geometry and the Hyperbolic Heintze–Karcher Inequality

Differential and convex geometry of smooth uniformly horospherically convex (`h`-convex) domains in
the hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`, the sharp `2π`-periodic
Wirtinger inequality with first-harmonic rigidity, and both geometric and analytic forms of the
planar hyperbolic Heintze–Karcher inequality with geodesic-ball equality rigidity.

## Main declarations

- `isHConvex_closedBall_center`, `isHConvexBody_closedBall_center`,
  `horoExpSupport_closedBall_center`, `horoSupport_closedBall_center`: `h`-convexity and exact
  horospherical support formulas for closed geodesic balls with arbitrary center.
- `planarRot`, `planarHyperboloidRot`, `planarHyperboloidSpaceRot`,
  `exists_planarUnitVec_eq_of_norm_eq_one`, `horoSupportKernel_planarHyperboloidRot`: planar
  orthogonal rotations, rotational hyperbolic isometries, and support-kernel equivariance.
- `planarHoroCurvOp`, `planarHoroRadCosh`, `IsPlanarHoroSupportFun`, `planarHoroCurveVec`,
  `planarHoroCurve`, `planarHoroUnitTangent`, `planarHoroNormal`, `planarHypSupport`,
  `planarGeodesicCurv`, `planarShiftedGeodesicCurv`, `hasDerivAt_planarHoroCurveVec`,
  `hasDerivAt_planarHoroNormal`, `planar_heintze_karcher_integrand_eq`: planar horospherical
  curvature operator, boundary curve, Darboux–Weingarten equations, and integrand identity.
- `horoSupportKernel_planarHoroCurve_lt`, `horoSupportKernel_planarHoroCurve_le`, `planarHoroBody`,
  `isHConvexBody_planarHoroBody`, `horoExpSupport_planarHoroBody`,
  `horoExpSupport_range_planarHoroCurve`, `image_planarHyperboloidRot_planarHoroBody_eq_self_iff`,
  `image_planarHyperboloidRot_range_planarHoroCurve_eq_self_iff`: supporting horoball inequalities,
  `h`-convex body reconstruction, support recovery, and rotational symmetry characterizations.
- `planarGeodesicBallSupport`, `planarGeodesicBallSupport_mul_planarHoroCurvOp`,
  `isPlanarHoroSupportFun_planarGeodesicBallSupport_iff`, `planarHoroBody_eq_closedBall_iff`:
  geodesic ball support profiles and closed-ball characterization.
- `integral_sq_le_integral_deriv_sq_of_periodic`,
  `integral_deriv_sq_sub_sq_eq_zero_iff_of_periodic`, `planar_horo_divergence_identity`,
  `planar_hyperbolic_heintze_karcher`, `planar_hyperbolic_heintze_karcher_geom`,
  `planar_hyperbolic_heintze_karcher_eq_zero_iff`,
  `planar_hyperbolic_heintze_karcher_geom_eq_zero_iff`,
  `planar_hyperbolic_heintze_karcher_eq_zero_iff_closedBall`: periodic Wirtinger rigidity,
  divergence identity, and planar hyperbolic Heintze–Karcher inequality and rigidity.
- `isPlanarHoroSupportFun_offCenterBall_witness`, `isPlanarHoroSupportFun_nonBall_witness`,
  `planarHoroCurvOp_horosphereLimit_eq_zero`: non-vacuity and sharpness witnesses.

## References

* Haizhong Li, Yao Wan, *Classification of solutions to the isotropic horospherical p-Minkowski
  problem in hyperbolic plane*, arXiv:2405.04301 (2024) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic

open ConvexBody MeasureTheory intervalIntegral Set
open scoped InnerProductSpace Real

namespace Hyperboloid

open TauCeti TauCeti.Hyperboloid
open HyperboloidSpace hiding
  IsHConvex isHConvex_iff time_sq time_pos lorentzForm_self_eq_neg_one

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Horospherical support of arbitrary-center geodesic balls -/

section ClosedBallCenter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every closed hyperbolic geodesic ball of radius `R ≥ 0` centered at an arbitrary point
`c : HyperboloidSpace E` is `h`-convex in `hyperboloid E`. -/
theorem isHConvex_closedBall_center (c : HyperboloidSpace E) {R : ℝ} (hR : 0 ≤ R) :
    IsHConvex (ofHyperboloid ⁻¹' Metric.closedBall c R) := by
  by_cases hnt : Nontrivial E
  · rw [isHConvex_iff_preimage]
    have hpre : toHyperboloid ⁻¹' (ofHyperboloid ⁻¹' Metric.closedBall c R) =
        Metric.closedBall c R := by ext p; simp
    rw [hpre]; exact HyperboloidSpace.isHConvex_closedBall c hR
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hc : c = origin := toHyperboloid.injective (Subtype.ext (Prod.ext (by
        have h1 := time_sq c.toHyperboloid; have h2 := time_sq (origin (E := E)).toHyperboloid
        simp only [Subsingleton.elim (c.toHyperboloid : ℝ × E).2 0,
          Subsingleton.elim ((origin (E := E)).toHyperboloid : ℝ × E).2 0,
          norm_zero, sq, mul_zero, add_zero] at h1 h2
        nlinarith [time_pos c.toHyperboloid, time_pos (origin (E := E)).toHyperboloid])
      (Subsingleton.elim _ _)))
    exact hc ▸ isHConvex_closedBall hR

/-- In a finite-dimensional real inner product space `E`, every closed hyperbolic geodesic ball of
positive radius `R > 0` centered at `c : HyperboloidSpace E` is an `h`-convex body. -/
theorem isHConvexBody_closedBall_center [FiniteDimensional ℝ E] (c : HyperboloidSpace E)
    {R : ℝ} (hR : 0 < R) : IsHConvexBody (ofHyperboloid ⁻¹' Metric.closedBall c R) := by
  rw [isHConvexBody_iff]; refine ⟨isHConvex_closedBall_center c hR.le, ?_,
    ⟨c.toHyperboloid, mem_interior.mpr ⟨ofHyperboloid ⁻¹' Metric.ball c R,
      preimage_mono Metric.ball_subset_closedBall,
      Metric.isOpen_ball.preimage continuous_ofHyperboloid, by simpa [Metric.mem_ball] using hR⟩⟩⟩
  rw [show (ofHyperboloid : hyperboloid E → HyperboloidSpace E) = hyperboloidHomeomorph.symm from
    funext fun p ↦ (hyperboloidHomeomorph_symm_apply p).symm]
  exact hyperboloidHomeomorph.symm.isCompact_preimage.mpr (isCompact_closedBall c R)

/-- **Horospherical exponential support of an arbitrary-center geodesic ball**: for `R ≥ 0` and
unit `e : E`, `horoExpSupport` of `closedBall c R` equals `exp R * horoSupportKernel c e`. -/
theorem horoExpSupport_closedBall_center (c : HyperboloidSpace E) {R : ℝ} (hR : 0 ≤ R)
    {e : E} (he : ‖e‖ = 1) :
    horoExpSupport (ofHyperboloid ⁻¹' Metric.closedBall c R) e =
      Real.exp R * horoSupportKernel c.toHyperboloid e := by
  set s : ℝ := horoSupportKernel c.toHyperboloid e
  have hs_pos : 0 < s := horoSupportKernel_pos c.toHyperboloid he
  have hcl : lorentzForm (c.toHyperboloid : ℝ × E) (lightVec e) = -s := by
    rw [show s = horoSupportKernel c.toHyperboloid e from rfl, horoSupportKernel_def]; ring
  have hll : lorentzForm (lightVec e) (lightVec e) = 0 := by
    rw [lorentzForm_apply, fst_lightVec, snd_lightVec, real_inner_self_eq_norm_sq, he]; norm_num
  have hub : ∀ ξ ∈ ofHyperboloid ⁻¹' Metric.closedBall c R,
      horoSupportKernel ξ e ≤ Real.exp R * s := fun ξ hξ ↦ by
    let p : HyperboloidSpace E := ofHyperboloid ξ
    have hbus : busemann e p - busemann e c ≤ R := (le_abs_self _).trans
      ((abs_busemann_sub_le_dist he p c).trans (Metric.mem_closedBall.mp hξ))
    have hlog_p : Real.log (horoSupportKernel ξ e) = busemann e p := by
      simpa [p] using log_horoSupportKernel_eq_busemann he p
    have hlog_c : Real.log s = busemann e c := log_horoSupportKernel_eq_busemann he c
    rw [← Real.exp_log (horoSupportKernel_pos ξ he), ← Real.exp_log hs_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let v_vec : ℝ × E := (c.toHyperboloid : ℝ × E) - s⁻¹ • lightVec e
  have hv_tan : v_vec ∈ tangent c.toHyperboloid := by
    rw [mem_tangent, ← sub_eq_zero, ← lorentzForm_apply]
    simp only [v_vec, map_sub, map_smul, lorentzForm_self_eq_neg_one, hcl, smul_eq_mul]
    field_simp [hs_pos.ne']; ring
  let v : tangent c.toHyperboloid := ⟨v_vec, hv_tan⟩
  have hv_unit : lorentzForm (v : ℝ × E) v = 1 := by
    have hlc : lorentzForm (lightVec e) (c.toHyperboloid : ℝ × E) = -s := by
      rw [lorentzForm_comm, hcl]
    simp only [v, v_vec, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      lorentzForm_self_eq_neg_one, hcl, hlc, hll]; field_simp [hs_pos.ne']; ring
  let y : HyperboloidSpace E := geodesicLine c v hv_unit R
  have hy_mem : y.toHyperboloid ∈ ofHyperboloid ⁻¹' Metric.closedBall c R := by
    rw [mem_preimage, ofHyperboloid_toHyperboloid, Metric.mem_closedBall, dist_comm]
    have hd := dist_geodesicLine c v hv_unit 0 R
    rw [geodesicLine_zero, zero_sub, abs_neg, abs_of_nonneg hR] at hd; exact hd.le
  have hy_val : horoSupportKernel y.toHyperboloid e = Real.exp R * s := by
    have hvl : lorentzForm (v : ℝ × E) (lightVec e) = -s := by simp [v, v_vec, hcl, hll]
    rw [horoSupportKernel_def, val_geodesicLine]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcl, hvl]
    rw [← Real.cosh_add_sinh]; ring
  rw [horoExpSupport_def]
  exact le_antisymm
    (csSup_le ⟨_, y.toHyperboloid, hy_mem, rfl⟩ fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hub ξ hξ)
    (hy_val ▸ le_csSup ⟨Real.exp R * s, fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hub ξ hξ⟩
      ⟨y.toHyperboloid, hy_mem, rfl⟩)

/-- **Horospherical logarithmic support of an arbitrary-center geodesic ball**: for `R ≥ 0` and
unit `e : E`, `horoSupport` of `closedBall c R` equals `R + busemann e c`. -/
theorem horoSupport_closedBall_center (c : HyperboloidSpace E) {R : ℝ} (hR : 0 ≤ R)
    {e : E} (he : ‖e‖ = 1) :
    horoSupport (ofHyperboloid ⁻¹' Metric.closedBall c R) e = R + busemann e c := by
  rw [horoSupport_def, horoExpSupport_closedBall_center c hR he,
    Real.log_mul (Real.exp_pos R).ne' (horoSupportKernel_pos c.toHyperboloid he).ne',
    Real.log_exp, log_horoSupportKernel_eq_busemann he c]
end ClosedBallCenter

/-! ### Planar orthogonal rotations and hyperboloid rotational isometries -/

section PlanarRotations
private lemma norm_sq_fin2 (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private noncomputable def planarRotFun (α : ℝ) (x : ℝ²) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![x 0 * Real.cos α - x 1 * Real.sin α, x 0 * Real.sin α + x 1 * Real.cos α]

private lemma planarRotFun_zero (x : ℝ²) : planarRotFun 0 x = x := by
  ext i; fin_cases i <;> simp [planarRotFun]

private lemma planarRotFun_add (α β : ℝ) (x : ℝ²) :
    planarRotFun (α + β) x = planarRotFun α (planarRotFun β x) := by
  ext i; fin_cases i <;> simp [planarRotFun, Real.cos_add, Real.sin_add] <;> ring

/-- Planar counterclockwise rotation by angle `α : ℝ` as a linear isometry equivalence of `ℝ²`. -/
noncomputable def planarRot (α : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := planarRotFun α
  map_add' x y := by ext i; fin_cases i <;> simp [planarRotFun] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [planarRotFun] <;> ring
  invFun := planarRotFun (-α)
  left_inv x := by rw [← planarRotFun_add, neg_add_cancel, planarRotFun_zero]
  right_inv x := by rw [← planarRotFun_add, add_neg_cancel, planarRotFun_zero]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_fin2, norm_sq_fin2]
    change (x 0 * Real.cos α - x 1 * Real.sin α) ^ 2 +
        (x 0 * Real.sin α + x 1 * Real.cos α) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α)

theorem planarRot_def (α : ℝ) (x : ℝ²) : planarRot α x = (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![x 0 * Real.cos α - x 1 * Real.sin α, x 0 * Real.sin α + x 1 * Real.cos α] := by rfl

@[simp, grind =] theorem planarRot_zero_coord (α : ℝ) (x : ℝ²) :
    planarRot α x 0 = x 0 * Real.cos α - x 1 * Real.sin α := by rfl

@[simp, grind =] theorem planarRot_one_coord (α : ℝ) (x : ℝ²) :
    planarRot α x 1 = x 0 * Real.sin α + x 1 * Real.cos α := by rfl

@[simp, grind =] theorem planarRot_planarUnitVec (α θ : ℝ) :
    planarRot α (planarUnitVec θ) = planarUnitVec (θ + α) := by
  ext i; fin_cases i
  · simp [Real.cos_add]
  · simp [Real.sin_add]; ring

@[simp, grind =] theorem planarRot_planarTangentVec (α θ : ℝ) :
    planarRot α (planarTangentVec θ) = planarTangentVec (θ + α) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp, grind =] theorem planarRot_zero (x : ℝ²) : planarRot 0 x = x := planarRotFun_zero x

theorem planarRot_add (α β : ℝ) (x : ℝ²) : planarRot (α + β) x = planarRot α (planarRot β x) :=
  planarRotFun_add α β x

@[simp, grind =] theorem planarRot_symm_apply (α : ℝ) (x : ℝ²) :
    (planarRot α).symm x = planarRot (-α) x := by rfl

/-- Every unit vector in `ℝ²` lies in `range planarUnitVec`. -/
theorem exists_planarUnitVec_eq_of_norm_eq_one {e : ℝ²} (he : ‖e‖ = 1) :
    ∃ θ : ℝ, planarUnitVec θ = e := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_fin2, he, one_pow]
  let z : ℂ := ⟨e 0, e 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; change √(e 0 ^ 2 + e 1 ^ 2) = 1; rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, ?_⟩; ext i; fin_cases i
  · change planarUnitVec z.arg 0 = e 0
    rw [planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · change planarUnitVec z.arg 1 = e 1
    rw [planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma exists_norm_smul_planarUnitVec (v : ℝ²) : ∃ θ₀ : ℝ, v = ‖v‖ • planarUnitVec θ₀ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨θ₀, hθ₀⟩ := exists_planarUnitVec_eq_of_norm_eq_one (show ‖‖v‖⁻¹ • v‖ = 1 by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne'])
    exact ⟨θ₀, by rw [hθ₀, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]⟩

/-- Rotational self-map `(t, x) ↦ (t, planarRot α x)` of `hyperboloid ℝ²`. -/
noncomputable def planarHyperboloidRot (α : ℝ) (ξ : hyperboloid ℝ²) : hyperboloid ℝ² :=
  ⟨((ξ : ℝ × ℝ²).1, planarRot α (ξ : ℝ × ℝ²).2), by
    have hq := (mem_hyperboloid.mp ξ.property).2; rw [minkowskiNormSq_def] at hq
    rw [mem_hyperboloid, minkowskiNormSq_def, LinearIsometryEquiv.norm_map]; exact ⟨time_pos ξ, hq⟩⟩

theorem planarHyperboloidRot_def (α : ℝ) (ξ : hyperboloid ℝ²) :
    (planarHyperboloidRot α ξ : ℝ × ℝ²) = ((ξ : ℝ × ℝ²).1, planarRot α (ξ : ℝ × ℝ²).2) := by rfl

@[simp, grind =] theorem fst_planarHyperboloidRot (α : ℝ) (ξ : hyperboloid ℝ²) :
    (planarHyperboloidRot α ξ : ℝ × ℝ²).1 = (ξ : ℝ × ℝ²).1 := by rfl

@[simp, grind =] theorem snd_planarHyperboloidRot (α : ℝ) (ξ : hyperboloid ℝ²) :
    (planarHyperboloidRot α ξ : ℝ × ℝ²).2 = planarRot α (ξ : ℝ × ℝ²).2 := by rfl

@[simp, grind =] theorem planarHyperboloidRot_zero (ξ : hyperboloid ℝ²) :
    planarHyperboloidRot 0 ξ = ξ := by apply Subtype.ext; apply Prod.ext <;> simp

theorem planarHyperboloidRot_add (α β : ℝ) (ξ : hyperboloid ℝ²) :
    planarHyperboloidRot (α + β) ξ = planarHyperboloidRot α (planarHyperboloidRot β ξ) := by
  apply Subtype.ext; exact Prod.ext rfl (planarRot_add α β _)

@[simp, grind =] theorem planarHyperboloidRot_neg_apply (α : ℝ) (ξ : hyperboloid ℝ²) :
    planarHyperboloidRot (-α) (planarHyperboloidRot α ξ) = ξ := by
  rw [← planarHyperboloidRot_add, neg_add_cancel, planarHyperboloidRot_zero]

/-- Rotational isometry equivalence of `HyperboloidSpace ℝ²`. -/
noncomputable def planarHyperboloidSpaceRot (α : ℝ) :
    HyperboloidSpace ℝ² ≃ᵢ HyperboloidSpace ℝ² where
  toFun p := ofHyperboloid (planarHyperboloidRot α p.toHyperboloid)
  invFun p := ofHyperboloid (planarHyperboloidRot (-α) p.toHyperboloid)
  left_inv p := by apply toHyperboloid.injective; simp
  right_inv p := by apply toHyperboloid.injective; simp [← planarHyperboloidRot_add]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    have hcosh : Real.cosh (dist (ofHyperboloid (planarHyperboloidRot α p.toHyperboloid))
        (ofHyperboloid (planarHyperboloidRot α q.toHyperboloid))) = Real.cosh (dist p q) := by
      rw [cosh_dist, cosh_dist]; simp [lorentzForm_apply]
    rw [← Real.arcosh_cosh dist_nonneg, hcosh, Real.arcosh_cosh dist_nonneg]

theorem planarHyperboloidSpaceRot_def (α : ℝ) (p : HyperboloidSpace ℝ²) :
    planarHyperboloidSpaceRot α p = ofHyperboloid (planarHyperboloidRot α p.toHyperboloid) := by rfl

@[simp, grind =] theorem toHyperboloid_planarHyperboloidSpaceRot (α : ℝ) (p : HyperboloidSpace ℝ²) :
    (planarHyperboloidSpaceRot α p).toHyperboloid = planarHyperboloidRot α p.toHyperboloid := by rfl

@[simp, grind =] theorem planarHyperboloidSpaceRot_symm_apply (α : ℝ) (p : HyperboloidSpace ℝ²) :
    (planarHyperboloidSpaceRot α).symm p = planarHyperboloidSpaceRot (-α) p := by rfl

/-- Rotational equivariance of `horoSupportKernel` along `planarUnitVec`. -/
@[simp, grind =] theorem horoSupportKernel_planarHyperboloidRot (α : ℝ) (ξ : hyperboloid ℝ²)
    (θ : ℝ) : horoSupportKernel (planarHyperboloidRot α ξ) (planarUnitVec (θ + α)) =
      horoSupportKernel ξ (planarUnitVec θ) := by
  rw [horoSupportKernel_eq, horoSupportKernel_eq, fst_planarHyperboloidRot,
    snd_planarHyperboloidRot, ← planarRot_planarUnitVec α θ, LinearIsometryEquiv.inner_map_map]
end PlanarRotations

/-! ### Planar horospherical curvature, boundary curve, and Darboux–Weingarten equations -/

section PlanarHoroCurve
/-- The planar horospherical curvature operator
`A[φ](θ) = φ''(θ) - φ'(θ)^2 / (2 * φ(θ)) + (φ(θ) - φ(θ)⁻¹) / 2`. -/
noncomputable def planarHoroCurvOp (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv (deriv φ) θ - (deriv φ θ) ^ 2 / (2 * φ θ) + (φ θ - (φ θ)⁻¹) / 2

theorem planarHoroCurvOp_def (φ : ℝ → ℝ) (θ : ℝ) : planarHoroCurvOp φ θ =
    deriv (deriv φ) θ - (deriv φ θ) ^ 2 / (2 * φ θ) + (φ θ - (φ θ)⁻¹) / 2 := by rfl

/-- Bridge expressing `planarHoroCurvOp` via `horoTensorScalar`. -/
theorem planarHoroCurvOp_eq_add_horoTensorScalar (φ : ℝ → ℝ) (θ : ℝ) :
    planarHoroCurvOp φ θ = deriv (deriv φ) θ + horoTensorScalar (φ θ) (deriv φ θ) := by
  rw [planarHoroCurvOp_def, horoTensorScalar_def, Real.norm_eq_abs, sq_abs]; ring

/-- Hyperbolic radial cosine `cosh r(θ) = φ'(θ)^2 / (2 * φ(θ)) + (φ(θ) + φ(θ)⁻¹) / 2`. -/
noncomputable def planarHoroRadCosh (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (deriv φ θ) ^ 2 / (2 * φ θ) + (φ θ + (φ θ)⁻¹) / 2

theorem planarHoroRadCosh_def (φ : ℝ → ℝ) (θ : ℝ) :
    planarHoroRadCosh φ θ = (deriv φ θ) ^ 2 / (2 * φ θ) + (φ θ + (φ θ)⁻¹) / 2 := by rfl

/-- An **admissible planar horospherical support function** is a `2π`-periodic `C²` strictly
positive function `φ : ℝ → ℝ` with `0 < planarHoroCurvOp φ θ` everywhere. -/
def IsPlanarHoroSupportFun (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧
    (∀ θ, 0 < φ θ) ∧ ∀ θ, 0 < planarHoroCurvOp φ θ

theorem isPlanarHoroSupportFun_def (φ : ℝ → ℝ) : IsPlanarHoroSupportFun φ =
    (ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧ ∀ θ, 0 < planarHoroCurvOp φ θ) := by rfl

@[simp, grind =] theorem isPlanarHoroSupportFun_iff {φ : ℝ → ℝ} : IsPlanarHoroSupportFun φ ↔
    ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      (∀ θ, 0 < φ θ) ∧ ∀ θ, 0 < planarHoroCurvOp φ θ := by rfl

theorem IsPlanarHoroSupportFun.contDiff {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ContDiff ℝ 2 φ := (isPlanarHoroSupportFun_iff.mp hφ).1

theorem IsPlanarHoroSupportFun.periodic {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    Function.Periodic φ (2 * Real.pi) := (isPlanarHoroSupportFun_iff.mp hφ).2.1

theorem IsPlanarHoroSupportFun.pos {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∀ θ, 0 < φ θ := (isPlanarHoroSupportFun_iff.mp hφ).2.2.1

theorem IsPlanarHoroSupportFun.curv_pos {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∀ θ, 0 < planarHoroCurvOp φ θ := (isPlanarHoroSupportFun_iff.mp hφ).2.2.2

/-- Ambient Minkowski position vector of the planar horospherical boundary curve `X_φ(θ)`. -/
noncomputable def planarHoroCurveVec (φ : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ² :=
  (planarHoroRadCosh φ θ,
    (planarHoroRadCosh φ θ - φ θ) • planarUnitVec θ - deriv φ θ • planarTangentVec θ)

theorem planarHoroCurveVec_def (φ : ℝ → ℝ) (θ : ℝ) : planarHoroCurveVec φ θ =
    (planarHoroRadCosh φ θ,
      (planarHoroRadCosh φ θ - φ θ) • planarUnitVec θ - deriv φ θ • planarTangentVec θ) := by rfl

@[simp, grind =] theorem fst_planarHoroCurveVec (φ : ℝ → ℝ) (θ : ℝ) :
    (planarHoroCurveVec φ θ).1 = planarHoroRadCosh φ θ := by rfl

@[simp, grind =] theorem snd_planarHoroCurveVec (φ : ℝ → ℝ) (θ : ℝ) : (planarHoroCurveVec φ θ).2 =
    (planarHoroRadCosh φ θ - φ θ) • planarUnitVec θ - deriv φ θ • planarTangentVec θ := by rfl

private lemma one_le_planarHoroRadCosh {φ : ℝ → ℝ} {θ : ℝ} (hφ : 0 < φ θ) :
    1 ≤ planarHoroRadCosh φ θ := by
  have hdiff : planarHoroRadCosh φ θ - 1 = ((deriv φ θ) ^ 2 + (φ θ - 1) ^ 2) / (2 * φ θ) := by
    rw [planarHoroRadCosh_def]; field_simp [hφ.ne']; ring
  have hnn : 0 ≤ ((deriv φ θ) ^ 2 + (φ θ - 1) ^ 2) / (2 * φ θ) := by positivity
  linarith

private lemma norm_sq_planar_combo (a b θ : ℝ) :
    ‖a • planarUnitVec θ - b • planarTangentVec θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_planarUnitVec_planarUnitVec,
    inner_planarUnitVec_planarTangentVec, inner_planarTangentVec_planarUnitVec,
    inner_planarTangentVec_planarTangentVec, sub_self, Real.cos_zero, Real.sin_zero]; ring

private lemma lorentzForm_planarHoroCurveVec_self {φ : ℝ → ℝ} {θ : ℝ} (hφ : φ θ ≠ 0) :
    lorentzForm (planarHoroCurveVec φ θ) (planarHoroCurveVec φ θ) = -1 := by
  rw [lorentzForm_apply, fst_planarHoroCurveVec, snd_planarHoroCurveVec,
    real_inner_self_eq_norm_sq, norm_sq_planar_combo, planarHoroRadCosh_def]; field_simp [hφ]; ring

/-- When `0 < φ θ`, `planarHoroCurveVec φ θ` lies on `hyperboloid ℝ²`. -/
theorem planarHoroCurveVec_mem_hyperboloid {φ : ℝ → ℝ} {θ : ℝ} (hφ : 0 < φ θ) :
    planarHoroCurveVec φ θ ∈ hyperboloid ℝ² := by
  rw [mem_hyperboloid, minkowskiNormSq_def, fst_planarHoroCurveVec, snd_planarHoroCurveVec,
    norm_sq_planar_combo]
  refine ⟨zero_lt_one.trans_le (one_le_planarHoroRadCosh hφ), ?_⟩
  rw [planarHoroRadCosh_def]; field_simp [hφ.ne']; ring

/-- The planar horospherical boundary curve on `hyperboloid ℝ²`. -/
noncomputable def planarHoroCurve (φ : ℝ → ℝ) (hφ : ∀ θ, 0 < φ θ) (θ : ℝ) : hyperboloid ℝ² :=
  ⟨planarHoroCurveVec φ θ, planarHoroCurveVec_mem_hyperboloid (hφ θ)⟩

theorem planarHoroCurve_def (φ : ℝ → ℝ) (hφ : ∀ θ, 0 < φ θ) (θ : ℝ) :
    (planarHoroCurve φ hφ θ : ℝ × ℝ²) = planarHoroCurveVec φ θ := by rfl

@[simp, grind =] theorem coe_planarHoroCurve (φ : ℝ → ℝ) (hφ : ∀ θ, 0 < φ θ) (θ : ℝ) :
    (planarHoroCurve φ hφ θ : ℝ × ℝ²) = planarHoroCurveVec φ θ := by rfl

/-- Contact identity `horoSupportKernel (planarHoroCurve φ hφ θ) (planarUnitVec θ) = φ θ`. -/
@[simp, grind =] theorem horoSupportKernel_planarHoroCurve_self (φ : ℝ → ℝ) (hφ : ∀ θ, 0 < φ θ)
    (θ : ℝ) : horoSupportKernel (planarHoroCurve φ hφ θ) (planarUnitVec θ) = φ θ := by
  rw [horoSupportKernel_eq, coe_planarHoroCurve, fst_planarHoroCurveVec, snd_planarHoroCurveVec,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
    inner_planarTangentVec_planarUnitVec, sub_self, Real.cos_zero, Real.sin_zero]; ring

/-- Unit Lorentzian tangent vector `T_φ(θ)` along `planarHoroCurveVec φ`. -/
noncomputable def planarHoroUnitTangent (φ : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ² :=
  (deriv φ θ / φ θ, (deriv φ θ / φ θ) • planarUnitVec θ - planarTangentVec θ)

theorem planarHoroUnitTangent_def (φ : ℝ → ℝ) (θ : ℝ) : planarHoroUnitTangent φ θ =
    (deriv φ θ / φ θ, (deriv φ θ / φ θ) • planarUnitVec θ - planarTangentVec θ) := by rfl

/-- Outward unit Lorentzian normal `N_φ(θ) = X_φ(θ) - φ(θ)⁻¹ • (1, e(θ))`. -/
noncomputable def planarHoroNormal (φ : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ² :=
  planarHoroCurveVec φ θ - (φ θ)⁻¹ • lightVec (planarUnitVec θ)

theorem planarHoroNormal_def (φ : ℝ → ℝ) (θ : ℝ) :
    planarHoroNormal φ θ = planarHoroCurveVec φ θ - (φ θ)⁻¹ • lightVec (planarUnitVec θ) := by rfl

/-- Hyperbolic support function `ũ_φ(θ) = -lorentzForm (1, 0) (planarHoroNormal φ θ)`. -/
noncomputable def planarHypSupport (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -lorentzForm ((1 : ℝ), (0 : ℝ²)) (planarHoroNormal φ θ)

theorem planarHypSupport_def (φ : ℝ → ℝ) (θ : ℝ) :
    planarHypSupport φ θ = -lorentzForm ((1 : ℝ), (0 : ℝ²)) (planarHoroNormal φ θ) := by rfl

/-- Explicit algebraic formula `planarHypSupport φ θ = planarHoroRadCosh φ θ - (φ θ)⁻¹`. -/
theorem planarHypSupport_eq (φ : ℝ → ℝ) (θ : ℝ) :
    planarHypSupport φ θ = planarHoroRadCosh φ θ - (φ θ)⁻¹ := by
  rw [planarHypSupport_def, planarHoroNormal_def, lorentzForm_apply]; simp [fst_planarHoroCurveVec]

/-- Hyperbolic geodesic curvature `κ_φ(θ) = 1 + (φ(θ) * A[φ](θ))⁻¹`. -/
noncomputable def planarGeodesicCurv (φ : ℝ → ℝ) (θ : ℝ) : ℝ := 1 + (φ θ * planarHoroCurvOp φ θ)⁻¹

theorem planarGeodesicCurv_def (φ : ℝ → ℝ) (θ : ℝ) :
    planarGeodesicCurv φ θ = 1 + (φ θ * planarHoroCurvOp φ θ)⁻¹ := by rfl

/-- Shifted geodesic curvature (horospherical curvature) `κ̃_φ(θ) = (φ(θ) * A[φ](θ))⁻¹`. -/
noncomputable def planarShiftedGeodesicCurv (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (φ θ * planarHoroCurvOp φ θ)⁻¹

theorem planarShiftedGeodesicCurv_def (φ : ℝ → ℝ) (θ : ℝ) :
    planarShiftedGeodesicCurv φ θ = (φ θ * planarHoroCurvOp φ θ)⁻¹ := by rfl

/-- The planar horospherical unit tangent vector has unit spacelike Lorentz norm. -/
@[grind =] theorem lorentzForm_planarHoroUnitTangent_self (φ : ℝ → ℝ) (θ : ℝ) :
    lorentzForm (planarHoroUnitTangent φ θ) (planarHoroUnitTangent φ θ) = 1 := by
  rw [lorentzForm_apply, planarHoroUnitTangent_def, real_inner_self_eq_norm_sq]
  have h := norm_sq_planar_combo (deriv φ θ / φ θ) 1 θ; simp only [one_smul, one_pow] at h; linarith

/-- Whenever `φ θ ≠ 0`, `planarHoroNormal φ θ` has unit spacelike Lorentz norm. -/
theorem lorentzForm_planarHoroNormal_self {φ : ℝ → ℝ} {θ : ℝ} (hφ : φ θ ≠ 0) :
    lorentzForm (planarHoroNormal φ θ) (planarHoroNormal φ θ) = 1 := by
  have hll : lorentzForm (lightVec (planarUnitVec θ)) (lightVec (planarUnitVec θ)) = 0 := by
    rw [lorentzForm_apply, fst_lightVec, snd_lightVec, real_inner_self_eq_norm_sq,
      norm_planarUnitVec]; norm_num
  have hxl : lorentzForm (planarHoroCurveVec φ θ) (lightVec (planarUnitVec θ)) = -φ θ := by
    rw [lorentzForm_apply, fst_planarHoroCurveVec, snd_planarHoroCurveVec, fst_lightVec,
      snd_lightVec, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_planarUnitVec_planarUnitVec, inner_planarTangentVec_planarUnitVec, sub_self,
      Real.cos_zero, Real.sin_zero]; ring
  have hlx : lorentzForm (lightVec (planarUnitVec θ)) (planarHoroCurveVec φ θ) = -φ θ := by
    rw [lorentzForm_comm, hxl]
  rw [planarHoroNormal_def]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    lorentzForm_planarHoroCurveVec_self hφ, hxl, hlx, hll]; field_simp [hφ]; ring

private lemma hasDerivAt_planarHoroRadCosh {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hφ : φ θ ≠ 0) :
    HasDerivAt (planarHoroRadCosh φ) (deriv φ θ / φ θ * planarHoroCurvOp φ θ) θ := by
  have h1 := (hc2.differentiable (by norm_num) θ).hasDerivAt
  have h2 := (hc2.differentiable_deriv_two θ).hasDerivAt
  have hterm1 : HasDerivAt (fun t ↦ (deriv φ t) ^ 2 / (2 * φ t))
      ((2 * deriv φ θ * deriv (deriv φ) θ * (2 * φ θ) -
        (deriv φ θ) ^ 2 * (2 * deriv φ θ)) / (2 * φ θ) ^ 2) θ := by
    convert (h2.pow 2).div (h1.const_mul 2) (mul_ne_zero two_ne_zero hφ) using 1; simp
  rw [show planarHoroRadCosh φ = fun t ↦ (deriv φ t) ^ 2 / (2 * φ t) + (φ t + (φ t)⁻¹) / 2 from
    funext (planarHoroRadCosh_def φ)]
  refine (hterm1.add ((h1.add (h1.inv hφ)).div_const 2)).congr_deriv ?_
  rw [planarHoroCurvOp_def]; field_simp [hφ]; ring

/-- **Velocity identity for `planarHoroCurveVec`**: for `ContDiff ℝ 2 φ` and `φ θ ≠ 0`,
`X_φ'(θ) = A[φ](θ) • T_φ(θ)`. -/
theorem hasDerivAt_planarHoroCurveVec {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ} (hφ : φ θ ≠ 0) :
    HasDerivAt (planarHoroCurveVec φ) (planarHoroCurvOp φ θ • planarHoroUnitTangent φ θ) θ := by
  have h1 := (hc2.differentiable (by norm_num) θ).hasDerivAt
  have h2 := (hc2.differentiable_deriv_two θ).hasDerivAt
  have hc := hasDerivAt_planarHoroRadCosh hc2 hφ
  have hsp : HasDerivAt
      (fun t ↦ (planarHoroRadCosh φ t - φ t) • planarUnitVec t - deriv φ t • planarTangentVec t)
      (((planarHoroRadCosh φ θ - φ θ) • planarTangentVec θ +
        (deriv φ θ / φ θ * planarHoroCurvOp φ θ - deriv φ θ) • planarUnitVec θ) -
        (deriv φ θ • -planarUnitVec θ + deriv (deriv φ) θ • planarTangentVec θ)) θ :=
    ((hc.sub h1).smul (hasDerivAt_planarUnitVec θ)).sub (h2.smul (hasDerivAt_planarTangentVec θ))
  rw [show planarHoroCurveVec φ = fun t ↦ (planarHoroRadCosh φ t,
      (planarHoroRadCosh φ t - φ t) • planarUnitVec t - deriv φ t • planarTangentVec t) from
    funext (planarHoroCurveVec_def φ)]
  refine (hc.prodMk hsp).congr_deriv (Prod.ext (by simp [planarHoroUnitTangent_def, mul_comm]) ?_)
  simp only [planarHoroUnitTangent_def, Prod.smul_snd, smul_sub, smul_smul, smul_neg]
  have hcoef2 : planarHoroRadCosh φ θ - φ θ - deriv (deriv φ) θ = -planarHoroCurvOp φ θ := by
    rw [planarHoroRadCosh_def, planarHoroCurvOp_def]; ring
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (planarTangentVec θ i) * hcoef2

/-- **Squared Lorentzian speed of `planarHoroCurveVec`**. -/
theorem lorentzForm_deriv_planarHoroCurveVec_self {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hφ : φ θ ≠ 0) : lorentzForm (deriv (planarHoroCurveVec φ) θ)
      (deriv (planarHoroCurveVec φ) θ) = (planarHoroCurvOp φ θ) ^ 2 := by
  rw [(hasDerivAt_planarHoroCurveVec hc2 hφ).deriv]
  simp only [map_smul, smul_apply, smul_eq_mul, lorentzForm_planarHoroUnitTangent_self]; ring

/-- **Weingarten equation for `planarHoroNormal`**: `N_φ'(θ) = (A[φ](θ) * κ_φ(θ)) • T_φ(θ)`. -/
theorem hasDerivAt_planarHoroNormal {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hφ : φ θ ≠ 0) (hA : planarHoroCurvOp φ θ ≠ 0) :
    HasDerivAt (planarHoroNormal φ)
      ((planarHoroCurvOp φ θ * planarGeodesicCurv φ θ) • planarHoroUnitTangent φ θ) θ := by
  have hinv := ((hc2.differentiable (by norm_num) θ).hasDerivAt).inv hφ
  have hl : HasDerivAt (fun t ↦ lightVec (planarUnitVec t)) (0, planarTangentVec θ) θ := by
    rw [show (fun t ↦ lightVec (planarUnitVec t)) = fun t ↦ ((1 : ℝ), planarUnitVec t) from
      funext fun _ ↦ lightVec_def _]
    exact (hasDerivAt_const θ (1 : ℝ)).prodMk (hasDerivAt_planarUnitVec θ)
  rw [show planarHoroNormal φ = fun t ↦ planarHoroCurveVec φ t -
      (φ t)⁻¹ • lightVec (planarUnitVec t) from funext (planarHoroNormal_def φ)]
  refine ((hasDerivAt_planarHoroCurveVec hc2 hφ).sub (hinv.smul hl)).congr_deriv (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, planarHoroUnitTangent_def,
      planarGeodesicCurv_def, fst_lightVec, smul_eq_mul, mul_zero, zero_add, mul_one]
    field_simp [hφ, hA]; ring
  · ext i; simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_add, planarHoroUnitTangent_def,
      planarGeodesicCurv_def, snd_lightVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Pi.inv_apply, smul_eq_mul]; field_simp [hφ, hA]; ring

/-- **Exact pointwise Heintze–Karcher integrand identity**: for `φ θ ≠ 0` and
`planarHoroCurvOp φ θ ≠ 0`, `((cosh r - ũ) / κ̃ - ũ) * A[φ] = (φ'' - φ'^2 / φ) * A[φ]`. -/
theorem planar_heintze_karcher_integrand_eq {φ : ℝ → ℝ} {θ : ℝ} (hφ : φ θ ≠ 0)
    (hA : planarHoroCurvOp φ θ ≠ 0) :
    ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
        planarHypSupport φ θ) * planarHoroCurvOp φ θ =
      (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ := by
  congr 1; rw [planarHypSupport_eq, planarShiftedGeodesicCurv_def, planarHoroRadCosh_def,
    planarHoroCurvOp_def]
  have hprod := mul_ne_zero hφ hA; rw [planarHoroCurvOp_def] at hprod
  field_simp [hφ, hprod]; ring
end PlanarHoroCurve

/-! ### Global supporting horoball inequality, body reconstruction, and rotational symmetry -/

section PlanarHoroBody
private lemma contDiff_one_deriv {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (deriv φ) :=
  (show ContDiff ℝ (1 + 1) φ from hc2).deriv'

private lemma periodic_deriv_two_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have hshift : deriv (fun t ↦ f (t + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const f (2 * Real.pi) x
  rw [← hshift, show (fun t ↦ f (t + 2 * Real.pi)) = f from funext hf]

private lemma periodic_planarHoroCurveVec {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) :
    Function.Periodic (planarHoroCurveVec φ) (2 * Real.pi) := fun θ ↦ by
  have hd := periodic_deriv_two_pi hper θ
  have hc : planarHoroRadCosh φ (θ + 2 * Real.pi) = planarHoroRadCosh φ θ := by
    rw [planarHoroRadCosh_def, planarHoroRadCosh_def, hper θ, hd]
  rw [planarHoroCurveVec_def, planarHoroCurveVec_def, hc, hper θ, hd, planarUnitVec_add_two_pi,
    planarTangentVec_add_two_pi]

private lemma exists_shift_mem_Icc (η θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc η (η + 2 * Real.pi) :=
  ⟨⌊(θ - η) / (2 * Real.pi)⌋,
    by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - η) / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ - η) / (2 * Real.pi)))]⟩

private lemma periodic_sub_int_mul {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : f θ = f (θ - k * (2 * Real.pi)) := by
  rw [show θ = (θ - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring]
  simpa [mul_comm] using hf.int_mul k (θ - k * (2 * Real.pi))

private lemma exists_forall_le_of_periodic {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : ∃ θ₀ : ℝ, ∀ t, f θ₀ ≤ f t := by
  obtain ⟨θ₀, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, Real.two_pi_pos.le⟩ hc.continuousOn
  exact ⟨θ₀, fun t ↦ by obtain ⟨k, hs⟩ := exists_shift_mem_Icc 0 t; rw [zero_add] at hs
                        exact (periodic_sub_int_mul hper k t).symm ▸ hmin hs⟩

/-- **Strict supporting horoball inequality**: for `IsPlanarHoroSupportFun φ` and any `η : ℝ`,
`horoSupportKernel (planarHoroCurve φ _ θ) (planarUnitVec η) < φ η` on `Ioo η (η + 2 * π)`. -/
theorem horoSupportKernel_planarHoroCurve_lt {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ)
    {η θ : ℝ} (hθ : θ ∈ Ioo η (η + 2 * Real.pi)) :
    horoSupportKernel (planarHoroCurve φ hφ.pos θ) (planarUnitVec η) < φ η := by
  have hc2 := hφ.contDiff; have hper := hφ.periodic
  have hpos := hφ.pos; have hcurv := hφ.curv_pos
  let g : ℝ → ℝ := fun t ↦ horoSupportKernel (planarHoroCurve φ hpos t) (planarUnitVec η)
  let F : ℝ → ℝ := fun t ↦ deriv φ t / φ t - Real.cos ((t - η) / 2) / Real.sin ((t - η) / 2)
  let L : (ℝ × ℝ²) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ² -
    (innerSL ℝ (planarUnitVec η)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ²)
  have hg_eq : g = fun t ↦ L (planarHoroCurveVec φ t) := funext fun t ↦ by
    dsimp only [g]; rw [horoSupportKernel_eq, coe_planarHoroCurve]; simp [L, real_inner_comm]
  have hg_deriv_all : ∀ t, HasDerivAt g (planarHoroCurvOp φ t *
      (deriv φ t / φ t * (1 - Real.cos (t - η)) + Real.sin (η - t))) t := fun t ↦ by
    have hX := hasDerivAt_planarHoroCurveVec hc2 (hpos t).ne'
    rw [hg_eq]; refine (L.hasFDerivAt.comp_hasDerivAt t hX).congr_deriv ?_
    simp only [L, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      Prod.smul_fst, Prod.smul_snd, planarHoroUnitTangent_def, smul_sub, inner_sub_right,
      real_inner_smul_right, smul_eq_mul, inner_planarUnitVec_planarUnitVec]
    rw [real_inner_comm (planarTangentVec t) (planarUnitVec η),
      inner_planarTangentVec_planarUnitVec, show η - t = -(t - η) by ring, Real.cos_neg,
      Real.sin_neg]; ring
  have hsin_pos : ∀ t ∈ Ioo η (η + 2 * Real.pi), 0 < Real.sin ((t - η) / 2) := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hg_deriv_Ioo : ∀ t ∈ Ioo η (η + 2 * Real.pi),
      HasDerivAt g (2 * planarHoroCurvOp φ t * Real.sin ((t - η) / 2) ^ 2 * F t) t := fun t ht ↦ by
    refine (hg_deriv_all t).congr_deriv ?_
    have hsne := (hsin_pos t ht).ne'
    have hcos2 : 1 - Real.cos (t - η) = 2 * Real.sin ((t - η) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((t - η) / 2)
      rw [show 2 * ((t - η) / 2) = t - η by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((t - η) / 2)]
    have hsin2 : Real.sin (η - t) = -2 * Real.sin ((t - η) / 2) * Real.cos ((t - η) / 2) := by
      rw [show η - t = -(2 * ((t - η) / 2)) by ring, Real.sin_neg, Real.sin_two_mul]; ring
    rw [hcos2, hsin2]; dsimp only [F]; field_simp [hsne]; ring
  have hF_deriv_zero : ∀ t₀ ∈ Ioo η (η + 2 * Real.pi), F t₀ = 0 →
      HasDerivAt F (planarHoroCurvOp φ t₀ / φ t₀ + 1 / (2 * φ t₀ ^ 2)) t₀ := fun t₀ ht₀ hFt₀ ↦ by
    have h1 := (hc2.differentiable (by norm_num) t₀).hasDerivAt
    have h2 := (hc2.differentiable_deriv_two t₀).hasDerivAt
    have hψ : HasDerivAt (fun t ↦ (t - η) / 2) (1 / 2) t₀ := by
      simpa using ((hasDerivAt_id' t₀).sub_const η).div_const 2
    refine ((h2.div h1 (hpos t₀).ne').sub (hψ.cos.div hψ.sin (hsin_pos t₀ ht₀).ne')).congr_deriv ?_
    have hsne := (hsin_pos t₀ ht₀).ne'; have hφne := (hpos t₀).ne'
    have hsin_inv : 1 / Real.sin ((t₀ - η) / 2) ^ 2 = 1 + (deriv φ t₀ / φ t₀) ^ 2 := by
      rw [← (sub_eq_zero.mp hFt₀).symm]; field_simp [hsne]; exact (Real.sin_sq_add_cos_sq _).symm
    have hsimp : (-Real.sin ((t₀ - η) / 2) * (1 / 2) * Real.sin ((t₀ - η) / 2) -
        Real.cos ((t₀ - η) / 2) * (Real.cos ((t₀ - η) / 2) * (1 / 2))) /
        Real.sin ((t₀ - η) / 2) ^ 2 = -(1 / 2) * (1 / Real.sin ((t₀ - η) / 2) ^ 2) := by
      field_simp [hsne]; linear_combination -(Real.sin_sq_add_cos_sq ((t₀ - η) / 2))
    rw [planarHoroCurvOp_def, hsimp, hsin_inv]; field_simp [hφne]; ring
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv_all t).continuousAt
  have hno_int_max : ∀ t₀ ∈ Ioo η (η + 2 * Real.pi),
      ¬ IsMaxOn g (Icc η (η + 2 * Real.pi)) t₀ := fun t₀ ht₀ hmax ↦ by
    have hg0 : 2 * planarHoroCurvOp φ t₀ * Real.sin ((t₀ - η) / 2) ^ 2 * F t₀ = 0 := by
      rw [← (hg_deriv_Ioo t₀ ht₀).deriv]
      exact (hmax.isLocalMax (Icc_mem_nhds ht₀.1 ht₀.2)).deriv_eq_zero
    have hcoef_pos : 0 < 2 * planarHoroCurvOp φ t₀ * Real.sin ((t₀ - η) / 2) ^ 2 :=
      mul_pos (mul_pos two_pos (hcurv t₀)) (sq_pos_of_pos (hsin_pos t₀ ht₀))
    have hFt₀ : F t₀ = 0 := (mul_eq_zero.mp hg0).resolve_left hcoef_pos.ne'
    set L₀ : ℝ := planarHoroCurvOp φ t₀ / φ t₀ + 1 / (2 * φ t₀ ^ 2)
    have hL_pos : 0 < L₀ := add_pos (div_pos (hcurv t₀) (hpos t₀))
      (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos (hpos t₀))))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hasDerivAt_iff_isLittleO_nhds_zero.mp (hF_deriv_zero t₀ ht₀ hFt₀)).bound (half_pos hL_pos))
    set δ : ℝ := min (ε / 2) ((η + 2 * Real.pi - t₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith [ht₀.2])
    have hmono : StrictMonoOn g (Icc t₀ (t₀ + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_Ioo : t ∈ Ioo η (η + 2 * Real.pi) := ⟨by linarith [ht₀.1, ht.1],
          by linarith [ht.2, min_le_right (ε / 2) ((η + 2 * Real.pi - t₀) / 2)]⟩
        rw [(hg_deriv_Ioo t ht_Ioo).deriv]
        have hh_pos : 0 < t - t₀ := by linarith [ht.1]
        have hbd := hball (show dist (t - t₀) 0 < ε by
          rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
          exact (show t - t₀ ≤ ε / 2 by
            linarith [ht.2, min_le_left (ε / 2) ((η + 2 * Real.pi - t₀) / 2)]).trans_lt
            (half_lt_self hε))
        rw [show t₀ + (t - t₀) = t by ring, hFt₀, sub_zero, smul_eq_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hh_pos] at hbd
        exact mul_pos (mul_pos (mul_pos two_pos (hcurv t)) (sq_pos_of_pos (hsin_pos t ht_Ioo)))
          (by linarith [(abs_le.mp hbd).1, mul_pos hh_pos hL_pos])
    have hlt : g t₀ < g (t₀ + δ) := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hle : g (t₀ + δ) ≤ g t₀ := hmax ⟨by linarith [ht₀.1],
      by linarith [min_le_right (ε / 2) ((η + 2 * Real.pi - t₀) / 2)]⟩
    linarith
  have hg_η : g η = φ η := horoSupportKernel_planarHoroCurve_self φ hpos η
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    rw [hg_eq]; dsimp only; rw [periodic_planarHoroCurveVec hper t]
  obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨η, le_rfl, (lt_add_of_pos_right η Real.two_pi_pos).le⟩ hg_cont.continuousOn
  have ht_val : g t_max = φ η := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | hgt
    · exact hg_η
    · rcases eq_or_lt_of_le ht_mem.2 with rfl | hlt
      · rw [hg_per η, hg_η]
      · exact False.elim (hno_int_max t_max ⟨hgt, hlt⟩ ht_max)
  refine lt_of_le_of_ne (ht_val ▸ ht_max ⟨hθ.1.le, hθ.2.le⟩) fun heq ↦
    hno_int_max θ hθ fun s hs ↦ ?_
  change g s ≤ g θ; rw [show g θ = φ η from heq, ← ht_val]; exact ht_max hs

/-- **Global supporting horoball inequality**: for `IsPlanarHoroSupportFun φ` and all `θ, η : ℝ`,
`horoSupportKernel (planarHoroCurve φ _ θ) (planarUnitVec η) ≤ φ η`. -/
theorem horoSupportKernel_planarHoroCurve_le {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ)
    (θ η : ℝ) : horoSupportKernel (planarHoroCurve φ hφ.pos θ) (planarUnitVec η) ≤ φ η := by
  have hg_per : Function.Periodic
      (fun t ↦ horoSupportKernel (planarHoroCurve φ hφ.pos t) (planarUnitVec η)) (2 * Real.pi) :=
    fun t ↦ by simp only [horoSupportKernel_eq, coe_planarHoroCurve,
      periodic_planarHoroCurveVec hφ.periodic t]
  obtain ⟨k, hs_lo, hs_hi⟩ := exists_shift_mem_Icc η θ
  rw [periodic_sub_int_mul hg_per k θ]
  set s : ℝ := θ - k * (2 * Real.pi)
  rcases eq_or_lt_of_le hs_lo with heq | hgt
  · rw [← heq, horoSupportKernel_planarHoroCurve_self]
  · rcases eq_or_lt_of_le hs_hi with heq | hlt
    · have hpη : horoSupportKernel (planarHoroCurve φ hφ.pos (η + 2 * Real.pi)) (planarUnitVec η) =
          horoSupportKernel (planarHoroCurve φ hφ.pos η) (planarUnitVec η) := hg_per η
      rw [heq, hpη, horoSupportKernel_planarHoroCurve_self]
    · exact (horoSupportKernel_planarHoroCurve_lt hφ ⟨hgt, hlt⟩).le

/-- The reconstructed planar `h`-convex domain `{ξ | ∀ θ, horoSupportKernel ξ (e θ) ≤ φ θ}`. -/
def planarHoroBody (φ : ℝ → ℝ) : Set (hyperboloid ℝ²) :=
  {ξ | ∀ θ : ℝ, horoSupportKernel ξ (planarUnitVec θ) ≤ φ θ}

theorem planarHoroBody_def (φ : ℝ → ℝ) :
    planarHoroBody φ = {ξ | ∀ θ : ℝ, horoSupportKernel ξ (planarUnitVec θ) ≤ φ θ} := by rfl

@[simp, grind =] theorem mem_planarHoroBody {φ : ℝ → ℝ} {ξ : hyperboloid ℝ²} :
    ξ ∈ planarHoroBody φ ↔ ∀ θ : ℝ, horoSupportKernel ξ (planarUnitVec θ) ≤ φ θ := by rfl

/-- Every point of `planarHoroCurve φ` belongs to `planarHoroBody φ` when `φ` is admissible. -/
theorem planarHoroCurve_mem_planarHoroBody {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) (θ : ℝ) :
    planarHoroCurve φ hφ.pos θ ∈ planarHoroBody φ :=
  fun η ↦ horoSupportKernel_planarHoroCurve_le hφ θ η

private lemma planarHoroBody_eq_biInter_horoball {φ : ℝ → ℝ} (hpos : ∀ θ, 0 < φ θ) :
    planarHoroBody φ =
      ⋂ l ∈ (fun θ : ℝ ↦ (φ θ)⁻¹ • lightVec (planarUnitVec θ)) '' Set.univ, horoball l := by
  ext ξ; simp only [mem_planarHoroBody, mem_iInter, mem_image, mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h θ ↦ ?_, fun h θ ↦ ?_⟩
  · rw [show (φ θ)⁻¹ = Real.exp (-Real.log (φ θ)) by rw [Real.exp_neg, Real.exp_log (hpos θ)],
      ← horoballDir_eq_horoball (norm_planarUnitVec θ) (Real.log (φ θ)),
      mem_horoballDir, Real.exp_log (hpos θ)]; exact h θ
  · have hmem := h θ
    rwa [show (φ θ)⁻¹ = Real.exp (-Real.log (φ θ)) by rw [Real.exp_neg, Real.exp_log (hpos θ)],
      ← horoballDir_eq_horoball (norm_planarUnitVec θ) (Real.log (φ θ)),
      mem_horoballDir, Real.exp_log (hpos θ)] at hmem

/-- For any strictly positive profile `φ : ℝ → ℝ`, `planarHoroBody φ` is `h`-convex. -/
theorem isHConvex_planarHoroBody {φ : ℝ → ℝ} (hpos : ∀ θ, 0 < φ θ) :
    IsHConvex (planarHoroBody φ) := by
  rw [isHConvex_iff]; refine ⟨(fun θ : ℝ ↦ (φ θ)⁻¹ • lightVec (planarUnitVec θ)) '' Set.univ,
    ?_, planarHoroBody_eq_biInter_horoball hpos⟩
  rintro _ ⟨θ, -, rfl⟩
  exact smul_mem_positiveLightCone (inv_pos.mpr (hpos θ))
    (lightVec_mem_positiveLightCone (norm_planarUnitVec θ))

/-- **Body reconstruction theorem**: for `IsPlanarHoroSupportFun φ`, `planarHoroBody φ` is an
`h`-convex body in `hyperboloid ℝ²`. -/
theorem isHConvexBody_planarHoroBody {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    IsHConvexBody (planarHoroBody φ) := by
  have hc2 := hφ.contDiff; have hper := hφ.periodic
  have hpos := hφ.pos; have hcurv := hφ.curv_pos
  have hconv : IsHConvex (planarHoroBody φ) := isHConvex_planarHoroBody hpos
  rw [isHConvexBody_iff]; refine ⟨hconv, ?_, ?_⟩
  · set R : ℝ := φ 0 + φ Real.pi + 1
    have hR_pos : 0 < R := by linarith [hpos 0, hpos Real.pi]
    have hsub : planarHoroBody φ ⊆ ofHyperboloid ⁻¹' Metric.closedBall (origin (E := ℝ²)) R := by
      intro ξ hξ
      have h0 := hξ 0; have hπ := hξ Real.pi; rw [horoSupportKernel_eq] at h0 hπ
      have heπ : planarUnitVec Real.pi = -planarUnitVec 0 := by ext i; fin_cases i <;> simp
      rw [heπ, inner_neg_right, sub_neg_eq_add] at hπ
      rw [mem_preimage, Metric.mem_closedBall, dist_comm]
      set d := dist (origin (E := ℝ²)) (ofHyperboloid ξ)
      have hcd : Real.cosh d = (ξ : ℝ × ℝ²).1 := cosh_dist_origin_left _
      have hcs : 0 < Real.cosh d - Real.sinh d := by rw [Real.cosh_sub_sinh]; exact Real.exp_pos _
      linarith [Real.add_one_le_exp d, Real.cosh_add_sinh d]
    exact (isHConvexBody_iff.mp (isHConvexBody_closedBall (E := ℝ²) hR_pos)).2.1.of_isClosed_subset
      hconv.isClosed hsub
  · have hc1_d := contDiff_one_deriv hc2
    have hA_cont : Continuous (planarHoroCurvOp φ) := by
      rw [show planarHoroCurvOp φ = fun t ↦ deriv (deriv φ) t - (deriv φ t) ^ 2 / (2 * φ t) +
          (φ t - (φ t)⁻¹) / 2 from funext (planarHoroCurvOp_def φ)]
      exact ((hc1_d.continuous_deriv le_rfl).sub
        ((hc1_d.continuous.pow 2).div (continuous_const.mul hc2.continuous)
          fun t ↦ mul_ne_zero two_ne_zero (hpos t).ne')).add
        ((hc2.continuous.sub (hc2.continuous.inv₀ fun t ↦ (hpos t).ne')).div_const 2)
    have hA_per : Function.Periodic (planarHoroCurvOp φ) (2 * Real.pi) := fun t ↦ by
      have hd1 := periodic_deriv_two_pi hper; have hd2 := periodic_deriv_two_pi hd1
      simp only [planarHoroCurvOp_def, hper t, hd1 t, hd2 t]
    obtain ⟨θ_φ, hφ_ge⟩ := exists_forall_le_of_periodic hc2.continuous hper
    obtain ⟨θ_A, hA_ge⟩ := exists_forall_le_of_periodic hA_cont hA_per
    set mφ : ℝ := φ θ_φ; set mA : ℝ := planarHoroCurvOp φ θ_A
    have hmφ : 0 < mφ := hpos θ_φ; have hmA : 0 < mA := hcurv θ_A
    set ε : ℝ := Real.log (1 + mA * mφ) / 2
    have hε_pos : 0 < ε := half_pos (Real.log_pos (by linarith [mul_pos hmA hmφ]))
    let φε : ℝ → ℝ := fun t ↦ Real.exp (-ε) * φ t
    have hφε_adm : IsPlanarHoroSupportFun φε := by
      rw [isPlanarHoroSupportFun_iff]
      refine ⟨contDiff_const.mul hc2, fun t ↦ by simp [φε, hper t],
        fun t ↦ mul_pos (Real.exp_pos _) (hpos t), fun t ↦ ?_⟩
      have hd1 : deriv φε = fun s ↦ Real.exp (-ε) * deriv φ s :=
        funext fun s ↦ (((hc2.differentiable (by norm_num) s).hasDerivAt).const_mul _).deriv
      have hd2 : deriv (deriv φε) t = Real.exp (-ε) * deriv (deriv φ) t := by
        rw [hd1]; exact (((hc2.differentiable_deriv_two t).hasDerivAt).const_mul _).deriv
      have hscale : Real.exp ε * planarHoroCurvOp φε t =
          planarHoroCurvOp φ t - (Real.exp (2 * ε) - 1) / (2 * φ t) := by
        rw [planarHoroCurvOp_def, planarHoroCurvOp_def, hd2, hd1]; dsimp only [φε]
        rw [Real.exp_neg, show 2 * ε = (2 : ℕ) * ε by norm_num, Real.exp_natCast_mul]
        field_simp [(hpos t).ne', (Real.exp_pos ε).ne']; ring
      have hexp2_eq : Real.exp (2 * ε) - 1 = mA * mφ := by
        rw [show 2 * ε = Real.log (1 + mA * mφ) by simp [ε]; ring,
          Real.exp_log (by linarith [mul_pos hmA hmφ])]; ring
      have hdiv_le : (mA * mφ) / (2 * φ t) ≤ mA / 2 := by
        rw [div_le_div_iff₀ (mul_pos two_pos (hpos t)) two_pos]; nlinarith [hφ_ge t]
      exact pos_of_mul_pos_right
        (by rw [hscale, hexp2_eq]; linarith [hA_ge t] : 0 < Real.exp ε * planarHoroCurvOp φε t)
        (Real.exp_pos ε).le
    let ξ₀ := planarHoroCurve φε hφε_adm.pos 0
    let I := (fun θ : ℝ ↦ (φ θ)⁻¹ • lightVec (planarUnitVec θ)) '' Set.univ
    have hI_cone : ∀ l ∈ I, l ∈ positiveLightCone ℝ² := by
      rintro _ ⟨θ, -, rfl⟩
      exact smul_mem_positiveLightCone (inv_pos.mpr (hpos θ))
        (lightVec_mem_positiveLightCone (norm_planarUnitVec θ))
    have hshrunk : planarHoroBody φε = ⋂ l ∈ I, horoball (Real.exp ε • l) := by
      rw [planarHoroBody_eq_biInter_horoball hφε_adm.pos]
      ext ζ; simp only [mem_iInter, mem_image, mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, I, φε]
      refine ⟨fun h θ ↦ ?_, fun h θ ↦ ?_⟩ <;>
      · convert h θ using 2; rw [mul_inv, Real.exp_neg, inv_inv, smul_smul]
    have hin : ofHyperboloid ξ₀ ∈ innerParallel ε (toHyperboloid ⁻¹' planarHoroBody φ) := by
      rw [planarHoroBody_eq_biInter_horoball hpos, innerParallel_biInter_horoball hI_cone hε_pos.le,
        ← hshrunk, mem_preimage, toHyperboloid_ofHyperboloid]
      exact planarHoroCurve_mem_planarHoroBody hφε_adm 0
    exact ⟨ξ₀, mem_interior.mpr ⟨ofHyperboloid ⁻¹' Metric.ball (ofHyperboloid ξ₀) ε,
      fun ζ hζ ↦ (mem_innerParallel.mp hin) (Metric.ball_subset_closedBall hζ),
      Metric.isOpen_ball.preimage continuous_ofHyperboloid,
      by simpa [Metric.mem_ball] using hε_pos⟩⟩

/-- **Exact support recovery on `planarHoroBody`**. -/
@[grind =] theorem horoExpSupport_planarHoroBody {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ)
    (θ : ℝ) : horoExpSupport (planarHoroBody φ) (planarUnitVec θ) = φ θ := by
  let ξ₀ := planarHoroCurve φ hφ.pos θ
  have hξ₀_mem : ξ₀ ∈ planarHoroBody φ := planarHoroCurve_mem_planarHoroBody hφ θ
  have hξ₀_val := horoSupportKernel_planarHoroCurve_self φ hφ.pos θ
  rw [horoExpSupport_def]
  exact le_antisymm
    (csSup_le ⟨_, ξ₀, hξ₀_mem, rfl⟩ fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hξ θ)
    (hξ₀_val ▸ le_csSup ⟨φ θ, fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hξ θ⟩ ⟨ξ₀, hξ₀_mem, rfl⟩)

/-- **Exact support recovery on the boundary curve `range (planarHoroCurve φ _)`**. -/
@[grind =] theorem horoExpSupport_range_planarHoroCurve {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) (θ : ℝ) :
    horoExpSupport (Set.range (planarHoroCurve φ hφ.pos)) (planarUnitVec θ) = φ θ := by
  let ξ₀ := planarHoroCurve φ hφ.pos θ
  have hξ₀_val := horoSupportKernel_planarHoroCurve_self φ hφ.pos θ
  rw [horoExpSupport_def]
  exact le_antisymm
    (csSup_le ⟨_, ξ₀, ⟨θ, rfl⟩, rfl⟩ fun _ ⟨_, ⟨η, rfl⟩, hEq⟩ ↦
      hEq ▸ horoSupportKernel_planarHoroCurve_le hφ η θ)
    (hξ₀_val ▸ le_csSup ⟨φ θ, fun _ ⟨_, ⟨η, rfl⟩, hEq⟩ ↦
      hEq ▸ horoSupportKernel_planarHoroCurve_le hφ η θ⟩ ⟨ξ₀, ⟨θ, rfl⟩, rfl⟩)

/-- **Rotational equivariance of `planarHoroCurve`**. -/
theorem planarHyperboloidRot_planarHoroCurve (α : ℝ) (φ : ℝ → ℝ) (hpos : ∀ θ, 0 < φ θ) (θ : ℝ) :
    planarHyperboloidRot α (planarHoroCurve φ hpos θ) =
      planarHoroCurve (fun t ↦ φ (t - α)) (fun t ↦ hpos (t - α)) (θ + α) := by
  have hd : deriv (fun t ↦ φ (t - α)) (θ + α) = deriv φ θ := by
    rw [deriv_comp_sub_const, add_sub_cancel_right]
  have hc : planarHoroRadCosh (fun t ↦ φ (t - α)) (θ + α) = planarHoroRadCosh φ θ := by
    rw [planarHoroRadCosh_def, planarHoroRadCosh_def, hd, add_sub_cancel_right]
  apply Subtype.ext; exact Prod.ext (by simp [hc]) (by simp [hc, hd, map_sub, map_smul])

private lemma isPlanarHoroSupportFun_shift {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) (α : ℝ) :
    IsPlanarHoroSupportFun (fun t ↦ φ (t - α)) := by
  rw [isPlanarHoroSupportFun_iff]
  have hd1 : deriv (fun t ↦ φ (t - α)) = fun t ↦ deriv φ (t - α) :=
    funext fun t ↦ deriv_comp_sub_const φ α t
  have hd2 : ∀ t, deriv (deriv (fun s ↦ φ (s - α))) t = deriv (deriv φ) (t - α) := fun t ↦ by
    rw [hd1]; exact deriv_comp_sub_const (deriv φ) α t
  refine ⟨hφ.contDiff.comp (contDiff_id.sub contDiff_const), fun t ↦ ?_,
    fun t ↦ hφ.pos (t - α), fun t ↦ ?_⟩
  · dsimp only; rw [show t + 2 * Real.pi - α = (t - α) + 2 * Real.pi by ring, hφ.periodic]
  · rw [planarHoroCurvOp_def, hd2, hd1]; exact hφ.curv_pos (t - α)

/-- **Rotational symmetry characterization for `planarHoroBody`**. -/
theorem image_planarHyperboloidRot_planarHoroBody_eq_self_iff {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) (α : ℝ) :
    planarHyperboloidRot α '' planarHoroBody φ = planarHoroBody φ ↔ Function.Periodic φ α := by
  have himg : planarHyperboloidRot α '' planarHoroBody φ = planarHoroBody (fun t ↦ φ (t - α)) := by
    ext ζ; simp only [mem_image, mem_planarHoroBody]
    refine ⟨fun ⟨ξ, hξ, hEq⟩ θ ↦ ?_, fun h ↦ ⟨planarHyperboloidRot (-α) ζ, fun θ ↦ ?_, ?_⟩⟩
    · subst hEq; have h1 := horoSupportKernel_planarHyperboloidRot α ξ (θ - α)
      rw [sub_add_cancel] at h1; rw [h1]; exact hξ (θ - α)
    · have h1 := horoSupportKernel_planarHyperboloidRot (-α) ζ (θ + α)
      rw [add_neg_cancel_right] at h1; rw [h1]; simpa using h (θ + α)
    · rw [← planarHyperboloidRot_add, add_neg_cancel, planarHyperboloidRot_zero]
  rw [himg]; refine ⟨fun hEq θ ↦ ?_, fun hper ↦ ?_⟩
  · have hsup := congrArg (fun Ω ↦ horoExpSupport Ω (planarUnitVec (θ + α))) hEq
    rw [horoExpSupport_planarHoroBody (isPlanarHoroSupportFun_shift hφ α),
      horoExpSupport_planarHoroBody hφ, add_sub_cancel_right] at hsup; exact hsup.symm
  · congr 1; ext t; simpa using (hper (t - α)).symm

/-- **Rotational symmetry characterization for `range (planarHoroCurve φ _)`**. -/
theorem image_planarHyperboloidRot_range_planarHoroCurve_eq_self_iff {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) (α : ℝ) :
    planarHyperboloidRot α '' Set.range (planarHoroCurve φ hφ.pos) =
      Set.range (planarHoroCurve φ hφ.pos) ↔ Function.Periodic φ α := by
  have himg : planarHyperboloidRot α '' Set.range (planarHoroCurve φ hφ.pos) =
      Set.range (planarHoroCurve (fun t ↦ φ (t - α)) (fun t ↦ hφ.pos (t - α))) := by
    ext ζ; simp only [mem_image, mem_range]
    refine ⟨fun ⟨_, ⟨θ, rfl⟩, hEq⟩ ↦ ⟨θ + α, by rw [← hEq, planarHyperboloidRot_planarHoroCurve]⟩,
      fun ⟨η, hEq⟩ ↦ ⟨planarHoroCurve φ hφ.pos (η - α), ⟨η - α, rfl⟩, ?_⟩⟩
    rw [planarHyperboloidRot_planarHoroCurve, sub_add_cancel, hEq]
  rw [himg]; refine ⟨fun hEq θ ↦ ?_, fun hper ↦ ?_⟩
  · have hsup := congrArg (fun Ω ↦ horoExpSupport Ω (planarUnitVec (θ + α))) hEq
    rw [horoExpSupport_range_planarHoroCurve (isPlanarHoroSupportFun_shift hφ α),
      horoExpSupport_range_planarHoroCurve hφ, add_sub_cancel_right] at hsup; exact hsup.symm
  · have hfun : (fun t ↦ φ (t - α)) = φ := funext fun t ↦ by simpa using (hper (t - α)).symm
    ext ζ; simp only [mem_range]; refine ⟨fun ⟨θ, h⟩ ↦ ⟨θ, ?_⟩, fun ⟨θ, h⟩ ↦ ⟨θ, ?_⟩⟩ <;>
    · rw [← h]; apply Subtype.ext; simp [hfun]
end PlanarHoroBody

/-! ### Geodesic ball support profiles, periodic Wirtinger, and Heintze–Karcher rigidity -/

section GeodesicBallAndHK
/-- Horospherical support profile `α * cos (θ - θ₀) + β` of a planar hyperbolic geodesic ball. -/
noncomputable def planarGeodesicBallSupport (α θ₀ β θ : ℝ) : ℝ := α * Real.cos (θ - θ₀) + β

theorem planarGeodesicBallSupport_def (α θ₀ β θ : ℝ) :
    planarGeodesicBallSupport α θ₀ β θ = α * Real.cos (θ - θ₀) + β := by rfl

private lemma deriv_planarGeodesicBallSupport (α θ₀ β : ℝ) :
    deriv (planarGeodesicBallSupport α θ₀ β) = fun θ ↦ -α * Real.sin (θ - θ₀) := funext fun θ ↦ by
  rw [show planarGeodesicBallSupport α θ₀ β = fun t ↦ α * Real.cos (t - θ₀) + β from
    funext (planarGeodesicBallSupport_def α θ₀ β)]
  exact (((((hasDerivAt_id' θ).sub_const θ₀).cos.const_mul α).add_const β).congr_deriv
    (by ring)).deriv

private lemma deriv2_planarGeodesicBallSupport (α θ₀ β θ : ℝ) :
    deriv (deriv (planarGeodesicBallSupport α θ₀ β)) θ = -α * Real.cos (θ - θ₀) := by
  rw [deriv_planarGeodesicBallSupport]
  exact (((((hasDerivAt_id' θ).sub_const θ₀).sin).const_mul (-α)).congr_deriv (by ring)).deriv

/-- **Constant curvature-product identity for `planarGeodesicBallSupport`**. -/
theorem planarGeodesicBallSupport_mul_planarHoroCurvOp {α θ₀ β θ : ℝ}
    (h : planarGeodesicBallSupport α θ₀ β θ ≠ 0) :
    planarGeodesicBallSupport α θ₀ β θ *
      planarHoroCurvOp (planarGeodesicBallSupport α θ₀ β) θ = (β ^ 2 - α ^ 2 - 1) / 2 := by
  rw [planarHoroCurvOp_def, deriv2_planarGeodesicBallSupport, deriv_planarGeodesicBallSupport]
  field_simp [h]; rw [planarGeodesicBallSupport_def]
  linear_combination -(α ^ 2 * Real.cos_sq_add_sin_sq (θ - θ₀))

/-- **Admissibility criterion for `planarGeodesicBallSupport`**: `√(1 + α^2) < β`. -/
theorem isPlanarHoroSupportFun_planarGeodesicBallSupport_iff (α θ₀ β : ℝ) :
    IsPlanarHoroSupportFun (planarGeodesicBallSupport α θ₀ β) ↔ Real.sqrt (1 + α ^ 2) < β := by
  rw [isPlanarHoroSupportFun_iff]
  refine ⟨fun ⟨_, _, hpos, hcurv⟩ ↦ ?_, fun hβ ↦ ?_⟩
  · have h0 : 0 < α + β := by simpa [planarGeodesicBallSupport_def] using hpos θ₀
    have hπ : 0 < -α + β := by simpa [planarGeodesicBallSupport_def] using hpos (θ₀ + Real.pi)
    have hprod := planarGeodesicBallSupport_mul_planarHoroCurvOp (hpos θ₀).ne'
    have hpos_prod : 0 < (β ^ 2 - α ^ 2 - 1) / 2 := hprod ▸ mul_pos (hpos θ₀) (hcurv θ₀)
    exact (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  · have hβ_pos : 0 < β := (Real.sqrt_pos.mpr (by positivity)).trans hβ
    have hsq : 1 + α ^ 2 < β ^ 2 := (Real.sqrt_lt' hβ_pos).mp hβ
    have habs : |α| < β := (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith) :
      |α| ≤ Real.sqrt (1 + α ^ 2)).trans_lt hβ
    have hpos : ∀ θ, 0 < planarGeodesicBallSupport α θ₀ β θ := fun θ ↦ by
      rw [planarGeodesicBallSupport_def]
      have hbd : |α * Real.cos (θ - θ₀)| ≤ |α| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg α) (Real.abs_cos_le_one _)
      linarith [neg_abs_le (α * Real.cos (θ - θ₀)), (abs_lt.mp habs).1, (abs_lt.mp habs).2]
    refine ⟨?_, fun θ ↦ ?_, hpos, fun θ ↦ ?_⟩
    · rw [show planarGeodesicBallSupport α θ₀ β = fun t ↦ α * Real.cos (t - θ₀) + β from
        funext (planarGeodesicBallSupport_def α θ₀ β)]
      exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))).add
        contDiff_const
    · rw [planarGeodesicBallSupport_def, planarGeodesicBallSupport_def,
        show θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · have hprod := planarGeodesicBallSupport_mul_planarHoroCurvOp (hpos θ).ne'
      exact pos_of_mul_pos_right (by linarith : 0 < planarGeodesicBallSupport α θ₀ β θ *
        planarHoroCurvOp (planarGeodesicBallSupport α θ₀ β) θ) (hpos θ).le

/-- **Closed geodesic ball characterization**: for `IsPlanarHoroSupportFun φ`, `planarHoroBody φ`
is a positive-radius closed geodesic ball iff `φ = planarGeodesicBallSupport α θ₀ β` with
`√(1 + α^2) < β`. -/
theorem planarHoroBody_eq_closedBall_iff {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    (∃ (c : HyperboloidSpace ℝ²) (R : ℝ),
      0 < R ∧ planarHoroBody φ = ofHyperboloid ⁻¹' Metric.closedBall c R) ↔
    ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧ ∀ θ, φ θ = planarGeodesicBallSupport α θ₀ β θ := by
  refine ⟨fun ⟨c, R, hR, hEq⟩ ↦ ?_, fun ⟨α, θ₀, β, hβ, hEq⟩ ↦ ?_⟩
  · have hsup : ∀ θ, φ θ = Real.exp R * horoSupportKernel c.toHyperboloid (planarUnitVec θ) :=
      fun θ ↦ by rw [← horoExpSupport_planarHoroBody hφ θ, hEq,
        horoExpSupport_closedBall_center c hR.le (norm_planarUnitVec θ)]
    set t₀ := (c.toHyperboloid : ℝ × ℝ²).1; set x₀ := (c.toHyperboloid : ℝ × ℝ²).2
    have ht₀_pos : 0 < t₀ := c.time_pos; have ht₀_sq : t₀ ^ 2 = 1 + ‖x₀‖ ^ 2 := c.time_sq
    obtain ⟨θ₀, hx_eq⟩ := exists_norm_smul_planarUnitVec (-x₀)
    rw [norm_neg] at hx_eq
    refine ⟨Real.exp R * ‖x₀‖, θ₀, Real.exp R * t₀,
      (Real.sqrt_lt' (mul_pos (Real.exp_pos R) ht₀_pos)).mpr ?_, fun θ ↦ ?_⟩
    · have hdiff : (Real.exp R * t₀) ^ 2 - (Real.exp R * ‖x₀‖) ^ 2 = Real.exp R ^ 2 := by
        linear_combination (Real.exp R ^ 2) * ht₀_sq
      nlinarith [Real.one_lt_exp_iff.mpr hR]
    · rw [hsup θ, horoSupportKernel_eq, planarGeodesicBallSupport_def]
      have hin : ⟪-x₀, planarUnitVec θ⟫_ℝ = ‖x₀‖ * Real.cos (θ - θ₀) := by
        rw [hx_eq, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
          show θ₀ - θ = -(θ - θ₀) by ring, Real.cos_neg]
      rw [inner_neg_left] at hin
      change Real.exp R * (t₀ - ⟪x₀, planarUnitVec θ⟫_ℝ) = _
      linear_combination Real.exp R * hin
  · have hβ_pos : 0 < β := (Real.sqrt_pos.mpr (by positivity)).trans hβ
    have hsq : 1 + α ^ 2 < β ^ 2 := (Real.sqrt_lt' hβ_pos).mp hβ
    set s := Real.sqrt (β ^ 2 - α ^ 2)
    have hs_sq : s ^ 2 = β ^ 2 - α ^ 2 := Real.sq_sqrt (by linarith)
    have hs_gt : 1 < s := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt
    set R := Real.log s; have hR : 0 < R := Real.log_pos hs_gt
    have hc_mem : (β / s, (-(α / s)) • planarUnitVec θ₀) ∈ hyperboloid ℝ² := by
      rw [mem_hyperboloid, minkowskiNormSq_def]; refine ⟨div_pos hβ_pos hs_pos, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, norm_planarUnitVec, mul_one, sq_abs, neg_sq]
      field_simp [hs_pos.ne']; linarith [hs_sq]
    let c := ofHyperboloid ⟨(β / s, (-(α / s)) • planarUnitVec θ₀), hc_mem⟩
    refine ⟨c, R, hR, ?_⟩
    have hB := isHConvexBody_iff.mp (isHConvexBody_closedBall_center c hR)
    rw [hB.1.eq_horoDualSet_horoExpSupport hB.2.1
      ⟨c.toHyperboloid, by simpa [Metric.mem_closedBall] using hR.le⟩]
    ext ξ; rw [mem_planarHoroBody, mem_horoDualSet]
    have hval : ∀ θ, horoExpSupport (ofHyperboloid ⁻¹' Metric.closedBall c R)
        (planarUnitVec θ) = φ θ := fun θ ↦ by
      rw [horoExpSupport_closedBall_center c hR.le (norm_planarUnitVec θ), Real.exp_log hs_pos,
        horoSupportKernel_eq, hEq θ, planarGeodesicBallSupport_def]
      change s * (β / s - ⟪(-(α / s)) • planarUnitVec θ₀, planarUnitVec θ⟫_ℝ) = _
      rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
        show θ₀ - θ = -(θ - θ₀) by ring, Real.cos_neg]; field_simp [hs_pos.ne']; ring
    refine ⟨fun h e he ↦ ?_, fun h θ ↦ hval θ ▸ h _ (norm_planarUnitVec θ)⟩
    obtain ⟨θ, rfl⟩ := exists_planarUnitVec_eq_of_norm_eq_one he; rw [hval θ]; exact h θ

private lemma memLp_two_ofReal_comp {u : ℝ → ℝ} (hu : Continuous u) :
    MemLp (fun x : ℝ ↦ (u x : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  have hc : Continuous (fun x : ℝ ↦ (u x : ℂ)) := Complex.continuous_ofReal.comp hu
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hC x (Ioc_subset_Icc_self hx)

private lemma integral_deriv_eq_zero_of_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) : ∫ θ in (0)..(2 * Real.pi), deriv f θ = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hf.differentiable one_ne_zero θ).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)]
  have hp := hper 0; rw [zero_add] at hp; linarith

private lemma fourier_deriv_norm_sq {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : Function.Periodic u (2 * Real.pi)) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (deriv u x)) n‖ ^ 2 =
      (n : ℝ) ^ 2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal
          (u x)) n‖ ^ 2 := by
  have hu' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_mul, sq_eq_zero_iff, norm_eq_zero]
    rw [AddCircle.fourierCoeffOn_eq_integral]
    let du : ℝ → ℝ := deriv u
    have hcongr : (fun x : ℝ ↦
        AddCircle.fourier (-0) (x : AddCircle (2 * Real.pi - 0)) • Complex.ofReal (deriv u x)) =
        fun x ↦ (du x : ℂ) := funext fun _ ↦ by simp [du]
    rw [hcongr, integral_ofReal, show ∫ x in (0)..(2 * Real.pi), du x = 0 from
      integral_deriv_eq_zero_of_periodic hu hper, Complex.ofReal_zero, smul_zero]
  · have hfd := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
      (f := fun x ↦ Complex.ofReal (u x)) (f' := fun x ↦ Complex.ofReal (deriv u x))
      (fun x _ ↦ ((hu.differentiable one_ne_zero x).hasDerivAt).ofReal_comp)
      ((Complex.continuous_ofReal.comp hu').intervalIntegrable _ _)
    have hp : Complex.ofReal (u (2 * Real.pi)) - Complex.ofReal (u 0) = 0 := by
      have h0 := hper 0; rw [zero_add] at h0; simp [h0]
    rw [hp, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hfd
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hrel : AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (deriv u x)) n =
        Complex.I * (n : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal
            (u x)) n := by
      rw [hfd]; push_cast; field_simp [hpi_ne, hn_ne, Complex.I_ne_zero]
    rw [hrel, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]

private lemma hasSum_fourier_wirtinger_diff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (hmean : ∫ θ in (0)..(2 * Real.pi), g θ = 0) :
    (AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) 0 = 0) ∧
    (∀ n : ℤ, 0 ≤ ((n : ℝ) ^ 2 - 1) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) n‖ ^ 2) ∧
    HasSum (fun n : ℤ ↦ ((n : ℝ) ^ 2 - 1) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) n‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ θ in (0)..(2 * Real.pi), ((deriv g θ) ^ 2 - (g θ) ^ 2)) := by
  have hc0 : AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) 0 = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have hcongr : (fun x : ℝ ↦
        AddCircle.fourier (-0) (x : AddCircle (2 * Real.pi - 0)) • Complex.ofReal (g x)) =
        fun x ↦ (g x : ℂ) := funext fun _ ↦ by simp
    rw [hcongr, integral_ofReal, hmean, Complex.ofReal_zero, smul_zero]
  have hsum_g := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos
      (memLp_two_ofReal_comp hg.continuous)
  have hsum_g' := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos
    (memLp_two_ofReal_comp (hg.continuous_deriv le_rfl))
  have hnorm_sq : ∀ y : ℝ, ‖Complex.ofReal y‖ ^ 2 = y ^ 2 := fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [sub_zero, hnorm_sq, smul_eq_mul] at hsum_g hsum_g'
  have hdiff := hsum_g'.sub hsum_g
  rw [← mul_sub, ← integral_sub (f := fun x ↦ (deriv g x) ^ 2) (g := fun x ↦ (g x) ^ 2)
    (((hg.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
    ((hg.continuous.pow 2).intervalIntegrable _ _)] at hdiff
  have hfn : (fun n : ℤ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (deriv g x)) n‖ ^ 2 -
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) n‖ ^ 2) =
      fun n : ℤ ↦ ((n : ℝ) ^ 2 - 1) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) n‖ ^ 2 :=
    funext fun n ↦ by rw [fourier_deriv_norm_sq hg hper n]; ring
  rw [hfn] at hdiff
  refine ⟨hc0, fun n ↦ ?_, hdiff⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [hc0]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- **Sharp `2π`-periodic Wirtinger inequality**: for `2π`-periodic `C¹` zero-mean `g : ℝ → ℝ`,
`∫ θ in (0)..(2 * π), g(θ)^2 ≤ ∫ θ in (0)..(2 * π), g'(θ)^2`. -/
theorem integral_sq_le_integral_deriv_sq_of_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (hmean : ∫ θ in (0)..(2 * Real.pi), g θ = 0) :
    ∫ θ in (0)..(2 * Real.pi), (g θ) ^ 2 ≤ ∫ θ in (0)..(2 * Real.pi), (deriv g θ) ^ 2 := by
  obtain ⟨hc0, hnn, hsum⟩ := hasSum_fourier_wirtinger_diff hg hper hmean
  have hlim_nn : 0 ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0)..(2 * Real.pi), ((deriv g θ) ^ 2 - (g θ) ^ 2) := by
    have hle := le_hasSum hsum 0 fun j _ ↦ hnn j
    simpa [hc0] using hle
  have hint_nn : 0 ≤ ∫ θ in (0)..(2 * Real.pi), ((deriv g θ) ^ 2 - (g θ) ^ 2) :=
    nonneg_of_mul_nonneg_right hlim_nn (inv_pos.mpr Real.two_pi_pos)
  rw [integral_sub (f := fun θ ↦ (deriv g θ) ^ 2) (g := fun θ ↦ (g θ) ^ 2)
    (((hg.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
    ((hg.continuous.pow 2).intervalIntegrable _ _)] at hint_nn
  linarith

/-- Nonnegativity form of the `2π`-periodic Wirtinger inequality. -/
theorem integral_deriv_sq_sub_sq_nonneg_of_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (hmean : ∫ θ in (0)..(2 * Real.pi), g θ = 0) :
    0 ≤ ∫ θ in (0)..(2 * Real.pi), ((deriv g θ) ^ 2 - (g θ) ^ 2) := by
  rw [integral_sub (f := fun θ ↦ (deriv g θ) ^ 2) (g := fun θ ↦ (g θ) ^ 2)
    (((hg.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _)
    ((hg.continuous.pow 2).intervalIntegrable _ _)]
  linarith [integral_sq_le_integral_deriv_sq_of_periodic hg hper hmean]

/-- **Equality characterization in the `2π`-periodic Wirtinger inequality**: for a `2π`-periodic
`C¹` zero-mean `g : ℝ → ℝ`, `∫_0^{2π} (g'^2 - g^2) = 0` iff `g(θ) = a * cos θ + b * sin θ`. -/
theorem integral_deriv_sq_sub_sq_eq_zero_iff_of_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) (hmean : ∫ θ in (0)..(2 * Real.pi), g θ = 0) :
    ∫ θ in (0)..(2 * Real.pi), ((deriv g θ) ^ 2 - (g θ) ^ 2) = 0 ↔
      ∃ a b : ℝ, ∀ θ, g θ = a * Real.cos θ + b * Real.sin θ := by
  refine ⟨fun hzero ↦ ?_, fun ⟨a, b, hEq⟩ ↦ ?_⟩
  · obtain ⟨hc0, hnn, hsum⟩ := hasSum_fourier_wirtinger_diff hg hper hmean
    rw [hzero, mul_zero] at hsum
    let T : ℝ := 2 * Real.pi - 0
    have : Fact (0 < T) := ⟨by dsimp [T]; linarith [Real.two_pi_pos]⟩
    have hper_c : Function.Periodic (fun x ↦ Complex.ofReal (g x)) T := fun x ↦ by simp [T, hper x]
    let F : C(AddCircle T, ℂ) :=
      ⟨hper_c.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg.continuous)⟩
    have hfc_eq : ∀ n, AddCircle.fourierCoeff F n =
        AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal (g x)) n := fun n ↦ by
      rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, AddCircle.fourierCoeffOn_eq_integral,
        zero_add]
      dsimp only [T, F]; simp only [sub_zero, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    have hvanish : ∀ n ∉ ({-1, 1} : Finset ℤ), AddCircle.fourierCoeff F n = 0 := fun n hn ↦ by
      rw [hfc_eq]
      by_cases hn0 : n = 0
      · exact hn0 ▸ hc0
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have habs_ge : (2 : ℤ) ≤ |n| := by
          have h1 := Int.one_le_abs hn0
          have hne1 : |n| ≠ 1 := fun habs ↦ by
            rcases (abs_eq (zero_le_one' ℤ)).mp habs with rfl | rfl
            · exact hn.2 rfl
            · exact hn.1 rfl
          omega
        have hsq_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs_ge
          nlinarith [sq_abs (n : ℝ)]
        have hle0 := le_hasSum hsum n fun j _ ↦ hnn j
        have hsq0 : ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun x ↦ Complex.ofReal
            (g x)) n‖ ^ 2 = 0 :=
          le_antisymm (by nlinarith) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsumm : Summable (AddCircle.fourierCoeff F) := summable_of_ne_finset_zero hvanish
    let c1 := AddCircle.fourierCoeff F 1; let cm1 := AddCircle.fourierCoeff F (-1)
    refine ⟨cm1.re + c1.re, cm1.im - c1.im, fun θ ↦ ?_⟩
    have hpt := (AddCircle.hasSum_fourier_series_apply_of_summable hsumm (θ : AddCircle T)).unique
      (hasSum_sum_of_ne_finset_zero (s := {-1, 1}) fun n hn ↦ by simp [hvanish n hn])
    rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)] at hpt
    have hf_val : F (θ : AddCircle T) = Complex.ofReal (g θ) := rfl
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hf1 : AddCircle.fourier 1 (θ : AddCircle T) =
        Complex.ofReal (Real.cos θ) + Complex.ofReal (Real.sin θ) * Complex.I := by
      rw [AddCircle.fourier_coe_apply]; dsimp only [T]; rw [sub_zero]
      rw [show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑θ / ↑(2 * Real.pi) =
        ↑θ * Complex.I by push_cast; field_simp [hpi_ne], Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hfm1 : AddCircle.fourier (-1) (θ : AddCircle T) =
        Complex.ofReal (Real.cos θ) - Complex.ofReal (Real.sin θ) * Complex.I := by
      rw [AddCircle.fourier_coe_apply]; dsimp only [T]; rw [sub_zero]
      rw [show 2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑θ / ↑(2 * Real.pi) =
        ((-θ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hpi_ne], Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hf_val, smul_eq_mul, smul_eq_mul, hf1, hfm1] at hpt
    have hre := congrArg Complex.re hpt
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at hre
    dsimp only [cm1, c1]; linarith
  · have hd : ∀ θ, deriv g θ = -a * Real.sin θ + b * Real.cos θ := fun θ ↦ by
      rw [funext hEq]
      exact ((((Real.hasDerivAt_cos θ).const_mul a).add
        ((Real.hasDerivAt_sin θ).const_mul b)).congr_deriv (by ring)).deriv
    let G : ℝ → ℝ := fun θ ↦ (b ^ 2 - a ^ 2) / 2 * Real.sin (2 * θ) + a * b * Real.cos (2 * θ)
    have hG : ∀ θ, HasDerivAt G ((deriv g θ) ^ 2 - (g θ) ^ 2) θ := fun θ ↦ by
      have ht1 := (((hasDerivAt_id' θ).const_mul 2).sin).const_mul ((b ^ 2 - a ^ 2) / 2)
      have ht2 := (((hasDerivAt_id' θ).const_mul 2).cos).const_mul (a * b)
      refine (ht1.add ht2).congr_deriv ?_
      rw [hd θ, hEq θ, Real.cos_two_mul', Real.sin_two_mul]; ring
    rw [integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG θ)
      ((((hg.continuous_deriv le_rfl).pow 2).sub (hg.continuous.pow 2)).intervalIntegrable _ _)]
    have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul]
    have hc4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
      rw [Real.cos_two_mul, Real.cos_two_pi]; norm_num
    simp [G, hs4, hc4]

/-- **Exact divergence identity for the planar Heintze–Karcher integrand**. -/
theorem planar_horo_divergence_identity {φ : ℝ → ℝ} (hc2 : ContDiff ℝ 2 φ) {θ : ℝ}
    (hpos : 0 < φ θ) :
    (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ =
      (deriv (deriv φ) θ) ^ 2 - (deriv φ θ) ^ 2 +
        deriv (fun t ↦ φ t * deriv φ t / 2 - (deriv φ t) ^ 3 / (2 * φ t) -
          deriv φ t / (2 * φ t)) θ := by
  have h1 := (hc2.differentiable (by norm_num) θ).hasDerivAt
  have h2 := (hc2.differentiable_deriv_two θ).hasDerivAt
  have h2φ : 2 * φ θ ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
  have hP := (((h1.mul h2).div_const 2).sub ((h2.pow 3).div (h1.const_mul 2) h2φ)).sub
    (h2.div (h1.const_mul 2) h2φ)
  have hfn : ((((φ * deriv φ) · / 2) - deriv φ ^ 3 / fun y ↦ 2 * φ y) -
      deriv φ / fun y ↦ 2 * φ y) = fun t ↦ φ t * deriv φ t / 2 - (deriv φ t) ^ 3 / (2 * φ t) -
      deriv φ t / (2 * φ t) := rfl
  rw [← hfn, hP.deriv, planarHoroCurvOp_def]; simp only [Pi.pow_apply]; field_simp [hpos.ne']; ring

private lemma hk_integral_eq_wirtinger {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ =
      ∫ θ in (0)..(2 * Real.pi), ((deriv (deriv φ) θ) ^ 2 - (deriv φ θ) ^ 2) := by
  have hc2 := hφ.contDiff; have hper := hφ.periodic; have hpos := hφ.pos
  have hc1_d := contDiff_one_deriv hc2; have hc1 : ContDiff ℝ 1 φ := hc2.of_le (by norm_num)
  let P : ℝ → ℝ := fun t ↦
    φ t * deriv φ t / 2 - (deriv φ t) ^ 3 / (2 * φ t) - deriv φ t / (2 * φ t)
  have hP_c1 : ContDiff ℝ 1 P :=
    (((hc1.mul hc1_d).div_const 2).sub
      ((hc1_d.pow 3).div (contDiff_const.mul hc1) fun t ↦ mul_ne_zero two_ne_zero (hpos t).ne')).sub
      (hc1_d.div (contDiff_const.mul hc1) fun t ↦ mul_ne_zero two_ne_zero (hpos t).ne')
  have hP_per : Function.Periodic P (2 * Real.pi) := fun t ↦ by
    simp only [P, hper t, periodic_deriv_two_pi hper t]
  have hcongr : (fun θ ↦ (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ) =
      fun θ ↦ ((deriv (deriv φ) θ) ^ 2 - (deriv φ θ) ^ 2) + deriv P θ :=
    funext fun θ ↦ planar_horo_divergence_identity hc2 (hpos θ)
  rw [hcongr, integral_add (f := fun θ ↦ (deriv (deriv φ) θ) ^ 2 - (deriv φ θ) ^ 2) (g := deriv P)
    ((((hc1_d.continuous_deriv le_rfl).pow 2).sub (hc1_d.continuous.pow 2)).intervalIntegrable _ _)
    ((hP_c1.continuous_deriv le_rfl).intervalIntegrable _ _),
    integral_deriv_eq_zero_of_periodic hP_c1 hP_per, add_zero]

private lemma hk_geom_integral_eq_analytic {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0)..(2 * Real.pi),
        ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
          planarHypSupport φ θ) * planarHoroCurvOp φ θ =
      ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ := by
  congr 1; ext θ; exact planar_heintze_karcher_integrand_eq (hφ.pos θ).ne' (hφ.curv_pos θ).ne'

/-- **Planar hyperbolic Heintze–Karcher inequality (analytic support-function form)**. -/
theorem planar_hyperbolic_heintze_karcher {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    0 ≤ ∫ θ in (0)..(2 * Real.pi),
      (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ := by
  rw [hk_integral_eq_wirtinger hφ]
  exact integral_deriv_sq_sub_sq_nonneg_of_periodic (contDiff_one_deriv hφ.contDiff)
    (periodic_deriv_two_pi hφ.periodic)
    (integral_deriv_eq_zero_of_periodic (hφ.contDiff.of_le (by norm_num)) hφ.periodic)

/-- **Planar hyperbolic Heintze–Karcher inequality (geometric curvature form)**. -/
theorem planar_hyperbolic_heintze_karcher_geom {φ : ℝ → ℝ} (hφ : IsPlanarHoroSupportFun φ) :
    0 ≤ ∫ θ in (0)..(2 * Real.pi),
      ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
        planarHypSupport φ θ) * planarHoroCurvOp φ θ := by
  rw [hk_geom_integral_eq_analytic hφ]; exact planar_hyperbolic_heintze_karcher hφ

/-- **Equality rigidity in the planar hyperbolic Heintze–Karcher inequality (analytic form)**. -/
theorem planar_hyperbolic_heintze_karcher_eq_zero_iff {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 ↔
      ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧
        ∀ θ, φ θ = planarGeodesicBallSupport α θ₀ β θ := by
  rw [hk_integral_eq_wirtinger hφ,
    integral_deriv_sq_sub_sq_eq_zero_iff_of_periodic (contDiff_one_deriv hφ.contDiff)
      (periodic_deriv_two_pi hφ.periodic)
      (integral_deriv_eq_zero_of_periodic (hφ.contDiff.of_le (by norm_num)) hφ.periodic)]
  refine ⟨fun ⟨a, b, hd_eq⟩ ↦ ?_, fun ⟨α, θ₀, β, _, hEq⟩ ↦ ?_⟩
  · let q : ℝ → ℝ := fun θ ↦ φ θ - (a * Real.sin θ - b * Real.cos θ)
    have hq_deriv : ∀ θ, deriv q θ = 0 := fun θ ↦ by
      have hd : HasDerivAt q (deriv φ θ - (a * Real.cos θ + b * Real.sin θ)) θ :=
        (((hφ.contDiff.differentiable (by norm_num) θ).hasDerivAt).sub
          (((Real.hasDerivAt_sin θ).const_mul a).sub
            ((Real.hasDerivAt_cos θ).const_mul b))).congr_deriv (by ring)
      rw [hd.deriv, hd_eq θ, sub_self]
    have hq_const : ∀ θ, q θ = q 0 := fun θ ↦ is_const_of_deriv_eq_zero
      (fun t ↦ (hφ.contDiff.differentiable (by norm_num) t).sub
        ((Real.differentiableAt_sin.const_mul a).sub (Real.differentiableAt_cos.const_mul b)))
      hq_deriv θ 0
    set β := q 0
    have hφ_ab : ∀ θ, φ θ = a * Real.sin θ - b * Real.cos θ + β := fun θ ↦ by
      have h := hq_const θ; dsimp only [q] at h; linarith
    let v : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-b, a]
    obtain ⟨θ₀, hv_eq⟩ := exists_norm_smul_planarUnitVec v
    have hb_eq : b = -(‖v‖ * Real.cos θ₀) := by
      have h : -b = ‖v‖ * Real.cos θ₀ := by simpa [v] using congrArg (fun x : ℝ² ↦ x 0) hv_eq
      linarith
    have ha_eq : a = ‖v‖ * Real.sin θ₀ := by simpa [v] using congrArg (fun x : ℝ² ↦ x 1) hv_eq
    have hφ_eq : φ = planarGeodesicBallSupport ‖v‖ θ₀ β := funext fun θ ↦ by
      rw [hφ_ab θ, planarGeodesicBallSupport_def, Real.cos_sub, ha_eq, hb_eq]; ring
    exact ⟨‖v‖, θ₀, β, (isPlanarHoroSupportFun_planarGeodesicBallSupport_iff ‖v‖ θ₀ β).mp
      (hφ_eq ▸ hφ), fun θ ↦ congrFun hφ_eq θ⟩
  · refine ⟨α * Real.sin θ₀, -α * Real.cos θ₀, fun θ ↦ ?_⟩
    rw [funext hEq, deriv_planarGeodesicBallSupport]; dsimp only; rw [Real.sin_sub]; ring

/-- **Equality rigidity in the planar hyperbolic Heintze–Karcher inequality (geometric form)**. -/
theorem planar_hyperbolic_heintze_karcher_geom_eq_zero_iff {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0)..(2 * Real.pi),
        ((planarHoroRadCosh φ θ - planarHypSupport φ θ) / planarShiftedGeodesicCurv φ θ -
          planarHypSupport φ θ) * planarHoroCurvOp φ θ = 0 ↔
      ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧
        ∀ θ, φ θ = planarGeodesicBallSupport α θ₀ β θ := by
  rw [hk_geom_integral_eq_analytic hφ]; exact planar_hyperbolic_heintze_karcher_eq_zero_iff hφ

/-- **Geometric closed-ball rigidity of the planar hyperbolic Heintze–Karcher inequality**. -/
theorem planar_hyperbolic_heintze_karcher_eq_zero_iff_closedBall {φ : ℝ → ℝ}
    (hφ : IsPlanarHoroSupportFun φ) :
    ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 ↔
      ∃ (c : HyperboloidSpace ℝ²) (R : ℝ),
        0 < R ∧ planarHoroBody φ = ofHyperboloid ⁻¹' Metric.closedBall c R :=
  (planar_hyperbolic_heintze_karcher_eq_zero_iff hφ).trans
    (planarHoroBody_eq_closedBall_iff hφ).symm
end GeodesicBallAndHK

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- **Off-center geodesic ball witness**: `φ(θ) = cos θ + 2` is a non-constant admissible planar
horospherical support function whose reconstructed body is a closed geodesic ball with vanishing
Heintze–Karcher integral. -/
theorem isPlanarHoroSupportFun_offCenterBall_witness :
    let φ : ℝ → ℝ := fun θ ↦ Real.cos θ + 2
    IsPlanarHoroSupportFun φ ∧ φ 0 ≠ φ Real.pi ∧
      (∃ (c : HyperboloidSpace ℝ²) (R : ℝ),
        0 < R ∧ planarHoroBody φ = ofHyperboloid ⁻¹' Metric.closedBall c R) ∧
      ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 := by
  intro φ
  have hφ_eq : φ = planarGeodesicBallSupport 1 0 2 := funext fun θ ↦ by
    simp [φ, planarGeodesicBallSupport_def]
  have hsqrt : Real.sqrt (1 + (1 : ℝ) ^ 2) < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have hadm : IsPlanarHoroSupportFun φ :=
    hφ_eq ▸ (isPlanarHoroSupportFun_planarGeodesicBallSupport_iff 1 0 2).mpr hsqrt
  have hhk : ∫ θ in (0)..(2 * Real.pi),
      (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ = 0 :=
    (planar_hyperbolic_heintze_karcher_eq_zero_iff hadm).mpr
      ⟨1, 0, 2, hsqrt, fun θ ↦ congrFun hφ_eq θ⟩
  exact ⟨hadm, by simp [φ]; norm_num,
    (planar_hyperbolic_heintze_karcher_eq_zero_iff_closedBall hadm).mp hhk, hhk⟩

/-- **Non-ball smooth uniformly `h`-convex witness**: `φ(θ) = 2 + (1 / 10) * cos (2 * θ)` is an
admissible `π`-periodic support function whose reconstructed body has half-turn symmetry, is not a
closed geodesic ball, and has strictly positive Heintze–Karcher integral. -/
theorem isPlanarHoroSupportFun_nonBall_witness :
    let φ : ℝ → ℝ := fun θ ↦ 2 + (1 / 10 : ℝ) * Real.cos (2 * θ)
    IsPlanarHoroSupportFun φ ∧ planarHyperboloidRot Real.pi '' planarHoroBody φ = planarHoroBody φ ∧
      ¬ (∃ (c : HyperboloidSpace ℝ²) (R : ℝ),
        0 < R ∧ planarHoroBody φ = ofHyperboloid ⁻¹' Metric.closedBall c R) ∧
      0 < ∫ θ in (0)..(2 * Real.pi),
        (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ := by
  intro φ
  have hd1 : deriv φ = fun θ ↦ -(1 / 5 : ℝ) * Real.sin (2 * θ) := funext fun θ ↦
    (((hasDerivAt_const θ (2 : ℝ)).add ((((hasDerivAt_id' θ).const_mul 2).cos).const_mul
      (1 / 10 : ℝ))).congr_deriv (by ring)).deriv
  have hd2 : ∀ θ, deriv (deriv φ) θ = -(2 / 5 : ℝ) * Real.cos (2 * θ) := fun θ ↦ by
    rw [hd1]
    exact (((((hasDerivAt_id' θ).const_mul 2).sin).const_mul (-(1 / 5 : ℝ))).congr_deriv
      (by ring)).deriv
  have hper_pi : Function.Periodic φ Real.pi := fun θ ↦ by
    dsimp only [φ]; rw [show 2 * (θ + Real.pi) = 2 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hpos : ∀ θ, (19 / 10 : ℝ) ≤ φ θ := fun θ ↦ by
    dsimp only [φ]; linarith [(abs_le.mp (Real.abs_cos_le_one (2 * θ))).1]
  have hadm : IsPlanarHoroSupportFun φ := by
    rw [isPlanarHoroSupportFun_iff]
    refine ⟨contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))),
      fun θ ↦ by rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, hper_pi, hper_pi],
      fun θ ↦ by linarith [hpos θ], fun θ ↦ ?_⟩
    rw [planarHoroCurvOp_def, hd2 θ, hd1]
    have hφ_lo := hpos θ; have hφ_pos : 0 < φ θ := by linarith
    have hd2_lo : -(2 / 5 : ℝ) ≤ -(2 / 5 : ℝ) * Real.cos (2 * θ) := by
      linarith [(abs_le.mp (Real.abs_cos_le_one (2 * θ))).2]
    have hq : (-(1 / 5 : ℝ) * Real.sin (2 * θ)) ^ 2 / (2 * φ θ) ≤ 1 / 95 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hφ_pos) (by norm_num)]
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    have hinv : (φ θ)⁻¹ ≤ 10 / 19 := by
      rw [inv_le_comm₀ hφ_pos (by norm_num)]; norm_num; exact hφ_lo
    linarith
  have hnot_ball_prof : ¬ ∃ α θ₀ β : ℝ, Real.sqrt (1 + α ^ 2) < β ∧
      ∀ θ, φ θ = planarGeodesicBallSupport α θ₀ β θ := by
    rintro ⟨α, θ₀, β, -, hEq⟩
    have h0 := hEq 0; have hπ := hEq Real.pi
    have hp2 := hEq (Real.pi / 2); have h3p2 := hEq (3 * Real.pi / 2)
    rw [planarGeodesicBallSupport_def] at h0 hπ hp2 h3p2
    have hc1 : Real.cos (Real.pi - θ₀) = -Real.cos (0 - θ₀) := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_sub]
    have hc2 : Real.cos (3 * Real.pi / 2 - θ₀) = -Real.cos (Real.pi / 2 - θ₀) := by
      rw [show 3 * Real.pi / 2 - θ₀ = (Real.pi / 2 - θ₀) + Real.pi by ring, Real.cos_add_pi]
    rw [hc1, show φ Real.pi = 21 / 10 by dsimp only [φ]; rw [Real.cos_two_pi]; norm_num] at hπ
    rw [show φ 0 = 21 / 10 by simp [φ]; norm_num] at h0
    rw [show φ (Real.pi / 2) = 19 / 10 by
      dsimp only [φ]; rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; norm_num] at hp2
    rw [hc2, show φ (3 * Real.pi / 2) = 19 / 10 by
      dsimp only [φ]; rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]; norm_num] at h3p2
    linarith
  have hhk_ne : ∫ θ in (0)..(2 * Real.pi),
      (deriv (deriv φ) θ - (deriv φ θ) ^ 2 / φ θ) * planarHoroCurvOp φ θ ≠ 0 :=
    fun hz ↦ hnot_ball_prof ((planar_hyperbolic_heintze_karcher_eq_zero_iff hadm).mp hz)
  exact ⟨hadm, (image_planarHyperboloidRot_planarHoroBody_eq_self_iff hadm Real.pi).mpr hper_pi,
    fun h ↦ hnot_ball_prof ((planarHoroBody_eq_closedBall_iff hadm).mp h),
    lt_of_le_of_ne (planar_hyperbolic_heintze_karcher hadm) (Ne.symm hhk_ne)⟩

/-- **Horospherical degeneracy sharpness witness**: `φ(θ) = cos θ + √2` is smooth, `2π`-periodic,
and strictly positive everywhere, yet `planarHoroCurvOp φ θ = 0` identically for all `θ : ℝ`. -/
theorem planarHoroCurvOp_horosphereLimit_eq_zero :
    let φ : ℝ → ℝ := fun θ ↦ Real.cos θ + Real.sqrt 2
    ContDiff ℝ ⊤ φ ∧ Function.Periodic φ (2 * Real.pi) ∧ (∀ θ, 0 < φ θ) ∧
      (∀ θ, planarHoroCurvOp φ θ = 0) ∧ ¬ IsPlanarHoroSupportFun φ := by
  intro φ
  have hφ_eq : φ = planarGeodesicBallSupport 1 0 (Real.sqrt 2) := funext fun θ ↦ by
    simp [φ, planarGeodesicBallSupport_def]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hpos : ∀ θ, 0 < φ θ := fun θ ↦ by
    dsimp only [φ]; linarith [(abs_le.mp (Real.abs_cos_le_one θ)).1]
  have hcurv0 : ∀ θ, planarHoroCurvOp φ θ = 0 := fun θ ↦ by
    have hprod : φ θ * planarHoroCurvOp φ θ = ((Real.sqrt 2) ^ 2 - 1 ^ 2 - 1) / 2 := by
      have hp := hpos θ; rw [hφ_eq] at hp ⊢
      exact planarGeodesicBallSupport_mul_planarHoroCurvOp hp.ne'
    rw [Real.sq_sqrt zero_le_two] at hprod
    exact (mul_eq_zero.mp (by linarith : φ θ * planarHoroCurvOp φ θ = 0)).resolve_left (hpos θ).ne'
  refine ⟨Real.contDiff_cos.add contDiff_const, fun θ ↦ by simp [φ, Real.cos_add_two_pi],
    hpos, hcurv0, fun hadm ↦ ?_⟩
  have hc := hadm.curv_pos 0; rw [hcurv0 0] at hc; exact lt_irrefl 0 hc
end Witnesses

end Hyperboloid
