module

public import PaperLib.Geometry.Convex.JohnUniqueness

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Affine Löwner Position, Minimal Circumscribed Ellipsoids, and Ellipsoid Ray Geometry

Minimal-volume circumscribed ellipsoids (Löwner ellipsoids) and ellipsoid center/boundary ray
geometry in finite-dimensional real normed and inner product spaces, extending
`Convex.IsEllipsoid` from `PaperLib.Geometry.Convex.JohnUniqueness`.

## Main definitions

- `PaperLib.Convex.IsEllipsoid.center`: the canonical center of an affine ellipsoid.
- `PaperLib.Convex.IsAffineLownerPosition`: affine Löwner position of a subset of a real normed
  space.
- `PaperLib.Convex.IsMinimalEllipsoid`: minimal circumscribed (Löwner) ellipsoid predicate.

## Main results

- `PaperLib.Convex.IsEllipsoid.center_eq_of_eq`, `center_eq_of_image_closedBall_eq`,
  `center_closedBall`, `center_closedBall_one`, `center_image_affineEquiv`, `center_mem`,
  `center_mem_interior`, `interior_eq_image_ball`, `frontier_eq_image_sphere`,
  `mem_frontier_image_affineEquiv_closedBall_iff`, `existsUnique_pos_add_smul_mem_frontier`.
- `PaperLib.Convex.isAffineLownerPosition_iff`,
  `PaperLib.Convex.isAffineLownerPosition_iff_forall_affineEquiv`,
  `isAffineLownerPosition_closedBall_one`, `isAffineLownerPosition_closedBall_iff`,
  `isAffineLownerPosition_map_linearIsometryEquiv_iff`,
  `isAffineLownerPosition_image_linearIsometryEquiv_iff`, `isAffineLownerPosition_neg_iff`,
  `isAffineLownerPosition_convexHull_iff`, `isAffineLownerPosition_closure_iff`.
- `PaperLib.Convex.isMinimalEllipsoid_iff`, `isMinimalEllipsoid_image_affineEquiv_iff`,
  `isMinimalEllipsoid_map_linearIsometryEquiv_iff`,
  `isMinimalEllipsoid_image_linearIsometryEquiv_iff`, `isMinimalEllipsoid_convexHull_iff`,
  `isMinimalEllipsoid_closure_iff`, `isMinimalEllipsoid_closedBall_one_iff`,
  `isMinimalEllipsoid_iff_minimal_volume`.
- `PaperLib.Convex.exists_affineEquiv_isAffineLownerPosition`,
  `PaperLib.Convex.exists_isMinimalEllipsoid`,
  `PaperLib.Convex.exists_isMinimalEllipsoid_of_isCompact`,
  `PaperLib.Convex.IsMinimalEllipsoid.eq_of_isMinimalEllipsoid`,
  `PaperLib.Convex.existsUnique_isMinimalEllipsoid`,
  `PaperLib.Convex.existsUnique_isMinimalEllipsoid_of_isCompact`,
  `PaperLib.Convex.IsMinimalEllipsoid.neg_eq_of_neg_eq`,
  `PaperLib.Convex.IsMinimalEllipsoid.center_eq_zero_of_neg_eq`,
  `PaperLib.Convex.IsMinimalEllipsoid.exists_linearEquiv_of_neg_eq`.

## References

- Fritz John, *Extremum Problems with Inequalities as Subsidiary Conditions*, in *Traces and
  Emergence of Nonlinear Programming*, Birkhäuser, 2013, pp. 197–215.
  DOI: `10.1007/978-3-0348-0439-4_9`.
- V. L. Klee, *Separation Properties of Convex Cones*, Proc. Amer. Math. Soc. 6 (1955), no. 2,
  313–318. DOI: `10.1090/s0002-9939-1955-0068113-7`.
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993.
  DOI: `10.1017/cbo9780511526282`.
- Peter M. Gruber, *Convex and Discrete Geometry*, Springer, 2007.
  DOI: `10.1007/978-3-540-71133-9`.
* Mikhail Nevskii, *On a Simplex Inscribed in a Ball*, arXiv:2505.15739 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib.Convex

open _root_.Convex

/-! ### Internal affine and determinant helpers -/

private theorem affineEquiv_apply_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd 0 x

private noncomputable def homothetyAddEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 r hr)).trans (AffineEquiv.constVAdd ℝ E c)

private theorem homothetyAddEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) : homothetyAddEquiv c hr x = r • x + c := by
  simp only [homothetyAddEquiv, AffineEquiv.trans_apply,
    AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, AffineEquiv.constVAdd_apply, Units.val_mk0]
  exact add_comm c (r • x)

private theorem homothetyAddEquiv_image_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r) :
    homothetyAddEquiv c hr.ne' '' closedBall (0 : E) 1 = closedBall c r := by
  ext y
  simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero, homothetyAddEquiv_apply]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨r⁻¹ • (y - c), ?_, ?_⟩⟩
  · rw [← hxy, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]; exact hy
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

private theorem abs_det_le_one_of_opNorm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E →L[ℝ] E} (hS : ‖S‖ ≤ 1) : |S.det| ≤ 1 :=
  (Real.norm_eq_abs S.det ▸ S.norm_det_le_opNorm_pow).trans
    ((pow_le_pow_left₀ (norm_nonneg S) hS _).trans_eq (one_pow _))

private theorem abs_det_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : E ≃ₗᵢ[ℝ] E) : |(U.toContinuousLinearEquiv : E →L[ℝ] E).det| = 1 := by
  have hle (V : E ≃ₗᵢ[ℝ] E) : |(V.toContinuousLinearEquiv : E →L[ℝ] E).det| ≤ 1 :=
    abs_det_le_one_of_opNorm_le_one
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [V.norm_map])
  have habs := congrArg abs (show (U.toContinuousLinearEquiv : E →L[ℝ] E).det *
      (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det = 1 from by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp, show ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((U.symm.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
      LinearMap.det_id])
  rw [abs_mul, abs_one] at habs
  nlinarith [hle U, hle U.symm, abs_nonneg (U.toContinuousLinearEquiv : E →L[ℝ] E).det,
    abs_nonneg (U.symm.toContinuousLinearEquiv : E →L[ℝ] E).det]

private theorem two_lt_pow_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] : (1 : ℝ) < (2 : ℝ) ^ finrank ℝ E :=
  one_lt_pow₀ (by norm_num) (finrank_pos (R := ℝ) (M := E)).ne'

/-! ### Ellipsoid center and boundary ray-intersection API (`Convex.IsEllipsoid`) -/

section EllipsoidCenterAndRay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical center of an affine ellipsoid `S`. -/
noncomputable def IsEllipsoid.center {S : Set E} (hS : IsEllipsoid S) : E :=
  (Classical.choose (isEllipsoid_iff.1 hS)) 0

/-- Two proofs of `IsEllipsoid` for equal sets determine the same center. -/
theorem IsEllipsoid.center_eq_of_eq {S₁ S₂ : Set E} (hS₁ : IsEllipsoid S₁) (hS₂ : IsEllipsoid S₂)
    (h : S₁ = S₂) : IsEllipsoid.center hS₁ = IsEllipsoid.center hS₂ := by subst h; rfl

/-- If `e '' closedBall 0 1 = S`, then the center of `S` is `e 0`. -/
theorem IsEllipsoid.center_eq_of_image_closedBall_eq {S : Set E} (hS : IsEllipsoid S)
    {e : E ≃ᵃ[ℝ] E} (he : e '' closedBall (0 : E) 1 = S) : IsEllipsoid.center hS = e 0 :=
  _root_.Convex.IsEllipsoid.affineEquiv_zero_eq
    ((Classical.choose_spec (isEllipsoid_iff.1 hS)).symm.trans he.symm)

/-- The center of the closed ball ellipsoid `closedBall c r` (`0 < r`) is `c`. -/
@[simp]
theorem IsEllipsoid.center_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsEllipsoid.center (isEllipsoid_closedBall c hr) = c :=
  (IsEllipsoid.center_eq_of_image_closedBall_eq (isEllipsoid_closedBall c hr)
    (homothetyAddEquiv_image_closedBall c hr)).trans
    (by rw [homothetyAddEquiv_apply, smul_zero, zero_add])

/-- The center of the unit closed ball ellipsoid `closedBall 0 1` is `0`. -/
theorem IsEllipsoid.center_closedBall_one :
    IsEllipsoid.center (isEllipsoid_closedBall_one (E := E)) = 0 :=
  IsEllipsoid.center_closedBall 0 one_pos

/-- Affine equivalences commute with taking the center of an ellipsoid. -/
theorem IsEllipsoid.center_image_affineEquiv {S : Set E} (hS : IsEllipsoid S) (f : E ≃ᵃ[ℝ] E) :
    IsEllipsoid.center (hS.image_affineEquiv f) = f (IsEllipsoid.center hS) := by
  let e := Classical.choose (isEllipsoid_iff.1 hS)
  have he : S = e '' closedBall (0 : E) 1 := Classical.choose_spec (isEllipsoid_iff.1 hS)
  exact IsEllipsoid.center_eq_of_image_closedBall_eq (hS.image_affineEquiv f)
    (by rw [he, ← image_comp]; rfl : (e.trans f) '' closedBall (0 : E) 1 = f '' S)

/-- The center of an ellipsoid belongs to the ellipsoid. -/
theorem IsEllipsoid.center_mem {S : Set E} (hS : IsEllipsoid S) : IsEllipsoid.center hS ∈ S := by
  let e := Classical.choose (isEllipsoid_iff.1 hS)
  have he : e '' closedBall (0 : E) 1 = S := (Classical.choose_spec (isEllipsoid_iff.1 hS)).symm
  rw [IsEllipsoid.center_eq_of_image_closedBall_eq hS he]
  exact he ▸ ⟨0, mem_closedBall_self zero_le_one, rfl⟩

/-- The interior of `e '' closedBall 0 1` in finite dimension equals `e '' ball 0 1`. -/
theorem IsEllipsoid.interior_eq_image_ball [FiniteDimensional ℝ E] {S : Set E} {e : E ≃ᵃ[ℝ] E}
    (he : S = e '' closedBall (0 : E) 1) : interior S = e '' ball (0 : E) 1 := by
  let h : E ≃ₜ E := e.toContinuousAffineEquiv.toHomeomorph
  rw [he, show e '' closedBall (0 : E) 1 = h '' closedBall (0 : E) 1 from rfl,
    ← h.image_interior, interior_closedBall 0 one_ne_zero]; rfl

/-- In a finite-dimensional real normed space, the center of an ellipsoid lies in its interior. -/
theorem IsEllipsoid.center_mem_interior [FiniteDimensional ℝ E] {S : Set E} (hS : IsEllipsoid S) :
    IsEllipsoid.center hS ∈ interior S := by
  let e := Classical.choose (isEllipsoid_iff.1 hS)
  have he : S = e '' closedBall (0 : E) 1 := Classical.choose_spec (isEllipsoid_iff.1 hS)
  rw [IsEllipsoid.center_eq_of_image_closedBall_eq hS he.symm,
    IsEllipsoid.interior_eq_image_ball he]
  exact ⟨0, mem_ball_self one_pos, rfl⟩

/-- The frontier of `e '' closedBall 0 1` in finite dimension equals `e '' sphere 0 1`. -/
theorem IsEllipsoid.frontier_eq_image_sphere [FiniteDimensional ℝ E] {S : Set E} {e : E ≃ᵃ[ℝ] E}
    (he : S = e '' closedBall (0 : E) 1) : frontier S = e '' sphere (0 : E) 1 := by
  let h : E ≃ₜ E := e.toContinuousAffineEquiv.toHomeomorph
  rw [he, show e '' closedBall (0 : E) 1 = h '' closedBall (0 : E) 1 from rfl,
    ← h.image_frontier, frontier_closedBall 0 one_ne_zero]; rfl

/-- Membership in `frontier (e '' closedBall 0 1)` is equivalent to `‖e.symm x‖ = 1`. -/
theorem IsEllipsoid.mem_frontier_image_affineEquiv_closedBall_iff [FiniteDimensional ℝ E]
    {e : E ≃ᵃ[ℝ] E} {x : E} : x ∈ frontier (e '' closedBall (0 : E) 1) ↔ ‖e.symm x‖ = 1 := by
  rw [IsEllipsoid.frontier_eq_image_sphere rfl]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, mem_sphere_zero_iff_norm] using hy,
    fun hx ↦ ⟨e.symm x, mem_sphere_zero_iff_norm.2 hx, e.apply_symm_apply x⟩⟩

end EllipsoidCenterAndRay

section EllipsoidRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unique boundary ray intersection for ellipsoids.** If `p ∈ S`, `q ≠ p`, and
`p + t₀ • (q - p) ∈ interior S` for some `t₀ > 0`, there is a unique `t > 0` such that
`p + t • (q - p) ∈ frontier S`. -/
theorem IsEllipsoid.existsUnique_pos_add_smul_mem_frontier {S : Set E} (hS : IsEllipsoid S)
    {p q : E} (hp : p ∈ S) (hpq : p ≠ q)
    (ht₀ : ∃ t₀ : ℝ, 0 < t₀ ∧ p + t₀ • (q - p) ∈ interior S) :
    ∃! t : ℝ, 0 < t ∧ p + t • (q - p) ∈ frontier S := by
  obtain ⟨e, he⟩ := isEllipsoid_iff.1 hS; obtain ⟨t₀, ht₀_pos, ht₀_int⟩ := ht₀
  set a : E := e.symm p; set v : E := e.symm q - e.symm p
  have ha_le : ‖a‖ ≤ 1 := by
    obtain ⟨y, hy, hyx⟩ := he ▸ hp; simpa [a, ← hyx, mem_closedBall_zero_iff] using hy
  have hline (t : ℝ) : e.symm (p + t • (q - p)) = a + t • v := by
    have h1 : p + t • (q - p) = AffineMap.lineMap p q t := by
      rw [AffineMap.lineMap_apply_module]; module
    have h2 : a + t • v = AffineMap.lineMap (e.symm p) (e.symm q) t := by
      rw [AffineMap.lineMap_apply_module]; dsimp [a, v]; module
    rw [h1, h2]; exact e.symm.toAffineMap.apply_lineMap p q t
  have hfront (t : ℝ) : p + t • (q - p) ∈ frontier S ↔ ‖a + t • v‖ = 1 := by
    rw [he, IsEllipsoid.mem_frontier_image_affineEquiv_closedBall_iff, hline]
  set A : ℝ := ‖v‖ ^ 2; set B : ℝ := ⟪a, v⟫_ℝ; set C : ℝ := ‖a‖ ^ 2 - 1
  have hA_pos : 0 < A :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (e.symm.injective.ne hpq.symm)))
  have hC_nonpos : C ≤ 0 := by nlinarith [norm_nonneg a]
  have hquad (t : ℝ) : ‖a + t • v‖ ^ 2 - 1 = A * t ^ 2 + 2 * B * t + C := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [A, B, C]; ring
  have hq0_neg : A * t₀ ^ 2 + 2 * B * t₀ + C < 0 := by
    rw [IsEllipsoid.interior_eq_image_ball he] at ht₀_int
    obtain ⟨y, hy, hyx⟩ := ht₀_int
    rw [← hquad, show a + t₀ • v = y by rw [← hline, ← hyx, e.symm_apply_apply]]
    nlinarith [norm_nonneg y, mem_ball_zero_iff.1 hy]
  set D : ℝ := B ^ 2 - A * C
  have hD_pos : 0 < D := by
    have h1 := sq_nonneg (B + A * t₀); have h2 := mul_neg_of_pos_of_neg hA_pos hq0_neg
    linarith [show D = (B + A * t₀) ^ 2 - A * (A * t₀ ^ 2 + 2 * B * t₀ + C) by dsimp [D]; ring]
  set r : ℝ := √D
  have hr_pos : 0 < r := Real.sqrt_pos.2 hD_pos
  have hr_sq : r ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hfac (t : ℝ) : A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B - r) * (A * t + B + r) := by
    calc A * (A * t ^ 2 + 2 * B * t + C) = (A * t + B) ^ 2 - D := by dsimp [D]; ring
      _ = (A * t + B - r) * (A * t + B + r) := by rw [← hr_sq]; ring
  have hroot_iff (t : ℝ) : ‖a + t • v‖ = 1 ↔ t = (-B + r) / A ∨ t = (-B - r) / A := by
    have hsq : ‖a + t • v‖ = 1 ↔ ‖a + t • v‖ ^ 2 - 1 = 0 :=
      ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)⟩
    rw [hsq, hquad]
    refine ⟨fun h ↦ (mul_eq_zero.1 (by rw [← hfac, h, mul_zero])).imp
      (fun h1 ↦ (eq_div_iff hA_pos.ne').2 (by linarith))
      (fun h2 ↦ (eq_div_iff hA_pos.ne').2 (by linarith)), ?_⟩
    rintro (rfl | rfl) <;> apply mul_left_cancel₀ hA_pos.ne' <;>
      rw [hfac, mul_zero, mul_div_cancel₀ _ hA_pos.ne'] <;> ring
  have ht₁_gt : t₀ < (-B + r) / A := by
    have hlt_sq : (A * t₀ + B) ^ 2 < r ^ 2 := by
      have hneg := mul_neg_of_pos_of_neg hA_pos hq0_neg; rw [hr_sq]
      linarith [show (A * t₀ + B) ^ 2 - D = A * (A * t₀ ^ 2 + 2 * B * t₀ + C) by dsimp [D]; ring]
    exact (lt_div_iff₀ hA_pos).2 (by linarith [(abs_lt_of_sq_lt_sq' hlt_sq hr_pos.le).2])
  have ht₂_nonpos : (-B - r) / A ≤ 0 := by
    have hle := sq_le_sq.1 (show B ^ 2 ≤ r ^ 2 by
      rw [hr_sq]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hA_pos.le hC_nonpos])
    rw [abs_of_pos hr_pos] at hle
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 hle).1]) hA_pos.le
  refine ⟨(-B + r) / A, ⟨ht₀_pos.trans ht₁_gt, (hfront _).2 ((hroot_iff _).2 (Or.inl rfl))⟩, ?_⟩
  rintro t ⟨ht_pos, ht_front⟩
  rcases (hroot_iff t).1 ((hfront t).1 ht_front) with rfl | rfl
  · rfl
  · exact False.elim (ht_pos.not_ge ht₂_nonpos)

end EllipsoidRay

/-! ### Affine Löwner position (`IsAffineLownerPosition`) -/

section AffineLownerPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K` of a real normed space `E` is in *affine Löwner position* if `K ⊆ closedBall 0 1`
and `|S.det| ≤ 1` whenever `MapsTo (fun x ↦ S x + v) K (closedBall 0 1)`. -/
def IsAffineLownerPosition (K : Set E) : Prop :=
  K ⊆ closedBall (0 : E) 1 ∧
    ∀ (S : E →L[ℝ] E) (v : E),
      MapsTo (fun x ↦ S x + v) K (closedBall (0 : E) 1) → |S.det| ≤ 1

/-- Definitional equality for `PaperLib.Convex.IsAffineLownerPosition`. -/
theorem isAffineLownerPosition_def (K : Set E) :
    IsAffineLownerPosition K =
      (K ⊆ closedBall (0 : E) 1 ∧
        ∀ (S : E →L[ℝ] E) (v : E),
          MapsTo (fun x ↦ S x + v) K (closedBall (0 : E) 1) → |S.det| ≤ 1) := by
  delta IsAffineLownerPosition; rfl

/-- Characterization of `PaperLib.Convex.IsAffineLownerPosition`. -/
@[grind =]
theorem isAffineLownerPosition_iff {K : Set E} :
    IsAffineLownerPosition K ↔
      K ⊆ closedBall (0 : E) 1 ∧
        ∀ (S : E →L[ℝ] E) (v : E),
          MapsTo (fun x ↦ S x + v) K (closedBall (0 : E) 1) → |S.det| ≤ 1 :=
  Iff.rfl

/-- A set in affine Löwner position is contained in `closedBall 0 1`. -/
theorem IsAffineLownerPosition.subset_closedBall {K : Set E} (hK : IsAffineLownerPosition K) :
    K ⊆ closedBall (0 : E) 1 := hK.1

/-- Every affine map `x ↦ S x + v` sending `K` into `closedBall 0 1` satisfies `|S.det| ≤ 1`. -/
theorem IsAffineLownerPosition.abs_det_le_one {K : Set E} (hK : IsAffineLownerPosition K)
    {S : E →L[ℝ] E} {v : E} (h : MapsTo (fun x ↦ S x + v) K (closedBall (0 : E) 1)) :
    |S.det| ≤ 1 := hK.2 S v h

/-- A set in affine Löwner position is bounded. -/
theorem IsAffineLownerPosition.isBounded {K : Set E} (hK : IsAffineLownerPosition K) :
    Bornology.IsBounded K := isBounded_closedBall.subset hK.subset_closedBall

/-- Affine Löwner position is equivalently characterized by `1 ≤ |det e.linear|` for every
affine equivalence `e` whose image of `closedBall 0 1` contains `K`. -/
theorem isAffineLownerPosition_iff_forall_affineEquiv {K : Set E} :
    IsAffineLownerPosition K ↔
      K ⊆ closedBall (0 : E) 1 ∧
        ∀ e : E ≃ᵃ[ℝ] E, K ⊆ e '' closedBall (0 : E) 1 → 1 ≤ |(e.linear : E →ₗ[ℝ] E).det| := by
  by_cases hfin : FiniteDimensional ℝ E
  · have : FiniteDimensional ℝ E := hfin
    constructor
    · intro hK
      refine ⟨hK.subset_closedBall, fun e he ↦ ?_⟩
      let S : E →L[ℝ] E := e.symm.linear.toContinuousLinearMap
      have hmaps : MapsTo (fun x ↦ S x + e.symm 0) K (closedBall (0 : E) 1) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := he hx
        have happly : S (e y) + e.symm 0 = y := by
          change e.symm.linear (e y) + e.symm 0 = y
          rw [← affineEquiv_apply_eq e.symm (e y), e.symm_apply_apply]
        dsimp only
        rwa [happly]
      have hSdet : |S.det| ≤ 1 := hK.abs_det_le_one hmaps
      have hcomp : (S : E →ₗ[ℝ] E).comp (e.linear : E →ₗ[ℝ] E) = LinearMap.id := by
        ext x; exact e.symm.linear.apply_symm_apply x
      have hprod : |S.det| * |(e.linear : E →ₗ[ℝ] E).det| = 1 := by
        rw [← abs_mul, ContinuousLinearMap.det, ← LinearMap.det_comp, hcomp, LinearMap.det_id,
          abs_one]
      have hpos : 0 < |(e.linear : E →ₗ[ℝ] E).det| :=
        abs_pos.2 e.linear.isUnit_det'.ne_zero
      nlinarith
    · rintro ⟨hsub, hdet⟩
      refine ⟨hsub, fun S v hmaps ↦ ?_⟩
      by_cases hS0 : S.det = 0
      · rw [hS0, abs_zero]; exact zero_le_one
      · let T : E ≃L[ℝ] E := S.toContinuousLinearEquivOfDetNeZero hS0
        let f : E ≃ᵃ[ℝ] E := T.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E v)
        have hf_apply (x : E) : f x = S x + v := by
          change v +ᵥ T x = S x + v
          rw [vadd_eq_add, add_comm]
          rfl
        have hKe : K ⊆ f.symm '' closedBall (0 : E) 1 := by
          intro x hx
          exact ⟨f x, by rw [hf_apply]; exact hmaps hx, f.symm_apply_apply x⟩
        have h1 : 1 ≤ |(f.symm.linear : E →ₗ[ℝ] E).det| := hdet f.symm hKe
        have hcomp : (f.symm.linear : E →ₗ[ℝ] E).comp (S : E →ₗ[ℝ] E) = LinearMap.id := by
          ext x
          change f.linear.symm (f.linear x) = x
          exact f.linear.symm_apply_apply x
        have hprod : |(f.symm.linear : E →ₗ[ℝ] E).det| * |S.det| = 1 := by
          rw [← abs_mul, ContinuousLinearMap.det, ← LinearMap.det_comp, hcomp, LinearMap.det_id,
            abs_one]
        have hpos : 0 < |S.det| := abs_pos.2 hS0
        nlinarith
  · classical
    have hno : ¬ ∃ s : Finset E, Nonempty (Basis s ℝ E) := fun ⟨s, ⟨b⟩⟩ ↦
      hfin (Module.Finite.of_basis b)
    have hdet_one (L : E →ₗ[ℝ] E) : L.det = 1 := by
      rw [LinearMap.coe_det, dite_eq_right hno]; rfl
    simp [isAffineLownerPosition_iff, ContinuousLinearMap.det, hdet_one]

/-- Positive witness: `closedBall (0 : E) 1` is in affine Löwner position. -/
@[simp]
theorem isAffineLownerPosition_closedBall_one : IsAffineLownerPosition (closedBall (0 : E) 1) := by
  refine ⟨Subset.rfl, fun S v hm ↦ abs_det_le_one_of_opNorm_le_one
    (ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx ↦ ?_)⟩
  have h1 := mem_closedBall_zero_iff.1 (hm (mem_closedBall_zero_iff.2 hx.le))
  have h2 := mem_closedBall_zero_iff.1 (hm (by rw [mem_closedBall_zero_iff, norm_neg, hx]))
  have hsub := norm_sub_le (S x + v) (S (-x) + v)
  rw [show (S x + v) - (S (-x) + v) = (2 : ℝ) • S x by rw [map_neg, two_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hsub; linarith

private theorem isAffineLownerPosition_map_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : E ≃ₗᵢ[ℝ] F) {S : Set E}
    (hS : IsAffineLownerPosition S) : IsAffineLownerPosition (V '' S) := by
  refine ⟨fun _ ⟨x, hx, h⟩ ↦ by
      rw [← h, mem_closedBall_zero_iff, V.norm_map]
      exact mem_closedBall_zero_iff.1 (hS.subset_closedBall hx),
    fun T v hmaps ↦ ?_⟩
  let T' : E →L[ℝ] E := (V.symm.toContinuousLinearEquiv : F →L[ℝ] E).comp
    (T.comp (V.toContinuousLinearEquiv : E →L[ℝ] F))
  have hmaps' : MapsTo (fun x ↦ T' x + V.symm v) S (closedBall (0 : E) 1) := by
    intro x hx
    have hmx : T (V x) + v ∈ closedBall (0 : F) 1 := hmaps ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hmx ⊢
    have heq : T' x + V.symm v = V.symm (T (V x) + v) := by simp [T', map_add]
    dsimp only
    rw [heq, V.symm.norm_map]
    exact hmx
  have hdet := hS.abs_det_le_one hmaps'
  have hconj : T'.det = T.det := by
    change LinearMap.det (V.symm.toLinearEquiv.conj (T : F →ₗ[ℝ] F)) =
      LinearMap.det (T : F →ₗ[ℝ] F)
    exact LinearMap.det_conj (T : F →ₗ[ℝ] F) V.symm.toLinearEquiv
  rwa [hconj] at hdet

/-- Linear isometry equivalences between real normed spaces transport affine Löwner position. -/
theorem isAffineLownerPosition_map_linearIsometryEquiv_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : Set E) :
    IsAffineLownerPosition (U '' K) ↔ IsAffineLownerPosition K := by
  refine ⟨fun h ↦ ?_, isAffineLownerPosition_map_linearIsometryEquiv U⟩
  simpa [← image_comp] using isAffineLownerPosition_map_linearIsometryEquiv U.symm h

/-- Linear isometry equivalences preserve affine Löwner position. -/
@[grind =]
theorem isAffineLownerPosition_image_linearIsometryEquiv_iff (U : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    IsAffineLownerPosition (U '' K) ↔ IsAffineLownerPosition K :=
  isAffineLownerPosition_map_linearIsometryEquiv_iff U K

/-- Central reflection preserves affine Löwner position. -/
@[grind =]
theorem isAffineLownerPosition_neg_iff (K : Set E) :
    IsAffineLownerPosition (-K) ↔ IsAffineLownerPosition K := by
  rw [show (-K : Set E) = (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' K by
    ext x; simp [Set.mem_neg]]
  exact isAffineLownerPosition_image_linearIsometryEquiv_iff (LinearIsometryEquiv.neg ℝ) K

private theorem isAffineLownerPosition_iff_of_maps {K L : Set E}
    (hcb : L ⊆ closedBall (0 : E) 1 ↔ K ⊆ closedBall (0 : E) 1)
    (hm : ∀ (S : E →L[ℝ] E) (v : E), MapsTo (fun x ↦ S x + v) L (closedBall (0 : E) 1) ↔
      MapsTo (fun x ↦ S x + v) K (closedBall (0 : E) 1)) :
    IsAffineLownerPosition L ↔ IsAffineLownerPosition K :=
  ⟨fun h ↦ ⟨hcb.1 h.subset_closedBall, fun S v hK ↦ h.abs_det_le_one ((hm S v).2 hK)⟩,
    fun h ↦ ⟨hcb.2 h.subset_closedBall, fun S v hL ↦ h.abs_det_le_one ((hm S v).1 hL)⟩⟩

/-- Taking the convex hull preserves affine Löwner position. -/
theorem isAffineLownerPosition_convexHull_iff (K : Set E) :
    IsAffineLownerPosition (convexHull ℝ K) ↔ IsAffineLownerPosition K :=
  isAffineLownerPosition_iff_of_maps
    ⟨(subset_convexHull ℝ K).trans, fun h ↦ convexHull_min h (convex_closedBall 0 1)⟩
    fun S v ↦ let A : E →ᵃ[ℝ] E := S.toLinearMap.toAffineMap + AffineMap.const ℝ E v
      have hA (x : E) : A x = S x + v := rfl
      ⟨fun h _ hx ↦ h (subset_convexHull ℝ K hx), fun h ↦ convexHull_min
        (fun x hx ↦ by simpa [hA] using h hx) ((convex_closedBall (0 : E) 1).affine_preimage A)⟩

/-- Taking the topological closure preserves affine Löwner position. -/
theorem isAffineLownerPosition_closure_iff (K : Set E) :
    IsAffineLownerPosition (closure K) ↔ IsAffineLownerPosition K :=
  isAffineLownerPosition_iff_of_maps
    ⟨subset_closure.trans, isClosed_closedBall.closure_subset_iff.2⟩
    fun S _ ↦ ⟨fun h _ hx ↦ h (subset_closure hx), fun h ↦
      (isClosed_closedBall.preimage (S.continuous.add continuous_const)).closure_subset_iff.2 h⟩

section NontrivialFiniteDim

variable [Nontrivial E] [FiniteDimensional ℝ E]

/-- Negative witness: `∅` is not in affine Löwner position. -/
@[simp]
theorem not_isAffineLownerPosition_empty : ¬ IsAffineLownerPosition (∅ : Set E) := fun h ↦ by
  have hdet := h.abs_det_le_one (S := (2 : ℝ) • ContinuousLinearMap.id ℝ E) (v := 0)
    (mapsTo_empty _ _)
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (by positivity) _)] at hdet
  linarith [two_lt_pow_finrank (E := E)]

/-- Negative witness: no singleton is in affine Löwner position. -/
theorem not_isAffineLownerPosition_singleton (x : E) :
    ¬ IsAffineLownerPosition ({x} : Set E) := fun h ↦ by
  have hdet := h.abs_det_le_one (S := (2 : ℝ) • ContinuousLinearMap.id ℝ E)
    (v := -(2 : ℝ) • x) fun y hy ↦ by
      obtain rfl : y = x := by simpa using hy
      simp
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
    abs_of_nonneg (pow_nonneg (by positivity) _)] at hdet
  linarith [two_lt_pow_finrank (E := E)]

/-- `closedBall 0 r` is in affine Löwner position if and only if `r = 1`. -/
@[grind =]
theorem isAffineLownerPosition_closedBall_iff {r : ℝ} :
    IsAffineLownerPosition (closedBall (0 : E) r) ↔ r = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isAffineLownerPosition_closedBall_one⟩
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [closedBall_eq_empty.2 hr_neg] at h; exact False.elim (not_isAffineLownerPosition_empty h)
  · rw [closedBall_zero] at h; exact False.elim (not_isAffineLownerPosition_singleton 0 h)
  · have hr_le : r ≤ 1 := by
      obtain ⟨u, hu⟩ := exists_norm_eq (E := E) hr_pos.le
      linarith [mem_closedBall_zero_iff.1 (h.subset_closedBall (mem_closedBall_zero_iff.2 hu.le))]
    have hdet := h.abs_det_le_one (S := r⁻¹ • ContinuousLinearMap.id ℝ E) (v := 0) fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx ⊢
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, add_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      exact (inv_mul_le_one₀ hr_pos).2 hx
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg (inv_nonneg.2 hr_pos.le) _)] at hdet
    by_contra hne
    exact (one_lt_pow₀ ((one_lt_inv₀ hr_pos).2 (lt_of_le_of_ne hr_le hne))
      (finrank_pos (R := ℝ) (M := E)).ne').not_ge hdet

/-- Negative witness: `closedBall 0 (1 / 2)` is not in affine Löwner position. -/
theorem not_isAffineLownerPosition_closedBall_half :
    ¬ IsAffineLownerPosition (closedBall (0 : E) (1 / 2)) := by
  rw [isAffineLownerPosition_closedBall_iff]; norm_num

end NontrivialFiniteDim

end AffineLownerPosition

/-! ### Minimal-volume circumscribed ellipsoid (`IsMinimalEllipsoid`) -/

section MinimalEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `S` is a **minimal circumscribed ellipsoid** (Löwner ellipsoid) of `K` if an affine equivalence
`e` sends `K` into affine Löwner position and maps `S` onto `closedBall 0 1`. -/
def IsMinimalEllipsoid (K S : Set E) : Prop :=
  ∃ e : E ≃ᵃ[ℝ] E, IsAffineLownerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1

/-- Definitional equality for `PaperLib.Convex.IsMinimalEllipsoid`. -/
theorem isMinimalEllipsoid_def (K S : Set E) :
    IsMinimalEllipsoid K S =
      (∃ e : E ≃ᵃ[ℝ] E, IsAffineLownerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1) := by
  delta IsMinimalEllipsoid; rfl

/-- Characterization of `PaperLib.Convex.IsMinimalEllipsoid`. -/
@[grind =]
theorem isMinimalEllipsoid_iff {K S : Set E} :
    IsMinimalEllipsoid K S ↔
      ∃ e : E ≃ᵃ[ℝ] E, IsAffineLownerPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1 :=
  Iff.rfl

/-- Every minimal circumscribed ellipsoid is an affine ellipsoid. -/
theorem IsMinimalEllipsoid.isEllipsoid {K S : Set E} (h : IsMinimalEllipsoid K S) :
    IsEllipsoid S :=
  let ⟨e, _, hS⟩ := isMinimalEllipsoid_iff.1 h
  isEllipsoid_iff.2 ⟨e.symm, hS⟩

/-- Every minimal circumscribed ellipsoid of `K` contains `K`. -/
theorem IsMinimalEllipsoid.subset {K S : Set E} (h : IsMinimalEllipsoid K S) : K ⊆ S := by
  obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 h
  exact fun x hx ↦ ⟨e x, he.subset_closedBall ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- Every minimal circumscribed ellipsoid is nonempty. -/
theorem IsMinimalEllipsoid.nonempty {K S : Set E} (h : IsMinimalEllipsoid K S) : S.Nonempty :=
  h.isEllipsoid.nonempty

/-- Any set admitting a minimal circumscribed ellipsoid in finite dimension is bounded. -/
theorem IsMinimalEllipsoid.isBounded [FiniteDimensional ℝ E] {K S : Set E}
    (h : IsMinimalEllipsoid K S) : Bornology.IsBounded K :=
  h.isEllipsoid.isConvexBody.isBounded.subset h.subset

/-- Minimal circumscribed ellipsoids are equivariant under affine equivalences. -/
@[simp, grind =]
theorem isMinimalEllipsoid_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] E) (K S : Set E) :
    IsMinimalEllipsoid (f '' K) (f '' S) ↔ IsMinimalEllipsoid K S := by
  have himg (g : E ≃ᵃ[ℝ] E) {A B : Set E} (h : IsMinimalEllipsoid A B) :
      IsMinimalEllipsoid (g '' A) (g '' B) := by
    obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 h
    exact isMinimalEllipsoid_iff.2
      ⟨g.symm.trans e, by simpa [← image_comp] using he, by rw [← image_comp]; rfl⟩
  refine ⟨fun h ↦ ?_, himg f⟩
  simpa [← image_comp] using himg f.symm h

/-- The image of a minimal circumscribed ellipsoid under `f : E ≃ᵃ[ℝ] E`. -/
theorem IsMinimalEllipsoid.image_affineEquiv {K S : Set E} (h : IsMinimalEllipsoid K S)
    (f : E ≃ᵃ[ℝ] E) : IsMinimalEllipsoid (f '' K) (f '' S) :=
  (isMinimalEllipsoid_image_affineEquiv_iff f K S).2 h

private theorem isMinimalEllipsoid_map_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : E ≃ₗᵢ[ℝ] F) {K' S' : Set E}
    (h : IsMinimalEllipsoid K' S') : IsMinimalEllipsoid (V '' K') (V '' S') := by
  obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 h
  let f : F ≃ᵃ[ℝ] F := V.symm.toLinearEquiv.toAffineEquiv.trans
    (e.trans V.toLinearEquiv.toAffineEquiv)
  have hf_symm (z : F) : f.symm z = V (e.symm (V.symm z)) := rfl
  refine isMinimalEllipsoid_iff.2 ⟨f, ?_, ?_⟩
  · have himgK : f '' (V '' K') = V '' (e '' K') := by
      ext y; simp [f]
    rw [himgK, isAffineLownerPosition_map_linearIsometryEquiv_iff]
    exact he
  · ext y; simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨V x, by rw [mem_closedBall_zero_iff, V.norm_map]; exact mem_closedBall_zero_iff.1 hx,
        by rw [hf_symm, V.symm_apply_apply]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.symm (V.symm z), ⟨V.symm z, ?_, rfl⟩, (hf_symm z).symm⟩
      rw [mem_closedBall_zero_iff, V.symm.norm_map]
      exact mem_closedBall_zero_iff.1 hz

/-- Linear isometry equivalences between real normed spaces transport minimal circumscribed
ellipsoids. -/
theorem isMinimalEllipsoid_map_linearIsometryEquiv_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E ≃ₗᵢ[ℝ] F) (K S : Set E) :
    IsMinimalEllipsoid (g '' K) (g '' S) ↔ IsMinimalEllipsoid K S := by
  refine ⟨fun h ↦ ?_, isMinimalEllipsoid_map_linearIsometryEquiv g⟩
  simpa [← image_comp] using isMinimalEllipsoid_map_linearIsometryEquiv g.symm h

/-- Minimal circumscribed ellipsoids are equivariant under linear isometry equivalences. -/
@[simp, grind =]
theorem isMinimalEllipsoid_image_linearIsometryEquiv_iff (g : E ≃ₗᵢ[ℝ] E) (K S : Set E) :
    IsMinimalEllipsoid (g '' K) (g '' S) ↔ IsMinimalEllipsoid K S :=
  isMinimalEllipsoid_image_affineEquiv_iff g.toLinearEquiv.toAffineEquiv K S

/-- The image of a minimal circumscribed ellipsoid under `g : E ≃ₗᵢ[ℝ] E`. -/
theorem IsMinimalEllipsoid.image_linearIsometryEquiv {K S : Set E} (h : IsMinimalEllipsoid K S)
    (g : E ≃ₗᵢ[ℝ] E) : IsMinimalEllipsoid (g '' K) (g '' S) :=
  (isMinimalEllipsoid_image_linearIsometryEquiv_iff g K S).2 h

/-- Taking the convex hull preserves minimal circumscribed ellipsoids. -/
theorem isMinimalEllipsoid_convexHull_iff (K S : Set E) :
    IsMinimalEllipsoid (convexHull ℝ K) S ↔ IsMinimalEllipsoid K S := by
  simp only [isMinimalEllipsoid_iff]
  refine exists_congr fun e ↦ and_congr_left fun _ ↦ ?_
  rw [show e '' convexHull ℝ K = convexHull ℝ (e '' K) from e.toAffineMap.image_convexHull K,
    isAffineLownerPosition_convexHull_iff]

/-- In finite dimension, taking the closure preserves minimal circumscribed ellipsoids. -/
theorem isMinimalEllipsoid_closure_iff [FiniteDimensional ℝ E] (K S : Set E) :
    IsMinimalEllipsoid (closure K) S ↔ IsMinimalEllipsoid K S := by
  simp only [isMinimalEllipsoid_iff]
  refine exists_congr fun e ↦ and_congr_left fun _ ↦ ?_
  rw [show e '' closure K = closure (e '' K) from
      e.toContinuousAffineEquiv.toHomeomorph.image_closure K, isAffineLownerPosition_closure_iff]

private theorem linearIsometryEquiv_of_symm_image_closedBall {e : E ≃ᵃ[ℝ] E}
    (hB : closedBall (0 : E) 1 = e.symm '' closedBall (0 : E) 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : E, U x = e.symm x := by
  have he0 : e.symm 0 = 0 := (_root_.Convex.IsEllipsoid.affineEquiv_zero_eq (by simpa using hB :
    (AffineEquiv.refl ℝ E) '' closedBall (0 : E) 1 = e.symm '' closedBall (0 : E) 1)).symm
  have he_lin (x : E) : e.symm x = e.symm.linear x := by
    simpa [he0] using affineEquiv_apply_eq e.symm x
  have himg : e.symm.linear '' closedBall (0 : E) 1 = closedBall (0 : E) 1 :=
    (show e.symm.linear '' closedBall (0 : E) 1 = e.symm '' closedBall (0 : E) 1 from by
      congr 1; ext x; exact (he_lin x).symm).trans hB.symm
  have hunit (L : E →ₗ[ℝ] E) (hL : L '' closedBall (0 : E) 1 ⊆ closedBall (0 : E) 1)
      (x : E) : ‖L x‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem := hL ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']), rfl⟩
    rwa [mem_closedBall_zero_iff, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hmem
  have hiso (x : E) : ‖e.symm.linear x‖ = ‖x‖ := by
    refine le_antisymm (hunit _ (by simpa [LinearEquiv.coe_toLinearMap] using himg.subset) x) ?_
    simpa using hunit (e.symm.linear.symm : E →ₗ[ℝ] E) (fun _ ⟨y, hy, h⟩ ↦ by
      obtain ⟨z, hz, hzy⟩ := himg.symm.subset hy; simpa [← h, ← hzy] using hz) (e.symm.linear x)
  exact ⟨{ e.symm.linear with norm_map' := hiso }, fun x ↦ (he_lin x).symm⟩

/-- `closedBall 0 1` is a minimal circumscribed ellipsoid of `K` iff `K` is in affine Löwner
position. -/
@[grind =]
theorem isMinimalEllipsoid_closedBall_one_iff (K : Set E) :
    IsMinimalEllipsoid K (closedBall (0 : E) 1) ↔ IsAffineLownerPosition K := by
  refine ⟨?_, fun hK ↦ isMinimalEllipsoid_iff.2 ⟨AffineEquiv.refl ℝ E, by simpa using hK, by simp⟩⟩
  rintro ⟨e, he, hB⟩; obtain ⟨U, hU⟩ := linearIsometryEquiv_of_symm_image_closedBall hB
  have hK : K = U '' (e '' K) := by
    ext y; refine ⟨fun hy ↦ ⟨e y, ⟨y, hy, rfl⟩, by rw [hU, e.symm_apply_apply]⟩, ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; rw [hU, e.symm_apply_apply] at h; rwa [← h]
  rwa [hK, isAffineLownerPosition_image_linearIsometryEquiv_iff]

/-- Positive witness: `closedBall 0 1` is a minimal circumscribed ellipsoid of itself. -/
@[simp]
theorem isMinimalEllipsoid_closedBall_one :
    IsMinimalEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 1) :=
  (isMinimalEllipsoid_closedBall_one_iff _).2 isAffineLownerPosition_closedBall_one

/-- Every closed ball of positive radius is its own minimal circumscribed ellipsoid. -/
theorem isMinimalEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsMinimalEllipsoid (closedBall c r) (closedBall c r) := by
  rw [← homothetyAddEquiv_image_closedBall c hr, isMinimalEllipsoid_image_affineEquiv_iff]
  exact isMinimalEllipsoid_closedBall_one

/-- Negative witness: `∅` is never a minimal circumscribed ellipsoid. -/
@[simp]
theorem not_isMinimalEllipsoid_empty_right (K : Set E) : ¬ IsMinimalEllipsoid K (∅ : Set E) :=
  fun h ↦ let ⟨_, hx⟩ := h.nonempty; hx

section NontrivialFiniteDim

variable [Nontrivial E] [FiniteDimensional ℝ E]

/-- Negative witness: `∅` has no minimal circumscribed ellipsoid. -/
@[simp]
theorem not_isMinimalEllipsoid_empty_left (S : Set E) : ¬ IsMinimalEllipsoid (∅ : Set E) S := by
  rintro ⟨e, he, _⟩; rw [image_empty] at he; exact not_isAffineLownerPosition_empty he

/-- Negative witness: no singleton has a minimal circumscribed ellipsoid. -/
theorem not_isMinimalEllipsoid_singleton_left (x : E) (S : Set E) :
    ¬ IsMinimalEllipsoid ({x} : Set E) S := by
  rintro ⟨e, he, _⟩; rw [image_singleton] at he; exact not_isAffineLownerPosition_singleton (e x) he

/-- Negative witness: `closedBall 0 2` is not a minimal circumscribed ellipsoid of
`closedBall 0 1`. -/
theorem not_isMinimalEllipsoid_closedBall_two_of_closedBall_one :
    ¬ IsMinimalEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 2) := by
  intro h
  let hhom := homothetyAddEquiv (0 : E) (by positivity : (1 / 2 : ℝ) ≠ 0)
  have h12 : hhom '' closedBall (0 : E) 2 = closedBall (0 : E) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff, hhom, homothetyAddEquiv_apply, add_zero]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨(2 : ℝ) • y, ?_, by rw [smul_smul]; norm_num⟩⟩
    · rw [← hxy, norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  have h1 := h.image_affineEquiv hhom
  rw [homothetyAddEquiv_image_closedBall 0 (by positivity : (0 : ℝ) < 1 / 2), h12,
    isMinimalEllipsoid_closedBall_one_iff] at h1
  exact not_isAffineLownerPosition_closedBall_half h1

end NontrivialFiniteDim

private theorem measureReal_image_affineEquiv_closedBall [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃ᵃ[ℝ] E) :
    μ.real (e '' closedBall (0 : E) 1) =
      |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1) := by
  have heq : e '' closedBall (0 : E) 1 = e 0 +ᵥ (e.linear '' closedBall (0 : E) 1) := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩,
        by rw [← h, affineEquiv_apply_eq e x, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h, affineEquiv_apply_eq e x, add_comm]⟩⟩
  rw [heq, measureReal_def, measure_vadd]
  change (μ ((e.linear : E →ₗ[ℝ] E) '' closedBall (0 : E) 1)).toReal =
    |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1)
  rw [μ.addHaar_image_linearMap (e.linear : E →ₗ[ℝ] E),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

/-- **Measure-theoretic equivalence.** In a finite-dimensional real normed space with an additive
Haar measure `μ`, `S` is a minimal circumscribed ellipsoid of `K` iff `S` is an ellipsoid
containing `K` of minimal `μ.real`-volume among all ellipsoids containing `K`. -/
theorem isMinimalEllipsoid_iff_minimal_volume [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (K S : Set E) :
    IsMinimalEllipsoid K S ↔
      IsEllipsoid S ∧ K ⊆ S ∧ ∀ S', IsEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by
  have hball_pos : 0 < μ.real (closedBall (0 : E) 1) :=
    isEllipsoid_closedBall_one.measureReal_pos μ
  constructor
  · intro h
    refine ⟨h.isEllipsoid, h.subset, fun S' hS' hKS' ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 h; obtain ⟨f, rfl⟩ := isEllipsoid_iff.1 hS'
    let g : E ≃ᵃ[ℝ] E := e.symm.trans f.symm
    have hdet : |(g.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
      simpa [ContinuousLinearMap.det] using he.abs_det_le_one
        (S := g.linear.toContinuousLinearMap) (v := g 0) fun _ ⟨k, hk, h⟩ ↦ by
          obtain ⟨z, hz, hzk⟩ := hKS' hk; dsimp only
          rw [← h, show g.linear.toContinuousLinearMap (e k) + g 0 = g (e k) from
            (affineEquiv_apply_eq g (e k)).symm]
          change f.symm (e.symm (e k)) ∈ closedBall (0 : E) 1
          rwa [e.symm_apply_apply, ← hzk, f.symm_apply_apply]
    have hf_mul : |(f.linear : E →ₗ[ℝ] E).det| * |(f.symm.linear : E →ₗ[ℝ] E).det| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp, show (f.linear : E →ₗ[ℝ] E).comp
        (f.symm.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id, abs_one]
    have he_le : |(e.symm.linear : E →ₗ[ℝ] E).det| ≤ |(f.linear : E →ₗ[ℝ] E).det| := by
      calc |(e.symm.linear : E →ₗ[ℝ] E).det| = |(f.linear : E →ₗ[ℝ] E).det| *
            (|(f.symm.linear : E →ₗ[ℝ] E).det| * |(e.symm.linear : E →ₗ[ℝ] E).det|) := by
            rw [← mul_assoc, hf_mul, one_mul]
        _ = |(f.linear : E →ₗ[ℝ] E).det| * |(g.linear : E →ₗ[ℝ] E).det| := by
            rw [show (g.linear : E →ₗ[ℝ] E).det =
              (f.symm.linear : E →ₗ[ℝ] E).det * (e.symm.linear : E →ₗ[ℝ] E).det from
              LinearMap.det_comp _ _, abs_mul]
        _ ≤ |(f.linear : E →ₗ[ℝ] E).det| := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    rw [measureReal_image_affineEquiv_closedBall μ e.symm,
      measureReal_image_affineEquiv_closedBall μ f]
    exact mul_le_mul_of_nonneg_right he_le hball_pos.le
  · rintro ⟨hS, hKS, hmin⟩
    obtain ⟨f, rfl⟩ := isEllipsoid_iff.1 hS
    refine isMinimalEllipsoid_iff.2 ⟨f.symm, ⟨?_, fun T v hmaps ↦ ?_⟩, by simp⟩
    · rintro _ ⟨k, hk, rfl⟩; obtain ⟨z, hz, hzk⟩ := hKS hk; rwa [← hzk, f.symm_apply_apply]
    · by_cases hT0 : T.det = 0
      · simp [hT0]
      let a : E ≃ᵃ[ℝ] E := ((T : E →ₗ[ℝ] E).equivOfDetNeZero hT0).toAffineEquiv.trans
        (AffineEquiv.constVAdd ℝ E v)
      let g : E ≃ᵃ[ℝ] E := a.symm.trans f
      have hgK : K ⊆ g '' closedBall (0 : E) 1 := fun k hk ↦ by
        have hmem := hmaps ⟨k, hk, rfl⟩; dsimp only at hmem
        refine ⟨a (f.symm k), by simpa [a, add_comm] using hmem, ?_⟩
        change f (a.symm (a (f.symm k))) = k; rw [a.symm_apply_apply, f.apply_symm_apply]
      have hvol := hmin (g '' closedBall (0 : E) 1) (isEllipsoid_iff.2 ⟨g, rfl⟩) hgK
      rw [measureReal_image_affineEquiv_closedBall μ f,
        measureReal_image_affineEquiv_closedBall μ g, mul_le_mul_iff_left₀ hball_pos] at hvol
      have hf_pos : 0 < |(f.linear : E →ₗ[ℝ] E).det| := abs_pos.2 f.linear.isUnit_det'.ne_zero
      have ha_mul : (a.symm.linear : E →ₗ[ℝ] E).det * T.det = 1 := by
        rw [← LinearMap.det_comp, show (a.symm.linear : E →ₗ[ℝ] E).comp (T : E →ₗ[ℝ] E) =
            LinearMap.id by
          ext x; change a.symm.linear (T x) = x
          have ha_lin : ∀ y, (a.linear : E →ₗ[ℝ] E) y = T y := fun _ ↦ rfl
          rw [← ha_lin x]; exact a.symm.linear.apply_symm_apply x, LinearMap.det_id]
      rw [show (g.linear : E →ₗ[ℝ] E).det =
          (f.linear : E →ₗ[ℝ] E).det * (a.symm.linear : E →ₗ[ℝ] E).det from
        LinearMap.det_comp _ _, abs_mul, le_mul_iff_one_le_right hf_pos] at hvol
      have habs_mul := congrArg abs ha_mul; rw [abs_mul, abs_one] at habs_mul
      have hT_pos : 0 < |T.det| := abs_pos.2 hT0
      nlinarith [abs_nonneg (a.symm.linear : E →ₗ[ℝ] E).det]

end MinimalEllipsoid

/-! ### Existence and uniqueness of the minimal circumscribed ellipsoid -/

section ExistenceAndUniqueness

/-- **Existence of affine Löwner position.** Every bounded set `K` whose convex hull has nonempty
interior in a finite-dimensional real normed space can be placed into affine Löwner position. -/
theorem exists_affineEquiv_isAffineLownerPosition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK_bdd : Bornology.IsBounded K) (hK_int : (interior (convexHull ℝ K)).Nonempty) :
    ∃ e : E ≃ᵃ[ℝ] E, IsAffineLownerPosition (e '' K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  set 𝒜 : Set ((E →L[ℝ] E) × E) := {p | MapsTo (fun x ↦ p.1 x + p.2) K (closedBall (0 : E) 1)}
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
  set B : ℝ := max R 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hp₀ : (B⁻¹ • ContinuousLinearMap.id ℝ E, (0 : E)) ∈ 𝒜 := fun x hx ↦ by
    dsimp only; rw [mem_closedBall_zero_iff, _root_.smul_apply, ContinuousLinearMap.id_apply,
      add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le)]
    exact (inv_mul_le_one₀ hB_pos).2 ((mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 1))
  have h𝒜_closed : IsClosed 𝒜 := by
    rw [show 𝒜 = ⋂ x ∈ K, {p : (E →L[ℝ] E) × E | p.1 x + p.2 ∈ closedBall (0 : E) 1} by
      ext p; simp [𝒜, MapsTo]]
    exact isClosed_biInter fun x _ ↦ isClosed_closedBall.preimage
      (((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_fst).add continuous_snd)
  obtain ⟨c, hc⟩ := hK_int; obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set r : ℝ := r' / 2 with hr_def; have hr : 0 < r := half_pos hr'
  have hball_sub : closedBall c r ⊆ convexHull ℝ K := fun y hy ↦ interior_subset <| hball <| by
    rw [mem_closedBall] at hy; rw [mem_ball]; linarith [hr_def]
  have h𝒜_sub : 𝒜 ⊆ closedBall (0 : (E →L[ℝ] E) × E) (max r⁻¹ (1 + r⁻¹ * ‖c‖)) := by
    rintro ⟨S, v⟩ hp
    let A : E →ᵃ[ℝ] E := S.toLinearMap.toAffineMap + AffineMap.const ℝ E v
    have hA (x : E) : A x = S x + v := rfl
    have hconv_maps : MapsTo (fun x ↦ S x + v) (convexHull ℝ K) (closedBall (0 : E) 1) :=
      convexHull_min (fun x hx ↦ by simpa [hA] using hp hx)
        ((convex_closedBall (0 : E) 1).affine_preimage A)
    have hc_mem := mem_closedBall_zero_iff.1 (hconv_maps (hball_sub (mem_closedBall_self hr.le)))
    have hS_norm : ‖S‖ ≤ r⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.2 hr.le) fun x hx ↦ ?_
      have hpm (s : ℝ) (hs : |s| = 1) : ‖S (c + (s * r) • x) + v‖ ≤ 1 := by
        refine mem_closedBall_zero_iff.1 (hconv_maps (hball_sub ?_))
        rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
          abs_of_nonneg hr.le, hx, mul_one]
      have h1 := hpm 1 (by norm_num); have h2 := hpm (-1) (by norm_num)
      have hsub := norm_sub_le (S (c + (1 * r) • x) + v) (S (c + (-1 * r) • x) + v)
      rw [show (S (c + (1 * r) • x) + v) - (S (c + (-1 * r) • x) + v) = (2 * r) • S x by
          simp only [one_mul, neg_mul, map_add, map_smul]; module,
        norm_smul, Real.norm_of_nonneg (by positivity)] at hsub
      rw [← one_div, le_div_iff₀ hr]; linarith
    have hv_norm : ‖v‖ ≤ 1 + r⁻¹ * ‖c‖ := by
      have hsub := norm_sub_le (S c + v) (S c); rw [add_sub_cancel_left] at hsub
      linarith [(S.le_opNorm c).trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg c))]
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨hS_norm.trans (le_max_left _ _), hv_norm.trans (le_max_right _ _)⟩
  obtain ⟨⟨T₀, v₀⟩, hT₀v₀, hmax⟩ :=
    ((isCompact_closedBall _ _).of_isClosed_subset h𝒜_closed h𝒜_sub).exists_isMaxOn ⟨_, hp₀⟩
      ((ContinuousLinearMap.continuous_det.comp continuous_fst).abs.continuousOn)
  have hpos : 0 < |T₀.det| := by
    have hle : |(B⁻¹ • ContinuousLinearMap.id ℝ E).det| ≤ |T₀.det| := hmax hp₀
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg (inv_nonneg.2 hB_pos.le) _)] at hle
    exact (pow_pos (inv_pos.2 hB_pos) _).trans_le hle
  let e : E ≃ᵃ[ℝ] E := (T₀.toContinuousLinearEquivOfDetNeZero (abs_pos.1 hpos)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ E v₀)
  have he_apply (x : E) : e x = T₀ x + v₀ := add_comm v₀ (T₀ x)
  refine ⟨e, fun _ ⟨x, hx, h⟩ ↦ h ▸ (he_apply x ▸ hT₀v₀ hx), fun S w hmaps ↦ ?_⟩
  have hcomp_mem : (S.comp T₀, S v₀ + w) ∈ 𝒜 := fun x hx ↦ by
    dsimp only; rw [ContinuousLinearMap.comp_apply, ← add_assoc, ← map_add, ← he_apply]
    exact hmaps ⟨x, hx, rfl⟩
  have hle : |(S.comp T₀).det| ≤ |T₀.det| := hmax hcomp_mem
  rw [show (S.comp T₀).det = S.det * T₀.det from LinearMap.det_comp _ _, abs_mul] at hle
  exact (mul_le_iff_le_one_left hpos).1 hle

/-- **Existence of a minimal circumscribed ellipsoid.** Every bounded set `K` whose convex hull
has nonempty interior in a finite-dimensional real normed space admits a minimal ellipsoid. -/
theorem exists_isMinimalEllipsoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_int : (interior (convexHull ℝ K)).Nonempty) : ∃ S, IsMinimalEllipsoid K S :=
  let ⟨e, he⟩ := exists_affineEquiv_isAffineLownerPosition hK_bdd hK_int
  ⟨e.symm '' closedBall (0 : E) 1, isMinimalEllipsoid_iff.2 ⟨e, he, rfl⟩⟩

/-- **Existence of a minimal circumscribed ellipsoid for compact sets with nonempty interior.** -/
theorem exists_isMinimalEllipsoid_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) : ∃ S, IsMinimalEllipsoid K S :=
  exists_isMinimalEllipsoid hK_comp.isBounded (hK_int.mono (interior_mono (subset_convexHull ℝ K)))

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_linearIsometryEquiv_comp_pos_diag (T : E ≃ₗ[ℝ] E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (μ : Fin (finrank ℝ E) → ℝ)
      (P : E →ₗ[ℝ] E) (U : E ≃ₗᵢ[ℝ] E),
      (∀ i, 0 < μ i) ∧ (∀ i, P (b i) = μ i • b i) ∧ (∀ x, T x = U (P x)) ∧
      (∏ i, μ i) = |(T : E →ₗ[ℝ] E).det| := by
  let Tₗ : E →ₗ[ℝ] E := T; let A : E →ₗ[ℝ] E := Tₗ.adjoint ∘ₗ Tₗ
  have hA_symm : A.IsSymmetric := fun x y ↦ by
    simp only [A, LinearMap.coe_comp, Function.comp_apply, Tₗ.adjoint_inner_right,
      ← Tₗ.adjoint_inner_left]
  have hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ := fun x hx ↦ by
    simp only [A, LinearMap.coe_comp, Function.comp_apply, Tₗ.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (by simpa [Tₗ] using T.injective.ne hx)
  let b := hA_symm.eigenvectorBasis rfl; let lam := hA_symm.eigenvalues rfl
  have hlam_pos : ∀ i, 0 < lam i :=
    fun i ↦ eigenvalue_pos_of_pos (hA_symm.hasEigenvalue_eigenvalues rfl i) hA_pos
  let μ : Fin (finrank ℝ E) → ℝ := fun i ↦ √(lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.2 (hlam_pos i)
  let diagOp (f : Fin (finrank ℝ E) → ℝ) : E →ₗ[ℝ] E :=
    ∑ i, f i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hdiag_b (f : Fin (finrank ℝ E) → ℝ) (j : Fin (finrank ℝ E)) :
      diagOp f (b j) = f j • b j := by
    simp only [diagOp, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [b.orthonormal.2 hij])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp [b.orthonormal.1 j]
  let P : E →ₗ[ℝ] E := diagOp μ; let Pinv : E →ₗ[ℝ] E := diagOp (fun i ↦ (μ i)⁻¹)
  have hPinv_P : Pinv ∘ₗ P = LinearMap.id :=
    b.toBasis.ext fun j ↦ by simp [P, Pinv, hdiag_b, smul_smul, (hμ_pos j).ne']
  have hP_Pinv : P ∘ₗ Pinv = LinearMap.id :=
    b.toBasis.ext fun j ↦ by simp [P, Pinv, hdiag_b, smul_smul, (hμ_pos j).ne']
  have hP_sq : P ∘ₗ P = A := b.toBasis.ext fun j ↦ by
    have hAb : A (b j) = lam j • b j := hA_symm.apply_eigenvectorBasis rfl j
    simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis,
      P, hdiag_b, map_smul, smul_smul, hAb]
    dsimp only [μ]; rw [Real.mul_self_sqrt (hlam_pos j).le]
  have hP_symm : P.IsSymmetric := LinearMap.isSymmetric_sum _ fun i _ x y ↦ by
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (b i) x]; ring
  let Umap : E →ₗ[ℝ] E := Tₗ ∘ₗ Pinv
  have hU_norm (y : E) : ‖Umap y‖ = ‖y‖ := by
    have h1 := LinearMap.congr_fun hP_Pinv y; have h2 := LinearMap.congr_fun hP_sq (Pinv y)
    have hsq : ‖Umap y‖ ^ 2 = ‖y‖ ^ 2 := by
      calc ‖Umap y‖ ^ 2 = ⟪Tₗ (Pinv y), Tₗ (Pinv y)⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; rfl
        _ = ⟪Pinv y, A (Pinv y)⟫_ℝ := by rw [← Tₗ.adjoint_inner_right]; rfl
        _ = ⟪Pinv y, P (P (Pinv y))⟫_ℝ := by rw [← h2]; rfl
        _ = ⟪P (Pinv y), P (Pinv y)⟫_ℝ := (hP_symm (Pinv y) (P (Pinv y))).symm
        _ = ‖y‖ ^ 2 := by simpa [real_inner_self_eq_norm_sq] using congrArg (fun z ↦ ⟪z, z⟫_ℝ) h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  let U : E ≃ₗᵢ[ℝ] E :=
    { LinearEquiv.ofInjectiveEndo Umap ((injective_iff_map_eq_zero Umap).2 fun y hy ↦ by
        have := hU_norm y; rw [hy, norm_zero] at this; exact norm_eq_zero.1 this.symm) with
      norm_map' := hU_norm }
  have hUP (x : E) : T x = U (P x) := by
    change Tₗ x = Tₗ (Pinv (P x)); rw [show Pinv (P x) = x from LinearMap.congr_fun hPinv_P x]
  have hP_det : P.det = ∏ i, μ i := by
    rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis P =
      Matrix.diagonal μ from by
        ext i j; by_cases hij : i = j <;> simp [hij, LinearMap.toMatrix_apply, P, hdiag_b],
      Matrix.det_diagonal]
  have hdet : ∏ i, μ i = |(T : E →ₗ[ℝ] E).det| := by
    have hTU_lin : (T : E →ₗ[ℝ] E) = (U.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ P := by ext x; exact hUP x
    rw [← hP_det, hTU_lin, LinearMap.det_comp, abs_mul,
      show ((U.toLinearEquiv : E →ₗ[ℝ] E).det) = (U.toContinuousLinearEquiv : E →L[ℝ] E).det from
        rfl, abs_det_linearIsometryEquiv U, one_mul,
      abs_of_pos (hP_det ▸ Finset.prod_pos fun i _ ↦ hμ_pos i)]
  exact ⟨b, μ, P, U, hμ_pos, fun i ↦ hdiag_b μ i, hUP, hdet⟩

private theorem abs_det_linear_eq_one_of_isAffineLownerPosition {K' : Set E}
    (he₁ : IsAffineLownerPosition K') {e₂ : E ≃ᵃ[ℝ] E} (he₂ : IsAffineLownerPosition (e₂ '' K')) :
    |(e₂.linear : E →ₗ[ℝ] E).det| = 1 := by
  have hdet_le : |(e₂.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
    simpa [ContinuousLinearMap.det] using he₁.abs_det_le_one (S := e₂.linear.toContinuousLinearMap)
      (v := e₂ 0) fun x hx ↦ by
        simpa [affineEquiv_apply_eq e₂ x] using he₂.subset_closedBall ⟨x, hx, rfl⟩
  have hinv : |(e₂.symm.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
    simpa [ContinuousLinearMap.det] using he₂.abs_det_le_one
      (S := e₂.symm.linear.toContinuousLinearMap) (v := e₂.symm 0) (by
        rintro _ ⟨x, hx, rfl⟩; dsimp only
        rw [show e₂.symm.linear.toContinuousLinearMap (e₂ x) + e₂.symm 0 = e₂.symm (e₂ x) from
          (affineEquiv_apply_eq e₂.symm (e₂ x)).symm, e₂.symm_apply_apply]
        exact he₁.subset_closedBall hx)
  have habs := congrArg abs (show (e₂.symm.linear : E →ₗ[ℝ] E).det *
      (e₂.linear : E →ₗ[ℝ] E).det = 1 by
    rw [← LinearMap.det_comp, show (e₂.symm.linear : E →ₗ[ℝ] E).comp (e₂.linear : E →ₗ[ℝ] E) =
      LinearMap.id by ext x; simp, LinearMap.det_id])
  rw [abs_mul, abs_one] at habs
  have hpos : 0 < |(e₂.linear : E →ₗ[ℝ] E).det| := abs_pos.2 e₂.linear.isUnit_det'.ne_zero
  exact le_antisymm hdet_le (by nlinarith [abs_nonneg (e₂.symm.linear : E →ₗ[ℝ] E).det])

private theorem eq_closedBall_neg_of_isAffineLownerPosition {K' S₂' : Set E}
    (he₁ : IsAffineLownerPosition K') (h₂' : IsMinimalEllipsoid K' S₂') :
    ∃ c : E, S₂' = closedBall (-c) 1 := by
  obtain ⟨e₂, he₂, hS₂'⟩ := isMinimalEllipsoid_iff.1 h₂'
  obtain ⟨b, μ, P, U, hμ_pos, hP_b, hUP, hμ_prod⟩ :=
    exists_linearIsometryEquiv_comp_pos_diag e₂.linear
  have hμ_prod_one : ∏ i, μ i = 1 :=
    hμ_prod.trans (abs_det_linear_eq_one_of_isAffineLownerPosition he₁ he₂)
  let c : E := U.symm (e₂ 0)
  have he₂_norm (x : E) : ‖e₂ x‖ = ‖P x + c‖ := by
    calc ‖e₂ x‖ = ‖U (P x + c)‖ := by
          rw [map_add, affineEquiv_apply_eq e₂ x, hUP x, U.apply_symm_apply]
      _ = ‖P x + c‖ := U.norm_map _
  let M : E →L[ℝ] E := ((1 / 2 : ℝ) • (LinearMap.id + P)).toContinuousLinearMap
  have hM_det : |M.det| ≤ 1 := by
    refine he₁.abs_det_le_one (v := (1 / 2 : ℝ) • c) fun x hx ↦ ?_
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (he₁.subset_closedBall hx)
    have h2 : ‖P x + c‖ ≤ 1 :=
      he₂_norm x ▸ mem_closedBall_zero_iff.1 (he₂.subset_closedBall ⟨x, hx, rfl⟩)
    dsimp only; rw [mem_closedBall_zero_iff, show M x + (1 / 2 : ℝ) • c =
        (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (P x + c) by
      change (1 / 2 : ℝ) • (x + P x) + (1 / 2 : ℝ) • c = _; module]
    calc ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (P x + c)‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 2 : ℝ) • (P x + c)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖P x + c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 := by linarith
  have hM_det_eq : M.det = ∏ i, ((1 + μ i) / 2) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis,
      show LinearMap.toMatrix b.toBasis b.toBasis (M : E →ₗ[ℝ] E) =
        Matrix.diagonal fun i ↦ (1 + μ i) / 2 from by
        ext i j; have hMj : (M : E →ₗ[ℝ] E) (b j) = ((1 + μ j) / 2) • b j := by
          change (1 / 2 : ℝ) • (b j + P (b j)) = ((1 + μ j) / 2) • b j; rw [hP_b j]; module
        by_cases hij : i = j <;> simp [hij, LinearMap.toMatrix_apply, hMj], Matrix.det_diagonal]
  rw [hM_det_eq, abs_of_pos (Finset.prod_pos fun i _ ↦ by linarith [hμ_pos i])] at hM_det
  have hsqrt_le (i : Fin (finrank ℝ E)) : √(μ i) ≤ (1 + μ i) / 2 := by
    have hsq : (√(μ i)) ^ 2 ≤ ((1 + μ i) / 2) ^ 2 := by
      rw [Real.sq_sqrt (hμ_pos i).le]; nlinarith [sq_nonneg (1 - μ i)]
    nlinarith [Real.sqrt_nonneg (μ i), hμ_pos i]
  have hsqrt_prod : ∏ i, √(μ i) = 1 := by
    rw [← Real.sqrt_prod Finset.univ fun i _ ↦ (hμ_pos i).le, hμ_prod_one, Real.sqrt_one]
  have hμ_eq_one : ∀ i, μ i = 1 := fun i ↦ by
    by_contra hne
    have hlt_i : √(μ i) < (1 + μ i) / 2 := lt_of_le_of_ne (hsqrt_le i) fun heq ↦ hne <| by
      have hsq := congrArg (· ^ 2) heq; rw [Real.sq_sqrt (hμ_pos i).le] at hsq
      nlinarith [sq_nonneg (μ i - 1)]
    have hprod_lt := Finset.prod_lt_prod₀ (s := Finset.univ)
      (fun j _ ↦ Real.sqrt_pos.2 (hμ_pos j)) (fun j _ ↦ hsqrt_le j) ⟨i, Finset.mem_univ i, hlt_i⟩
    linarith
  have hP_id : P = LinearMap.id := b.toBasis.ext fun i ↦ by simp [hP_b i, hμ_eq_one i]
  refine ⟨c, ?_⟩
  ext y; rw [hS₂', mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  refine ⟨?_, fun hy ↦ ⟨e₂ y, ?_, e₂.symm_apply_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [← LinearMap.id_apply (R := ℝ) (e₂.symm z), ← hP_id, ← he₂_norm, e₂.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hz
  · rw [mem_closedBall_zero_iff, he₂_norm, hP_id, LinearMap.id_apply]; exact hy

private theorem eq_zero_of_isAffineLownerPosition_subset_closedBall_neg [Nontrivial E]
    {K' : Set E} (he₁ : IsAffineLownerPosition K') {c : E} (hsub : K' ⊆ closedBall (-c) 1) :
    c = 0 := by
  by_contra hc_ne; let m : E := (1 / 2 : ℝ) • (-c)
  have hm_pos : 0 < ‖m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_neg]
    exact mul_pos (by positivity) (norm_pos_iff.2 hc_ne)
  have hK'_par : ∀ x ∈ K', ‖x - m‖ ^ 2 ≤ 1 - ‖m‖ ^ 2 := fun x hx ↦ by
    have hx1 := mem_closedBall_zero_iff.1 (he₁.subset_closedBall hx)
    have hx2 : ‖x - (-c)‖ ≤ 1 := by have hmem := hsub hx; rwa [mem_closedBall, dist_eq_norm] at hmem
    have hpar := parallelogram_law_with_norm ℝ (x - m) m
    rw [sub_add_cancel, show (x - m) - m = x - (-c) by dsimp [m]; module] at hpar
    nlinarith [norm_nonneg x, norm_nonneg (x - (-c))]
  have hcontra (k : ℝ) (hk : 1 < k) (hk_le : ∀ x ∈ K', k * ‖x - m‖ ≤ 1) : False := by
    have hdet := he₁.abs_det_le_one (S := k • ContinuousLinearMap.id ℝ E) (v := -(k • m))
      fun x hx ↦ by
        have hlin : (k • ContinuousLinearMap.id ℝ E) x + -(k • m) = k • (x - m) := by
          simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_sub]; module
        dsimp only; rw [mem_closedBall_zero_iff, hlin, norm_smul, Real.norm_of_nonneg (by linarith)]
        exact hk_le x hx
    rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one,
      abs_of_nonneg (pow_nonneg (by linarith) _)] at hdet
    exact (one_lt_pow₀ hk (finrank_pos (R := ℝ) (M := E)).ne').not_ge hdet
  rcases le_or_gt 1 ‖m‖ with hm_ge | hm_lt
  · exact hcontra 2 (by norm_num) fun x hx ↦ by
      have hsq : ‖x - m‖ ^ 2 ≤ 0 := by nlinarith [hK'_par x hx]
      have h0 : ‖x - m‖ = 0 := by nlinarith [norm_nonneg (x - m)]
      linarith
  · set r : ℝ := √(1 - ‖m‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (by nlinarith)
    have hr_lt : r < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos hm_pos]
    exact hcontra r⁻¹ ((one_lt_inv₀ hr_pos).2 hr_lt) fun x hx ↦
      (inv_mul_le_one₀ hr_pos).2 (Real.le_sqrt_of_sq_le (hK'_par x hx))

/-- **Uniqueness of the minimal circumscribed ellipsoid.** Any two minimal circumscribed ellipsoids
of a subset `K` in a finite-dimensional real inner product space coincide. -/
theorem IsMinimalEllipsoid.eq_of_isMinimalEllipsoid {K S₁ S₂ : Set E}
    (h₁ : IsMinimalEllipsoid K S₁) (h₂ : IsMinimalEllipsoid K S₂) : S₁ = S₂ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (Subsingleton.eq_univ_of_nonempty h₁.nonempty).trans
      (Subsingleton.eq_univ_of_nonempty h₂.nonempty).symm
  obtain ⟨e₁, he₁, rfl⟩ := isMinimalEllipsoid_iff.1 h₁
  let K' : Set E := e₁ '' K; let S₂' : Set E := e₁ '' S₂
  have h₂' : IsMinimalEllipsoid K' S₂' := by simpa [K', S₂'] using h₂.image_affineEquiv e₁
  obtain ⟨c, hc⟩ := eq_closedBall_neg_of_isAffineLownerPosition he₁ h₂'
  have hc0 : c = 0 :=
    eq_zero_of_isAffineLownerPosition_subset_closedBall_neg he₁ (hc ▸ h₂'.subset)
  have hball : closedBall (0 : E) 1 = S₂' := by rw [hc, hc0, neg_zero]
  calc e₁.symm '' closedBall (0 : E) 1 = e₁.symm '' S₂' := by rw [hball]
    _ = S₂ := by simp [S₂', ← image_comp]

/-- **Existence and uniqueness of the minimal circumscribed ellipsoid.** Every bounded set `K` whose
convex hull has nonempty interior in a finite-dimensional real inner product space admits a unique
minimal circumscribed ellipsoid. -/
theorem existsUnique_isMinimalEllipsoid {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_int : (interior (convexHull ℝ K)).Nonempty) : ∃! S, IsMinimalEllipsoid K S :=
  let ⟨S, hS⟩ := exists_isMinimalEllipsoid hK_bdd hK_int
  ⟨S, hS, fun _ hS' ↦ hS'.eq_of_isMinimalEllipsoid hS⟩

/-- **Existence and uniqueness of the minimal circumscribed ellipsoid for compact sets with
nonempty interior.** -/
theorem existsUnique_isMinimalEllipsoid_of_isCompact {K : Set E} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) : ∃! S, IsMinimalEllipsoid K S :=
  let ⟨S, hS⟩ := exists_isMinimalEllipsoid_of_isCompact hK_comp hK_int
  ⟨S, hS, fun _ hS' ↦ hS'.eq_of_isMinimalEllipsoid hS⟩

/-- The minimal circumscribed ellipsoid of an origin-symmetric set (`-K = K`) is itself
origin-symmetric (`-S = S`). -/
theorem IsMinimalEllipsoid.neg_eq_of_neg_eq {K S : Set E}
    (hKsym : -K = K) (hS : IsMinimalEllipsoid K S) : -S = S := by
  have hneg : IsMinimalEllipsoid (-K) (-S) := by
    simpa [image_neg_eq_neg] using
      hS.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  rw [hKsym] at hneg
  exact hneg.eq_of_isMinimalEllipsoid hS

/-- The minimal circumscribed ellipsoid of an origin-symmetric set (`-K = K`) is centered at the
origin. -/
theorem IsMinimalEllipsoid.center_eq_zero_of_neg_eq {K S : Set E}
    (hKsym : -K = K) (hS : IsMinimalEllipsoid K S) :
    IsEllipsoid.center hS.isEllipsoid = 0 := by
  have hSneg : -S = S := hS.neg_eq_of_neg_eq hKsym
  let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have himg : negIso '' S = S := by simpa [negIso, image_neg_eq_neg] using hSneg
  have hc := IsEllipsoid.center_image_affineEquiv hS.isEllipsoid
    negIso.toLinearEquiv.toAffineEquiv
  have hce : IsEllipsoid.center (hS.isEllipsoid.image_affineEquiv
      negIso.toLinearEquiv.toAffineEquiv) = IsEllipsoid.center hS.isEllipsoid :=
    IsEllipsoid.center_eq_of_eq _ _ himg
  rw [hce] at hc
  have hnegc : IsEllipsoid.center hS.isEllipsoid = -IsEllipsoid.center hS.isEllipsoid := by
    simpa [negIso] using hc
  have h2c : (2 : ℝ) • IsEllipsoid.center hS.isEllipsoid = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hnegc
  exact (smul_eq_zero.1 h2c).resolve_left two_ne_zero

/-- The minimal circumscribed ellipsoid of an origin-symmetric set (`-K = K`) is the image of
`closedBall 0 1` under a linear equivalence `A : E ≃ₗ[ℝ] E`. -/
theorem IsMinimalEllipsoid.exists_linearEquiv_of_neg_eq {K S : Set E}
    (hKsym : -K = K) (hS : IsMinimalEllipsoid K S) :
    ∃ A : E ≃ₗ[ℝ] E, S = A '' closedBall (0 : E) 1 := by
  obtain ⟨e, he⟩ := isEllipsoid_iff.1 hS.isEllipsoid
  have he0 : e 0 = 0 := by
    rw [← IsEllipsoid.center_eq_of_image_closedBall_eq hS.isEllipsoid he.symm]
    exact hS.center_eq_zero_of_neg_eq hKsym
  refine ⟨e.linear, he.trans ?_⟩
  congr 1; ext x; rw [affineEquiv_apply_eq, he0, add_zero]

end Uniqueness

end ExistenceAndUniqueness

end PaperLib.Convex
