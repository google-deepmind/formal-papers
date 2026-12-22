module

public import PaperLib.Geometry.Convex.MinimalEllipsoid.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Concentric Ellipsoid Dilations, John's Outer Contact Decomposition, and Dilation Bounds

This module develops center-homothetic dilations (`Convex.dilateEllipsoid`) about the canonical
ellipsoid center `PaperLib.Convex.IsEllipsoid.center`, outer unit-sphere contact sets
(`Convex.loewnerContactSet`), John's outer contact characterization for
`PaperLib.Convex.IsAffineLownerPosition` and `PaperLib.Convex.IsMinimalEllipsoid`, the
concentric `1 / n` and `n` dilation inclusions (strict when `2 ≤ finrank ℝ E`), and planar-cube
and one-dimensional sharpness witnesses.

## Main declarations

- **Concentric ellipsoid dilations**: `Convex.dilateEllipsoid`, `Convex.dilateEllipsoid_def`,
  `Convex.IsEllipsoid.dilateEllipsoid_eq`, `Convex.IsEllipsoid.mem_dilateEllipsoid_iff`,
  `Convex.dilateEllipsoid_one`, `Convex.IsEllipsoid.dilateEllipsoid_eq_image`,
  `Convex.dilateEllipsoid_closedBall_one`, `Convex.dilateEllipsoid_closedBall`,
  `Convex.IsEllipsoid.dilateEllipsoid`, `Convex.IsEllipsoid.center_dilateEllipsoid`,
  `Convex.IsEllipsoid.dilateEllipsoid_image_affineEquiv`, `Convex.IsEllipsoid.dilateEllipsoid_mono`.
- **Contact characterization**: `Convex.loewnerContactSet`, `Convex.loewnerContactSet_def`,
  `Convex.mem_loewnerContactSet_iff`, `Convex.isCompact_loewnerContactSet`,
  `Convex.loewnerContactSet_eq_frontier_inter`,
  `Convex.IsAffineLownerPosition.exists_contact_inner_apply_add_nonneg`,
  `Convex.IsAffineLownerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero`,
  `Convex.IsAffineLownerPosition.loewnerContactSet_nonempty`,
  `Convex.isAffineLownerPosition_and_eq_closedBall_one_of_exists_contact`,
  `Convex.isAffineLownerPosition_of_exists_contact`,
  `Convex.IsMinimalEllipsoid.eq_closedBall_one_of_exists_contact`,
  `Convex.isMinimalEllipsoid_closedBall_one_iff_exists_contact`.
- **Dilation bounds & sharpness witnesses**:
  `Convex.IsAffineLownerPosition.closedBall_inv_finrank_subset`,
  `Convex.IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_subset`,
  `Convex.IsJohnEllipsoid.subset_dilateEllipsoid_finrank`,
  `Convex.IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_ssubset`,
  `Convex.IsJohnEllipsoid.ssubset_dilateEllipsoid_finrank`,
  `Convex.isMinimalEllipsoid_symmUnitCube_two`,
  `Convex.dilateEllipsoid_inv_finrank_closedBall_euclideanSpace_one`,
  `Convex.dilateEllipsoid_finrank_closedBall_euclideanSpace_one`.

## References

* Raziel Gartsman, Nati Linial, *On the L\"owner-John Ellipsoids of the Metric Polytope*,
  arXiv:2305.02113 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

open PaperLib.Convex

/-! ### Concentric homothetic dilation (`dilateEllipsoid`) -/

section EllipsoidDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def affineEquivOfLinearEquivAdd (T : E ≃ₗ[ℝ] E) (c : E) : E ≃ᵃ[ℝ] E :=
  T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)

private theorem affineEquivOfLinearEquivAdd_apply (T : E ≃ₗ[ℝ] E) (c x : E) :
    affineEquivOfLinearEquivAdd T c x = T x + c := add_comm c (T x)

private theorem affineEquiv_apply_eq (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd 0 x

private noncomputable def homothetyAddEquiv (c : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 r hr)).trans (AffineEquiv.constVAdd ℝ E c)

private theorem homothetyAddEquiv_apply (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    homothetyAddEquiv c hr x = r • x + c := by
  simp only [homothetyAddEquiv, AffineEquiv.trans_apply,
    AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
    vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, AffineEquiv.constVAdd_apply, Units.val_mk0]
  exact add_comm c (r • x)

private theorem homothetyAddEquiv_image_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    homothetyAddEquiv c hr.ne' '' closedBall (0 : E) 1 = closedBall c r := by
  ext y; simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero, homothetyAddEquiv_apply]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨r⁻¹ • (y - c), ?_, ?_⟩⟩
  · rw [← hxy, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]; exact hy
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- Homothetic dilation of `S` by factor `r` about its canonical center
`PaperLib.Convex.IsEllipsoid.center hS` when `S` is an affine ellipsoid (and about `0`
otherwise). -/
noncomputable def dilateEllipsoid (r : ℝ) (S : Set E) : Set E := by
  classical exact
    if h : IsEllipsoid S then
      AffineMap.homothety (PaperLib.Convex.IsEllipsoid.center h) r '' S
    else AffineMap.homothety (0 : E) r '' S

/-- Definitional unfolding of `Convex.dilateEllipsoid`. -/
theorem dilateEllipsoid_def (r : ℝ) (S : Set E) :
    dilateEllipsoid r S = @dite (Set E) (IsEllipsoid S) (Classical.propDecidable _)
      (fun h ↦ AffineMap.homothety (PaperLib.Convex.IsEllipsoid.center h) r '' S)
      (fun _ ↦ AffineMap.homothety (0 : E) r '' S) := by rfl

/-- For an affine ellipsoid `S`, `dilateEllipsoid r S` is homothety about
`PaperLib.Convex.IsEllipsoid.center hS`. -/
theorem IsEllipsoid.dilateEllipsoid_eq {S : Set E} (hS : IsEllipsoid S) (r : ℝ) :
    Convex.dilateEllipsoid r S =
      AffineMap.homothety (PaperLib.Convex.IsEllipsoid.center hS) r '' S := by
  rw [dilateEllipsoid_def, dite_eq_left_of_eq_true (eq_true hS)]

/-- Membership characterization for `Convex.dilateEllipsoid` on an affine ellipsoid. -/
@[grind =]
theorem IsEllipsoid.mem_dilateEllipsoid_iff {S : Set E} (hS : IsEllipsoid S) {r : ℝ} {y : E} :
    y ∈ Convex.dilateEllipsoid r S ↔
      ∃ x ∈ S, r • (x - PaperLib.Convex.IsEllipsoid.center hS) +
        PaperLib.Convex.IsEllipsoid.center hS = y := by
  simp [hS.dilateEllipsoid_eq, AffineMap.homothety_apply]

/-- Dilating by `1` leaves any set unchanged. -/
@[simp]
theorem dilateEllipsoid_one (S : Set E) : dilateEllipsoid 1 S = S := by
  rw [dilateEllipsoid_def]; split_ifs <;> simp

/-- Explicit image formula for `dilateEllipsoid r S` when `S = (fun x ↦ A x + c) '' closedBall 0 1`.
-/
theorem IsEllipsoid.dilateEllipsoid_eq_image {S : Set E} {A : E ≃ₗ[ℝ] E} {c : E} (r : ℝ)
    (hS : S = (fun x ↦ A x + c) '' closedBall (0 : E) 1) :
    dilateEllipsoid r S = (fun x ↦ r • A x + c) '' closedBall (0 : E) 1 := by
  have hS' : S = affineEquivOfLinearEquivAdd A c '' closedBall (0 : E) 1 := by
    rw [hS]; congr 1; funext x; exact (affineEquivOfLinearEquivAdd_apply A c x).symm
  have hEll : IsEllipsoid S := isEllipsoid_iff.2 ⟨affineEquivOfLinearEquivAdd A c, hS'⟩
  have hc : PaperLib.Convex.IsEllipsoid.center hEll = c := by
    simpa [affineEquivOfLinearEquivAdd_apply] using
      PaperLib.Convex.IsEllipsoid.center_eq_of_image_closedBall_eq hEll hS'.symm
  rw [hEll.dilateEllipsoid_eq, hc, hS, ← image_comp]
  congr 1; funext x; simp [AffineMap.homothety_apply]

/-- Dilating `closedBall 0 1` by `r > 0` gives `closedBall 0 r`. -/
theorem dilateEllipsoid_closedBall_one {r : ℝ} (hr : 0 < r) :
    dilateEllipsoid r (closedBall (0 : E) 1) = closedBall (0 : E) r := by
  have h1 : closedBall (0 : E) 1 =
      (fun x ↦ (LinearEquiv.refl ℝ E) x + (0 : E)) '' closedBall (0 : E) 1 := by simp
  rw [IsEllipsoid.dilateEllipsoid_eq_image r h1, ← homothetyAddEquiv_image_closedBall 0 hr]
  congr 1; funext x; simp [homothetyAddEquiv_apply]

/-- Dilating `closedBall c R` (`R > 0`) by `r > 0` gives `closedBall c (r * R)`. -/
theorem dilateEllipsoid_closedBall (c : E) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    dilateEllipsoid r (closedBall c R) = closedBall c (r * R) := by
  have hEll : IsEllipsoid (closedBall c R) := isEllipsoid_closedBall c hR
  ext y
  rw [hEll.mem_dilateEllipsoid_iff, PaperLib.Convex.IsEllipsoid.center_closedBall c hR]
  simp only [mem_closedBall, dist_eq_norm]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨r⁻¹ • (y - c) + c, ?_, ?_⟩⟩
  · rw [← hxy, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_le_iff₀ hr]; exact hy
  · rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- Nonzero homothetic dilation about the center preserves affine ellipsoids. -/
theorem IsEllipsoid.dilateEllipsoid {S : Set E} (hS : IsEllipsoid S) {r : ℝ} (hr : r ≠ 0) :
    IsEllipsoid (Convex.dilateEllipsoid r S) := by
  let f : E ≃ᵃ[ℝ] E := AffineEquiv.homothetyUnitsMulHom
    (PaperLib.Convex.IsEllipsoid.center hS) (Units.mk0 r hr)
  rw [show Convex.dilateEllipsoid r S = f '' S by ext y; simp [hS.dilateEllipsoid_eq r, f]]
  exact hS.image_affineEquiv f

/-- Nonzero homothetic dilation about the center preserves the canonical ellipsoid center. -/
theorem IsEllipsoid.center_dilateEllipsoid {S : Set E} (hS : IsEllipsoid S) {r : ℝ}
    (hr : r ≠ 0) :
    PaperLib.Convex.IsEllipsoid.center (hS.dilateEllipsoid hr) =
      PaperLib.Convex.IsEllipsoid.center hS := by
  let f : E ≃ᵃ[ℝ] E := AffineEquiv.homothetyUnitsMulHom
    (PaperLib.Convex.IsEllipsoid.center hS) (Units.mk0 r hr)
  have hfd : Convex.dilateEllipsoid r S = f '' S := by ext y; simp [hS.dilateEllipsoid_eq r, f]
  rw [PaperLib.Convex.IsEllipsoid.center_eq_of_eq (hS.dilateEllipsoid hr)
      (hS.image_affineEquiv f) hfd,
    PaperLib.Convex.IsEllipsoid.center_image_affineEquiv hS f]
  simp [f]

/-- Homothetic ellipsoid dilation commutes with every affine equivalence. -/
theorem IsEllipsoid.dilateEllipsoid_image_affineEquiv {S : Set E} (hS : IsEllipsoid S)
    (f : E ≃ᵃ[ℝ] E) (r : ℝ) :
    Convex.dilateEllipsoid r (f '' S) = f '' Convex.dilateEllipsoid r S := by
  rw [(hS.image_affineEquiv f).dilateEllipsoid_eq r, hS.dilateEllipsoid_eq r,
    PaperLib.Convex.IsEllipsoid.center_image_affineEquiv hS f, ← image_comp, ← image_comp]
  congr 1; funext x
  simp only [Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  rw [affineEquiv_apply_eq f (r • (x - PaperLib.Convex.IsEllipsoid.center hS) +
        PaperLib.Convex.IsEllipsoid.center hS),
    affineEquiv_apply_eq f x,
    affineEquiv_apply_eq f (PaperLib.Convex.IsEllipsoid.center hS),
    map_add f.linear, map_smul f.linear, map_sub f.linear]
  module

/-- Center-homothetic dilation of an ellipsoid is monotone in the scale factor for `0 ≤ r₁ ≤ r₂`. -/
theorem IsEllipsoid.dilateEllipsoid_mono {S : Set E} (hS : IsEllipsoid S) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    Convex.dilateEllipsoid r₁ S ⊆ Convex.dilateEllipsoid r₂ S := by
  obtain ⟨A, c, hA⟩ := isEllipsoid_iff_exists_linearEquiv_add.1 hS
  rw [IsEllipsoid.dilateEllipsoid_eq_image r₁ hA, IsEllipsoid.dilateEllipsoid_eq_image r₂ hA]
  rcases eq_or_lt_of_le (hr₁.trans hle) with rfl | hr₂
  · obtain rfl : r₁ = 0 := le_antisymm hle hr₁; exact Subset.rfl
  · rintro _ ⟨x, hx, rfl⟩; refine ⟨(r₁ / r₂) • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hr₂.le)]
      nlinarith [norm_nonneg x, (div_le_one hr₂).2 hle]
    · dsimp only; rw [map_smul, smul_smul, mul_div_cancel₀ r₁ hr₂.ne']

end EllipsoidDilation

/-! ### John's outer contact characterization -/

section LoewnerContactSet

variable {E : Type*} [NormedAddCommGroup E]

/-- The outer Löwner contact set `K ∩ sphere 0 1` of `K` with the unit sphere. -/
def loewnerContactSet (K : Set E) : Set E := K ∩ sphere (0 : E) 1

/-- Definitional unfolding of `Convex.loewnerContactSet`. -/
theorem loewnerContactSet_def (K : Set E) : loewnerContactSet K = K ∩ sphere (0 : E) 1 := by rfl

/-- Membership characterization for `Convex.loewnerContactSet`. -/
@[simp, grind =]
theorem mem_loewnerContactSet_iff {K : Set E} {u : E} :
    u ∈ loewnerContactSet K ↔ u ∈ K ∧ ‖u‖ = 1 := by simp [loewnerContactSet_def]

/-- `loewnerContactSet K` is compact in finite dimension whenever `K` is closed. -/
theorem isCompact_loewnerContactSet [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsClosed K) : IsCompact (loewnerContactSet K) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact (isCompact_sphere (0 : E) 1).inter_left hK

/-- For closed `K ⊆ closedBall 0 1` in a real normed space, `loewnerContactSet K` equals
`frontier K ∩ frontier (closedBall 0 1)`. -/
theorem loewnerContactSet_eq_frontier_inter [NormedSpace ℝ E] {K : Set E}
    (hK : IsClosed K) (hsub : K ⊆ closedBall (0 : E) 1) :
    loewnerContactSet K = frontier K ∩ frontier (closedBall (0 : E) 1) := by
  rw [loewnerContactSet_def, frontier_closedBall (0 : E) one_ne_zero, hK.frontier_eq]
  ext x; simp only [mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_sdiff]
  refine ⟨fun ⟨hxK, hx1⟩ ↦ ⟨⟨hxK, fun hx_int ↦ ?_⟩, hx1⟩, fun ⟨⟨hxK, _⟩, hx1⟩ ↦ ⟨hxK, hx1⟩⟩
  have hball : x ∈ ball (0 : E) 1 := by
    rw [← interior_closedBall (0 : E) one_ne_zero]; exact interior_mono hsub hx_int
  exact (mem_ball_zero_iff.1 hball).ne hx1

end LoewnerContactSet

section LoewnerDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **First-order optimality of affine Löwner position.** For compact `K` in affine Löwner position,
every `H : E →L[ℝ] E` with `0 ≤ trace H` and `v : E` satisfies `0 ≤ ⟪u, H u⟫ + ⟪v, u⟫` at some
`u ∈ loewnerContactSet K`. -/
theorem IsAffineLownerPosition.exists_contact_inner_apply_add_nonneg [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLownerPosition K)
    (H : E →L[ℝ] E) (hH : 0 ≤ LinearMap.trace ℝ E H) (v : E) :
    ∃ u ∈ loewnerContactSet K, 0 ≤ ⟪u, H u⟫_ℝ + ⟪v, u⟫_ℝ := by
  by_contra! hneg
  have hC_comp : IsCompact (loewnerContactSet K) := isCompact_loewnerContactSet hK_comp.isClosed
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ loewnerContactSet K,
      ⟪u, H u⟫_ℝ + ⟪v, u⟫_ℝ < -2 * ε := by
    rcases (loewnerContactSet K).eq_empty_or_nonempty with hC₀ | hCne
    · exact ⟨1, one_pos, fun u hu ↦ by simp [hC₀] at hu⟩
    · obtain ⟨u₀, hu₀, hmax⟩ := hC_comp.exists_isMaxOn hCne
        (by fun_prop : Continuous fun x : E ↦ ⟪x, H x⟫_ℝ + ⟪v, x⟫_ℝ).continuousOn
      exact ⟨-(⟪u₀, H u₀⟫_ℝ + ⟪v, u₀⟫_ℝ) / 4, by linarith [hneg u₀ hu₀],
        fun u hu ↦ by have : _ ≤ _ := hmax hu; linarith [hneg u₀ hu₀]⟩
  let H₁ : E →L[ℝ] E := H + ε • ContinuousLinearMap.id ℝ E
  set φ : E → ℝ := fun x ↦ ⟪x, H₁ x⟫_ℝ + ⟪v, x⟫_ℝ
  have hφ_C (u : E) (hu : u ∈ loewnerContactSet K) : φ u < -ε := by
    have hu1 : ‖u‖ = 1 := (mem_loewnerContactSet_iff.1 hu).2
    have hexp : φ u = ⟪u, H u⟫_ℝ + ⟪v, u⟫_ℝ + ε := by
      simp only [φ, H₁, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1]; ring
    linarith [hεC u hu]
  have htr_pos : 0 < LinearMap.trace ℝ E H₁ := by
    have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E))
    have htr : LinearMap.trace ℝ E H₁ = LinearMap.trace ℝ E H + ε * finrank ℝ E := by
      change LinearMap.trace ℝ E ((H : E →ₗ[ℝ] E) + ε • LinearMap.id) = _
      rw [map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
    nlinarith
  set B : Set E := K ∩ {x : E | -(ε / 2) ≤ φ x}
  have hB_comp : IsCompact B :=
    hK_comp.inter_right (isClosed_le continuous_const (by fun_prop : Continuous φ))
  obtain ⟨r, hr, hrB⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, ‖x‖ ≤ 1 - r := by
    rcases B.eq_empty_or_nonempty with hB₀ | hBne
    · exact ⟨1 / 2, by positivity, fun x hx ↦ by simp [hB₀] at hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hB_comp.exists_isMaxOn hBne continuous_norm.continuousOn
      have hlt1 : ‖x₀‖ < 1 := lt_of_le_of_ne
        (mem_closedBall_zero_iff.1 (hK.subset_closedBall hx₀.1)) fun heq ↦ by
          have : -(ε / 2) ≤ φ x₀ := hx₀.2
          linarith [hφ_C x₀ (mem_loewnerContactSet_iff.2 ⟨hx₀.1, heq⟩)]
      exact ⟨1 - ‖x₀‖, by linarith, fun x hx ↦ by have : ‖x‖ ≤ ‖x₀‖ := hmax hx; linarith⟩
  obtain ⟨P, hP⟩ := ContinuousLinearMap.exists_le_norm_det_id_sub_smul (-H₁)
  set M : ℝ := ‖H₁‖ + ‖v‖
  have hsmall (A L : ℝ) (hL : 0 < L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * A < L :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul A)).eventually (gt_mem_nhds hL))
  obtain ⟨δ, ⟨⟨⟨hδ₁, hδ₂⟩, hδ₃⟩, hδ₄⟩, hδ⟩ :=
    (((hsmall 1 1 one_pos).and (hsmall M r hr)).and (hsmall (M ^ 2) ε hε)).and
      (hsmall P (LinearMap.trace ℝ E H₁) htr_pos) |>.and self_mem_nhdsWithin |>.exists
  replace hδ₁ : δ < 1 := by simpa using hδ₁
  have hmaps : MapsTo (fun x ↦ (ContinuousLinearMap.id ℝ E + δ • H₁) x + δ • v)
      K (closedBall (0 : E) 1) := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK.subset_closedBall hx)
    have hMx : ‖H₁ x + v‖ ≤ M := (norm_add_le _ _).trans <| by
      dsimp only [M]; linarith [H₁.le_opNorm x, mul_le_of_le_one_right (norm_nonneg H₁) hx1]
    rw [mem_closedBall_zero_iff]
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply]
    rw [show x + δ • H₁ x + δ • v = x + δ • (H₁ x + v) by rw [smul_add, add_assoc]]
    by_cases hcase : -(ε / 2) ≤ φ x
    · have htri : ‖x + δ • (H₁ x + v)‖ ≤ ‖x‖ + δ * M := (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg hδ.le]; gcongr
      linarith [hrB x ⟨hx, hcase⟩]
    · push Not at hcase
      have hsq : ‖x + δ • (H₁ x + v)‖ ^ 2 ≤ 1 := by
        rw [norm_add_sq_real, inner_smul_right, inner_add_right, real_inner_comm v x,
          norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
        have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hM_sq : δ ^ 2 * ‖H₁ x + v‖ ^ 2 ≤ δ ^ 2 * M ^ 2 := by gcongr
        have hφx : ⟪x, H₁ x⟫_ℝ + ⟪v, x⟫_ℝ < -(ε / 2) := hcase
        nlinarith [mul_lt_mul_of_pos_left hδ₃ hδ, mul_lt_mul_of_pos_left hφx hδ]
      nlinarith [norm_nonneg (x + δ • (H₁ x + v))]
  have hdet := hK.abs_det_le_one hmaps
  have hraw : 1 - δ * LinearMap.trace ℝ E (-H₁) - P * δ ^ 2 ≤
      |(ContinuousLinearMap.id ℝ E - δ • (-H₁)).det| := by
    simpa [RCLike.re_to_real] using hP δ ⟨hδ.le, hδ₁.le⟩
  rw [show LinearMap.trace ℝ E (-H₁) = -LinearMap.trace ℝ E H₁ from
      map_neg (LinearMap.trace ℝ E) (H₁ : E →ₗ[ℝ] E),
    show ContinuousLinearMap.id ℝ E - δ • (-H₁) = ContinuousLinearMap.id ℝ E + δ • H₁ by
      simp [sub_neg_eq_add]] at hraw
  nlinarith [mul_lt_mul_of_pos_left hδ₄ hδ]

private theorem inv_finrank_smul_zero_mem_convexHull_loewner [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLownerPosition K)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ((finrank ℝ E : ℝ)⁻¹ • (fun p : ι × ι ↦ ⟪b p.1, b p.2⟫_ℝ), (0 : E)) ∈
      convexHull ℝ ((fun u : E ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)) ''
        loewnerContactSet K) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set n := finrank ℝ E
  set M : E → (ι × ι → ℝ) × E := fun u ↦ (fun p : ι × ι ↦ ⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ, u)
  set I₀ : ι × ι → ℝ := fun p ↦ ⟪b p.1, b p.2⟫_ℝ
  have hQ : IsCompact (convexHull ℝ (M '' loewnerContactSet K)) :=
    ((isCompact_loewnerContactSet hK_comp.isClosed).image (by fun_prop : Continuous M)).convexHull
  by_contra hx
  obtain ⟨f, t, hft, hfQ⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ.isClosed hx
  set f₁ : (ι × ι → ℝ) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (ι × ι → ℝ) E)
  set f₂ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ (ι × ι → ℝ) E)
  have hf_split (A : ι × ι → ℝ) (y : E) : f (A, y) = f₁ A + f₂ y := by
    conv_lhs => rw [show (A, y) = (A, 0) + (0, y) by simp]
    rw [map_add]; rfl
  set e : ι × ι → ι × ι → ℝ := fun p q ↦ if p = q then 1 else 0
  have hf₁ (A : ι × ι → ℝ) : f₁ A = ∑ p, A p * f₁ (e p) := by
    simpa [smul_eq_mul] using (f₁ : (ι × ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ A
  set v₀ : E := (InnerProductSpace.toDual ℝ E).symm f₂
  have hf₂ (y : E) : f₂ y = ⟪v₀, y⟫_ℝ := by
    change f₂ y = (InnerProductSpace.toDual ℝ E) v₀ y; simp [v₀]
  let H : E →L[ℝ] E :=
    t • ContinuousLinearMap.id ℝ E - ∑ p, f₁ (e p) • rankOne ℝ (b p.2) (b p.1)
  have hHu (u : E) (hu : ‖u‖ = 1) : ⟪u, H u⟫_ℝ + ⟪-v₀, u⟫_ℝ = t - f (M u) := by
    rw [hf_split, hf₁, hf₂]
    simp only [H, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      _root_.sum_apply, rankOne_apply, inner_sub_right, inner_smul_right, inner_sum,
      inner_neg_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [show ∑ p : ι × ι, f₁ (e p) * (⟪b p.1, u⟫_ℝ * ⟪u, b p.2⟫_ℝ) =
        ∑ p : ι × ι, (M u).1 p * f₁ (e p) from Finset.sum_congr rfl fun p _ ↦ by dsimp [M]; ring]
    ring
  have htr : LinearMap.trace ℝ E H = t * n - f₁ I₀ := by
    have hθ : LinearMap.trace ℝ E H =
        ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) H := rfl
    rw [hf₁ I₀, hθ]; simp [H, trace_rankOne, I₀, n, mul_comm]
  have hfI : f ((n : ℝ)⁻¹ • I₀, (0 : E)) = (n : ℝ)⁻¹ * f₁ I₀ := by
    rw [hf_split, map_smul, smul_eq_mul, map_zero, add_zero]
  rw [hfI, inv_mul_lt_iff₀ (Nat.cast_pos.2 (finrank_pos (R := ℝ) (M := E)))] at hft
  obtain ⟨u, hu, hnonneg⟩ :=
    IsAffineLownerPosition.exists_contact_inner_apply_add_nonneg
      hK_comp hK H (by linarith) (-v₀)
  linarith [hfQ (M u) (subset_convexHull ℝ _ ⟨u, hu, rfl⟩),
    hHu u (mem_loewnerContactSet_iff.1 hu).2]

/-- **John's outer contact decomposition (forward direction).** If a compact set `K` is in affine
Löwner position in `E`, there exist `m ≥ finrank ℝ E` contact points `u i ∈ loewnerContactSet K`
and positive weights `lam i > 0` with `∑ i, lam i • u i = 0`,
`∑ i, lam i • rankOne ℝ (u i) (u i) = id`, and `∑ i, lam i = finrank ℝ E`. -/
theorem IsAffineLownerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLownerPosition K) :
    ∃ (m : ℕ) (u : Fin m → E) (lam : Fin m → ℝ),
      finrank ℝ E ≤ m ∧ (∀ i, u i ∈ loewnerContactSet K) ∧ (∀ i, 0 < lam i) ∧
      ∑ i, lam i • u i = 0 ∧
      ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E ∧
      ∑ i, lam i = finrank ℝ E := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ⟨0, Fin.elim0, Fin.elim0, by simp [finrank_zero_of_subsingleton],
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by ext x; exact Subsingleton.elim _ _,
      by simp [finrank_zero_of_subsingleton]⟩
  set n := finrank ℝ E; have hn : 0 < n := finrank_pos; let b := stdOrthonormalBasis ℝ E
  obtain ⟨ι, _, z, w, hzs, -, hw₀, hw₁, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (inv_finrank_smul_zero_mem_convexHull_loewner hK_comp hK b)
  choose u hu hMu using fun i ↦ hzs (mem_range_self i)
  let σ := Fintype.equivFin ι
  let u' : Fin (Fintype.card ι) → E := u ∘ σ.symm
  let lam : Fin (Fintype.card ι) → ℝ := fun j ↦ n * w (σ.symm j)
  have hid : ∑ j, lam j • rankOne ℝ (u' j) (u' j) = ContinuousLinearMap.id ℝ E := by
    simp only [u', lam, Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • rankOne ℝ (u i) (u i))]
    apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k ↦ ext_inner_left_basis b.toBasis fun j ↦ ?_
    have hjk := congrFun (congrArg Prod.fst hwz) (j, k)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hMu] at hjk
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_sum, inner_smul_right]
    calc ∑ i, (n : ℝ) * w i * (⟪u i, b k⟫_ℝ * ⟪b j, u i⟫_ℝ)
        = n * ∑ i, w i * (⟪b j, u i⟫_ℝ * ⟪u i, b k⟫_ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪b j, b k⟫_ℝ := by rw [hjk, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  have hcard : n ≤ Fintype.card ι := by
    have hspan : Submodule.span ℝ (↑(Finset.univ.image u') : Set E) = ⊤ := top_unique fun x _ ↦ by
      have hx := DFunLike.congr_fun hid x
      simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply,
        ContinuousLinearMap.id_apply] at hx
      rw [← hx]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <|
        Submodule.smul_mem _ _ <| Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_univ j)))
    have hfin : finrank ℝ (Submodule.span ℝ (↑(Finset.univ.image u') : Set E)) ≤ Fintype.card ι :=
      ((finrank_span_le_card (↑(Finset.univ.image u') : Set E)).trans (by simp)).trans
        ((Finset.card_image_le (f := u') (s := Finset.univ)).trans (by simp))
    rwa [hspan, finrank_top] at hfin
  refine ⟨Fintype.card ι, u', lam, hcard, fun j ↦ hu (σ.symm j),
    fun j ↦ mul_pos (Nat.cast_pos.2 hn) (hw₀ (σ.symm j)), ?_, hid, ?_⟩
  · simp only [u', lam, Function.comp_apply]
    rw [σ.symm.sum_comp (fun i ↦ ((n : ℝ) * w i) • u i)]
    have hsnd := congrArg Prod.snd hwz; simp only [Prod.snd_sum, Prod.smul_snd, ← hMu] at hsnd
    calc ∑ i, ((n : ℝ) * w i) • u i = (n : ℝ) • ∑ i, w i • u i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = 0 := by rw [hsnd, smul_zero]
  · simp only [lam]; rw [σ.symm.sum_comp (fun i ↦ (n : ℝ) * w i), ← Finset.mul_sum, hw₁, mul_one]

/-- Every compact set in affine Löwner position in a nontrivial space meets the unit sphere. -/
theorem IsAffineLownerPosition.loewnerContactSet_nonempty [Nontrivial E] {K : Set E}
    (hK_comp : IsCompact K) (hK : IsAffineLownerPosition K) :
    (loewnerContactSet K).Nonempty :=
  let ⟨u, hu, _⟩ :=
    IsAffineLownerPosition.exists_contact_inner_apply_add_nonneg hK_comp hK 0 (by simp) 0
  ⟨u, hu⟩

private theorem abs_det_eq_one_of_mul_eq_one {a b : ℝ} (hab : a * b = 1) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) : |a| = 1 := by
  have h := congrArg abs hab; rw [abs_mul, abs_one] at h; nlinarith [abs_nonneg a, abs_nonneg b]

/-- **John's outer contact optimality and uniqueness (backward direction).** If
`K ⊆ closedBall 0 1` admits unit contact vectors `u i ∈ K` and positive weights `lam i > 0` with
`∑ i, lam i • u i = 0` and `∑ i, lam i • rankOne ℝ (u i) (u i) = id`, then `K` is in affine Löwner
position and `closedBall 0 1` is the unique minimal ellipsoid of `K`. -/
theorem isAffineLownerPosition_and_eq_closedBall_one_of_exists_contact {K : Set E}
    (hsub : K ⊆ closedBall (0 : E) 1) {m : ℕ} {u : Fin m → E} {lam : Fin m → ℝ}
    (huK : ∀ i, u i ∈ K) (hu_norm : ∀ i, ‖u i‖ = 1) (hlam_pos : ∀ i, 0 < lam i)
    (hsum_zero : ∑ i, lam i • u i = 0)
    (hid : ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E) :
    IsAffineLownerPosition K ∧ ∀ S, IsMinimalEllipsoid K S → S = closedBall (0 : E) 1 := by
  have hlam_sum : ∑ i, lam i = finrank ℝ E := by
    have htr := congrArg (fun L : E →L[ℝ] E ↦
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) L) hid
    rw [map_sum] at htr
    simpa [ContinuousLinearMap.toLinearMap_smul, trace_rankOne, real_inner_self_eq_norm_sq,
      hu_norm] using htr
  have hnorm_sq_id (y : E) : ‖y‖ ^ 2 = ∑ i, lam i * ⟪u i, y⟫_ℝ ^ 2 := by
    have hy := congrArg (fun L : E →L[ℝ] E ↦ ⟪y, L y⟫_ℝ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, real_inner_self_eq_norm_sq] at hy
    rw [← hy]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm y (u i)]; ring
  have hstep (T : E →L[ℝ] E) (v : E)
      (hmaps : MapsTo (fun x ↦ T x + v) K (closedBall (0 : E) 1)) :
      |T.det| ≤ 1 ∧ (|T.det| = 1 → v = 0 ∧ ∀ x, ‖T x‖ = ‖x‖) := by
    let Tₗ : E →ₗ[ℝ] E := T; let A : E →ₗ[ℝ] E := Tₗ ∘ₗ Tₗ.adjoint
    have hA_symm : A.IsSymmetric := fun x y ↦ by
      simp only [A, LinearMap.coe_comp, Function.comp_apply]
      rw [← Tₗ.adjoint_inner_right, Tₗ.adjoint_inner_left]
    let b := hA_symm.eigenvectorBasis rfl; let ν := hA_symm.eigenvalues rfl
    have hAb (j : Fin (finrank ℝ E)) : A (b j) = ν j • b j := hA_symm.apply_eigenvectorBasis rfl j
    have hν_eq (j : Fin (finrank ℝ E)) : ν j = ‖Tₗ.adjoint (b j)‖ ^ 2 := by
      have hip : ⟪b j, A (b j)⟫_ℝ = ν j := by
        rw [hAb j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
          mul_one]
      rw [← hip, show A (b j) = Tₗ (Tₗ.adjoint (b j)) from rfl, ← Tₗ.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
    have hν_nonneg (j : Fin (finrank ℝ E)) : 0 ≤ ν j := by rw [hν_eq j]; positivity
    have hA_det : ∏ j, ν j = |T.det| ^ 2 := by
      have hA_mat : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal ν := by
        ext j k; by_cases hjk : j = k
        · subst hjk; simp [LinearMap.toMatrix_apply, hAb j]
        · simp [hjk, LinearMap.toMatrix_apply, hAb k]
      have hadj_mat : LinearMap.toMatrix b.toBasis b.toBasis Tₗ.adjoint =
          (LinearMap.toMatrix b.toBasis b.toBasis Tₗ).transpose := by
        ext j k
        have hrepr (w : E) (r : Fin (finrank ℝ E)) : b.toBasis.repr w r = ⟪b r, w⟫_ℝ := by
          change (b.repr w).ofLp r = ⟪b r, w⟫_ℝ; rw [b.repr_apply_apply]
        simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, Matrix.transpose_apply,
          hrepr, Tₗ.adjoint_inner_right, real_inner_comm]
      calc ∏ j, ν j = (Matrix.diagonal ν).det := Matrix.det_diagonal.symm
        _ = A.det := by rw [← hA_mat, LinearMap.det_toMatrix]
        _ = Tₗ.det * Tₗ.adjoint.det := LinearMap.det_comp _ _
        _ = |T.det| ^ 2 := by
            rw [← LinearMap.det_toMatrix b.toBasis Tₗ.adjoint, hadj_mat, Matrix.det_transpose,
              LinearMap.det_toMatrix, sq_abs]; ring
    have hsum_le : (∑ j, ν j) + (finrank ℝ E : ℝ) * ‖v‖ ^ 2 ≤ finrank ℝ E := by
      have hparseval (x : E) : ‖x‖ ^ 2 = ∑ j, ⟪x, b j⟫_ℝ ^ 2 := by
        have hp := b.sum_inner_mul_inner x x; rw [real_inner_self_eq_norm_sq] at hp; rw [← hp]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j) x, sq]
      have htr_T : ∑ j, ν j = ∑ i, lam i * ‖T (u i)‖ ^ 2 := by
        calc ∑ j, ν j = ∑ j, ‖Tₗ.adjoint (b j)‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ hν_eq j
          _ = ∑ j, ∑ i, lam i * ⟪T (u i), b j⟫_ℝ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
              rw [hnorm_sq_id]; exact Finset.sum_congr rfl fun i _ ↦ by
                rw [Tₗ.adjoint_inner_right]; rfl
          _ = ∑ i, lam i * ‖T (u i)‖ ^ 2 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
                rw [← Finset.mul_sum, ← hparseval (T (u i))]
      have hcross : ∑ i, lam i * (2 * ⟪T (u i), v⟫_ℝ) = 0 := by
        have hip := congrArg (fun z ↦ 2 * ⟪z, v⟫_ℝ) (show T (∑ i, lam i • u i) = 0 by
          rw [hsum_zero, map_zero])
        rw [map_sum, sum_inner, Finset.mul_sum, inner_zero_left, mul_zero] at hip; rw [← hip]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, inner_smul_left, RCLike.conj_to_real]; ring
      have hexp : (∑ j, ν j) + (finrank ℝ E : ℝ) * ‖v‖ ^ 2 =
          ∑ i, lam i * ‖T (u i) + v‖ ^ 2 := by
        rw [htr_T, ← hlam_sum, Finset.sum_mul, ← add_zero (∑ i, lam i * ‖T (u i)‖ ^ 2),
          ← hcross, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_add_sq_real]; ring
      rw [hexp, ← hlam_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle1 : ‖T (u i) + v‖ ≤ 1 := mem_closedBall_zero_iff.1 (hmaps (huK i))
      have hsq1 : ‖T (u i) + v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (T (u i) + v)]
      nlinarith [hlam_pos i]
    by_cases hT0 : T.det = 0; · exact ⟨by simp [hT0], fun h1 ↦ by simp [hT0] at h1⟩
    have hprod_pos : 0 < ∏ j, ν j := by rw [hA_det]; exact sq_pos_of_ne_zero (abs_ne_zero.2 hT0)
    have hν_pos (j : Fin (finrank ℝ E)) : 0 < ν j := lt_of_le_of_ne (hν_nonneg j) fun h0 ↦
      hprod_pos.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h0.symm)
    have hlog_sum : Real.log (|T.det| ^ 2) = ∑ j, Real.log (ν j) := by
      rw [← hA_det, Real.log_prod fun j _ ↦ (hν_pos j).ne']
    have hlog_le (j : Fin (finrank ℝ E)) : Real.log (ν j) ≤ ν j - 1 :=
      Real.log_le_sub_one_of_pos (hν_pos j)
    have hsum_sub : ∑ j, (ν j - 1) = (∑ j, ν j) - finrank ℝ E := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsum_log_le : ∑ j, Real.log (ν j) ≤ ∑ j, (ν j - 1) :=
      Finset.sum_le_sum fun j _ ↦ hlog_le j
    have hv_nn : 0 ≤ (finrank ℝ E : ℝ) * ‖v‖ ^ 2 := by positivity
    have hlog_nonpos : Real.log (|T.det| ^ 2) ≤ 0 := by linarith
    have hdet_sq_le : |T.det| ^ 2 ≤ 1 := by
      rw [← Real.log_one] at hlog_nonpos
      exact (Real.log_le_log_iff (sq_pos_of_ne_zero (abs_ne_zero.2 hT0)) one_pos).1 hlog_nonpos
    refine ⟨by nlinarith [abs_nonneg T.det], fun hdet_eq ↦ ?_⟩
    have hlog_zero : ∑ j, Real.log (ν j) = 0 := by
      rw [← hlog_sum, hdet_eq, one_pow, Real.log_one]
    have hv_zero : v = 0 := by
      rcases subsingleton_or_nontrivial E with hE | hE
      · exact Subsingleton.elim v 0
      · have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
        exact norm_eq_zero.1 (sq_eq_zero_iff.1
          ((mul_eq_zero.1 (by linarith : (finrank ℝ E : ℝ) * ‖v‖ ^ 2 = 0)).resolve_left hn_pos.ne'))
    have hν_one (j : Fin (finrank ℝ E)) : ν j = 1 := by
      by_contra hne
      have hstrict := Finset.sum_lt_sum (fun k _ ↦ hlog_le k)
        ⟨j, Finset.mem_univ j, Real.log_lt_sub_one_of_pos (hν_pos j) hne⟩
      linarith
    have hA_id : A = LinearMap.id := b.toBasis.ext fun j ↦ by
      rw [OrthonormalBasis.coe_toBasis, hAb j, hν_one j, one_smul, LinearMap.id_apply]
    have hadj_T (x : E) : Tₗ.adjoint (Tₗ x) = x :=
      (Tₗ.equivOfDetNeZero hT0).injective (by simpa [A] using LinearMap.congr_fun hA_id (Tₗ x))
    refine ⟨hv_zero, fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    rw [← real_inner_self_eq_norm_sq (T x), show T x = Tₗ x from rfl, ← Tₗ.adjoint_inner_right,
      hadj_T x, real_inner_self_eq_norm_sq]
  refine ⟨isAffineLownerPosition_iff.2 ⟨hsub, fun T v hmaps ↦ (hstep T v hmaps).1⟩, fun S hS ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 hS
  let T : E →L[ℝ] E := e.linear.toContinuousLinearMap
  have hmaps_e : MapsTo (fun x ↦ T x + e 0) K (closedBall (0 : E) 1) := fun x hx ↦ by
    dsimp only; rw [show T x + e 0 = e x from (affineEquiv_apply_eq e x).symm]
    exact he.subset_closedBall ⟨x, hx, rfl⟩
  have hmaps_symm : MapsTo (fun x ↦ e.symm.linear.toContinuousLinearMap x + e.symm 0)
      (e '' K) (closedBall (0 : E) 1) := by
    rintro _ ⟨x, hx, rfl⟩; change e.symm.linear (e x) + e.symm 0 ∈ closedBall (0 : E) 1
    rw [← affineEquiv_apply_eq e.symm (e x), e.symm_apply_apply]; exact hsub hx
  have hdet_eq : |T.det| = 1 := abs_det_eq_one_of_mul_eq_one
    (b := (e.symm.linear : E →ₗ[ℝ] E).det)
    (by change (e.linear : E →ₗ[ℝ] E).det * (e.symm.linear : E →ₗ[ℝ] E).det = 1
        rw [← LinearMap.det_comp, show (e.linear : E →ₗ[ℝ] E).comp
          (e.symm.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id])
    ((hstep T (e 0) hmaps_e).1)
    (by simpa [ContinuousLinearMap.det] using he.abs_det_le_one hmaps_symm)
  obtain ⟨he0, hnorm⟩ := (hstep T (e 0) hmaps_e).2 hdet_eq
  have he_norm (x : E) : ‖e x‖ = ‖x‖ := by
    rw [affineEquiv_apply_eq e x, he0, add_zero]; exact hnorm x
  ext y; simp only [mem_image, mem_closedBall_zero_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← he_norm y, ← hxy, e.apply_symm_apply],
    fun hy ↦ ⟨e y, by rwa [he_norm], e.symm_apply_apply y⟩⟩

/-- Contact sufficiency for `IsAffineLownerPosition K`. -/
theorem isAffineLownerPosition_of_exists_contact {K : Set E}
    (hsub : K ⊆ closedBall (0 : E) 1) {m : ℕ} {u : Fin m → E} {lam : Fin m → ℝ}
    (huK : ∀ i, u i ∈ K) (hu_norm : ∀ i, ‖u i‖ = 1) (hlam_pos : ∀ i, 0 < lam i)
    (hsum_zero : ∑ i, lam i • u i = 0)
    (hid : ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E) :
    IsAffineLownerPosition K :=
  (isAffineLownerPosition_and_eq_closedBall_one_of_exists_contact hsub huK hu_norm hlam_pos
    hsum_zero hid).1

/-- Contact uniqueness: under a Löwner contact decomposition on `closedBall 0 1`, any minimal
ellipsoid of `K` equals `closedBall 0 1`. -/
theorem IsMinimalEllipsoid.eq_closedBall_one_of_exists_contact {K S : Set E}
    (hS : IsMinimalEllipsoid K S) (hsub : K ⊆ closedBall (0 : E) 1)
    {m : ℕ} {u : Fin m → E} {lam : Fin m → ℝ}
    (huK : ∀ i, u i ∈ K) (hu_norm : ∀ i, ‖u i‖ = 1) (hlam_pos : ∀ i, 0 < lam i)
    (hsum_zero : ∑ i, lam i • u i = 0)
    (hid : ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E) :
    S = closedBall (0 : E) 1 :=
  (isAffineLownerPosition_and_eq_closedBall_one_of_exists_contact hsub huK hu_norm hlam_pos
    hsum_zero hid).2 S hS

/-- **John's outer contact characterization of the unit-ball minimal ellipsoid.** -/
theorem isMinimalEllipsoid_closedBall_one_iff_exists_contact {K : Set E}
    (hK : IsConvexBody K) (hsub : K ⊆ closedBall (0 : E) 1) :
    IsMinimalEllipsoid K (closedBall (0 : E) 1) ↔
      ∃ (m : ℕ) (u : Fin m → E) (lam : Fin m → ℝ),
        finrank ℝ E ≤ m ∧ (∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) ∧
        (∀ i, 0 < lam i) ∧ (∑ i, lam i • u i = 0) ∧
        ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E := by
  rw [isMinimalEllipsoid_closedBall_one_iff,
    ← loewnerContactSet_eq_frontier_inter hK.isClosed hsub]
  refine ⟨fun hpos ↦ ?_, fun ⟨m, u, lam, _, hu, hlam, hzero, hid⟩ ↦
    isAffineLownerPosition_of_exists_contact hsub
      (fun i ↦ (mem_loewnerContactSet_iff.1 (hu i)).1)
      (fun i ↦ (mem_loewnerContactSet_iff.1 (hu i)).2) hlam hzero hid⟩
  obtain ⟨m, u, lam, hm, hu, hlam, hzero, hid, -⟩ :=
    IsAffineLownerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero hK.isCompact hpos
  exact ⟨m, u, lam, hm, hu, hlam, hzero, hid⟩

end LoewnerDecomposition

/-! ### Löwner–John dilation sandwiching and strictness in dimension `≥ 2` -/

section DilationSandwiching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inner ball bound in affine Löwner position:** `closedBall 0 n⁻¹ ⊆ K` for any convex body `K`
in affine Löwner position in a nontrivial `n`-dimensional real inner product space. -/
theorem IsAffineLownerPosition.closedBall_inv_finrank_subset [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) (hpos : IsAffineLownerPosition K) :
    closedBall (0 : E) (finrank ℝ E : ℝ)⁻¹ ⊆ K := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set N : ℕ := finrank ℝ E; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 finrank_pos
  obtain ⟨m, u, lam, -, hu, hlam, hzero, hid, hlam_sum⟩ :=
    IsAffineLownerPosition.exists_sum_rankOne_eq_id_and_sum_eq_zero hK.isCompact hpos
  intro x hx; by_contra hxK
  obtain ⟨f, s, hfs, hfx⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hxK
  set z : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfz (y : E) : f y = ⟪y, z⟫_ℝ := by
    rw [real_inner_comm]; change f y = (InnerProductSpace.toDual ℝ E) z y; simp [z]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 fun hz0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hK.nonempty
    have h1 := hfs y₀ hy₀; rw [hfz, hz0, inner_zero_right] at h1
    rw [hfz, hz0, inner_zero_right] at hfx; linarith
  set w : E := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  set c : ℝ := ‖z‖⁻¹ * s
  have hc_lt : c < (N : ℝ)⁻¹ := by
    have h1 : s < ⟪x, z⟫_ℝ := by rwa [← hfz]
    have h2 : c < ⟪x, w⟫_ℝ := by
      dsimp only [c, w]; rw [inner_smul_right]; exact mul_lt_mul_of_pos_left h1 (inv_pos.2 hz_pos)
    exact h2.trans_le ((real_inner_le_norm x w).trans (by
      rw [hw, mul_one]; exact mem_closedBall_zero_iff.1 hx))
  set t : Fin m → ℝ := fun i ↦ ⟪u i, w⟫_ℝ
  have ht_lt (i : Fin m) : t i < c := by
    have h1 := hfs (u i) (mem_loewnerContactSet_iff.1 (hu i)).1; rw [hfz] at h1
    dsimp only [t, w, c]; rw [inner_smul_right]; exact mul_lt_mul_of_pos_left h1 (inv_pos.2 hz_pos)
  have ht_ge (i : Fin m) : -1 ≤ t i := (abs_le.1 ((abs_real_inner_le_norm (u i) w).trans_eq (by
    rw [(mem_loewnerContactSet_iff.1 (hu i)).2, hw, mul_one]))).1
  have hsum_t : ∑ i, lam i * t i = 0 := by
    calc ∑ i, lam i * t i = ⟪∑ i, lam i • u i, w⟫_ℝ := by simp [t, sum_inner, inner_smul_left]
      _ = 0 := by rw [hzero, inner_zero_left]
  have hsum_t_sq : ∑ i, lam i * (t i) ^ 2 = 1 := by
    have hw_id := congrArg (fun L : E →L[ℝ] E ↦ ⟪w, L w⟫_ℝ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow] at hw_id
    rw [← hw_id]; exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [t]; rw [real_inner_comm w (u i)]; ring
  have hnonneg : 0 ≤ ∑ i, lam i * ((c - t i) * (1 + t i)) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam i).le (mul_nonneg (by linarith [ht_lt i]) (by linarith [ht_ge i]))
  have hexp : ∑ i, lam i * ((c - t i) * (1 + t i)) = (N : ℝ) * c - 1 := by
    have hsplit : ∑ i, lam i * ((c - t i) * (1 + t i)) =
        (∑ i, lam i) * c + (c - 1) * (∑ i, lam i * t i) - ∑ i, lam i * (t i) ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hlam_sum, hsum_t, hsum_t_sq, mul_zero, add_zero]
  have hNc : (N : ℝ) * c < 1 := by
    simpa [mul_inv_cancel₀ hN_pos.ne'] using mul_lt_mul_of_pos_left hc_lt hN_pos
  linarith

/-- **Löwner `(1 / n)`-dilation inclusion:** `dilateEllipsoid n⁻¹ S ⊆ K`. -/
theorem IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_subset [Nontrivial E] {K S : Set E}
    (hK : IsConvexBody K) (hS : IsMinimalEllipsoid K S) :
    dilateEllipsoid (finrank ℝ E : ℝ)⁻¹ S ⊆ K := by
  obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 hS
  have hsub := IsAffineLownerPosition.closedBall_inv_finrank_subset (hK.image_affineEquiv e) he
  rw [isEllipsoid_closedBall_one.dilateEllipsoid_image_affineEquiv e.symm,
    dilateEllipsoid_closedBall_one (inv_pos.2 (Nat.cast_pos.2 finrank_pos))]
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hyx⟩ := hsub hx; rwa [← hyx, e.symm_apply_apply]

/-- **John `n`-dilation inclusion:** `K ⊆ dilateEllipsoid n S`. -/
theorem IsJohnEllipsoid.subset_dilateEllipsoid_finrank [Nontrivial E] {K S : Set E}
    (hK : IsConvexBody K) (hS : IsJohnEllipsoid K S) :
    K ⊆ dilateEllipsoid (finrank ℝ E : ℝ) S := by
  obtain ⟨e, he, rfl⟩ := isJohnEllipsoid_iff.1 hS
  have hKe : IsConvexBody (e '' K) := hK.image_affineEquiv e
  have hsub := he.subset_closedBall_finrank hKe.convex hKe.isCompact
  rw [isEllipsoid_closedBall_one.dilateEllipsoid_image_affineEquiv e.symm,
    dilateEllipsoid_closedBall_one (Nat.cast_pos.2 finrank_pos)]
  exact fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- **Strict Löwner `(1 / n)`-dilation inclusion in dimension `≥ 2`:** `dilateEllipsoid n⁻¹ S ⊂ K`.
-/
theorem IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_ssubset (hdim : 2 ≤ finrank ℝ E)
    {K S : Set E} (hK : IsConvexBody K) (hS : IsMinimalEllipsoid K S) :
    dilateEllipsoid (finrank ℝ E : ℝ)⁻¹ S ⊂ K := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by omega) hdim)
  refine ssubset_iff_subset_ne.2
    ⟨IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_subset hK hS, fun heq ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := isMinimalEllipsoid_iff.1 hS
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have himg := congrArg (fun A : Set E ↦ e '' A) heq
  rw [isEllipsoid_closedBall_one.dilateEllipsoid_image_affineEquiv e.symm,
    dilateEllipsoid_closedBall_one (inv_pos.2 hn_pos), ← image_comp,
    show (e : E → E) ∘ e.symm = id by ext x; simp, image_id] at himg
  rw [← himg, isAffineLownerPosition_closedBall_iff, inv_eq_one] at he
  have hn1 : finrank ℝ E = 1 := Nat.cast_injective (R := ℝ) (by simpa using he); omega

/-- **Strict John `n`-dilation inclusion in dimension `≥ 2`:** `K ⊂ dilateEllipsoid n S`. -/
theorem IsJohnEllipsoid.ssubset_dilateEllipsoid_finrank (hdim : 2 ≤ finrank ℝ E)
    {K S : Set E} (hK : IsConvexBody K) (hS : IsJohnEllipsoid K S) :
    K ⊂ dilateEllipsoid (finrank ℝ E : ℝ) S := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by omega) hdim)
  refine ssubset_iff_subset_ne.2 ⟨hS.subset_dilateEllipsoid_finrank hK, fun heq ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := isJohnEllipsoid_iff.1 hS
  have hn_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have himg := congrArg (fun A : Set E ↦ e '' A) heq
  rw [isEllipsoid_closedBall_one.dilateEllipsoid_image_affineEquiv e.symm,
    dilateEllipsoid_closedBall_one hn_pos, ← image_comp,
    show (e : E → E) ∘ e.symm = id by ext x; simp, image_id] at himg
  rw [himg, isAffineJohnPosition_closedBall_iff] at he
  have hn1 : finrank ℝ E = 1 := Nat.cast_injective (R := ℝ) (by simpa using he); omega

end DilationSandwiching

/-! ### Planar-cube minimal ellipsoid and one-dimensional sharpness witnesses -/

section Witnesses

/-- **Planar symmetric unit cube witness:** the minimal circumscribed ellipsoid of `symmUnitCube 2`
is `closedBall 0 √2`, certified by its four corners `(±1, ±1)`. -/
theorem isMinimalEllipsoid_symmUnitCube_two :
    IsMinimalEllipsoid (symmUnitCube 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) √2) := by
  have hsqrt2_pos : 0 < (√2 : ℝ) := Real.sqrt_pos.2 zero_lt_two
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let f := homothetyAddEquiv (0 : EuclideanSpace ℝ (Fin 2)) (inv_ne_zero hsqrt2_pos.ne')
  have hf_apply (x : EuclideanSpace ℝ (Fin 2)) : f x = (√2 : ℝ)⁻¹ • x := by
    simp [f, homothetyAddEquiv_apply]
  have hf_ball : f '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) √2 =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← homothetyAddEquiv_image_closedBall 0 hsqrt2_pos, ← image_comp,
      show (f : _ → _) ∘ homothetyAddEquiv 0 hsqrt2_pos.ne' = id by
        ext x; simp [hf_apply, homothetyAddEquiv_apply, smul_smul],
      image_id]
  rw [← isMinimalEllipsoid_image_affineEquiv_iff f, hf_ball, isMinimalEllipsoid_closedBall_one_iff]
  have hsub : f '' symmUnitCube 2 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_ball := mem_closedBall_zero_iff.1 (symmUnitCube_subset_closedBall 2 hx)
    rw [Nat.cast_ofNat] at hx_ball
    rw [mem_closedBall_zero_iff, hf_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hsqrt2_pos.le)]
    exact (inv_mul_le_one₀ hsqrt2_pos).2 hx_ball
  let c : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1],
      WithLp.toLp 2 ![-1, -1], WithLp.toLp 2 ![-1, 1]]
  let u : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ f (c i)
  let lam : Fin 4 → ℝ := fun _ ↦ 1 / 2
  refine isAffineLownerPosition_of_exists_contact hsub
    (u := u) (lam := lam) (fun i ↦ ⟨c i, ?_, rfl⟩) (fun i ↦ ?_) (fun _ ↦ by positivity) ?_ ?_
  · rw [mem_symmUnitCube_iff]; intro j; fin_cases i <;> fin_cases j <;> simp [c]
  · have hc_sq : ‖c i‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;> simp [c, Fin.sum_univ_two] <;> norm_num
    have hu_sq : ‖u i‖ ^ 2 = 1 := by
      rw [show u i = (√2 : ℝ)⁻¹ • c i from hf_apply (c i), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hsqrt2_pos.le), mul_pow, inv_pow, hc_sq, hsq2,
        inv_mul_cancel₀ two_ne_zero]
    nlinarith [norm_nonneg (u i)]
  · ext j; simp only [Fin.sum_univ_four, u, lam, hf_apply, c]; fin_cases j <;> simp
  · apply ContinuousLinearMap.coe_injective; ext x j
    have hinv_sq : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by rw [← sq, inv_pow, hsq2, one_div]
    fin_cases j <;> simp [Fin.sum_univ_four, u, lam, hf_apply, c, rankOne_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · linear_combination (2 * x 0) * hinv_sq
    · linear_combination (2 * x 1) * hinv_sq

/-- **One-dimensional sharpness witness for strict Löwner dilation:** in `EuclideanSpace ℝ (Fin 1)`,
`dilateEllipsoid n⁻¹ (closedBall 0 1) = closedBall 0 1`, so `2 ≤ finrank ℝ E` is sharp. -/
theorem dilateEllipsoid_inv_finrank_closedBall_euclideanSpace_one :
    IsConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    IsMinimalEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)⁻¹
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
    ¬ (dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)⁻¹
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ⊂
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hdil : dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)⁻¹
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp
  exact ⟨isConvexBody_closedBall 0 one_pos, isMinimalEllipsoid_closedBall_one, hdil,
    by rw [hdil]; exact ssubset_irrefl _⟩

/-- **One-dimensional sharpness witness for strict John dilation:** in `EuclideanSpace ℝ (Fin 1)`,
`dilateEllipsoid n (closedBall 0 1) = closedBall 0 1`, so `2 ≤ finrank ℝ E` is sharp. -/
theorem dilateEllipsoid_finrank_closedBall_euclideanSpace_one :
    IsConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    IsJohnEllipsoid (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
    ¬ (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊂
      dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  have hdil : dilateEllipsoid (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp
  exact ⟨isConvexBody_closedBall 0 one_pos, isJohnEllipsoid_closedBall_one, hdil,
    by rw [hdil]; exact ssubset_irrefl _⟩

end Witnesses

end Convex
