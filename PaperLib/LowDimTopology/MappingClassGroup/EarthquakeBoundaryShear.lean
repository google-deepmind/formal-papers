module

public import PaperLib.LowDimTopology.MappingClassGroup.EarthquakeHomeomorph
public import PaperLib.Topology.SurfaceMappingClass.RegionBoundaryLimit
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Geometry.Hyperbolic.FermiShearLipschitz
import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Ideal-Boundary Shear of Simple Earthquakes and the Kerckhoff–Wolpert Twist Theorem

This module constructs the ideal-boundary homeomorphism `earthquakeBoundaryMap` induced by the
simple-closed-geodesic earthquake quasi-isometry `earthquakeMap` and proves the full
Kerckhoff–Wolpert Fenchel–Nielsen twist theorem under standard Lean axioms.

## Main declarations

* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeBoundaryMap`: ideal-boundary homeomorphism
  `OnePoint ℝ ≃ₜ OnePoint ℝ` of `earthquakeMap r ha hx₀ t`, together with equivariance
  (`earthquakeBoundaryMap_smul`) and boundary-edge endpoint fixation
  (`earthquakeBoundaryMap_boundaryEdge_endpoints`).
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeBoundaryMap_boundaryEdge_shear`: boundary shear
  monotonicity `0 ≤ t * (y - Real.exp t * x)` along every boundary edge `h_e` of the basepoint
  complementary region.
* `PaperLib.Fuchsian.TeichmullerSpace.isOrientationPreservingBoundary_earthquakeBoundaryMap` and
  `PaperLib.Fuchsian.TeichmullerSpace.isFuchsianSurfaceRep_earthquakeRep`: orientation preservation
  of the boundary map and membership of `earthquakeRep r ha hx₀ t` in marked Fuchsian surface
  representations.
* `PaperLib.Fuchsian.TeichmullerSpace.earthquakeRepSub`,
  `PaperLib.Fuchsian.TeichmullerSpace.continuous_mk_earthquakeRepSub`,
  `PaperLib.Fuchsian.TeichmullerSpace.mk_earthquakeRepSub_eq_of_mk_eq`, and
  `PaperLib.Fuchsian.TeichmullerSpace.kerckhoff_fenchelNielsenTwist_proof`: continuous twist paths
  in Teichmüller space satisfying all five Kerckhoff–Wolpert axioms.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Fuchsian Fuchsian.TeichmullerSpace Matrix Matrix.ProjectiveSpecialLinearGroup Metric
  MulAction OnePoint PaperLib Real Set TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology
  UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace PaperLib.Fuchsian.TeichmullerSpace

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Ideal-Boundary Homeomorphism and Equivariance -/

/-- The ideal-boundary homeomorphism `OnePoint ℝ ≃ₜ OnePoint ℝ` induced by the simple earthquake
quasi-isometry `earthquakeMap r ha hx₀ t`. -/
def earthquakeBoundaryMap {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  TauCeti.UpperHalfPlane.boundaryHomeomorphOfQI (isQuasiIsometry_earthquakeMap r ha hx₀ t)

/-- Definitional unfolding of `earthquakeBoundaryMap`. -/
theorem earthquakeBoundaryMap_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    earthquakeBoundaryMap r ha hx₀ t =
      TauCeti.UpperHalfPlane.boundaryHomeomorphOfQI (isQuasiIsometry_earthquakeMap r ha hx₀ t) := by
  rfl

/-- `earthquakeBoundaryMap` intertwines the `r`-action and the `earthquakeRep`-action on
`OnePoint ℝ`. -/
theorem earthquakeBoundaryMap_smul {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) (b : Orientable g 0) (ξ : OnePoint ℝ) :
    earthquakeBoundaryMap r ha hx₀ t (r.val b • ξ) =
      earthquakeRep r ha hx₀ t b • earthquakeBoundaryMap r ha hx₀ t ξ := by
  have hQI := (isQuasiIsometry_earthquakeMap r ha hx₀ t).1
  have hS1 := (isometry_smul ℍ (r.val b)).isQuasiIsometricEmbedding
  have hS2 := (isometry_smul ℍ (earthquakeRep r ha hx₀ t b)).isQuasiIsometricEmbedding
  have hcongr : boundaryMapOfQI (hQI.comp hS1) = boundaryMapOfQI (hS2.comp hQI) :=
    boundaryMapOfQI_congr_bounded (hQI.comp hS1) (hS2.comp hQI) (D := 0) fun z ↦ by
      simp only [Function.comp_apply, earthquakeMap_smul, dist_self, le_refl]
  have hξ := congrFun hcongr ξ
  rw [boundaryMapOfQI_comp hS1 hQI, boundaryMapOfQI_comp hQI hS2, boundaryMapOfQI_smul,
    boundaryMapOfQI_smul] at hξ
  simpa only [earthquakeBoundaryMap_def, boundaryHomeomorphOfQI_apply] using hξ

private theorem homeomorph_fix_attracting_of_commute {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    {u : PSL(2, ℝ)} (hu : TauCeti.UpperHalfPlane.IsHyperbolic u)
    (hcomm : ∀ ξ : OnePoint ℝ, F (u • ξ) = u • F ξ) :
    F (attractingFixedPoint hu) = attractingFixedPoint hu := by
  have hex : ∃ ξ : OnePoint ℝ, ξ ≠ repellingFixedPoint hu ∧ F ξ ≠ repellingFixedPoint hu := by
    have hinf : ({repellingFixedPoint hu} ∪ F ⁻¹' {repellingFixedPoint hu} :
        Set (OnePoint ℝ)).Finite :=
      (Set.finite_singleton _).union ((Set.finite_singleton _).preimage F.injective.injOn)
    have hne : ({repellingFixedPoint hu} ∪ F ⁻¹' {repellingFixedPoint hu} :
        Set (OnePoint ℝ)) ≠ Set.univ := fun h ↦ Set.infinite_univ (h ▸ hinf)
    obtain ⟨ξ, hξ⟩ := Set.nonempty_compl.mpr hne
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_preimage,
      not_or] at hξ
    exact ⟨ξ, hξ.1, hξ.2⟩
  obtain ⟨ξ, hξ1, hξ2⟩ := hex
  have hlim1 := F.continuous.continuousAt.tendsto.comp
    (tendsto_pow_smul_attractingFixedPoint hu hξ1)
  have hpow : ∀ n : ℕ, F ((u ^ n) • ξ) = (u ^ n) • F ξ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hcomm, ih, ← mul_smul]
  have hlim2 : Tendsto (fun n : ℕ ↦ F ((u ^ n) • ξ)) atTop (𝓝 (attractingFixedPoint hu)) :=
    (tendsto_pow_smul_attractingFixedPoint hu hξ2).congr fun n ↦ (hpow n).symm
  exact tendsto_nhds_unique hlim1 hlim2

private theorem homeomorph_fix_repelling_of_commute {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    {u : PSL(2, ℝ)} (hu : TauCeti.UpperHalfPlane.IsHyperbolic u)
    (hcomm : ∀ ξ : OnePoint ℝ, F (u • ξ) = u • F ξ) :
    F (repellingFixedPoint hu) = repellingFixedPoint hu := by
  have hcomm_inv : ∀ ξ : OnePoint ℝ, F (u⁻¹ • ξ) = u⁻¹ • F ξ := fun ξ ↦ by
    have h := hcomm (u⁻¹ • ξ)
    rw [smul_inv_smul] at h
    exact eq_inv_smul_iff.mpr h.symm
  have h := homeomorph_fix_attracting_of_commute (isHyperbolic_inv_iff.mpr hu) hcomm_inv
  rwa [attractingFixedPoint_inv hu] at h

/-- `earthquakeBoundaryMap` fixes both ideal endpoints `h_e • 0` and `h_e • ∞` of every boundary
edge `h_e` of the basepoint complementary region `complementaryRegion r a x₀`. -/
theorem earthquakeBoundaryMap_boundaryEdge_endpoints {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e) (t : ℝ) :
    earthquakeBoundaryMap r ha hx₀ t (h_e • ((0 : ℝ) : OnePoint ℝ)) =
      h_e • ((0 : ℝ) : OnePoint ℝ) ∧
    earthquakeBoundaryMap r ha hx₀ t (h_e • (∞ : OnePoint ℝ)) = h_e • (∞ : OnePoint ℝ) := by
  obtain ⟨ha1, ⟨c, hc⟩, _, _⟩ := (isBoundaryEdge_def _ _ _ _).mp he
  have hstab := (IsBoundaryEdge.edgeStabilizer_mem_regionStabilizer ha he hc).1
  have hfix_rep : earthquakeRep r ha hx₀ t (c * a * c⁻¹) = r.val (c * a * c⁻¹) :=
    earthquakeRep_eq_of_mem_regionStabilizer r ha hx₀ t hstab
  have hcomm : ∀ ξ : OnePoint ℝ,
      earthquakeBoundaryMap r ha hx₀ t (r.val (c * a * c⁻¹) • ξ) =
        r.val (c * a * c⁻¹) • earthquakeBoundaryMap r ha hx₀ t ξ := fun ξ ↦ by
    rw [earthquakeBoundaryMap_smul, hfix_rep]
  obtain ⟨s, hs0, htw⟩ := IsBoundaryEdge.edgeStabilizer_eq_twistShear ha1 hc
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦
    ha1 (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hu : TauCeti.UpperHalfPlane.IsHyperbolic (r.val (c * a * c⁻¹)) :=
    r.property.isHyperbolic_of_ne_one hcac
  have ha_fix := homeomorph_fix_attracting_of_commute hu hcomm
  have hr_fix := homeomorph_fix_repelling_of_commute hu hcomm
  rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
  · have htw' : r.val (c * a * c⁻¹) =
        (h_e * TauCeti.pslS) * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) *
          (h_e * TauCeti.pslS)⁻¹ := by
      rw [htw, ← twistShear_def, twistShear_mul_pslS, neg_neg]
    have hA : attractingFixedPoint hu = h_e • ((0 : ℝ) : OnePoint ℝ) := by
      rw [attractingFixedPoint_eq_of_conj_dilation (neg_pos.mpr hs_neg) htw' hu,
        mul_smul, pslS_smul_infty]
    have hR : repellingFixedPoint hu = h_e • (∞ : OnePoint ℝ) := by
      rw [repellingFixedPoint_eq_of_conj_dilation (neg_pos.mpr hs_neg) htw' hu,
        mul_smul, pslS_smul_zero]
    rw [hA] at ha_fix
    rw [hR] at hr_fix
    exact ⟨ha_fix, hr_fix⟩
  · have htw' : r.val (c * a * c⁻¹) =
        h_e * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * h_e⁻¹ := by
      rwa [twistShear_def] at htw
    have hA : attractingFixedPoint hu = h_e • (∞ : OnePoint ℝ) :=
      attractingFixedPoint_eq_of_conj_dilation hs_pos htw' hu
    have hR : repellingFixedPoint hu = h_e • ((0 : ℝ) : OnePoint ℝ) :=
      repellingFixedPoint_eq_of_conj_dilation hs_pos htw' hu
    rw [hA] at ha_fix
    rw [hR] at hr_fix
    exact ⟨hr_fix, ha_fix⟩

/-! ### 2. Boundary Shear Monotonicity Along Every Boundary Edge -/

private theorem dist_lt_of_smul_infty_eq {g₁ g₂ : PSL(2, ℝ)}
    (hinf : g₁ • (∞ : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ t₂ : ℝ, dist (geodesicLine g₁ t₁) (geodesicLine g₂ t₂) < δ := by
  have hk_inf : (g₁⁻¹ * g₂) • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul, ← hinf, inv_smul_smul]
  obtain ⟨c, s, hk⟩ := exists_eq_upperRightHom_mul_dilation hk_inf
  have hcosh_gt : 1 < Real.cosh δ := Real.one_lt_cosh.mpr hδ.ne'
  have hlim : Tendsto (fun u : ℝ ↦ 1 + c ^ 2 / (2 * (Real.exp u) ^ 2)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun u : ℝ ↦ 2 * (Real.exp u) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_exp_atTop)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hexp)
  obtain ⟨u, hu⟩ := (hlim.eventually (Iio_mem_nhds hcosh_gt)).exists
  refine ⟨u, u - s, ?_⟩
  have hsmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  have hd_eq : dist (geodesicLine g₁ u) (geodesicLine g₂ (u - s)) =
      dist (geodesicLine (1 : PSL(2, ℝ)) u) (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u) := by
    have hg1 : geodesicLine g₁ u = g₁ • geodesicLine (1 : PSL(2, ℝ)) u := by
      rw [smul_geodesicLine, mul_one]
    have hg2 : geodesicLine g₂ (u - s) = g₁ • (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u) := by
      rw [hsmul, ← smul_geodesicLine, hk, ← smul_geodesicLine,
        TauCeti.UpperHalfPlane.upperRightHom_smul,
        show (↑(dilation s) : PSL(2, ℝ)) = 1 * ↑(dilation s) from (one_mul _).symm,
        geodesicLine_mul_dilation, show s + (u - s) = u by ring]
    rw [hg1, hg2, (isometry_smul ℍ g₁).dist_eq]
  rw [hd_eq]
  have hcosh_eq : Real.cosh (dist (geodesicLine (1 : PSL(2, ℝ)) u)
      (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u)) = 1 + c ^ 2 / (2 * (Real.exp u) ^ 2) := by
    rw [UpperHalfPlane.cosh_dist']
    have hre1 : (geodesicLine (1 : PSL(2, ℝ)) u).re = 0 := by
      rw [geodesicLine_one_apply]; rfl
    have him1 : (geodesicLine (1 : PSL(2, ℝ)) u).im = Real.exp u := by
      rw [geodesicLine_one_apply]; rfl
    have hre2 : (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u).re = c := by
      rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re,
        UpperHalfPlane.coe_re, hre1, add_zero]
    have him2 : (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u).im = Real.exp u := by
      rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_vadd, Complex.add_im, Complex.ofReal_im,
        UpperHalfPlane.coe_im, him1, zero_add]
    rw [hre1, him1, hre2, him2]
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hexp_ne]
    ring
  have hlt_cosh : Real.cosh (dist (geodesicLine (1 : PSL(2, ℝ)) u)
      (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u)) < Real.cosh δ := by
    rw [hcosh_eq]; exact hu
  by_contra hnot
  push Not at hnot
  have hle : Real.cosh δ ≤ Real.cosh (dist (geodesicLine (1 : PSL(2, ℝ)) u)
      (c +ᵥ geodesicLine (1 : PSL(2, ℝ)) u)) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hδ, abs_of_nonneg dist_nonneg]; exact hnot)
  linarith

private theorem disjoint_endpoints_of_dist_ge_pos {g₁ g₂ : PSL(2, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z₁ ∈ Set.range (geodesicLine g₁), ∀ z₂ ∈ Set.range (geodesicLine g₂),
      δ ≤ dist z₁ z₂) :
    Disjoint ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ))
      {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} := by
  rw [Set.disjoint_left]
  intro ξ hξ₁ hξ₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hξ₁ hξ₂
  rcases hξ₁ with rfl | rfl <;> rcases hξ₂ with heq | heq
  · have hinf : (g₁ * TauCeti.pslS) • (∞ : OnePoint ℝ) =
        (g₂ * TauCeti.pslS) • (∞ : OnePoint ℝ) := by
      simpa [mul_smul, pslS_smul_infty] using heq
    obtain ⟨t₁, t₂, hlt⟩ := dist_lt_of_smul_infty_eq hinf hδ
    rw [geodesicLine_mul_pslS, geodesicLine_mul_pslS] at hlt
    exact (not_lt_of_ge (hsep _ ⟨-t₁, rfl⟩ _ ⟨-t₂, rfl⟩)) hlt
  · have hinf : (g₁ * TauCeti.pslS) • (∞ : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ) := by
      simpa [mul_smul, pslS_smul_infty] using heq
    obtain ⟨t₁, t₂, hlt⟩ := dist_lt_of_smul_infty_eq hinf hδ
    rw [geodesicLine_mul_pslS] at hlt
    exact (not_lt_of_ge (hsep _ ⟨-t₁, rfl⟩ _ ⟨t₂, rfl⟩)) hlt
  · have hinf : g₁ • (∞ : OnePoint ℝ) = (g₂ * TauCeti.pslS) • (∞ : OnePoint ℝ) := by
      simpa [mul_smul, pslS_smul_infty] using heq
    obtain ⟨t₁, t₂, hlt⟩ := dist_lt_of_smul_infty_eq hinf hδ
    rw [geodesicLine_mul_pslS] at hlt
    exact (not_lt_of_ge (hsep _ ⟨t₁, rfl⟩ _ ⟨-t₂, rfl⟩)) hlt
  · obtain ⟨t₁, t₂, hlt⟩ := dist_lt_of_smul_infty_eq heq hδ
    exact (not_lt_of_ge (hsep _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩)) hlt

private theorem tendsto_discCoordinate_I_of_dist_le {p q : ℕ → ℍ} {c : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hp_top : Tendsto (fun n : ℕ ↦ dist (p n) UpperHalfPlane.I) atTop atTop)
    (hp_lim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (p n)) atTop (𝓝 c))
    (hdist : ∀ n : ℕ, dist (p n) (q n) ≤ B) :
    Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (q n)) atTop (𝓝 c) := by
  have hdiff0 : Tendsto (fun n : ℕ ↦
      ‖discCoordinate UpperHalfPlane.I (q n) - discCoordinate UpperHalfPlane.I (p n)‖)
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        ‖discCoordinate UpperHalfPlane.I (q n) - discCoordinate UpperHalfPlane.I (p n)‖ ≤
          Real.sinh (B / 2) / Real.cosh (dist (p n) UpperHalfPlane.I / 2) := fun n ↦ by
      rw [norm_discCoordinate_I_sub, dist_comm (q n) (p n)]
      have hnum : Real.sinh (dist (p n) (q n) / 2) ≤ Real.sinh (B / 2) :=
        Real.sinh_le_sinh.mpr (by linarith [hdist n])
      have hden : Real.cosh (dist (p n) UpperHalfPlane.I / 2) ≤
          Real.cosh (dist (q n) UpperHalfPlane.I / 2) *
            Real.cosh (dist (p n) UpperHalfPlane.I / 2) :=
        le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _)
      exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum (Real.cosh_pos _) hden
    have hc_top : Tendsto (fun n : ℕ ↦ Real.cosh (dist (p n) UpperHalfPlane.I / 2))
        atTop atTop :=
      Real.tendsto_cosh_atTop.comp (hp_top.atTop_div_const zero_lt_two)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using tendsto_const_nhds.div_atTop hc_top)
  simpa only [sub_add_cancel, zero_add] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff0).add hp_lim

private theorem leftHalfPlane_eq_of_range_eq_and_mem {h₁ h₂ : PSL(2, ℝ)} {x : ℍ}
    (hrange : Set.range (geodesicLine h₁) = Set.range (geodesicLine h₂))
    (hx₁ : x ∈ leftHalfPlane h₁) (hx₂ : x ∈ leftHalfPlane h₂) :
    leftHalfPlane h₁ = leftHalfPlane h₂ := by
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [hs, leftHalfPlane_mul_dilation]
  · rw [hs, leftHalfPlane_mul_dilation, leftHalfPlane_mul_pslS] at hx₂
    exact False.elim (Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane h₁) hx₂ hx₁)

private theorem rightHalfPlane_subset_of_leftHalfPlane_subset {h₁ h₂ : PSL(2, ℝ)}
    (hsub : leftHalfPlane h₁ ⊆ leftHalfPlane h₂) :
    rightHalfPlane h₂ ⊆ rightHalfPlane h₁ := by
  intro z hz
  by_contra hnot
  have hu := (Set.ext_iff.mp (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₁) z).mpr
    (Set.mem_univ _)
  have hcl1 : z ∈ closure (leftHalfPlane h₁) := by
    rw [closure_leftHalfPlane]
    rcases hu with (hR | hL) | hL
    · exact absurd hR hnot
    · exact Or.inr hL
    · exact Or.inl hL
  exact Set.disjoint_left.mp (disjoint_rightHalfPlane_closure_leftHalfPlane h₂) hz
    (closure_mono hsub hcl1)

private theorem twistShear_smul_mem_rightHalfPlane {h : PSL(2, ℝ)} {w : ℍ}
    (hw : w ∈ rightHalfPlane h) (t : ℝ) :
    twistShear h t • w ∈ rightHalfPlane h := by
  rw [mem_rightHalfPlane_iff] at hw ⊢
  have heq : h⁻¹ • (twistShear h t • w) =
      ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) • (h⁻¹ • w) := by
    rw [twistShear_def, ← mul_smul, ← mul_smul]
    congr 1; group
  rw [heq, ← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul, coe_dilation_smul,
    Complex.re_ofReal_mul, UpperHalfPlane.coe_re]
  exact mul_pos (Real.exp_pos t) hw

private theorem exists_oriented_of_liftBefore {x₀ : ℍ} {h₁ : PSL(2, ℝ)} {L₂ : Set ℍ}
    (hx₀1 : x₀ ∈ leftHalfPlane h₁) (hbef : liftBefore x₀ (Set.range (geodesicLine h₁)) L₂) :
    ∃ h₂ : PSL(2, ℝ), Set.range (geodesicLine h₂) = L₂ ∧ x₀ ∈ leftHalfPlane h₂ ∧
      leftHalfPlane h₁ ⊂ leftHalfPlane h₂ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hxk₁, hxk₂, hss⟩ := (liftBefore_def x₀ _ _).mp hbef
  have hL1 : leftHalfPlane k₁ = leftHalfPlane h₁ :=
    leftHalfPlane_eq_of_range_eq_and_mem hk₁ hxk₁ hx₀1
  exact ⟨k₂, hk₂, hxk₂, hL1 ▸ hss⟩

private theorem list_prod_mem_rightHalfPlane {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} {x₀ : ℍ} (t : ℝ) :
    ∀ (l : List (Set ℍ)) (h_b : PSL(2, ℝ)) (z : ℍ),
      l.Pairwise (liftBefore x₀) →
      x₀ ∈ leftHalfPlane h_b →
      z ∈ rightHalfPlane h_b →
      (∀ L ∈ l, L ∈ separatingLifts r a x₀ z ∧ liftBefore x₀ (Set.range (geodesicLine h_b)) L) →
      (l.map (fun L ↦ liftShear r a L x₀ t)).prod • z ∈ rightHalfPlane h_b := by
  intro l
  induction l with
  | nil =>
    intro h_b z _ _ hz _
    simpa using hz
  | cons L rest ih =>
    intro h_b z hpw hx₀b hzb hmem
    rw [List.pairwise_cons] at hpw
    have hL_sep := (hmem L (List.mem_cons_self ..)).1
    have hL_bef := (hmem L (List.mem_cons_self ..)).2
    rw [separatingLifts_def] at hL_sep
    obtain ⟨hL_ax, h', hh'L, hx₀', hz'⟩ := hL_sep
    obtain ⟨h, hhL, hx₀h, hss⟩ := exists_oriented_of_liftBefore hx₀b hL_bef
    have hLh : leftHalfPlane h = leftHalfPlane h' :=
      leftHalfPlane_eq_of_range_eq_and_mem (hhL.trans hh'L.symm) hx₀h hx₀'
    have hzh : z ∈ rightHalfPlane h := by
      have hRh : rightHalfPlane h' ⊆ rightHalfPlane h :=
        rightHalfPlane_subset_of_leftHalfPlane_subset hLh.subset
      exact hRh hz'
    have hrest_mem : (rest.map (fun L' ↦ liftShear r a L' x₀ t)).prod • z ∈ rightHalfPlane h := by
      refine ih h z hpw.2 hx₀h hzh fun L' hL' ↦ ?_
      exact ⟨(hmem L' (List.mem_cons_of_mem _ hL')).1, hhL.symm ▸ hpw.1 L' hL'⟩
    have hshear_eq : liftShear r a L x₀ t = twistShear h t :=
      liftShear_eq_twistShear r hL_ax hhL hx₀h t
    rw [List.map_cons, List.prod_cons, mul_smul, hshear_eq]
    exact rightHalfPlane_subset_of_leftHalfPlane_subset hss.subset
      (twistShear_smul_mem_rightHalfPlane hrest_mem t)

private theorem list_prod_re_monotone {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ}
    {h_e : PSL(2, ℝ)} (hLe : IsLiftAxis r a (Set.range (geodesicLine h_e)))
    (hx₀e : x₀ ∈ leftHalfPlane h_e) (t : ℝ) :
    ∀ (l : List (Set ℍ)) (z : ℍ),
      l.Pairwise (liftBefore x₀) →
      z ∈ rightHalfPlane h_e →
      (∀ L ∈ l, L ∈ separatingLifts r a x₀ z ∧ liftBefore x₀ (Set.range (geodesicLine h_e)) L) →
      0 ≤ t * ((h_e⁻¹ • ((l.map (fun L ↦ liftShear r a L x₀ t)).prod • z) : ℍ).re -
        (h_e⁻¹ • z : ℍ).re) := by
  intro l
  induction l with
  | nil =>
    intro z _ _ _
    simp
  | cons L rest ih =>
    intro z hpw hze hmem
    rw [List.pairwise_cons] at hpw
    have hL_sep := (hmem L (List.mem_cons_self ..)).1
    have hL_bef := (hmem L (List.mem_cons_self ..)).2
    rw [separatingLifts_def] at hL_sep
    obtain ⟨hL_ax, h', hh'L, hx₀', hz'⟩ := hL_sep
    obtain ⟨h, hhL, hx₀h, hss⟩ := exists_oriented_of_liftBefore hx₀e hL_bef
    have hLh : leftHalfPlane h = leftHalfPlane h' :=
      leftHalfPlane_eq_of_range_eq_and_mem (hhL.trans hh'L.symm) hx₀h hx₀'
    have hzh : z ∈ rightHalfPlane h :=
      rightHalfPlane_subset_of_leftHalfPlane_subset hLh.subset hz'
    have hrest_re := ih z hpw.2 hze fun L' hL' ↦ hmem L' (List.mem_cons_of_mem _ hL')
    set w := (rest.map (fun L' ↦ liftShear r a L' x₀ t)).prod • z
    have hw_mem : w ∈ rightHalfPlane h :=
      list_prod_mem_rightHalfPlane r t rest h z hpw.2 hx₀h hzh fun L' hL' ↦
        ⟨(hmem L' (List.mem_cons_of_mem _ hL')).1, hhL.symm ▸ hpw.1 L' hL'⟩
    have hne_L : Set.range (geodesicLine h_e) ≠ L := fun heq ↦
      liftBefore_irrefl x₀ L (heq ▸ hL_bef)
    have hR_sub : rightHalfPlane h ⊆ rightHalfPlane h_e :=
      rightHalfPlane_subset_of_leftHalfPlane_subset hss.subset
    have hrange_sub : Set.range (geodesicLine h) ⊆ rightHalfPlane h_e := by
      intro p hp
      have hp_not_Le : p ∉ Set.range (geodesicLine h_e) := fun hpLe ↦
        Set.disjoint_left.mp (IsLiftAxis.disjoint_of_ne ha hLe hL_ax hne_L) hpLe (hhL ▸ hp)
      have hp_not_Lh : p ∉ leftHalfPlane h := fun hpL ↦
        Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h) hpL hp
      have hu := (Set.ext_iff.mp
        (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h_e) p).mpr (Set.mem_univ _)
      rcases hu with (hR | hL') | hL'
      · exact hR
      · exact absurd hL' hp_not_Le
      · exact absurd (hss.subset hL') hp_not_Lh
    have hdisj_ep : Disjoint ({(h_e * TauCeti.pslS) • ((0 : ℝ) : OnePoint ℝ),
        (h_e * TauCeti.pslS) • ∞} : Set (OnePoint ℝ))
        {h • ((0 : ℝ) : OnePoint ℝ), h • ∞} := by
      refine disjoint_endpoints_of_dist_ge_pos (mul_pos two_pos (collarRadius_pos r ha.ne_one))
        fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rw [range_geodesicLine_mul_pslS] at hz₁
      exact dist_ge_two_mul_collarRadius_of_ne_lift r ha hLe hL_ax hne_L hz₁ (hhL ▸ hz₂)
    have hcl_sub : closure (boundaryRightHalfPlane h) ⊆ boundaryRightHalfPlane h_e := by
      have h1 := closure_boundaryRightHalfPlane_subset_boundaryLeftHalfPlane_of_disjoint
        (h₁ := h_e * TauCeti.pslS) (h₂ := h)
        (by rw [leftHalfPlane_mul_pslS]; exact hrange_sub)
        (by rw [leftHalfPlane_mul_pslS]; exact hR_sub) hdisj_ep
      rwa [boundaryLeftHalfPlane_mul_pslS] at h1
    let k : PSL(2, ℝ) := h_e⁻¹ * h
    have hkR : rightHalfPlane k ⊆ rightHalfPlane 1 := by
      intro p hp
      have hp' : h_e • p ∈ rightHalfPlane h := by
        rw [← mul_inv_cancel_left h_e h, ← smul_rightHalfPlane]
        exact Set.smul_mem_smul_set hp
      have hp'' := hR_sub hp'
      rw [mem_rightHalfPlane_iff, inv_smul_smul] at hp''
      rwa [rightHalfPlane_one]
    have hk0 : k • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane 1 := by
      have hmem0 : h • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h_e :=
        hcl_sub (by rw [closure_boundaryRightHalfPlane_eq_union]; exact Or.inr (Or.inl rfl))
      have hsm : h_e⁻¹ • boundaryRightHalfPlane h_e = boundaryRightHalfPlane 1 := by
        rw [smul_boundaryRightHalfPlane, inv_mul_cancel]
      rw [← hsm, mul_smul]
      exact Set.smul_mem_smul_set hmem0
    have hki : k • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane 1 := by
      have hmemi : h • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h_e :=
        hcl_sub (by rw [closure_boundaryRightHalfPlane_eq_union]; exact Or.inr (Or.inr rfl))
      have hsm : h_e⁻¹ • boundaryRightHalfPlane h_e = boundaryRightHalfPlane 1 := by
        rw [smul_boundaryRightHalfPlane, inv_mul_cancel]
      rw [← hsm, mul_smul]
      exact Set.smul_mem_smul_set hmemi
    have hwk : h_e⁻¹ • w ∈ rightHalfPlane k := by
      rw [← smul_rightHalfPlane]
      exact Set.smul_mem_smul_set hw_mem
    have hstep := UpperHalfPlane.re_twistShear_smul_sub_mul_nonneg hkR hk0 hki hwk t
    have hshear_eq : liftShear r a L x₀ t = twistShear h t :=
      liftShear_eq_twistShear r hL_ax hhL hx₀h t
    have hconj : h_e⁻¹ • (liftShear r a L x₀ t • w) = twistShear k t • (h_e⁻¹ • w) := by
      rw [hshear_eq, show twistShear k t = h_e⁻¹ * twistShear h t * h_e by
        simpa [k] using (twistShear_mul_left h_e⁻¹ h t).symm,
        mul_smul, mul_smul, smul_inv_smul]
    rw [List.map_cons, List.prod_cons, mul_smul]
    change 0 ≤ t * ((h_e⁻¹ • (liftShear r a L x₀ t • w) : ℍ).re - (h_e⁻¹ • z : ℍ).re)
    rw [hconj]
    linarith

private theorem separatingLiftsList_head_eq_boundaryEdge {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ z : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e)
    (hz : z ∈ rightHalfPlane h_e) :
    ∃ rest : List (Set ℍ),
      separatingLiftsList r ha x₀ z = Set.range (geodesicLine h_e) :: rest := by
  have hLe : IsLiftAxis r a (Set.range (geodesicLine h_e)) := by
    obtain ⟨ha1, ⟨c, hc⟩, _, _⟩ := (isBoundaryEdge_def _ _ _ _).mp he
    exact (isLiftAxis_def r a _).mpr ⟨ha1, c, hc⟩
  have hx₀e : x₀ ∈ leftHalfPlane h_e := he.subset_leftHalfPlane (mem_complementaryRegion_self hx₀)
  have hLe_mem : Set.range (geodesicLine h_e) ∈ separatingLiftsList r ha x₀ z := by
    rw [mem_separatingLiftsList_iff, separatingLifts_def]
    exact ⟨hLe, h_e, rfl, hx₀e, hz⟩
  cases hl : separatingLiftsList r ha x₀ z with
  | nil =>
    rw [hl] at hLe_mem
    cases hLe_mem
  | cons L₁ rest =>
    refine ⟨rest, ?_⟩
    by_cases hEq : L₁ = Set.range (geodesicLine h_e)
    · rw [hEq]
    · exfalso
      have hpw := pairwise_liftBefore_separatingLiftsList r ha x₀ z
      rw [hl, List.pairwise_cons] at hpw
      have hLe_rest : Set.range (geodesicLine h_e) ∈ rest := by
        rw [hl] at hLe_mem
        rcases List.mem_cons.mp hLe_mem with h1 | h2
        · exact absurd h1.symm hEq
        · exact h2
      have hbef : liftBefore x₀ L₁ (Set.range (geodesicLine h_e)) := hpw.1 _ hLe_rest
      have hL₁_sep : L₁ ∈ separatingLifts r a x₀ z := by
        rw [← mem_separatingLiftsList_iff r ha, hl]
        exact List.mem_cons_self ..
      rw [separatingLifts_def] at hL₁_sep
      have hL₁_ax : IsLiftAxis r a L₁ := hL₁_sep.1
      obtain ⟨h₁, h₂, hh₁, hh₂, hx₀₁, _, hss⟩ := (liftBefore_def x₀ _ _).mp hbef
      have hP_sub_u : complementaryRegion r a x₀ ⊆ leftHalfPlane h₁ ∪ rightHalfPlane h₁ := by
        intro p hp
        have hp_not_L₁ : p ∉ L₁ := fun hpL₁ ↦
          complementaryRegion_subset_compl r a x₀ hp
            (mem_liftAxesSet_iff_exists_isLiftAxis.mpr ⟨L₁, hL₁_ax, hpL₁⟩)
        have hu := (Set.ext_iff.mp
          (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₁) p).mpr (Set.mem_univ _)
        rcases hu with (hR | hL) | hL
        · exact Or.inr hR
        · exact absurd (hh₁ ▸ hL) hp_not_L₁
        · exact Or.inl hL
      have hP_sub : complementaryRegion r a x₀ ⊆ leftHalfPlane h₁ :=
        (isConnected_complementaryRegion r a hx₀).isPreconnected.subset_left_of_subset_union
          (isOpen_leftHalfPlane h₁) (isOpen_rightHalfPlane h₁)
          (disjoint_rightHalfPlane_leftHalfPlane h₁).symm hP_sub_u
          ⟨x₀, mem_complementaryRegion_self hx₀, hx₀₁⟩
      have hp0_cl : geodesicLine h₂ 0 ∈ closure (leftHalfPlane h₁) :=
        closure_mono hP_sub (he.range_subset_closure ha (hh₂ ▸ ⟨0, rfl⟩))
      rw [closure_leftHalfPlane] at hp0_cl
      rcases hp0_cl with hp0_L₁ | hp0_g₁
      · exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine h₂)
          (hss.subset hp0_L₁) ⟨0, rfl⟩
      · exact Set.disjoint_left.mp (IsLiftAxis.disjoint_of_ne ha hL₁_ax hLe hEq)
          (hh₁ ▸ hp0_g₁) (hh₂ ▸ ⟨0, rfl⟩)

private theorem raw_earthquake_re_bound {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ z : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e)
    (hz : z ∈ rightHalfPlane h_e) (t : ℝ) :
    0 < (h_e⁻¹ • (earthquakeCocycle r ha t x₀ z • z) : ℍ).re ∧
      0 ≤ t * ((h_e⁻¹ • (earthquakeCocycle r ha t x₀ z • z) : ℍ).re -
        Real.exp t * (h_e⁻¹ • z : ℍ).re) := by
  have hLe : IsLiftAxis r a (Set.range (geodesicLine h_e)) := by
    obtain ⟨ha1, ⟨c, hc⟩, _, _⟩ := (isBoundaryEdge_def _ _ _ _).mp he
    exact (isLiftAxis_def r a _).mpr ⟨ha1, c, hc⟩
  have hx₀e : x₀ ∈ leftHalfPlane h_e := he.subset_leftHalfPlane (mem_complementaryRegion_self hx₀)
  obtain ⟨rest, hlist⟩ := separatingLiftsList_head_eq_boundaryEdge r ha hx₀ he hz
  have hpw := pairwise_liftBefore_separatingLiftsList r ha x₀ z
  rw [hlist, List.pairwise_cons] at hpw
  have hrest_mem : ∀ L ∈ rest,
      L ∈ separatingLifts r a x₀ z ∧ liftBefore x₀ (Set.range (geodesicLine h_e)) L := fun L hL ↦
    ⟨(mem_separatingLiftsList_iff r ha x₀ z L).mp (by rw [hlist]; exact List.mem_cons_of_mem _ hL),
      hpw.1 L hL⟩
  set w := (rest.map (fun L ↦ liftShear r a L x₀ t)).prod • z
  have hw_mem : w ∈ rightHalfPlane h_e :=
    list_prod_mem_rightHalfPlane r t rest h_e z hpw.2 hx₀e hz hrest_mem
  have hw_re := list_prod_re_monotone r ha hLe hx₀e t rest z hpw.2 hz hrest_mem
  have hcoc : earthquakeCocycle r ha t x₀ z • z = twistShear h_e t • w := by
    rw [earthquakeCocycle_def, hlist, List.map_cons, List.prod_cons, mul_smul,
      liftShear_eq_twistShear r hLe rfl hx₀e t]
  have hre_eq : (h_e⁻¹ • (twistShear h_e t • w) : ℍ).re = Real.exp t * (h_e⁻¹ • w : ℍ).re := by
    have heq : h_e⁻¹ • (twistShear h_e t • w) =
        ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) • (h_e⁻¹ • w) := by
      rw [twistShear_def, mul_assoc, mul_smul, mul_smul, inv_smul_smul]
    rw [heq, ← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul, coe_dilation_smul,
      Complex.re_ofReal_mul, UpperHalfPlane.coe_re]
  rw [hcoc, hre_eq]
  have hw_re_pos : 0 < (h_e⁻¹ • w : ℍ).re := (mem_rightHalfPlane_iff h_e w).mp hw_mem
  refine ⟨mul_pos (Real.exp_pos t) hw_re_pos, ?_⟩
  have hmul := mul_nonneg (Real.exp_pos t).le hw_re
  linarith

private theorem exists_ray_param_notMem_liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ}
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ s ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      geodesicLine (h_e * upperRightHom x * TauCeti.pslS) s ∉ liftAxesSet r a := by
  let g_ray : PSL(2, ℝ) := h_e * upperRightHom x * TauCeti.pslS
  have hLe : IsLiftAxis r a (Set.range (geodesicLine h_e)) := by
    obtain ⟨ha1, ⟨c, hc⟩, _, _⟩ := (isBoundaryEdge_def _ _ _ _).mp he
    exact (isLiftAxis_def r a _).mpr ⟨ha1, c, hc⟩
  have hray_re : ∀ s : ℝ, (h_e⁻¹ • geodesicLine g_ray s : ℍ).re = x := fun s ↦ by
    have heq : h_e⁻¹ • geodesicLine g_ray s = x +ᵥ geodesicLine (1 : PSL(2, ℝ)) (-s) := by
      rw [smul_geodesicLine, show h_e⁻¹ * g_ray = upperRightHom x * TauCeti.pslS by
          dsimp [g_ray]; group,
        ← smul_geodesicLine, TauCeti.UpperHalfPlane.upperRightHom_smul,
        show TauCeti.pslS = 1 * TauCeti.pslS from (one_mul _).symm, geodesicLine_mul_pslS]
    rw [heq, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re,
      UpperHalfPlane.coe_re, geodesicLine_one_apply]
    simp
  have hne_lift : ∀ L : Set ℍ, IsLiftAxis r a L → Set.range (geodesicLine g_ray) ≠ L := by
    intro L hL hEq
    by_cases hL_eq : L = Set.range (geodesicLine h_e)
    · have h0_mem : geodesicLine g_ray 0 ∈ Set.range (geodesicLine h_e) := by
        rw [← hL_eq, ← hEq]; exact ⟨0, rfl⟩
      have h0_R : geodesicLine g_ray 0 ∈ rightHalfPlane h_e := by
        rw [mem_rightHalfPlane_iff, hray_re 0]; exact hx
      exact Set.disjoint_left.mp (disjoint_rightHalfPlane_range_geodesicLine h_e) h0_R h0_mem
    · have hinf : (g_ray * TauCeti.pslS) • (∞ : OnePoint ℝ) = h_e • (∞ : OnePoint ℝ) := by
        dsimp [g_ray]
        rw [mul_assoc, mul_assoc, TauCeti.pslS_mul_self, mul_one, mul_smul,
          upperRightHom_smul_infty]
      obtain ⟨t₁, t₂, hlt⟩ := dist_lt_of_smul_infty_eq hinf
        (mul_pos two_pos (collarRadius_pos r ha.ne_one))
      rw [geodesicLine_mul_pslS] at hlt
      have hz₁ : geodesicLine g_ray (-t₁) ∈ L := hEq ▸ ⟨-t₁, rfl⟩
      have hge := dist_ge_two_mul_collarRadius_of_ne_lift r ha hL hLe hL_eq hz₁ ⟨t₂, rfl⟩
      linarith
  set w := collarRadius r a
  have hw_pos : 0 < w := collarRadius_pos r ha.ne_one
  let S : Set ℝ := Set.Icc (n : ℝ) ((n : ℝ) + 1) ∩ geodesicLine g_ray ⁻¹' liftAxesSet r a
  have hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 2 * w ≤ |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂ hne
    obtain ⟨L₁, hL₁, hz₁⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hs₁.2
    obtain ⟨L₂, hL₂, hz₂⟩ := mem_liftAxesSet_iff_exists_isLiftAxis.mp hs₂.2
    have hLne : L₁ ≠ L₂ := by
      intro hEq
      obtain ⟨g₁, hg₁⟩ := hL₁.exists_geodesicLine
      have hsub := TopologicalSpace.geodesicLine_inter_subsingleton
        (g₁ := g_ray) (g₂ := g₁) (hg₁.symm ▸ hne_lift L₁ hL₁)
      have heq_pt : geodesicLine g_ray s₁ = geodesicLine g_ray s₂ :=
        hsub ⟨⟨s₁, rfl⟩, hg₁.symm ▸ hz₁⟩ ⟨⟨s₂, rfl⟩, hg₁.symm ▸ (hEq ▸ hz₂)⟩
      exact hne (geodesicLine_injective g_ray heq_pt)
    have hdist := dist_ge_two_mul_collarRadius_of_ne_lift r ha hL₁ hL₂ hLne hz₁ hz₂
    rwa [dist_geodesicLine] at hdist
  have hS_fin : S.Finite := by
    let f : ℝ → ℤ := fun s ↦ ⌊s / w⌋
    have hf_inj : Set.InjOn f S := by
      intro s₁ hs₁ s₂ hs₂ hf
      by_contra hne
      have h1 : (⌊s₁ / w⌋ : ℝ) ≤ s₁ / w := Int.floor_le _
      have h2 : s₁ / w < (⌊s₁ / w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (⌊s₂ / w⌋ : ℝ) ≤ s₂ / w := Int.floor_le _
      have h4 : s₂ / w < (⌊s₂ / w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hfeq : (⌊s₁ / w⌋ : ℝ) = (⌊s₂ / w⌋ : ℝ) := by exact_mod_cast hf
      have habs : |s₁ / w - s₂ / w| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hw_pos, div_lt_one hw_pos] at habs
      linarith [hsep s₁ hs₁ s₂ hs₂ hne]
    have hf_maps : Set.MapsTo f S (Set.Icc ⌊(n : ℝ) / w⌋ ⌊((n : ℝ) + 1) / w⌋) := by
      intro s hs
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hs.1.1 hw_pos.le),
        Int.floor_mono (div_le_div_of_nonneg_right hs.1.2 hw_pos.le)⟩
    exact Set.Finite.of_finite_image
      ((Set.finite_Icc ⌊(n : ℝ) / w⌋ ⌊((n : ℝ) + 1) / w⌋).subset hf_maps.image_subset) hf_inj
  have hIcc_inf : (Set.Icc (n : ℝ) ((n : ℝ) + 1)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨s, hs_Icc, hs_not⟩ := (hIcc_inf.sdiff hS_fin).nonempty
  exact ⟨s, hs_Icc, fun hmem ↦ hs_not ⟨hs_Icc, hmem⟩⟩

private theorem tendsto_re_of_tendsto_discCoordinate_I_coe {u : ℕ → ℍ} {y : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (u n)) atTop
      (𝓝 (cayleyBoundary (y : OnePoint ℝ) : ℂ))) :
    Tendsto (fun n : ℕ ↦ (u n).re) atTop (𝓝 y) := by
  let invC : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  have hy_den : (y : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have h1sub_ne : (1 : ℂ) - (cayleyBoundary (y : OnePoint ℝ) : ℂ) ≠ 0 := by
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley]
    have heq : (1 : ℂ) - ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I) =
        2 * Complex.I / ((y : ℂ) + Complex.I) := by
      field_simp [hy_den]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hy_den
  have hinv_cont : ContinuousAt invC (cayleyBoundary (y : OnePoint ℝ) : ℂ) :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) h1sub_ne
  have hinv_y : invC (cayleyBoundary (y : OnePoint ℝ) : ℂ) = (y : ℂ) := by
    dsimp only [invC]
    rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley]
    field_simp [hy_den]
    ring_nf
  have hinv_u : ∀ p : ℍ, invC (discCoordinate UpperHalfPlane.I p) = (p : ℂ) := fun p ↦ by
    dsimp only [invC]
    rw [discCoordinate_I_eq]
    have hp_den : (p : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at this
      linarith [UpperHalfPlane.im_pos p]
    field_simp [hp_den]
    ring_nf
  have hlim_coe : Tendsto (fun n : ℕ ↦ ((u n : ℍ) : ℂ)) atTop (𝓝 (y : ℂ)) := by
    have hcomp := hinv_cont.tendsto.comp hlim
    rw [hinv_y] at hcomp
    exact hcomp.congr fun n ↦ hinv_u (u n)
  simpa only [Function.comp_def, UpperHalfPlane.coe_re, Complex.ofReal_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp hlim_coe)

/-- **Boundary shear monotonicity**: along every boundary edge `h_e` of
`complementaryRegion r a x₀`, for every `x > 0` and every `t : ℝ`,
`earthquakeBoundaryMap r ha hx₀ t (h_e • x) = h_e • y` for some `y > 0` satisfying
`0 ≤ t * (y - Real.exp t * x)`. -/
theorem earthquakeBoundaryMap_boundaryEdge_shear {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e)
    (x : ℝ) (hx : 0 < x) (t : ℝ) :
    ∃ y : Set.Ioi (0 : ℝ), 0 ≤ t * ((y : ℝ) - Real.exp t * x) ∧
      earthquakeBoundaryMap r ha hx₀ t (h_e • (x : OnePoint ℝ)) =
        h_e • ((y : ℝ) : OnePoint ℝ) := by
  let g_ray : PSL(2, ℝ) := h_e * upperRightHom x * TauCeti.pslS
  let γ : ℝ → ℍ := geodesicLine g_ray
  have hγ_inv : ∀ s : ℝ, h_e⁻¹ • γ s = x +ᵥ geodesicLine (1 : PSL(2, ℝ)) (-s) := fun s ↦ by
    dsimp only [γ, g_ray]
    rw [smul_geodesicLine, show h_e⁻¹ * (h_e * upperRightHom x * TauCeti.pslS) =
        upperRightHom x * TauCeti.pslS by group,
      ← smul_geodesicLine, TauCeti.UpperHalfPlane.upperRightHom_smul,
      show TauCeti.pslS = 1 * TauCeti.pslS from (one_mul _).symm, geodesicLine_mul_pslS]
  have hγ_re : ∀ s : ℝ, (h_e⁻¹ • γ s : ℍ).re = x := fun s ↦ by
    rw [hγ_inv s, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd, Complex.add_re,
      Complex.ofReal_re, UpperHalfPlane.coe_re, geodesicLine_one_apply]
    simp
  have hγ_lim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (γ (n : ℝ))) atTop
      (𝓝 (cayleyBoundary (h_e • (x : OnePoint ℝ)) : ℂ)) := by
    have hlim_inv : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (h_e⁻¹ • γ (n : ℝ)))
        atTop (𝓝 (cayleyBoundary (x : OnePoint ℝ) : ℂ)) := by
      have hcoe_lim : Tendsto (fun n : ℕ ↦ ((h_e⁻¹ • γ (n : ℝ) : ℍ) : ℂ)) atTop (𝓝 (x : ℂ)) := by
        have heq : ∀ n : ℕ, ((h_e⁻¹ • γ (n : ℝ) : ℍ) : ℂ) =
            (x : ℂ) + ((Real.exp (-(n : ℝ)) : ℝ) : ℂ) * Complex.I := fun n ↦ by
          rw [hγ_inv (n : ℝ), UpperHalfPlane.coe_vadd, coe_geodesicLine_one]
        simp_rw [heq]
        have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hexp0).mul tendsto_const_nhds)
      have hx_den : (x : ℂ) + Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      have hq := (hcoe_lim.sub (tendsto_const_nhds (x := Complex.I))).div
        (hcoe_lim.add (tendsto_const_nhds (x := Complex.I))) hx_den
      rw [cayleyBoundary_coe, TauCeti.coe_boundaryCayley]
      exact hq.congr fun n ↦ (discCoordinate_I_eq _).symm
    simpa only [smul_inv_smul] using tendsto_discCoordinate_I_smul h_e hlim_inv
  choose s hs_Icc hs_not using fun n : ℕ ↦ exists_ray_param_notMem_liftAxesSet r ha he hx n
  let z : ℕ → ℍ := fun n ↦ γ (s n)
  have hdist_zγ : ∀ n : ℕ, dist (z n) (γ (n : ℝ)) ≤ 1 := fun n ↦ by
    dsimp only [z, γ]
    rw [dist_geodesicLine, abs_le]
    exact ⟨by linarith [(hs_Icc n).1], by linarith [(hs_Icc n).2]⟩
  have hγ_top : Tendsto (fun n : ℕ ↦ dist (γ (n : ℝ)) UpperHalfPlane.I) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈max M 0 + dist (γ 0) UpperHalfPlane.I⌉₊, fun n hn ↦ ?_⟩
    have hn' : max M 0 + dist (γ 0) UpperHalfPlane.I ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hdn : dist (γ (n : ℝ)) (γ 0) = (n : ℝ) := by
      dsimp only [γ]; rw [dist_geodesicLine, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)]
    have htri := dist_triangle (γ (n : ℝ)) UpperHalfPlane.I (γ 0)
    rw [dist_comm UpperHalfPlane.I (γ 0)] at htri
    linarith [le_max_left M 0]
  have hz_lim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (z n)) atTop
      (𝓝 (cayleyBoundary (h_e • (x : OnePoint ℝ)) : ℂ)) :=
    tendsto_discCoordinate_I_of_dist_le zero_le_one hγ_top hγ_lim fun n ↦ by
      rw [dist_comm]; exact hdist_zγ n
  have hz_qg : ∀ m n : ℕ, (1 : ℝ)⁻¹ * |(m : ℝ) - n| - 2 ≤ dist (z m) (z n) ∧
      dist (z m) (z n) ≤ 1 * |(m : ℝ) - n| + 2 := fun m n ↦ by
    dsimp only [z, γ]
    rw [dist_geodesicLine, inv_one, one_mul]
    have hsm : |s m - (m : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hs_Icc m).1], by linarith [(hs_Icc m).2]⟩
    have hsn : |s n - (n : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hs_Icc n).1], by linarith [(hs_Icc n).2]⟩
    have hdiff : |(s m - s n) - ((m : ℝ) - n)| ≤ 2 := by
      calc |(s m - s n) - ((m : ℝ) - n)|
          = |(s m - (m : ℝ)) - (s n - (n : ℝ))| := by ring_nf
        _ ≤ |s m - (m : ℝ)| + |s n - (n : ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hsm hsn
        _ = 2 := by norm_num
    have h1 : |(m : ℝ) - n| - |s m - s n| ≤ |(s m - s n) - ((m : ℝ) - n)| := by
      rw [abs_sub_comm (s m - s n)]
      exact abs_sub_abs_le_abs_sub ((m : ℝ) - n) (s m - s n)
    have h2 := abs_sub_abs_le_abs_sub (s m - s n) ((m : ℝ) - n)
    exact ⟨by linarith, by linarith⟩
  have hQI := (isQuasiIsometry_earthquakeMap r ha hx₀ t).1
  have hSmul := (isometry_smul ℍ h_e⁻¹).isQuasiIsometricEmbedding
  have hΦ := hSmul.comp hQI
  have hΦ_lim : Tendsto (fun n : ℕ ↦
      discCoordinate UpperHalfPlane.I (h_e⁻¹ • earthquakeMap r ha hx₀ t (z n))) atTop
      (𝓝 (cayleyBoundary (h_e⁻¹ • earthquakeBoundaryMap r ha hx₀ t
        (h_e • (x : OnePoint ℝ))) : ℂ)) := by
    have h := tendsto_discCoordinate_I_comp_of_quasiGeodesicRay hΦ le_rfl (by norm_num) hz_qg hz_lim
    rw [boundaryMapOfQI_comp hQI hSmul, boundaryMapOfQI_smul] at h
    simpa only [Function.comp_def, earthquakeBoundaryMap_def, boundaryHomeomorphOfQI_apply] using h
  have hΦ_top : Tendsto (fun n : ℕ ↦
      dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z n)) UpperHalfPlane.I) atTop atTop := by
    set L := (1 + |t| * Real.cosh (collarRadius r a / 2) / collarRadius r a) * 1
    have hLpos : 0 < L := hΦ.pos
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨⌈L * (max M 0 + dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0)) UpperHalfPlane.I) + 2⌉₊,
      fun n hn ↦ ?_⟩
    have hn' : L * (max M 0 + dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0)) UpperHalfPlane.I) + 2 ≤
        (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h1 := (hz_qg n 0).1
    simp only [inv_one, one_mul, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
    have h2 := hΦ.le_dist (z n) (z 0)
    simp only [Function.comp_apply, mul_zero, add_zero, sub_zero] at h2
    have h3 : L⁻¹ * ((n : ℝ) - 2) ≤
        dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z n)) (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0)) :=
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hLpos.le)).trans h2
    have h4 : max M 0 + dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0)) UpperHalfPlane.I ≤
        L⁻¹ * ((n : ℝ) - 2) := by
      have := mul_le_mul_of_nonneg_left
        (show L * (max M 0 + dist (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0)) UpperHalfPlane.I) ≤
          (n : ℝ) - 2 by linarith) (inv_nonneg.mpr hLpos.le)
      rwa [inv_mul_cancel_left₀ hLpos.ne'] at this
    have htri := dist_triangle (h_e⁻¹ • earthquakeMap r ha hx₀ t (z n)) UpperHalfPlane.I
      (h_e⁻¹ • earthquakeMap r ha hx₀ t (z 0))
    rw [dist_comm UpperHalfPlane.I _] at htri
    linarith [le_max_left M 0]
  let u : ℕ → ℍ := fun n ↦ h_e⁻¹ • (earthquakeCocycle r ha t x₀ (z n) • z n)
  have hu_lim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (u n)) atTop
      (𝓝 (cayleyBoundary (h_e⁻¹ • earthquakeBoundaryMap r ha hx₀ t
        (h_e • (x : OnePoint ℝ))) : ℂ)) := by
    refine tendsto_discCoordinate_I_of_dist_le
      (mul_nonneg (abs_nonneg t) (Real.cosh_pos (collarRadius r a / 2)).le) hΦ_top hΦ_lim
      fun n ↦ ?_
    dsimp only [u]
    rw [(isometry_smul ℍ h_e⁻¹).dist_eq]
    exact dist_earthquakeMap_raw_le r ha hx₀ t (hs_not n)
  set η : OnePoint ℝ := h_e⁻¹ • earthquakeBoundaryMap r ha hx₀ t (h_e • (x : OnePoint ℝ))
  have hfix := earthquakeBoundaryMap_boundaryEdge_endpoints r ha hx₀ he t
  have hη_ne_infty : η ≠ ∞ := by
    intro hEq
    have h1 : earthquakeBoundaryMap r ha hx₀ t (h_e • (x : OnePoint ℝ)) =
        earthquakeBoundaryMap r ha hx₀ t (h_e • (∞ : OnePoint ℝ)) := by
      rw [hfix.2]
      have h2 := congrArg (h_e • ·) hEq
      dsimp only [η] at h2
      rwa [smul_inv_smul] at h2
    exact OnePoint.coe_ne_infty x (MulAction.injective h_e
      ((earthquakeBoundaryMap r ha hx₀ t).injective h1))
  have hη_ne_zero : η ≠ ((0 : ℝ) : OnePoint ℝ) := by
    intro hEq
    have h1 : earthquakeBoundaryMap r ha hx₀ t (h_e • (x : OnePoint ℝ)) =
        earthquakeBoundaryMap r ha hx₀ t (h_e • ((0 : ℝ) : OnePoint ℝ)) := by
      rw [hfix.1]
      have h2 := congrArg (h_e • ·) hEq
      dsimp only [η] at h2
      rwa [smul_inv_smul] at h2
    have hx0' : (x : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) :=
      MulAction.injective h_e ((earthquakeBoundaryMap r ha hx₀ t).injective h1)
    exact hx.ne' (OnePoint.coe_injective hx0')
  cases hη_eq : η with
  | infty => exact False.elim (hη_ne_infty hη_eq)
  | coe y =>
    have hy_ne : y ≠ 0 := fun h0 ↦ hη_ne_zero (hη_eq.trans (by rw [h0]))
    rw [hη_eq] at hu_lim
    have hre_lim : Tendsto (fun n : ℕ ↦ (u n).re) atTop (𝓝 y) :=
      tendsto_re_of_tendsto_discCoordinate_I_coe hu_lim
    have hu_bounds : ∀ n : ℕ, 0 < (u n).re ∧ 0 ≤ t * ((u n).re - Real.exp t * x) := fun n ↦ by
      have hzR : z n ∈ rightHalfPlane h_e := by
        rw [mem_rightHalfPlane_iff, hγ_re (s n)]; exact hx
      have hb := raw_earthquake_re_bound r ha hx₀ he hzR t
      rwa [hγ_re (s n)] at hb
    have hy_nonneg : 0 ≤ y := ge_of_tendsto' hre_lim fun n ↦ (hu_bounds n).1.le
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg hy_ne.symm
    have hshear_lim : Tendsto (fun n : ℕ ↦ t * ((u n).re - Real.exp t * x)) atTop
        (𝓝 (t * (y - Real.exp t * x))) :=
      tendsto_const_nhds.mul (hre_lim.sub tendsto_const_nhds)
    have hshear : 0 ≤ t * (y - Real.exp t * x) :=
      ge_of_tendsto' hshear_lim fun n ↦ (hu_bounds n).2
    refine ⟨⟨y, hy_pos⟩, hshear, ?_⟩
    have hsm : h_e • η = earthquakeBoundaryMap r ha hx₀ t (h_e • (x : OnePoint ℝ)) :=
      smul_inv_smul h_e _
    rw [← hsm, hη_eq]

/-! ### 3. Orientation Preservation, Fuchsian Representations, and the Twist Theorem -/

/-- `earthquakeBoundaryMap r ha hx₀ t` is orientation-preserving on `OnePoint ℝ`. -/
theorem isOrientationPreservingBoundary_earthquakeBoundaryMap {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    IsOrientationPreservingBoundary (earthquakeBoundaryMap r ha hx₀ t) := by
  obtain ⟨h_e, he⟩ := exists_isBoundaryEdge_of_complementaryRegion r ha hx₀
  let G : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    (pslOnePointHomeomorph h_e).trans
      ((earthquakeBoundaryMap r ha hx₀ t).trans (pslOnePointHomeomorph h_e⁻¹))
  have hfix := earthquakeBoundaryMap_boundaryEdge_endpoints r ha hx₀ he t
  have hG0 : G ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp [G, pslOnePointHomeomorph_apply, hfix.1]
  have hGi : G ∞ = ∞ := by
    simp [G, pslOnePointHomeomorph_apply, hfix.2]
  obtain ⟨⟨y, hy⟩, _, h1⟩ := earthquakeBoundaryMap_boundaryEdge_shear r ha hx₀ he 1 one_pos t
  have hGpos : ∃ y' : ℝ, 0 < y' ∧ G ((1 : ℝ) : OnePoint ℝ) = (y' : OnePoint ℝ) :=
    ⟨y, hy, by simp [G, pslOnePointHomeomorph_apply, h1]⟩
  have hG_orient : IsOrientationPreservingBoundary G :=
    UpperHalfPlane.isOrientationPreservingBoundary_of_fix_zero_infty_pos hG0 hGi hGpos
  have hF_eq : earthquakeBoundaryMap r ha hx₀ t =
      (pslOnePointHomeomorph h_e⁻¹).trans (G.trans (pslOnePointHomeomorph h_e)) := by
    ext ξ
    simp [G, pslOnePointHomeomorph_apply]
  rw [hF_eq]
  exact isOrientationPreservingBoundary_trans (isOrientationPreservingBoundary_psl h_e⁻¹)
    (isOrientationPreservingBoundary_trans hG_orient (isOrientationPreservingBoundary_psl h_e))

/-- Every simple earthquake representation `earthquakeRep r ha hx₀ t` is a marked cocompact
Fuchsian surface representation. -/
theorem isFuchsianSurfaceRep_earthquakeRep {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    IsFuchsianSurfaceRep hg (earthquakeRep r ha hx₀ t) := by
  obtain ⟨_, _, _, ⟨f₀, hf₀⟩, ⟨F₀, hF₀_orient, hF₀_eq⟩⟩ :=
      (isFuchsianSurfaceRep_def hg r.val).mp r.property
  rw [isFuchsianSurfaceRep_def]
  refine ⟨discreteTopology_earthquakeRep_range r ha hx₀ t,
    injective_earthquakeRep r ha hx₀ t,
    compactSpace_quotient_earthquakeRep r ha hx₀ t,
    ⟨f₀.trans (earthquakeHomeomorph r ha hx₀ t), fun b z ↦ ?_⟩,
    ⟨F₀.trans (earthquakeBoundaryMap r ha hx₀ t),
      isOrientationPreservingBoundary_trans hF₀_orient
        (isOrientationPreservingBoundary_earthquakeBoundaryMap r ha hx₀ t),
      fun b ξ ↦ ?_⟩⟩
  · simp only [Homeomorph.trans_apply, hf₀, earthquakeHomeomorph_smul]
  · simp only [Homeomorph.trans_apply, hF₀_eq, earthquakeBoundaryMap_smul]

/-- The earthquake representation packaged as an element of the subtype of marked Fuchsian surface
representations. -/
def earthquakeRepSub {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    { rep : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg rep } :=
  ⟨earthquakeRep r ha hx₀ t, isFuchsianSurfaceRep_earthquakeRep r ha hx₀ t⟩

/-- Definitional unfolding of `earthquakeRepSub`. -/
theorem earthquakeRepSub_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    earthquakeRepSub r ha hx₀ t =
      ⟨earthquakeRep r ha hx₀ t, isFuchsianSurfaceRep_earthquakeRep r ha hx₀ t⟩ := by
  rfl

/-- Underlying homomorphism of `earthquakeRepSub`. -/
@[simp, grind =]
theorem coe_earthquakeRepSub {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (t : ℝ) :
    (earthquakeRepSub r ha hx₀ t).val = earthquakeRep r ha hx₀ t := by
  rfl

/-- The earthquake path `t ↦ mk (earthquakeRepSub r ha hx₀ t)` is continuous in
`TeichmullerSpace hg`. -/
theorem continuous_mk_earthquakeRepSub {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    Continuous (fun t : ℝ ↦ mk (earthquakeRepSub r ha hx₀ t)) := by
  let _ : TopologicalSpace { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    instTopologicalSpaceFuchsianRepSub hg
  refine continuous_mk.comp ?_
  rw [continuous_induced_rng]
  exact continuous_pi fun b ↦ continuous_earthquakeRep_apply r ha hx₀ b

/-- The Teichmüller-space point `mk (earthquakeRepSub r ha hx₀ t)` depends only on `mk r` and `t`,
and not on the representative `r` or the basepoint `x₀ ∉ liftAxesSet r a`. -/
theorem mk_earthquakeRepSub_eq_of_mk_eq {g : ℕ} {hg : 2 ≤ g}
    {r₁ r₂ : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    (hmk : mk r₁ = mk r₂) {a : Orientable g 0} (ha : IsSimpleElt hg a)
    {x₁ x₂ : ℍ} (hx₁ : x₁ ∉ liftAxesSet r₁ a) (hx₂ : x₂ ∉ liftAxesSet r₂ a) (t : ℝ) :
    mk (earthquakeRepSub r₁ ha hx₁ t) = mk (earthquakeRepSub r₂ ha hx₂ t) := by
  obtain ⟨k, hk⟩ := mk_eq_mk_iff.mp hmk
  let r₁' : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨(MulAut.conj k).toMonoidHom.comp r₁.val, r₁.property.conj k⟩
  have hr_eq : r₁' = r₂ := Subtype.ext (MonoidHom.ext fun b ↦ (hk b).symm)
  have hx₁' : k • x₁ ∉ liftAxesSet r₁' a := smul_notMem_liftAxesSet_conj r₁ k hx₁
  have h1 : mk (earthquakeRepSub r₁ ha hx₁ t) = mk (earthquakeRepSub r₁' ha hx₁' t) :=
    mk_eq_mk_iff.mpr ⟨k, fun b ↦ earthquakeRep_conj r₁ k ha hx₁ t b⟩
  have hx₂' : k • x₁ ∉ liftAxesSet r₂ a := hr_eq ▸ hx₁'
  have h2 : mk (earthquakeRepSub r₁' ha hx₁' t) = mk (earthquakeRepSub r₂ ha hx₂' t) := by
    subst hr_eq; rfl
  have h3 : mk (earthquakeRepSub r₂ ha hx₂' t) = mk (earthquakeRepSub r₂ ha hx₂ t) :=
    mk_eq_mk_iff.mpr ⟨(earthquakeCocycle r₂ ha t (k • x₁) x₂)⁻¹, fun b ↦ by
      simpa only [coe_earthquakeRepSub, inv_inv] using
        earthquakeRep_change_basepoint r₂ ha hx₂' hx₂ t b⟩
  exact h1.trans (h2.trans h3)

/-- **Kerckhoff–Wolpert Fenchel–Nielsen twist theorem (complete proof under standard Lean axioms)**:
every point `X : TeichmullerSpace hg` and simple element `a : Orientable g 0` admits a continuous
twist path `gam : C(ℝ, TeichmullerSpace hg)` with `gam 0 = X` lifting, for every representative
`r` of `X` and every basepoint `x₀ ∉ liftAxesSet r a`, to marked Fuchsian surface representations
`r_t` and orientation-preserving equivariant boundary homeomorphisms `F t` fixing
`regionStabilizer r (complementaryRegion r a x₀)` and shearing every boundary edge monotonically. -/
theorem kerckhoff_fenchelNielsenTwist_proof {g : ℕ} (hg : 2 ≤ g)
    (X : TeichmullerSpace hg) {a : Orientable g 0} (ha : IsSimpleElt hg a) :
    ∃ gam : C(ℝ, TeichmullerSpace hg), (gam 0 = X ∧
      ∀ (r : { rep : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg rep }),
        mk r = X → ∀ (x0 : ℍ), x0 ∉ liftAxesSet r a →
        ∃ (r_t : ℝ → { rep : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg rep })
          (F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ)),
          (∀ t : ℝ, mk (r_t t) = gam t) ∧
          (∀ t : ℝ, IsOrientationPreservingBoundary (F t)) ∧
          (∀ (t : ℝ) (b : Orientable g 0) (xi : OnePoint ℝ),
            F t (r.val b • xi) = (r_t t).val b • F t xi) ∧
          (∀ (t : ℝ) (b : Orientable g 0),
            r.val b ∈ regionStabilizer r (complementaryRegion r a x0) → (r_t t).val b = r.val b) ∧
          (∀ (h_e : PSL(2, ℝ)), IsBoundaryEdge r a (complementaryRegion r a x0) h_e →
            ∀ (x : ℝ), 0 < x → ∀ (t : ℝ), ∃ y : Set.Ioi (0 : ℝ),
              0 ≤ t * ((y : ℝ) - Real.exp t * x) ∧
              F t (h_e • (x : OnePoint ℝ)) = h_e • ((y : ℝ) : OnePoint ℝ))) := by
  obtain ⟨r₀, hr₀⟩ := exists_rep X
  obtain ⟨x₀, hx₀⟩ := exists_notMem_liftAxesSet r₀ ha
  refine ⟨⟨fun t ↦ mk (earthquakeRepSub r₀ ha hx₀ t),
    continuous_mk_earthquakeRepSub r₀ ha hx₀⟩, ?_, ?_⟩
  · change mk (earthquakeRepSub r₀ ha hx₀ 0) = X
    have h0 : earthquakeRepSub r₀ ha hx₀ 0 = r₀ :=
      Subtype.ext (earthquakeRep_zero r₀ ha hx₀)
    rw [h0, hr₀]
  · intro r hr x0 hx0
    refine ⟨fun t ↦ earthquakeRepSub r ha hx0 t,
      fun t ↦ earthquakeBoundaryMap r ha hx0 t, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact mk_earthquakeRepSub_eq_of_mk_eq (hr.trans hr₀.symm) ha hx0 hx₀ t
    · intro t
      exact isOrientationPreservingBoundary_earthquakeBoundaryMap r ha hx0 t
    · intro t b xi
      exact earthquakeBoundaryMap_smul r ha hx0 t b xi
    · intro t b hb
      exact earthquakeRep_eq_of_mem_regionStabilizer r ha hx0 t hb
    · intro h_e he x hx t
      exact earthquakeBoundaryMap_boundaryEdge_shear r ha hx0 he x hx t

end PaperLib.Fuchsian.TeichmullerSpace

end
