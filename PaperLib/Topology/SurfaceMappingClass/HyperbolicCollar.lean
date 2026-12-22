module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Disk

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-!
# Right-Angled Hyperbolic Hexagons, Polygon Side-Matching, Fermi Coordinates, and Collar Twists

Re-exports `PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon` and constructs:
1. **Right-angled hyperbolic hexagons (`rightAngledHexagon`)**: `CompactConvexPolygon 6` with all
   interior angles `π / 2` (`interiorAngle_rightAngledHexagon`), side inclusions
   (`rightAngledHexagon_side_subset`), and reflection-gluing identities
   (`rightAngledHexagon_reflection_gluing`).
2. **Radial cone extension and polygon side-matching**: `radialConeHomeomorph`, frontier extension
   (`CompactConvexPolygon.exists_homeomorph_of_frontierHomeomorph`), side-homeomorphism gluing
   (`CompactConvexPolygon.exists_homeomorph_of_sideHomeomorphs`), and proportional-arclength
   matching (`CompactConvexPolygon.exists_homeomorph_matching_sides`).
3. **Global Fermi coordinates (`fermiImag`, `fermiCoord`)**: hyperbolic Pythagorean theorem,
   distance formula (`infDist_fermiCoord_range_geodesicLine`), and tubular collar characterization.
4. **Collar twists and periodic reparametrizations**: two-sided (`collarTwist`,
   `geodesicCollarTwist`), one-sided (`oneSidedCollarTwist`, `geodesicOneSidedCollarTwist`), and
   convex-blend (`stripConvexBlend`, `geodesicCollarReparam`) collar maps with ambient isotopies.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation rotation)

/-! ### 1. Right-Angled Hyperbolic Hexagons -/

section RightAngledHexagon

/-- The 6 orthogonal intersection vertices of a counterclockwise inward triple, indexed by `Fin 6`:
`0: M₂₀ ∩ L₀`, `1: L₀ ∩ M₀₁`, `2: M₀₁ ∩ L₁`, `3: L₁ ∩ M₁₂`, `4: M₁₂ ∩ L₂`, `5: L₂ ∩ M₂₀`. -/
def hexagonVertex {g₀ g₁ g₂ : PSL(2, ℝ)} (h : IsCCWInwardTriple g₀ g₁ g₂) : Fin 6 → ℍ
  | ⟨0, _⟩ => orthoInter (areOrthogonal_commonPerpendicular_right h.areUltraparallel_20)
  | ⟨1, _⟩ => orthoInter (areOrthogonal_left_commonPerpendicular h.areUltraparallel_01)
  | ⟨2, _⟩ => orthoInter (areOrthogonal_commonPerpendicular_right h.areUltraparallel_01)
  | ⟨3, _⟩ => orthoInter (areOrthogonal_left_commonPerpendicular h.areUltraparallel_12)
  | ⟨4, _⟩ => orthoInter (areOrthogonal_commonPerpendicular_right h.areUltraparallel_12)
  | ⟨5, _⟩ => orthoInter (areOrthogonal_left_commonPerpendicular h.areUltraparallel_20)

private theorem hexagonVertex_mul_left (a : PSL(2, ℝ)) {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) (i : Fin 6) :
    hexagonVertex ((isCCWInwardTriple_mul_left a g₀ g₁ g₂).2 h) i = a • hexagonVertex h i := by
  have stepL : ∀ {x y : PSL(2, ℝ)} (hxy : AreUltraparallel x y),
      orthoInter (areOrthogonal_left_commonPerpendicular ((areUltraparallel_mul_left a x y).2 hxy))
        = a • orthoInter (areOrthogonal_left_commonPerpendicular hxy) := fun hxy ↦ by
    rw [orthoInter_eq_of_range_eq rfl (range_commonPerpendicular_mul_left a hxy) _
      ((areOrthogonal_mul_left a _ _).2 (areOrthogonal_left_commonPerpendicular hxy)),
      orthoInter_mul_left]
  have stepR : ∀ {x y : PSL(2, ℝ)} (hxy : AreUltraparallel x y),
      orthoInter (areOrthogonal_commonPerpendicular_right
        ((areUltraparallel_mul_left a x y).2 hxy))
        = a • orthoInter (areOrthogonal_commonPerpendicular_right hxy) := fun hxy ↦ by
    rw [orthoInter_eq_of_range_eq (range_commonPerpendicular_mul_left a hxy) rfl _
      ((areOrthogonal_mul_left a _ _).2 (areOrthogonal_commonPerpendicular_right hxy)),
      orthoInter_mul_left]
  fin_cases i <;> first | exact stepR _ | exact stepL _

private theorem hexagonVertex_rotate {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) (i : Fin 6) :
    hexagonVertex h.rotate i = hexagonVertex h (i + 2) := by
  fin_cases i <;> rfl

private theorem normSq_of_mem_semicircle {k : PSL(2, ℝ)} {a b : ℝ} {z : ℍ} (hab : a ≠ b)
    (h0 : k • ((0 : ℝ) : OnePoint ℝ) = a) (hinf : k • (∞ : OnePoint ℝ) = b)
    (hz : z ∈ Set.range (geodesicLine k)) :
    Complex.normSq (z : ℂ) = (a + b) * z.re - a * b := by
  have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero k z).1 hz
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0 hinf
  rw [hform] at hsf
  have h0' := (mul_eq_zero.1 hsf).resolve_left (mul_ne_zero hκ.ne' (sub_ne_zero.2 hab.symm))
  rw [Complex.normSq_apply] at h0'; rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h0' ⊢
  linarith

private theorem hexagonVertex_side0_side1 {g₀ g₁ g₂ : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂) :
    (∀ j : Fin 6, j ≠ 0 → j ≠ 1 → hexagonVertex h j ∈
      leftHalfPlane (geodesicBetween (hexagonVertex h 0) (hexagonVertex h 1))) ∧
    (∀ j : Fin 6, j ≠ 1 → j ≠ 2 → hexagonVertex h j ∈
      leftHalfPlane (geodesicBetween (hexagonVertex h 1) (hexagonVertex h 2))) := by
  obtain ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hg0, hg10, hg1i, hg20, hg2i⟩ :=
    (isCCWInwardTriple_def _ _ _).1 h
  have hstd : IsCCWInwardTriple pslS (u * g₁) (u * g₂) := by
    rw [← hg0]; exact (isCCWInwardTriple_mul_left u g₀ g₁ g₂).2 h
  have hshift : ∀ i : Fin 6, hexagonVertex hstd i = u • hexagonVertex h i := fun i ↦ by
    simpa only [hg0] using hexagonVertex_mul_left u h i
  have hmap : ∀ {a b j : Fin 6}, hexagonVertex hstd a ≠ hexagonVertex hstd b →
      hexagonVertex hstd j ∈
        leftHalfPlane (geodesicBetween (hexagonVertex hstd a) (hexagonVertex hstd b)) →
      hexagonVertex h j ∈
        leftHalfPlane (geodesicBetween (hexagonVertex h a) (hexagonVertex h b)) :=
    fun {a b j} hne hm ↦ by
      have hne' : hexagonVertex h a ≠ hexagonVertex h b := fun e ↦ hne (by rw [hshift, hshift, e])
      rwa [hshift, hshift, hshift, geodesicBetween_smul u hne', ← smul_leftHalfPlane,
        Set.smul_mem_smul_set_iff] at hm
  suffices hsuff :
      (hexagonVertex hstd 0 ≠ hexagonVertex hstd 1 ∧
        ∀ j : Fin 6, j ≠ 0 → j ≠ 1 → hexagonVertex hstd j ∈
          leftHalfPlane (geodesicBetween (hexagonVertex hstd 0) (hexagonVertex hstd 1))) ∧
      (hexagonVertex hstd 1 ≠ hexagonVertex hstd 2 ∧
        ∀ j : Fin 6, j ≠ 1 → j ≠ 2 → hexagonVertex hstd j ∈
          leftHalfPlane (geodesicBetween (hexagonVertex hstd 1) (hexagonVertex hstd 2))) from
    ⟨fun j hj0 hj1 ↦ hmap hsuff.1.1 (hsuff.1.2 j hj0 hj1),
      fun j hj1 hj2 ↦ hmap hsuff.2.1 (hsuff.2.2 j hj1 hj2)⟩
  generalize u * g₁ = k₁ at hstd hg10 hg1i; generalize u * g₂ = k₂ at hstd hg20 hg2i
  set r₁ : ℝ := √(a₁ * b₁); set r₂ : ℝ := √(a₂ * b₂)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.2 (mul_pos ha₁ (ha₁.trans hab₁))
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  have hr₁_sq : r₁ ^ 2 = a₁ * b₁ := Real.sq_sqrt (mul_pos ha₁ (ha₁.trans hab₁)).le
  have hr₂_sq : r₂ ^ 2 = a₂ * b₂ := Real.sq_sqrt (mul_pos (by linarith) (by linarith)).le
  have hr₁_lt_r₂ : r₁ < r₂ := Real.sqrt_lt_sqrt (mul_pos ha₁ (ha₁.trans hab₁)).le (by nlinarith)
  let m₁ : PSL(2, ℝ) := ↑(dilation (Real.log r₁)) * ↑(rotation (π / 4))
  let m₂ : PSL(2, ℝ) := ↑(dilation (Real.log r₂)) * ↑(rotation (π / 4))
  have hpslS_orth : ∀ s : ℝ, AreOrthogonal pslS (↑(dilation s) * ↑(rotation (π / 4))) := fun s ↦
    (areOrthogonal_of_range_eq (by rw [← one_mul pslS, range_geodesicLine_mul_pslS]) rfl).2
      ((areOrthogonal_iff_exists_range_eq 1 _).2 ⟨s, by rw [one_mul]⟩)
  have hm₀₁_eq : Set.range (geodesicLine (commonPerpendicular hstd.areUltraparallel_01)) =
      Set.range (geodesicLine m₁) :=
    (range_eq_commonPerpendicular_of_areOrthogonal hstd.areUltraparallel_01 (hpslS_orth _) (by
      simpa [m₁, AddChar.map_zero_eq_one, one_mul] using
        areOrthogonal_semicircle_of_swap (c := 0) hr₁_pos hab₁ ha₁.ne' (ha₁.trans hab₁).ne'
          (by rw [hr₁_sq]; ring) hg10 hg1i)).symm
  have hm₂₀_eq : Set.range (geodesicLine (commonPerpendicular hstd.areUltraparallel_20)) =
      Set.range (geodesicLine m₂) :=
    (range_eq_commonPerpendicular_of_areOrthogonal hstd.areUltraparallel_20 (by
      simpa [m₂, AddChar.map_zero_eq_one, one_mul] using
        (areOrthogonal_semicircle_of_swap (c := 0) hr₂_pos hab₂ (by linarith) (by linarith)
          (by rw [hr₂_sq]; ring) hg20 hg2i).symm) (hpslS_orth _).symm).symm
  have hfoot : ∀ {r : ℝ}, geodesicLine (↑(dilation (Real.log r)) * ↑(rotation (π / 4))) 0 =
      geodesicLine pslS (-Real.log r) := fun {r} ↦ by
    rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul,
      rotation_smul_I, ← geodesicLine_one_eq_dilation_smul_I, ← one_mul pslS,
      geodesicLine_mul_pslS, neg_neg]
  have hw0 : hexagonVertex hstd 0 = geodesicLine pslS (-Real.log r₂) :=
    (orthoInter_eq_of_mem _ (hm₂₀_eq ▸ ⟨0, hfoot⟩) ⟨-Real.log r₂, rfl⟩).symm
  have hw1 : hexagonVertex hstd 1 = geodesicLine pslS (-Real.log r₁) :=
    (orthoInter_eq_of_mem _ ⟨-Real.log r₁, rfl⟩ (hm₀₁_eq ▸ ⟨0, hfoot⟩)).symm
  have hw0_ne_w1 : hexagonVertex hstd 0 ≠ hexagonVertex hstd 1 := by
    rw [hw0, hw1]
    exact (geodesicLine_injective pslS).ne (by linarith [Real.log_lt_log hr₁_pos hr₁_lt_r₂])
  have hside0_lh : leftHalfPlane (geodesicBetween (hexagonVertex hstd 0) (hexagonVertex hstd 1)) =
      leftHalfPlane pslS :=
    IsGeodesicFromTo.leftHalfPlane_eq (p := .inl (hexagonVertex hstd 0))
      (q := .inl (hexagonVertex hstd 1)) (isGeodesicFromTo_inl_inl.2 ⟨-Real.log r₂, -Real.log r₁,
        by linarith [Real.log_lt_log hr₁_pos hr₁_lt_r₂], hw0.symm, hw1.symm⟩)
      (isGeodesicFromTo_geodesicBetween hw0_ne_w1)
  have hre_k1 : ∀ z ∈ Set.range (geodesicLine k₁), a₁ < z.re := by
    rintro _ ⟨t, rfl⟩; exact lt_re_geodesicLine hg10 hg1i hab₁ t
  have hre_k2 : ∀ z ∈ Set.range (geodesicLine k₂), a₂ < z.re := by
    rintro _ ⟨t, rfl⟩; exact lt_re_geodesicLine hg20 hg2i hab₂ t
  have hpsl_lh : leftHalfPlane pslS = rightHalfPlane (1 : PSL(2, ℝ)) := by
    rw [← one_mul pslS, leftHalfPlane_mul_pslS]
  have hside0 : ∀ j : Fin 6, j ≠ 0 → j ≠ 1 → hexagonVertex hstd j ∈
      leftHalfPlane (geodesicBetween (hexagonVertex hstd 0) (hexagonVertex hstd 1)) := by
    intro j hj0 hj1; rw [hside0_lh, hpsl_lh, mem_rightHalfPlane_iff, inv_one, one_smul]
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd rfl hj1
    · change 0 < (hexagonVertex hstd 2).re
      linarith [hre_k1 (hexagonVertex hstd 2) (orthoInter_mem_right _)]
    · change 0 < (hexagonVertex hstd 3).re
      linarith [hre_k1 (hexagonVertex hstd 3) (orthoInter_mem_left _)]
    · change 0 < (hexagonVertex hstd 4).re
      linarith [hre_k2 (hexagonVertex hstd 4) (orthoInter_mem_right _)]
    · change 0 < (hexagonVertex hstd 5).re
      linarith [hre_k2 (hexagonVertex hstd 5) (orthoInter_mem_left _)]
  have hm₁_endpoints : (m₁ * pslS) • ((0 : ℝ) : OnePoint ℝ) = ((-r₁ : ℝ) : OnePoint ℝ) ∧
      (m₁ * pslS) • (∞ : OnePoint ℝ) = (r₁ : OnePoint ℝ) :=
    ⟨by rw [mul_smul, pslS_smul_zero, mul_smul, rotation_pi_div_four_smul_infty, dilation_smul_coe,
        Real.exp_log hr₁_pos, mul_neg_one],
      by rw [mul_smul, pslS_smul_infty, mul_smul, rotation_pi_div_four_smul_zero, dilation_smul_coe,
        Real.exp_log hr₁_pos, mul_one]⟩
  have hw1_re : (hexagonVertex hstd 1).re = 0 := by
    rw [hw1, ← one_mul pslS, geodesicLine_mul_pslS, neg_neg, geodesicLine_one_apply]; rfl
  have hw2_re : a₁ < (hexagonVertex hstd 2).re := hre_k1 _ (orthoInter_mem_right _)
  have hw1_ne_w2 : hexagonVertex hstd 1 ≠ hexagonVertex hstd 2 :=
    fun e ↦ by linarith [congrArg UpperHalfPlane.re e]
  have hside1_lh : leftHalfPlane (geodesicBetween (hexagonVertex hstd 1) (hexagonVertex hstd 2)) =
      leftHalfPlane (m₁ * pslS) := by
    obtain ⟨s₁, hs₁⟩ : hexagonVertex hstd 1 ∈ Set.range (geodesicLine (m₁ * pslS)) := by
      rw [range_geodesicLine_mul_pslS, ← hm₀₁_eq]; exact orthoInter_mem_right _
    obtain ⟨s₂, hs₂⟩ : hexagonVertex hstd 2 ∈ Set.range (geodesicLine (m₁ * pslS)) := by
      rw [range_geodesicLine_mul_pslS, ← hm₀₁_eq]; exact orthoInter_mem_left _
    have hs12 : s₁ < s₂ := by
      by_contra hge; rcases (not_lt.1 hge).eq_or_lt with rfl | hgt
      · exact hw1_ne_w2 (hs₁.symm.trans hs₂)
      · have hre := strictMono_re_geodesicLine hm₁_endpoints.1 hm₁_endpoints.2 (by linarith) hgt
        dsimp only at hre; rw [hs₁, hs₂] at hre; linarith
    exact IsGeodesicFromTo.leftHalfPlane_eq (p := .inl (hexagonVertex hstd 1))
      (q := .inl (hexagonVertex hstd 2)) (isGeodesicFromTo_inl_inl.2 ⟨s₁, s₂, hs12, hs₁, hs₂⟩)
      (isGeodesicFromTo_geodesicBetween hw1_ne_w2)
  have hmem_m1_iff :
      ∀ z : ℍ, z ∈ leftHalfPlane (m₁ * pslS) ↔ a₁ * b₁ < Complex.normSq (z : ℂ) := fun z ↦ by
    rw [mem_leftHalfPlane_iff_sideForm_neg]
    obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty
      hm₁_endpoints.1 hm₁_endpoints.2
    rw [hform, show (r₁ - -r₁) / 2 = r₁ by ring, show (-r₁ + r₁) / 2 = 0 by ring,
      Complex.ofReal_zero, sub_zero, hr₁_sq]
    exact ⟨fun hneg ↦ by
        have := neg_of_mul_neg_right hneg (mul_pos hκ (by linarith : 0 < r₁ - -r₁)).le; linarith,
      fun hlt ↦ mul_neg_of_pos_of_neg (mul_pos hκ (by linarith : 0 < r₁ - -r₁)) (by linarith)⟩
  have hw3_norm : a₁ * b₁ < Complex.normSq (hexagonVertex hstd 3 : ℂ) := by
    have hden_pos : 0 < a₂ + b₂ - a₁ - b₁ := by linarith
    set c : ℝ := (a₂ * b₂ - a₁ * b₁) / (a₂ + b₂ - a₁ - b₁)
    have hc_gt_b₁ : b₁ < c := by rw [lt_div_iff₀ hden_pos]; nlinarith
    have hc_lt_a₂ : c < a₂ := by rw [div_lt_iff₀ hden_pos]; nlinarith
    have hrad_eq : (c - a₁) * (c - b₁) = (a₂ - c) * (b₂ - c) := by
      have := div_mul_cancel₀ (a₂ * b₂ - a₁ * b₁) hden_pos.ne'; nlinarith
    have hrad_pos : 0 < (c - a₁) * (c - b₁) := mul_pos (by linarith) (by linarith)
    set ρ : ℝ := √((c - a₁) * (c - b₁)); have hρ_pos : 0 < ρ := Real.sqrt_pos.2 hrad_pos
    have hρ_sq : ρ ^ 2 = (c - a₁) * (c - b₁) := Real.sq_sqrt hrad_pos.le
    let k₁₂ : PSL(2, ℝ) := upperRightHom c * ↑(dilation (Real.log ρ)) * ↑(rotation (π / 4))
    have hk₁₂_eq : Set.range (geodesicLine (commonPerpendicular hstd.areUltraparallel_12)) =
        Set.range (geodesicLine k₁₂) :=
      (range_eq_commonPerpendicular_of_areOrthogonal hstd.areUltraparallel_12
        (areOrthogonal_semicircle_of_swap hρ_pos hab₁ (by linarith) (by linarith)
          hρ_sq.symm hg10 hg1i).symm
        (areOrthogonal_semicircle_of_swap hρ_pos hab₂ (by linarith) (by linarith)
          (by linarith) hg20 hg2i)).symm
    set w3 := hexagonVertex hstd 3
    have hw3_k1 : Complex.normSq (w3 : ℂ) = (a₁ + b₁) * w3.re - a₁ * b₁ :=
      normSq_of_mem_semicircle hab₁.ne hg10 hg1i (orthoInter_mem_left _)
    have hw3_k12 : Complex.normSq (w3 : ℂ) = 2 * c * w3.re - (c ^ 2 - ρ ^ 2) := by
      have h0 := normSq_of_mem_semicircle (by linarith : c + ρ ≠ c - ρ)
        (by simp only [k₁₂, mul_smul, rotation_pi_div_four_smul_zero, dilation_smul_coe,
          Real.exp_log hρ_pos, mul_one, upperRightHom_smul_coe, add_comm])
        (by simp only [k₁₂, mul_smul, rotation_pi_div_four_smul_infty, dilation_smul_coe,
          Real.exp_log hρ_pos, mul_neg_one, upperRightHom_smul_coe]; congr 1; ring)
        (hk₁₂_eq ▸ orthoInter_mem_right
          (areOrthogonal_left_commonPerpendicular hstd.areUltraparallel_12))
      change Complex.normSq (w3 : ℂ) = (c + ρ + (c - ρ)) * w3.re - (c + ρ) * (c - ρ) at h0; linarith
    have hre_eq : (2 * c - (a₁ + b₁)) * w3.re = c * (a₁ + b₁) - 2 * a₁ * b₁ := by
      linarith [hw3_k1, hw3_k12, hρ_sq]
    have hprod_pos : 0 < (2 * c - (a₁ + b₁)) * ((a₁ + b₁) * w3.re - 2 * a₁ * b₁) := by
      rw [show (2 * c - (a₁ + b₁)) * ((a₁ + b₁) * w3.re - 2 * a₁ * b₁) =
        (a₁ + b₁) * ((2 * c - (a₁ + b₁)) * w3.re) - 2 * a₁ * b₁ * (2 * c - (a₁ + b₁)) by ring,
        hre_eq, show (a₁ + b₁) * (c * (a₁ + b₁) - 2 * a₁ * b₁) -
        2 * a₁ * b₁ * (2 * c - (a₁ + b₁)) = c * (b₁ - a₁) ^ 2 by ring]
      exact mul_pos (by linarith) (sq_pos_of_pos (sub_pos.2 hab₁))
    nlinarith
  have hk2_norm :
      ∀ z ∈ Set.range (geodesicLine k₂), a₁ * b₁ < Complex.normSq (z : ℂ) := fun z hz ↦ by
    have hre := hre_k2 z hz
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [UpperHalfPlane.im_pos z]
  have hside1 : ∀ j : Fin 6, j ≠ 1 → j ≠ 2 → hexagonVertex hstd j ∈
      leftHalfPlane (geodesicBetween (hexagonVertex hstd 1) (hexagonVertex hstd 2)) := by
    intro j hj1 hj2; rw [hside1_lh, hmem_m1_iff]
    fin_cases j
    · change a₁ * b₁ < Complex.normSq (hexagonVertex hstd 0 : ℂ)
      rw [hw0, ← one_mul pslS, geodesicLine_mul_pslS, neg_neg, geodesicLine_one_apply,
        Complex.normSq_apply]
      change a₁ * b₁ < (0 : ℝ) * 0 + Real.exp (Real.log r₂) * Real.exp (Real.log r₂)
      rw [Real.exp_log hr₂_pos]; nlinarith [hr₂_sq]
    · exact absurd rfl hj1
    · exact absurd rfl hj2
    · exact hw3_norm
    · exact hk2_norm _ (orthoInter_mem_right _)
    · exact hk2_norm _ (orthoInter_mem_left _)
  exact ⟨⟨hw0_ne_w1, hside0⟩, ⟨hw1_ne_w2, hside1⟩⟩

/-- **Right-angled hyperbolic hexagon**: the 6 orthogonal intersection vertices of a
counterclockwise inward triple `(g₀, g₁, g₂)` and its 3 pairwise common perpendiculars form a
`CompactConvexPolygon 6`. -/
def rightAngledHexagon {g₀ g₁ g₂ : PSL(2, ℝ)} (h : IsCCWInwardTriple g₀ g₁ g₂) :
    CompactConvexPolygon 6 where
  vertex := hexagonVertex h
  three_le := by decide
  vertex_mem_leftHalfPlane i j hji hji' := by
    have hrot1 := hexagonVertex_rotate h
    have hrot2 : ∀ k : Fin 6, hexagonVertex h.rotate.rotate k = hexagonVertex h (k + 4) :=
      fun k ↦ by rw [hexagonVertex_rotate h.rotate, hrot1, add_assoc]; rfl
    have hsh : ∀ {g₀' g₁' g₂' : PSL(2, ℝ)} (h' : IsCCWInwardTriple g₀' g₁' g₂') (d a : Fin 6),
        (∀ k, hexagonVertex h' k = hexagonVertex h (k + d)) → j ≠ a + d → j ≠ a + 1 + d →
        (hexagonVertex h' (j - d) ∈
          leftHalfPlane (geodesicBetween (hexagonVertex h' a) (hexagonVertex h' (a + 1)))) →
        hexagonVertex h j ∈
          leftHalfPlane (geodesicBetween (hexagonVertex h (a + d))
            (hexagonVertex h (a + 1 + d))) := fun h' d a hr _ _ hm ↦ by
      rwa [hr (j - d), hr a, hr (a + 1), sub_add_cancel] at hm
    fin_cases i
    · exact (hexagonVertex_side0_side1 h).1 j hji hji'
    · exact (hexagonVertex_side0_side1 h).2 j hji hji'
    · exact hsh h.rotate 2 0 hrot1 hji hji' ((hexagonVertex_side0_side1 h.rotate).1 (j - 2)
        (fun e ↦ hji (by change j = 2; rw [← sub_add_cancel j 2, e]; decide))
        (fun e ↦ hji' (by change j = 3; rw [← sub_add_cancel j 2, e]; decide)))
    · exact hsh h.rotate 2 1 hrot1 hji hji' ((hexagonVertex_side0_side1 h.rotate).2 (j - 2)
        (fun e ↦ hji (by change j = 3; rw [← sub_add_cancel j 2, e]; decide))
        (fun e ↦ hji' (by change j = 4; rw [← sub_add_cancel j 2, e]; decide)))
    · exact hsh h.rotate.rotate 4 0 hrot2 hji hji'
        ((hexagonVertex_side0_side1 h.rotate.rotate).1 (j - 4)
        (fun e ↦ hji (by change j = 4; rw [← sub_add_cancel j 4, e]; decide))
        (fun e ↦ hji' (by change j = 5; rw [← sub_add_cancel j 4, e]; decide)))
    · exact hsh h.rotate.rotate 4 1 hrot2 hji hji'
        ((hexagonVertex_side0_side1 h.rotate.rotate).2 (j - 4)
        (fun e ↦ hji (by change j = 5; rw [← sub_add_cancel j 4, e]; decide))
        (fun e ↦ hji' (by change j = 0; rw [← sub_add_cancel j 4, e]; decide)))

/-- The vertices of `rightAngledHexagon h` are `hexagonVertex h`. -/
@[simp]
theorem rightAngledHexagon_vertex {g₀ g₁ g₂ : PSL(2, ℝ)} (h : IsCCWInwardTriple g₀ g₁ g₂)
    (i : Fin 6) : (rightAngledHexagon h).vertex i = hexagonVertex h i := by rfl

/-- Every interior angle of `rightAngledHexagon h` is `π / 2`. -/
theorem interiorAngle_rightAngledHexagon {g₀ g₁ g₂ : PSL(2, ℝ)} (h : IsCCWInwardTriple g₀ g₁ g₂)
    (i : Fin 6) : (rightAngledHexagon h).interiorAngle i = π / 2 := by
  rw [CompactConvexPolygon.interiorAngle_def]
  have hp := (rightAngledHexagon h).vertex_ne_vertex_sub_one i
  have hn := (rightAngledHexagon h).vertex_ne_vertex_add_one i
  fin_cases i <;> exact interiorAngle_eq_pi_div_two_of_areOrthogonal _
    (orthoInter_mem_right _) (orthoInter_mem_left _) hp hn

/-- The six sides of `rightAngledHexagon h` lie alternately on `g₀, m₀₁, g₁, m₁₂, g₂, m₂₀`. -/
theorem rightAngledHexagon_side_subset {g₀ g₁ g₂ : PSL(2, ℝ)} (h : IsCCWInwardTriple g₀ g₁ g₂) :
    (rightAngledHexagon h).side 0 ⊆ Set.range (geodesicLine g₀) ∧
    (rightAngledHexagon h).side 1 ⊆
      Set.range (geodesicLine (commonPerpendicular h.areUltraparallel_01)) ∧
    (rightAngledHexagon h).side 2 ⊆ Set.range (geodesicLine g₁) ∧
    (rightAngledHexagon h).side 3 ⊆
      Set.range (geodesicLine (commonPerpendicular h.areUltraparallel_12)) ∧
    (rightAngledHexagon h).side 4 ⊆ Set.range (geodesicLine g₂) ∧
    (rightAngledHexagon h).side 5 ⊆
      Set.range (geodesicLine (commonPerpendicular h.areUltraparallel_20)) := by
  have sub_of : ∀ (i : Fin 6) (k : PSL(2, ℝ)), hexagonVertex h i ∈ Set.range (geodesicLine k) →
      hexagonVertex h (i + 1) ∈ Set.range (geodesicLine k) →
      (rightAngledHexagon h).side i ⊆ Set.range (geodesicLine k) := fun i k h1 h2 ↦ by
    rw [CompactConvexPolygon.side_def]
    exact (geodesicSegment_subset_range_geodesicLine _ _).trans_eq
      (range_geodesicLine_geodesicBetween_of_mem h1 h2
        ((rightAngledHexagon h).vertex_ne_vertex_add_one i))
  exact ⟨sub_of 0 g₀ (orthoInter_mem_right _) (orthoInter_mem_left _),
    sub_of 1 _ (orthoInter_mem_right _) (orthoInter_mem_left _),
    sub_of 2 g₁ (orthoInter_mem_right _) (orthoInter_mem_left _),
    sub_of 3 _ (orthoInter_mem_right _) (orthoInter_mem_left _),
    sub_of 4 g₂ (orthoInter_mem_right _) (orthoInter_mem_left _),
    sub_of 5 _ (orthoInter_mem_right _) (orthoInter_mem_left _)⟩

/-- **Reflection-gluing side identities**: given a reflection factorization on a counterclockwise
inward triple `(l_u, l_v, l_w)`, reflecting across `m_uv` glues the two copies along `m_uv` while
`u` and `v` pair the remaining seam sides pointwise and double the cuff side lengths. -/
theorem rightAngledHexagon_reflection_gluing
    {u v w l_u l_v l_w : PSL(2, ℝ)} {τ_u τ_v τ_w : ℝ} (h : IsCCWInwardTriple l_u l_v l_w)
    (hτw : τ_w ≠ 0) (hu : u = l_u * ↑(dilation τ_u) * l_u⁻¹)
    (hv : v = l_v * ↑(dilation τ_v) * l_v⁻¹) (hw : w = l_w * ↑(dilation τ_w) * l_w⁻¹)
    (hprod : u * v * w = 1) :
    let H := rightAngledHexagon h
    let m_uv := commonPerpendicular h.areUltraparallel_01
    (∀ z ∈ H.side 5, u • geodesicReflection m_uv z = z) ∧
    (∀ z ∈ H.side 3, v • z = geodesicReflection m_uv z) ∧
    dist (H.vertex 0) (H.vertex 1) = |τ_u| / 2 ∧
    dist (H.vertex 2) (H.vertex 3) = |τ_v| / 2 ∧
    dist (H.vertex 4) (H.vertex 5) = |τ_w| / 2 := by
  obtain ⟨hu_r, hv_r, hw_r⟩ := reflection_factorization_of_mul_eq_one hτw hu hv hw hprod
    h.areUltraparallel_01 h.areUltraparallel_12 h.areUltraparallel_20
  have hsub := rightAngledHexagon_side_subset h
  have hcuff : ∀ {a b l : PSL(2, ℝ)} {τ : ℝ} (h1 : AreOrthogonal a l) (h2 : AreOrthogonal l b),
      geodesicReflectionComp a b = l * ↑(dilation τ) * l⁻¹ →
      dist (orthoInter h1) (orthoInter h2) = |τ| / 2 := fun h1 h2 hc ↦ by
    rw [← orthoInter_comm h2]; exact dist_orthoInter_eq_half_abs_of_geodesicReflectionComp _ _ hc
  exact ⟨fun z hz ↦ by
      rw [hu_r, geodesicReflectionComp_smul, geodesicReflection_geodesicReflection]
      exact (geodesicReflection_apply_eq_self_iff _ _).2 (hsub.2.2.2.2.2 hz),
    fun z hz ↦ by
      rw [hv_r, geodesicReflectionComp_smul]; congr 1
      exact (geodesicReflection_apply_eq_self_iff _ _).2 (hsub.2.2.2.1 hz),
    hcuff _ _ (hu_r.symm.trans hu), hcuff _ _ (hv_r.symm.trans hv), hcuff _ _ (hw_r.symm.trans hw)⟩

end RightAngledHexagon

/-! ### 2. Radial Cone Extension and Polygon Side-Matching Homeomorphisms -/

section PolygonSideMatching

private theorem unit_vec_mem_sphere {z : ℂ} (hz : z ≠ 0) :
    ((‖z‖⁻¹ : ℝ) : ℂ) * z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

private def radialConeFun (φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0 else (‖z‖ : ℂ) * (φ ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, unit_vec_mem_sphere hz⟩ : ℂ)

private theorem norm_radialConeFun (φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1) (z : ℂ) :
    ‖radialConeFun φ z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [radialConeFun, hz]
  · rw [radialConeFun, dite_eq_right hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), mem_sphere_zero_iff_norm.1 (φ _).property, mul_one]

private theorem continuous_radialConeFun {φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1}
    (hφ : Continuous φ) : Continuous (radialConeFun φ) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, show radialConeFun φ 0 = 0 by simp [radialConeFun], sub_zero,
      norm_radialConeFun]; simpa [dist_zero_right] using hy
  · let g : ({y : ℂ | y ≠ 0} : Set ℂ) → ℂ := fun y ↦
      (‖(y : ℂ)‖ : ℂ) * (φ ⟨((‖(y : ℂ)‖⁻¹ : ℝ) : ℂ) * (y : ℂ), unit_vec_mem_sphere y.property⟩ : ℂ)
    have hg : Continuous g :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtypeVal)).mul
        (continuous_subtypeVal.comp (hφ.comp (Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_subtypeVal).inv₀
            fun y ↦ norm_ne_zero_iff.2 y.property)).mul continuous_subtypeVal) _)))
    have hcont : ContinuousOn (radialConeFun φ) {y : ℂ | y ≠ 0} :=
      continuousOn_iff_continuous_domRestrict.2 (hg.congr fun y ↦ by
        change g y = radialConeFun φ y.val; rw [radialConeFun, dite_eq_right y.property])
    exact hcont.continuousAt (isOpen_ne.mem_nhds hz)

private theorem radialConeFun_comp_inv (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) (z : ℂ) :
    radialConeFun φ.symm (radialConeFun φ z) = z := by
  by_cases hz : z = 0
  · simp [radialConeFun, hz]
  · set w := radialConeFun φ z; have hnw : ‖w‖ = ‖z‖ := norm_radialConeFun φ z
    have hw0 : w ≠ 0 := fun h0 ↦ hz (norm_eq_zero.1 (by rw [← hnw, h0, norm_zero]))
    have hunit : (⟨((‖w‖⁻¹ : ℝ) : ℂ) * w, unit_vec_mem_sphere hw0⟩ : sphere (0 : ℂ) 1) =
        φ ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, unit_vec_mem_sphere hz⟩ := Subtype.ext (by
      change ((‖w‖⁻¹ : ℝ) : ℂ) * w = _
      rw [hnw, show w = (‖z‖ : ℂ) * (φ ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, unit_vec_mem_sphere hz⟩ : ℂ) by
        rw [show w = radialConeFun φ z from rfl, radialConeFun, dite_eq_right hz],
        ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz),
        Complex.ofReal_one, one_mul])
    rw [radialConeFun, dite_eq_right hw0, hunit, Homeomorph.symm_apply_apply, hnw]
    change (‖z‖ : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz),
      Complex.ofReal_one, one_mul]

/-- **Radial cone (Alexander) extension**: any homeomorphism of `sphere (0 : ℂ) 1` extends
radially to a homeomorphism of `closedBall (0 : ℂ) 1`. -/
def radialConeHomeomorph (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨radialConeFun φ z, by
    rw [mem_closedBall_zero_iff, norm_radialConeFun]; exact mem_closedBall_zero_iff.1 z.property⟩
  invFun z := ⟨radialConeFun φ.symm z, by
    rw [mem_closedBall_zero_iff, norm_radialConeFun]; exact mem_closedBall_zero_iff.1 z.property⟩
  left_inv z := Subtype.ext (radialConeFun_comp_inv φ z)
  right_inv z := Subtype.ext (radialConeFun_comp_inv φ.symm z)
  continuous_toFun := ((continuous_radialConeFun φ.continuous).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_radialConeFun φ.symm.continuous).comp
    continuous_subtypeVal).subtype_mk _

/-- On the unit circle, `radialConeHomeomorph φ` agrees with `φ`. -/
theorem radialConeHomeomorph_apply_mem_sphere (φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ sphere (0 : ℂ) 1) :
    (radialConeHomeomorph φ z : ℂ) = (φ ⟨z, hz⟩ : ℂ) := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hz0 : (z : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  change radialConeFun φ z = (φ ⟨z, hz⟩ : ℂ); rw [radialConeFun, dite_eq_right hz0]
  rw [show (⟨((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ), unit_vec_mem_sphere hz0⟩ : sphere (0 : ℂ) 1) =
    ⟨z, hz⟩ from Subtype.ext (by simp [hnorm]), hnorm, Complex.ofReal_one, one_mul]

private def frontierHomeomorphOfDisk {n : ℕ} [NeZero n] (P : CompactConvexPolygon n)
    (e : P.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hb : ∀ z, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔ ∃ i, (z : ℍ) ∈ P.side i) :
    frontier P.carrier ≃ₜ sphere (0 : ℂ) 1 := by
  have hfr : frontier P.carrier = ⋃ i, P.side i := by
    simpa only [CompactConvexPolygon.carrier_toConvexPolygon,
      CompactConvexPolygon.side_toConvexPolygon] using P.toConvexPolygon.frontier_carrier
  have hmem : ∀ z : P.carrier, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (z : ℍ) ∈ frontier P.carrier :=
    fun z ↦ (hb z).trans (by rw [hfr, Set.mem_iUnion])
  exact
    { toFun := fun z ↦ ⟨e ⟨z, P.isClosed_carrier.frontier_subset z.property⟩, (hmem _).2 z.property⟩
      invFun := fun w ↦ ⟨e.symm ⟨w, sphere_subset_closedBall w.property⟩, (hmem _).1 (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp)
      continuous_toFun := (continuous_subtypeVal.comp (e.continuous.comp
        (continuous_subtypeVal.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp (e.symm.continuous.comp
        (continuous_subtypeVal.subtype_mk _))).subtype_mk _ }

/-- **Boundary-to-interior extension for compact convex polygons**: any homeomorphism between the
frontiers of two compact convex polygons extends to a homeomorphism between their carriers. -/
theorem CompactConvexPolygon.exists_homeomorph_of_frontierHomeomorph
    {n m : ℕ} [NeZero n] [NeZero m] (P : CompactConvexPolygon n) (Q : CompactConvexPolygon m)
    (φ : frontier P.carrier ≃ₜ frontier Q.carrier) :
    ∃ Φ : P.carrier ≃ₜ Q.carrier,
      ∀ (z : ℍ) (hz : z ∈ frontier P.carrier),
        (Φ ⟨z, P.isClosed_carrier.frontier_subset hz⟩ : ℍ) = (φ ⟨z, hz⟩ : ℍ) := by
  obtain ⟨eP, _, hPb⟩ := P.exists_homeomorph_closedBall
  obtain ⟨eQ, _, hQb⟩ := Q.exists_homeomorph_closedBall
  let bP := frontierHomeomorphOfDisk P eP hPb; let bQ := frontierHomeomorphOfDisk Q eQ hQb
  let ψ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := (bP.symm.trans φ).trans bQ
  refine ⟨(eP.trans (radialConeHomeomorph ψ)).trans eQ.symm, fun z hz ↦ ?_⟩
  simp only [Homeomorph.trans_apply]
  have hrad : radialConeHomeomorph ψ (eP ⟨z, P.isClosed_carrier.frontier_subset hz⟩) =
      eQ ⟨φ ⟨z, hz⟩, Q.isClosed_carrier.frontier_subset (φ ⟨z, hz⟩).property⟩ := Subtype.ext (by
    rw [radialConeHomeomorph_apply_mem_sphere ψ (bP ⟨z, hz⟩).property]
    change (bQ (φ (bP.symm (bP ⟨z, hz⟩))) : ℂ) = _; rw [bP.symm_apply_apply]; rfl)
  rw [hrad, eQ.symm_apply_apply]

/-- **Side-gluing extension for compact convex polygons**: any permutation `σ : Fin n ≃ Fin n`
and family of side homeomorphisms `f i : P.side i ≃ₜ Q.side (σ i)` agreeing on side overlaps
extends to a global homeomorphism `Φ : P.carrier ≃ₜ Q.carrier`. -/
theorem CompactConvexPolygon.exists_homeomorph_of_sideHomeomorphs
    {n : ℕ} [NeZero n] (P Q : CompactConvexPolygon n) (σ : Fin n ≃ Fin n)
    (f : ∀ i : Fin n, P.side i ≃ₜ Q.side (σ i))
    (hf : ∀ i j (z : ℍ) (hi : z ∈ P.side i) (hj : z ∈ P.side j),
      (f i ⟨z, hi⟩ : ℍ) = (f j ⟨z, hj⟩ : ℍ))
    (hfinv : ∀ i j (w : ℍ) (hi : w ∈ Q.side (σ i)) (hj : w ∈ Q.side (σ j)),
      ((f i).symm ⟨w, hi⟩ : ℍ) = ((f j).symm ⟨w, hj⟩ : ℍ)) :
    ∃ Φ : P.carrier ≃ₜ Q.carrier,
      ∀ (i : Fin n) (z : ℍ) (hz : z ∈ P.side i),
        (Φ ⟨z, P.side_subset_carrier i hz⟩ : ℍ) = (f i ⟨z, hz⟩ : ℍ) := by
  classical
  have hfrP : frontier P.carrier = ⋃ i, P.side i := by
    simpa only [CompactConvexPolygon.carrier_toConvexPolygon,
      CompactConvexPolygon.side_toConvexPolygon] using P.toConvexPolygon.frontier_carrier
  have hfrQ : frontier Q.carrier = ⋃ i, Q.side i := by
    simpa only [CompactConvexPolygon.carrier_toConvexPolygon,
      CompactConvexPolygon.side_toConvexPolygon] using Q.toConvexPolygon.frontier_carrier
  have hsubP : ∀ i, P.side i ⊆ frontier P.carrier := fun i ↦ hfrP ▸ Set.subset_iUnion _ i
  have hsubQ : ∀ i, Q.side i ⊆ frontier Q.carrier := fun i ↦ hfrQ ▸ Set.subset_iUnion _ i
  have hexP : ∀ z : frontier P.carrier, ∃ i, (z : ℍ) ∈ P.side i := fun z ↦
    Set.mem_iUnion.1 (hfrP ▸ z.property)
  have hexQ : ∀ w : frontier Q.carrier, ∃ i, (w : ℍ) ∈ Q.side (σ i) := fun w ↦
    let ⟨j, hj⟩ := Set.mem_iUnion.1 (hfrQ.subset w.property); ⟨σ.symm j, by simpa using hj⟩
  let gFun : frontier P.carrier → frontier Q.carrier := fun z ↦
    ⟨f (hexP z).choose ⟨z, (hexP z).choose_spec⟩, hsubQ _ (f _ _).property⟩
  let gInv : frontier Q.carrier → frontier P.carrier := fun w ↦
    ⟨(f (hexQ w).choose).symm ⟨w, (hexQ w).choose_spec⟩, hsubP _ ((f _).symm _).property⟩
  have hgFun_eq : ∀ (i : Fin n) (z : frontier P.carrier) (hi : (z : ℍ) ∈ P.side i),
      (gFun z : ℍ) = (f i ⟨z, hi⟩ : ℍ) := fun i z hi ↦ hf _ i z (hexP z).choose_spec hi
  have hgInv_eq : ∀ (i : Fin n) (w : frontier Q.carrier) (hi : (w : ℍ) ∈ Q.side (σ i)),
      (gInv w : ℍ) = ((f i).symm ⟨w, hi⟩ : ℍ) := fun i w hi ↦ hfinv _ i w (hexQ w).choose_spec hi
  let gEquiv : frontier P.carrier ≃ frontier Q.carrier :=
    { toFun := gFun, invFun := gInv
      left_inv := fun z ↦ by
        obtain ⟨i, hi⟩ := hexP z; apply Subtype.ext
        have hm : (gFun z : ℍ) ∈ Q.side (σ i) := by rw [hgFun_eq i z hi]; exact (f i _).property
        rw [hgInv_eq i (gFun z) hm,
          show (⟨(gFun z : ℍ), hm⟩ : Q.side (σ i)) = f i ⟨z, hi⟩ from Subtype.ext (hgFun_eq i z hi),
          Homeomorph.symm_apply_apply]
      right_inv := fun w ↦ by
        obtain ⟨i, hi⟩ := hexQ w; apply Subtype.ext
        have hm : (gInv w : ℍ) ∈ P.side i := by rw [hgInv_eq i w hi]; exact ((f i).symm _).property
        rw [hgFun_eq i (gInv w) hm,
          show (⟨(gInv w : ℍ), hm⟩ : P.side i) = (f i).symm ⟨w, hi⟩ from
            Subtype.ext (hgInv_eq i w hi), Homeomorph.apply_symm_apply] }
  have hcont : Continuous gEquiv := by
    rw [continuous_iff_isClosed]; intro C hC
    let S : Fin n → Set (frontier P.carrier) := fun i ↦ {z | (z : ℍ) ∈ P.side i}
    rw [show gEquiv ⁻¹' C = ⋃ i : Fin n, S i ∩ gEquiv ⁻¹' C by
      ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, S, Set.mem_ofPred_eq]
      exact ⟨fun hz ↦ let ⟨i, hi⟩ := hexP z; ⟨i, hi, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩]
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    have hSi_closed : IsClosed (S i) :=
      (show IsClosed (P.side i) by
        rw [P.side_def]; exact (isCompact_geodesicSegment _ _).isClosed).preimage
        continuous_subtypeVal
    let fi : S i → frontier Q.carrier :=
      fun z ↦ ⟨f i ⟨(z.val : ℍ), z.property⟩, hsubQ (σ i) (f i _).property⟩
    have hfi_cont : Continuous fi :=
      (continuous_subtypeVal.comp ((f i).continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))).subtype_mk _
    have hpre : (Subtype.val : S i → frontier P.carrier) '' (fi ⁻¹' C) = S i ∩ gEquiv ⁻¹' C := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨w, hw⟩, hfiw, h⟩ ↦ h ▸ ⟨hw, by rwa [show gEquiv w = fi ⟨w, hw⟩ from
          Subtype.ext (hgFun_eq i w hw)]⟩,
        fun ⟨hzi, hzC⟩ ↦ ⟨⟨z, hzi⟩, by rwa [show fi ⟨z, hzi⟩ = gEquiv z from
          Subtype.ext (hgFun_eq i z hzi).symm], rfl⟩⟩
    rw [← hpre]; exact hSi_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hfi_cont)
  let hcomp : CompactSpace (frontier P.carrier) := isCompact_iff_compactSpace.1
    (P.isCompact_carrier.of_isClosed_subset isClosed_frontier P.isClosed_carrier.frontier_subset)
  obtain ⟨Φ, hΦ⟩ := P.exists_homeomorph_of_frontierHomeomorph Q
    (@Continuous.homeoOfEquivCompactToT2 _ _ _ _ hcomp _ gEquiv hcont)
  exact ⟨Φ, fun i z hz ↦ (hΦ z (hsubP i hz)).trans (hgFun_eq i ⟨z, hsubP i hz⟩ hz)⟩

/-- Arc-length homeomorphism `[0, 1] ≃ₜ geodesicSegment z w` sending
`t ↦ geodesicLine _ (t * d)`. -/
def geodesicSegmentHomeomorph {z w : ℍ} (h : z ≠ w) :
    Set.Icc (0 : ℝ) 1 ≃ₜ geodesicSegment z w := by
  have hd : 0 < dist z w := dist_pos.2 h
  let fFun : Set.Icc (0 : ℝ) 1 → geodesicSegment z w := fun t ↦
    ⟨geodesicLine (geodesicBetween z w) (t.val * dist z w),
      (mem_geodesicSegment_iff z w _).2 ⟨t.val * dist z w,
        ⟨mul_nonneg t.property.1 hd.le, by nlinarith [t.property.2]⟩, rfl⟩⟩
  have hbij : Function.Bijective fFun :=
    ⟨fun _ _ hab ↦ Subtype.ext (mul_right_cancel₀ hd.ne' (geodesicLine_injective _
        (congrArg Subtype.val hab))),
      fun y ↦ let ⟨s, ⟨hs0, hsd⟩, hsy⟩ := (mem_geodesicSegment_iff z w y.val).1 y.property
        ⟨⟨s / dist z w, div_nonneg hs0 hd.le, (div_le_one hd).2 hsd⟩,
          Subtype.ext (by simp only [fFun, div_mul_cancel₀ _ hd.ne', hsy])⟩⟩
  let hIcc : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact @Continuous.homeoOfEquivCompactToT2 _ _ _ _ hIcc _ (Equiv.ofBijective fFun hbij)
    (((isometry_geodesicLine (geodesicBetween z w)).continuous.comp
      (continuous_subtypeVal.mul continuous_const)).subtype_mk _)

/-- **Proportional-arclength polygon side-matching**: any two compact convex `n`-gons admit a
homeomorphism `P.carrier ≃ₜ Q.carrier` carrying each side `P.side i` onto `Q.side i` by
proportional hyperbolic arclength (and sending `P.vertex i ↦ Q.vertex i`). -/
theorem CompactConvexPolygon.exists_homeomorph_matching_sides
    {n : ℕ} [NeZero n] (P Q : CompactConvexPolygon n) :
    ∃ Φ : P.carrier ≃ₜ Q.carrier,
      (∀ i : Fin n, (Φ ⟨P.vertex i, P.vertex_mem_carrier i⟩ : ℍ) = Q.vertex i) ∧
      (∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        let p := geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
          (t * dist (P.vertex i) (P.vertex (i + 1)))
        let q := geodesicLine (geodesicBetween (Q.vertex i) (Q.vertex (i + 1)))
          (t * dist (Q.vertex i) (Q.vertex (i + 1)))
        ∀ hp : p ∈ P.carrier, (Φ ⟨p, hp⟩ : ℍ) = q) := by
  let eP := fun i : Fin n ↦ geodesicSegmentHomeomorph (P.vertex_ne_vertex_add_one i)
  let eQ := fun i : Fin n ↦ geodesicSegmentHomeomorph (Q.vertex_ne_vertex_add_one i)
  let f : ∀ i : Fin n, P.side i ≃ₜ Q.side i := fun i ↦
    ((eP i).trans (Homeomorph.setCongr (P.side_def i).symm)).symm.trans
      ((eQ i).trans (Homeomorph.setCongr (Q.side_def i).symm))
  have hf_val : ∀ (i : Fin n) (t : Set.Icc (0 : ℝ) 1),
      (f i ⟨geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
        (t.val * dist (P.vertex i) (P.vertex (i + 1))),
        by rw [P.side_def]; exact (eP i t).property⟩ : ℍ) =
      geodesicLine (geodesicBetween (Q.vertex i) (Q.vertex (i + 1)))
        (t.val * dist (Q.vertex i) (Q.vertex (i + 1))) := fun i t ↦ by
    have hsymm : ((eP i).trans (Homeomorph.setCongr (P.side_def i).symm)).symm
        ⟨geodesicLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
          (t.val * dist (P.vertex i) (P.vertex (i + 1))),
          by rw [P.side_def]; exact (eP i t).property⟩ = t :=
      ((eP i).trans (Homeomorph.setCongr (P.side_def i).symm)).injective
        (by rw [Homeomorph.apply_symm_apply]; rfl)
    change ((eQ i) (((eP i).trans (Homeomorph.setCongr (P.side_def i).symm)).symm _) : ℍ) = _
    rw [hsymm]; rfl
  have hf_v0 : ∀ (i : Fin n) (h0 : P.vertex i ∈ P.side i),
      (f i ⟨P.vertex i, h0⟩ : ℍ) = Q.vertex i := fun i h0 ↦ by
    simpa [geodesicLine_geodesicBetween_zero] using hf_val i ⟨0, le_rfl, zero_le_one⟩
  have hf_v1 : ∀ (i : Fin n) (h1 : P.vertex (i + 1) ∈ P.side i),
      (f i ⟨P.vertex (i + 1), h1⟩ : ℍ) = Q.vertex (i + 1) := fun i h1 ↦ by
    simpa [geodesicLine_geodesicBetween_dist] using hf_val i ⟨1, zero_le_one, le_rfl⟩
  have hcompat : ∀ {A B : CompactConvexPolygon n} (g : ∀ i, A.side i → B.side i),
      (∀ i h0, (g i ⟨A.vertex i, h0⟩ : ℍ) = B.vertex i) →
      (∀ i h1, (g i ⟨A.vertex (i + 1), h1⟩ : ℍ) = B.vertex (i + 1)) →
      ∀ i j (z : ℍ) (hi : z ∈ A.side i) (hj : z ∈ A.side j),
        (g i ⟨z, hi⟩ : ℍ) = (g j ⟨z, hj⟩ : ℍ) := fun {A B} g hg0 hg1 i j z hi hj ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have hi' : z ∈ A.toConvexPolygon.side i := by simpa using hi
      have hj' : z ∈ A.toConvexPolygon.side j := by simpa using hj
      have hend : z = A.vertex i ∨ z = A.vertex (i + 1) := by
        by_contra hne; push Not at hne
        exact hij (A.toConvexPolygon.eq_of_mem_side_of_mem_side hi'
          (fun h ↦ hne.1 (Sum.inl.inj (A.vertex_toConvexPolygon i ▸ h).symm))
          (fun h ↦ hne.2 (Sum.inl.inj (A.vertex_toConvexPolygon (i + 1) ▸ h).symm)) hj')
      rcases hend with rfl | rfl
      · rcases A.toConvexPolygon.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side
            (A.vertex_toConvexPolygon i) hj' with rfl | hEq
        · exact absurd rfl hij
        · rw [hg0 i hi]; subst hEq; rw [hg1 j hj]
      · rcases A.toConvexPolygon.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side
            (A.vertex_toConvexPolygon (i + 1)) hj' with hEq | hEq
        · rw [hg1 i hi]; subst hEq; rw [hg0 (i + 1) hj]
        · exact absurd (add_right_cancel hEq) hij
  have hinv_v : ∀ (i : Fin n) {p q : ℍ} (hp : p ∈ P.side i) (hq : q ∈ Q.side i),
      (f i ⟨p, hp⟩ : ℍ) = q → ((f i).symm ⟨q, hq⟩ : ℍ) = p := fun i {p q} hp hq heq ↦
    congrArg Subtype.val ((f i).symm_apply_eq.2 (show ⟨q, hq⟩ = f i ⟨p, hp⟩ from
      Subtype.ext heq.symm))
  obtain ⟨Φ, hΦ⟩ := P.exists_homeomorph_of_sideHomeomorphs Q (Equiv.refl (Fin n)) f
    (hcompat (fun i ↦ f i) hf_v0 hf_v1)
    (hcompat (fun i ↦ (f i).symm)
      (fun i h0 ↦ hinv_v i (by rw [P.side_def]; exact left_mem_geodesicSegment _ _) h0 (hf_v0 i _))
      (fun i h1 ↦
        hinv_v i (by rw [P.side_def]; exact right_mem_geodesicSegment _ _) h1 (hf_v1 i _)))
  exact ⟨Φ, fun i ↦ (hΦ i _ (by rw [P.side_def]; exact left_mem_geodesicSegment _ _)).trans
      (hf_v0 i _),
    fun i t ht _ ↦ (hΦ i _ (by rw [P.side_def]; exact (eP i ⟨t, ht⟩).property)).trans (hf_val i ⟨t,
      ht⟩)⟩

end PolygonSideMatching

/-! ### 3. Global Fermi Collar Coordinates -/

section FermiCoordinates

private def fermiImagFun (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨-Real.exp p.1 * Real.tanh p.2, Real.exp p.1 / Real.cosh p.2⟩
    (div_pos (Real.exp_pos p.1) (Real.cosh_pos p.2))

private def fermiImagInvFun (z : ℍ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * Real.log (Complex.normSq (z : ℂ)), -Real.arsinh (z.re / z.im))

/-- **Global Fermi coordinates about the imaginary axis**:
`(t, r) ↦ e^t (-tanh r + i / cosh r)` is a global homeomorphism `ℝ × ℝ ≃ₜ ℍ`. -/
def fermiImag : ℝ × ℝ ≃ₜ ℍ where
  toFun := fermiImagFun
  invFun := fermiImagInvFun
  left_inv p := by
    rcases p with ⟨t, r⟩
    have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    have hnorm : Complex.normSq (fermiImagFun (t, r) : ℂ) = Real.exp (2 * t) := by
      rw [Complex.normSq_apply]
      change (-Real.exp t * Real.tanh r) * (-Real.exp t * Real.tanh r) +
        (Real.exp t / Real.cosh r) * (Real.exp t / Real.cosh r) = Real.exp (2 * t)
      have hsq : Real.sinh r ^ 2 + 1 = Real.cosh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
      rw [Real.tanh_eq_sinh_div_cosh, show (2 : ℝ) * t = t + t by ring, Real.exp_add]
      field_simp [hcne]; nlinarith [hsq]
    have hdiv : (fermiImagFun (t, r)).re / (fermiImagFun (t, r)).im = -Real.sinh r := by
      change (-Real.exp t * Real.tanh r) / (Real.exp t / Real.cosh r) = -Real.sinh r
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcne, (Real.exp_pos t).ne']
    simp only [fermiImagInvFun, hnorm, Real.log_exp, hdiv, Real.arsinh_neg, Real.arsinh_sinh,
      neg_neg]
    exact Prod.ext (by ring) rfl
  right_inv z := by
    have hy : 0 < z.im := UpperHalfPlane.im_pos z
    have hnsq : 0 < Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; nlinarith
    have hsqne : √(Complex.normSq (z : ℂ)) ≠ 0 := (Real.sqrt_pos.2 hnsq).ne'
    have hexp : Real.exp ((1 / 2 : ℝ) * Real.log (Complex.normSq (z : ℂ))) =
        √(Complex.normSq (z : ℂ)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hnsq, Real.sqrt_eq_rpow]
    have hcosh : Real.cosh (-Real.arsinh (z.re / z.im)) = √(Complex.normSq (z : ℂ)) / z.im := by
      rw [Real.cosh_neg, Real.cosh_arsinh, show 1 + (z.re / z.im) ^ 2 =
        Complex.normSq (z : ℂ) / z.im ^ 2 by
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        field_simp [hy.ne']; ring, Real.sqrt_div hnsq.le, Real.sqrt_sq hy.le]
    apply UpperHalfPlane.ext; apply Complex.ext
    · change -Real.exp ((1 / 2 : ℝ) * Real.log (Complex.normSq (z : ℂ))) *
        Real.tanh (-Real.arsinh (z.re / z.im)) = z.re
      rw [Real.tanh_eq_sinh_div_cosh, hexp, Real.sinh_neg, Real.sinh_arsinh, hcosh]
      field_simp [hy.ne', hsqne]
    · change Real.exp ((1 / 2 : ℝ) * Real.log (Complex.normSq (z : ℂ))) /
        Real.cosh (-Real.arsinh (z.re / z.im)) = z.im
      rw [hexp, hcosh]; field_simp [hy.ne', hsqne]
  continuous_toFun := continuous_induced_rng.2 <|
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((Continuous.congr (g := fun p : ℝ × ℝ ↦ -Real.exp p.1 * Real.tanh p.2)
        ((Real.continuous_exp.comp continuous_fst).neg.mul
          ((Real.continuous_sinh.comp continuous_snd).div (Real.continuous_cosh.comp continuous_snd)
            fun p ↦ (Real.cosh_pos p.2).ne'))
        fun p ↦ by simp [Real.tanh_eq_sinh_div_cosh]).prodMk
        ((Real.continuous_exp.comp continuous_fst).div (Real.continuous_cosh.comp continuous_snd)
          fun p ↦ (Real.cosh_pos p.2).ne'))).congr fun _ ↦ by apply Complex.ext <;> rfl
  continuous_invFun :=
    (continuous_const.mul ((Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe).log
      fun z ↦ by
        change Complex.normSq (z : ℂ) ≠ 0
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        nlinarith [UpperHalfPlane.im_pos z])).prodMk
      (Real.continuous_arsinh.comp
        ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).div
          (Complex.continuous_im.comp UpperHalfPlane.continuous_coe)
          fun z ↦ (UpperHalfPlane.im_pos z).ne')).neg

private theorem fermiImag_apply (t r : ℝ) : fermiImag (t, r) = fermiImagFun (t, r) := rfl

private def pslSmulHomeomorph (g : PSL(2, ℝ)) : ℍ ≃ₜ ℍ where
  toFun z := g • z
  invFun z := g⁻¹ • z
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := (isometry_smul ℍ g).continuous
  continuous_invFun := (isometry_smul ℍ g⁻¹).continuous

/-- **Global Fermi coordinates about an arbitrary geodesic `g : PSL(2, ℝ)`**:
`fermiCoord g (t, r) = g • fermiImag (t, r)`. -/
def fermiCoord (g : PSL(2, ℝ)) : ℝ × ℝ ≃ₜ ℍ := fermiImag.trans (pslSmulHomeomorph g)

/-- Unfolding lemma for `fermiCoord`. -/
theorem fermiCoord_apply (g : PSL(2, ℝ)) (t r : ℝ) :
    fermiCoord g (t, r) = g • fermiImag (t, r) := by rfl

/-- Along `r = 0`, `fermiCoord g` parametrizes `geodesicLine g` by signed hyperbolic arclength. -/
@[simp]
theorem fermiCoord_zero_snd (g : PSL(2, ℝ)) (t : ℝ) :
    fermiCoord g (t, 0) = geodesicLine g t := by
  rw [fermiCoord_apply, show geodesicLine g t = g • geodesicLine 1 t by
    rw [smul_geodesicLine, mul_one]]
  congr 1; apply UpperHalfPlane.ext; rw [fermiImag_apply, geodesicLine_one_apply]
  apply Complex.ext <;> simp [fermiImagFun]

/-- Shifting the first Fermi coordinate by `τ` corresponds to the hyperbolic translation
`g * dilation τ * g⁻¹` along `g`. -/
theorem fermiCoord_add_fst (g : PSL(2, ℝ)) (t τ r : ℝ) :
    fermiCoord g (t + τ, r) = (g * ↑(dilation τ) * g⁻¹) • fermiCoord g (t, r) := by
  rw [fermiCoord_apply, fermiCoord_apply, mul_smul, mul_smul, inv_smul_smul]; congr 1
  apply UpperHalfPlane.ext; rw [UpperHalfPlane.pslMk_smul, coe_dilation_smul, fermiImag_apply,
    fermiImag_apply]; apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    change -Real.exp (t + τ) * Real.tanh r = Real.exp τ * (-Real.exp t * Real.tanh r)
    rw [Real.exp_add]; ring
  · rw [Complex.im_ofReal_mul]
    change Real.exp (t + τ) / Real.cosh r = Real.exp τ * (Real.exp t / Real.cosh r)
    rw [Real.exp_add]; ring

/-- Reflection across `g` negates the signed distance coordinate `r`. -/
theorem geodesicReflection_fermiCoord (g : PSL(2, ℝ)) (t r : ℝ) :
    geodesicReflection g (fermiCoord g (t, r)) = fermiCoord g (t, -r) := by
  rw [fermiCoord_apply, fermiCoord_apply, geodesicReflection_apply, inv_smul_smul]; congr 1
  apply UpperHalfPlane.ext; apply Complex.ext
  · rw [UpperHalfPlane.coe_re, imaginaryAxisReflection_re, fermiImag_apply, fermiImag_apply]
    change -(-Real.exp t * Real.tanh r) = -Real.exp t * Real.tanh (-r); rw [Real.tanh_neg]; ring
  · rw [UpperHalfPlane.coe_im, imaginaryAxisReflection_im, fermiImag_apply, fermiImag_apply]
    change Real.exp t / Real.cosh r = Real.exp t / Real.cosh (-r); rw [Real.cosh_neg]

/-- `fermiCoord g (t, r)` lies in `leftHalfPlane g` iff `0 < r`. -/
theorem fermiCoord_mem_leftHalfPlane_iff (g : PSL(2, ℝ)) (t r : ℝ) :
    fermiCoord g (t, r) ∈ leftHalfPlane g ↔ 0 < r := by
  rw [fermiCoord_apply, mem_leftHalfPlane_iff, inv_smul_smul]
  change -Real.exp t * Real.tanh r < 0 ↔ 0 < r
  rw [neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left (Real.exp_pos t), Real.tanh_eq_sinh_div_cosh,
    div_pos_iff_of_pos_right (Real.cosh_pos r), Real.sinh_pos_iff]

/-- **Hyperbolic Pythagorean theorem in Fermi coordinates**:
`cosh (dist (fermiCoord g (t, r)) (geodesicLine g s)) = cosh (t - s) * cosh r`. -/
theorem cosh_dist_fermiCoord_geodesicLine (g : PSL(2, ℝ)) (t r s : ℝ) :
    Real.cosh (dist (fermiCoord g (t, r)) (geodesicLine g s)) =
      Real.cosh (t - s) * Real.cosh r := by
  rw [fermiCoord_apply, show geodesicLine g s = g • geodesicLine 1 s by
    rw [smul_geodesicLine, mul_one], (isometry_smul ℍ g).dist_eq, UpperHalfPlane.cosh_dist,
    Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, fermiImag_apply, geodesicLine_one_apply]
  change 1 + (((-Real.exp t * Real.tanh r - 0) * (-Real.exp t * Real.tanh r - 0) +
      (Real.exp t / Real.cosh r - Real.exp s) * (Real.exp t / Real.cosh r - Real.exp s)) /
    (2 * (Real.exp t / Real.cosh r) * Real.exp s)) = Real.cosh (t - s) * Real.cosh r
  have hsq : Real.sinh r ^ 2 + 1 = Real.cosh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_eq (t - s), Real.exp_sub, Real.exp_neg, Real.exp_sub,
    inv_div]
  field_simp [(Real.cosh_pos r).ne', (Real.exp_pos t).ne', (Real.exp_pos s).ne']; nlinarith [hsq]

/-- The hyperbolic distance from `fermiCoord g (t, r)` to `geodesicLine g t` is `|r|`. -/
theorem dist_fermiCoord_geodesicLine_self (g : PSL(2, ℝ)) (t r : ℝ) :
    dist (fermiCoord g (t, r)) (geodesicLine g t) = |r| := by
  have h := cosh_dist_fermiCoord_geodesicLine g t r t
  rw [sub_self, Real.cosh_zero, one_mul] at h
  simpa [abs_of_nonneg dist_nonneg] using
    le_antisymm (Real.cosh_le_cosh.1 h.le) (Real.cosh_le_cosh.1 h.ge)

/-- **Exact distance to the geodesic axis**: the infimal hyperbolic distance from
`fermiCoord g (t, r)` to `Set.range (geodesicLine g)` equals `|r|`. -/
theorem infDist_fermiCoord_range_geodesicLine (g : PSL(2, ℝ)) (t r : ℝ) :
    Metric.infDist (fermiCoord g (t, r)) (Set.range (geodesicLine g)) = |r| :=
  le_antisymm (by
      rw [← dist_fermiCoord_geodesicLine_self g t r]; exact Metric.infDist_le_dist_of_mem ⟨t, rfl⟩)
    ((Metric.le_infDist (Set.range_nonempty _)).2 <| by
      rintro _ ⟨s, rfl⟩
      have hle : Real.cosh r ≤ Real.cosh (dist (fermiCoord g (t, r)) (geodesicLine g s)) := by
        rw [cosh_dist_fermiCoord_geodesicLine]
        exact le_mul_of_one_le_left (Real.cosh_pos r).le (Real.one_le_cosh (t - s))
      simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 hle)

/-- **Tubular collar characterization**: `fermiCoord g` maps the open strip `ℝ × (-w, w)` onto the
open `w`-collar `{z | infDist z (range (geodesicLine g)) < w}`. -/
theorem fermiCoord_image_strip (g : PSL(2, ℝ)) {w : ℝ} :
    fermiCoord g '' (Set.univ ×ˢ Set.Ioo (-w) w) =
      {z : ℍ | Metric.infDist z (Set.range (geodesicLine g)) < w} := by
  ext z
  exact ⟨by rintro ⟨⟨t, r⟩, ⟨_, hr⟩, rfl⟩
            simpa [infDist_fermiCoord_range_geodesicLine, abs_lt] using hr,
    fun hz ↦ by
      rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
      have hz_eq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
      exact ⟨(t, r), ⟨trivial, by
        simpa [← hz_eq, infDist_fermiCoord_range_geodesicLine, abs_lt] using hz⟩, hz_eq⟩⟩

end FermiCoordinates

/-! ### 4. Linear Collar Twists, Periodic Reparametrizations, and Ambient Isotopies -/

section CollarTwist

/-- Symmetric piecewise-linear collar cutoff: `1` at `r = 0`, `0` for `|r| ≥ w`. -/
def collarCutoff (w r : ℝ) : ℝ := max 0 (min 1 (1 - |r| / w))

/-- Unfolding lemma for `collarCutoff`. -/
theorem collarCutoff_def (w r : ℝ) : collarCutoff w r = max 0 (min 1 (1 - |r| / w)) := by rfl

/-- `collarCutoff w` is continuous. -/
theorem continuous_collarCutoff (w : ℝ) : Continuous (collarCutoff w) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const w)))

/-- `collarCutoff w r` lies in `[0, 1]`. -/
theorem collarCutoff_mem_Icc (w r : ℝ) : collarCutoff w r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `collarCutoff w 0 = 1`. -/
@[simp] theorem collarCutoff_zero (w : ℝ) : collarCutoff w 0 = 1 := by simp [collarCutoff_def]

/-- `collarCutoff w r = 0` whenever `w > 0` and `w ≤ |r|`. -/
theorem collarCutoff_eq_zero_of_le_abs {w r : ℝ} (hw : 0 < w) (hr : w ≤ |r|) :
    collarCutoff w r = 0 := by
  have h2 : 1 - |r| / w ≤ 0 := by linarith [(one_le_div hw).2 hr]
  rw [collarCutoff_def, min_eq_right (h2.trans zero_le_one), max_eq_left h2]

/-- One-sided piecewise-linear collar cutoff: `1` for `r ≤ 0`, `0` for `r ≥ w`. -/
def oneSidedCollarCutoff (w r : ℝ) : ℝ := max 0 (min 1 (1 - r / w))

/-- Unfolding lemma for `oneSidedCollarCutoff`. -/
theorem oneSidedCollarCutoff_def (w r : ℝ) :
    oneSidedCollarCutoff w r = max 0 (min 1 (1 - r / w)) := by rfl

/-- `oneSidedCollarCutoff w` is continuous. -/
theorem continuous_oneSidedCollarCutoff (w : ℝ) : Continuous (oneSidedCollarCutoff w) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_id.div_const w)))

/-- `oneSidedCollarCutoff w r` lies in `[0, 1]`. -/
theorem oneSidedCollarCutoff_mem_Icc (w r : ℝ) :
    oneSidedCollarCutoff w r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `oneSidedCollarCutoff w r = 1` for `w > 0` and `r ≤ 0`. -/
theorem oneSidedCollarCutoff_of_nonpos {w r : ℝ} (hw : 0 < w) (hr : r ≤ 0) :
    oneSidedCollarCutoff w r = 1 := by
  have h1 : r / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr hw.le
  rw [oneSidedCollarCutoff_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `oneSidedCollarCutoff w r = 0` for `w > 0` and `w ≤ r`. -/
theorem oneSidedCollarCutoff_of_le {w r : ℝ} (hw : 0 < w) (hr : w ≤ r) :
    oneSidedCollarCutoff w r = 0 := by
  have h2 : 1 - r / w ≤ 0 := by linarith [(one_le_div hw).2 hr]
  rw [oneSidedCollarCutoff_def, min_eq_right (h2.trans zero_le_one), max_eq_left h2]

/-- Horizontal shear `(t, r) ↦ (t + f r, r)` as a homeomorphism of `ℝ × ℝ`. -/
def stripShear (f : ℝ → ℝ) (hf : Continuous f) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add (hf.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hf.comp continuous_snd)).prodMk continuous_snd

/-- Unfolding lemma for `stripShear`. -/
@[simp] theorem stripShear_apply (f : ℝ → ℝ) (hf : Continuous f) (t r : ℝ) :
    stripShear f hf (t, r) = (t + f r, r) := by rfl

/-- Symmetric two-sided linear collar twist on `ℝ × ℝ`: shifts `r = 0` by `α` and equals the
identity on `|r| ≥ w`. -/
def collarTwist (w α : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  stripShear (fun r ↦ α * collarCutoff w r) (continuous_const.mul (continuous_collarCutoff w))

/-- Ambient isotopy `s ↦ collarTwist w (s * α)` from the identity (`s = 0`) to `collarTwist w α`
(`s = 1`), fixing `|r| ≥ w` and commuting with all horizontal translations. -/
def collarTwistIsotopy (w α s : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ := collarTwist w (s * α)

/-- Unfolding lemma for `collarTwist`. -/
theorem collarTwist_apply (w α t r : ℝ) :
    collarTwist w α (t, r) = (t + α * collarCutoff w r, r) := by rfl

/-- `collarTwist w α` shifts the axis `r = 0` by `α`. -/
@[simp] theorem collarTwist_axis (w α t : ℝ) : collarTwist w α (t, 0) = (t + α, 0) := by
  simp [collarTwist_apply]

/-- `collarTwist w α` is the identity outside the `w`-collar (`|r| ≥ w`). -/
theorem collarTwist_outside {w r : ℝ} (hw : 0 < w) (hr : w ≤ |r|) (α t : ℝ) :
    collarTwist w α (t, r) = (t, r) := by
  simp [collarTwist_apply, collarCutoff_eq_zero_of_le_abs hw hr]

/-- `collarTwist w α` commutes with every horizontal translation `(t, r) ↦ (t + τ, r)`. -/
theorem collarTwist_comm_translate (w α τ t r : ℝ) :
    collarTwist w α (t + τ, r) =
      ((collarTwist w α (t, r)).1 + τ, (collarTwist w α (t, r)).2) := by
  simp only [collarTwist_apply]; exact Prod.ext (by ring) rfl

/-- `collarTwistIsotopy w α` is jointly continuous in `(s, p)`. -/
theorem continuous_collarTwistIsotopy (w α : ℝ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ collarTwistIsotopy w α q.1 q.2) :=
  ((continuous_fst.comp continuous_snd).add
    ((continuous_fst.mul continuous_const).mul
      ((continuous_collarCutoff w).comp (continuous_snd.comp continuous_snd)))).prodMk
    (continuous_snd.comp continuous_snd)

/-- At `s = 0`, `collarTwistIsotopy w α 0` is the identity. -/
@[simp]
theorem collarTwistIsotopy_zero (w α : ℝ) : collarTwistIsotopy w α 0 = Homeomorph.refl _ := by
  ext ⟨t, r⟩ <;> simp [collarTwistIsotopy, collarTwist_apply]

/-- At `s = 1`, `collarTwistIsotopy w α 1` is `collarTwist w α`. -/
@[simp] theorem collarTwistIsotopy_one (w α : ℝ) : collarTwistIsotopy w α 1 = collarTwist w α := by
  ext ⟨t, r⟩ <;> simp [collarTwistIsotopy, collarTwist_apply]

/-- One-sided linear collar twist on `ℝ × ℝ`: acts as rigid shift `(t + α, r)` on `r ≤ 0` and
as the identity on `r ≥ w`. -/
def oneSidedCollarTwist (w α : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  stripShear (fun r ↦ α * oneSidedCollarCutoff w r)
    (continuous_const.mul (continuous_oneSidedCollarCutoff w))

/-- Ambient isotopy `s ↦ oneSidedCollarTwist w (s * α)` from `id` to `oneSidedCollarTwist w α`. -/
def oneSidedCollarTwistIsotopy (w α s : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ := oneSidedCollarTwist w (s * α)

/-- Unfolding lemma for `oneSidedCollarTwist`. -/
theorem oneSidedCollarTwist_apply (w α t r : ℝ) :
    oneSidedCollarTwist w α (t, r) = (t + α * oneSidedCollarCutoff w r, r) := by rfl

/-- On `r ≤ 0`, `oneSidedCollarTwist w α` is rigid translation by `α`. -/
theorem oneSidedCollarTwist_nonpos {w r : ℝ} (hw : 0 < w) (hr : r ≤ 0) (α t : ℝ) :
    oneSidedCollarTwist w α (t, r) = (t + α, r) := by
  simp [oneSidedCollarTwist_apply, oneSidedCollarCutoff_of_nonpos hw hr]

/-- On `r ≥ w`, `oneSidedCollarTwist w α` is the identity. -/
theorem oneSidedCollarTwist_outside {w r : ℝ} (hw : 0 < w) (hr : w ≤ r) (α t : ℝ) :
    oneSidedCollarTwist w α (t, r) = (t, r) := by
  simp [oneSidedCollarTwist_apply, oneSidedCollarCutoff_of_le hw hr]

/-- `oneSidedCollarTwistIsotopy w α` is jointly continuous in `(s, p)`. -/
theorem continuous_oneSidedCollarTwistIsotopy (w α : ℝ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ oneSidedCollarTwistIsotopy w α q.1 q.2) :=
  ((continuous_fst.comp continuous_snd).add
    ((continuous_fst.mul continuous_const).mul
      ((continuous_oneSidedCollarCutoff w).comp (continuous_snd.comp continuous_snd)))).prodMk
    (continuous_snd.comp continuous_snd)

private theorem geodesic_stripShear_smul_conj_dilation (g : PSL(2, ℝ)) (f : ℝ → ℝ)
    (hf : Continuous f) (τ : ℝ) (z : ℍ) :
    ((fermiCoord g).symm.trans ((stripShear f hf).trans (fermiCoord g)))
        ((g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) •
        ((fermiCoord g).symm.trans ((stripShear f hf).trans (fermiCoord g))) z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, ← fermiCoord_add_fst]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, stripShear_apply]
  rw [show t + τ + f r = (t + f r) + τ by ring, fermiCoord_add_fst]

/-- **Hyperbolic collar twist along a geodesic `g`**: pushes `collarTwist w α` forward to `ℍ`
via `fermiCoord g`. -/
def geodesicCollarTwist (g : PSL(2, ℝ)) (w α : ℝ) : ℍ ≃ₜ ℍ :=
  (fermiCoord g).symm.trans ((collarTwist w α).trans (fermiCoord g))

/-- Ambient isotopy `s ↦ geodesicCollarTwist g w (s * α)` from the identity to
`geodesicCollarTwist g w α`. -/
def geodesicCollarTwistIsotopy (g : PSL(2, ℝ)) (w α s : ℝ) : ℍ ≃ₜ ℍ :=
  geodesicCollarTwist g w (s * α)

/-- On the geodesic `g`, `geodesicCollarTwist g w α` translates by `α`. -/
theorem geodesicCollarTwist_geodesicLine (g : PSL(2, ℝ)) (w α t : ℝ) :
    geodesicCollarTwist g w α (geodesicLine g t) = geodesicLine g (t + α) := by
  rw [← fermiCoord_zero_snd g t, ← fermiCoord_zero_snd g (t + α)]
  simp only [geodesicCollarTwist, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    collarTwist_axis]

/-- Outside the `w`-collar around `g`, `geodesicCollarTwist g w α` is the identity. -/
theorem geodesicCollarTwist_eq_self_of_le_infDist (g : PSL(2, ℝ)) {w : ℝ} (hw : 0 < w)
    (α : ℝ) {z : ℍ} (hz : w ≤ Metric.infDist z (Set.range (geodesicLine g))) :
    geodesicCollarTwist g w α z = z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at hz
  simp only [geodesicCollarTwist, Homeomorph.trans_apply, hp, collarTwist_outside hw hz, hzeq]

/-- `geodesicCollarTwist g w α` commutes with every hyperbolic translation
`g * dilation τ * g⁻¹`. -/
theorem geodesicCollarTwist_smul_conj_dilation (g : PSL(2, ℝ)) (w α τ : ℝ) (z : ℍ) :
    geodesicCollarTwist g w α ((g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) • geodesicCollarTwist g w α z :=
  geodesic_stripShear_smul_conj_dilation g _ _ τ z

/-- `geodesicCollarTwistIsotopy g w α` is jointly continuous in `(s, z)`. -/
theorem continuous_geodesicCollarTwistIsotopy (g : PSL(2, ℝ)) (w α : ℝ) :
    Continuous (fun q : ℝ × ℍ ↦ geodesicCollarTwistIsotopy g w α q.1 q.2) :=
  (fermiCoord g).continuous.comp ((continuous_collarTwistIsotopy w α).comp
    (continuous_fst.prodMk ((fermiCoord g).symm.continuous.comp continuous_snd)))

/-- At `s = 0`, `geodesicCollarTwistIsotopy g w α 0` is the identity. -/
@[simp] theorem geodesicCollarTwistIsotopy_zero (g : PSL(2, ℝ)) (w α : ℝ) :
    geodesicCollarTwistIsotopy g w α 0 = Homeomorph.refl _ := by
  ext z
  simp only [geodesicCollarTwistIsotopy, zero_mul, geodesicCollarTwist, Homeomorph.trans_apply,
    Homeomorph.refl_apply]
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  rw [collarTwist_apply, zero_mul, add_zero, ← hp, Homeomorph.apply_symm_apply]; rfl

/-- At `s = 1`, `geodesicCollarTwistIsotopy g w α 1` is `geodesicCollarTwist g w α`. -/
@[simp] theorem geodesicCollarTwistIsotopy_one (g : PSL(2, ℝ)) (w α : ℝ) :
    geodesicCollarTwistIsotopy g w α 1 = geodesicCollarTwist g w α := by
  ext z; simp [geodesicCollarTwistIsotopy]

/-- **One-sided hyperbolic collar twist along `g`**: rigid translation by `g * dilation α * g⁻¹`
on `r ≤ 0`, identity on `r ≥ w`, commuting with all translations along `g`. -/
def geodesicOneSidedCollarTwist (g : PSL(2, ℝ)) (w α : ℝ) : ℍ ≃ₜ ℍ :=
  (fermiCoord g).symm.trans ((oneSidedCollarTwist w α).trans (fermiCoord g))

/-- Ambient isotopy for `geodesicOneSidedCollarTwist`. -/
def geodesicOneSidedCollarTwistIsotopy (g : PSL(2, ℝ)) (w α s : ℝ) : ℍ ≃ₜ ℍ :=
  geodesicOneSidedCollarTwist g w (s * α)

/-- `geodesicOneSidedCollarTwist g w α` commutes with every translation `g * dilation τ * g⁻¹`. -/
theorem geodesicOneSidedCollarTwist_smul_conj_dilation (g : PSL(2, ℝ)) (w α τ : ℝ) (z : ℍ) :
    geodesicOneSidedCollarTwist g w α ((g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) • geodesicOneSidedCollarTwist g w α z :=
  geodesic_stripShear_smul_conj_dilation g _ _ τ z

/-- **Convex-blend collar reparametrization**: for any strictly increasing homeomorphism
`h : ℝ ≃ₜ ℝ` with bounded displacement `|h t - t| ≤ B` and any continuous cutoff `χ : ℝ → ℝ`
valued in `[0, 1]`, `(t, r) ↦ ((1 - χ r) * t + χ r * h t, r)` is a homeomorphism of `ℝ × ℝ`. -/
def stripConvexBlend (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {B : ℝ} (hB : ∀ t, |h t - t| ≤ B)
    (χ : ℝ → ℝ) (hχ_cont : Continuous χ) (hχ_mem : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1) :
    ℝ × ℝ ≃ₜ ℝ × ℝ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((1 - χ p.2) * p.1 + χ p.2 * h p.1, p.2)
  have hF_cont : Continuous F :=
    (((continuous_const.sub (hχ_cont.comp continuous_snd)).mul continuous_fst).add
      ((hχ_cont.comp continuous_snd).mul (h.continuous.comp continuous_fst))).prodMk continuous_snd
  have hF_shift : ∀ p : ℝ × ℝ, |(F p).1 - p.1| ≤ B := fun p ↦ by
    rw [show (F p).1 - p.1 = χ p.2 * (h p.1 - p.1) by dsimp [F]; ring,
      abs_mul, abs_of_nonneg (hχ_mem p.2).1]
    exact (mul_le_mul (hχ_mem p.2).2 (hB p.1) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hF_bij : Function.Bijective F := ⟨fun p q hpq ↦ by
      have hr : p.2 = q.2 := by simpa [F] using congrArg Prod.snd hpq
      have hmono : StrictMono (fun t : ℝ ↦ (1 - χ p.2) * t + χ p.2 * h t) := fun a b hab ↦ by
        rcases (hχ_mem p.2).1.eq_or_lt with h0 | hpos
        · rw [← h0]; linarith
        · linarith [mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 (hχ_mem p.2).2),
            mul_lt_mul_of_pos_left (hh hab) hpos]
      exact Prod.ext (hmono.injective (by simpa only [F, hr] using congrArg Prod.fst hpq)) hr,
    fun ⟨u, r⟩ ↦ by
      let g : ℝ → ℝ := fun t ↦ (1 - χ r) * t + χ r * h t
      have hg_cont : Continuous g :=
        (continuous_const.mul continuous_id).add (continuous_const.mul h.continuous)
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : u - B ≤ u + B) hg_cont.continuousOn
        ⟨(by have := (abs_le.1 (hF_shift (u - B, r))).2; dsimp [F] at this; dsimp [g]; linarith :
            g (u - B) ≤ u),
          (by have := (abs_le.1 (hF_shift (u + B, r))).1; dsimp [F] at this; dsimp [g]; linarith :
            u ≤ g (u + B))⟩
      exact ⟨(t, r), Prod.ext ht rfl⟩⟩
  let e : ℝ × ℝ ≃ ℝ × ℝ := Equiv.ofBijective F hF_bij
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]; rintro ⟨u₀, r₀⟩
    let K : Set (ℝ × ℝ) := Set.Icc (u₀ - 1 - B) (u₀ + 1 + B) ×ˢ Set.Icc (r₀ - 1) (r₀ + 1)
    let hK_inst : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let eK_eq : K ≃ F '' K :=
      { toFun := fun p ↦ ⟨F p.val, p.val, p.property, rfl⟩
        invFun := fun q ↦ ⟨e.symm q.val, by
          obtain ⟨p, hp, hFp⟩ := q.property
          rwa [show e.symm q.val = p from e.injective ((e.apply_symm_apply q.val).trans hFp.symm)]⟩
        left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.val)
        right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.val) }
    let hK_homeo : K ≃ₜ F '' K := @Continuous.homeoOfEquivCompactToT2 _ _ _ _ hK_inst _ eK_eq
      ((hF_cont.comp continuous_subtypeVal).subtype_mk _)
    let U : Set (ℝ × ℝ) := Set.Ioo (u₀ - 1) (u₀ + 1) ×ˢ Set.Ioo (r₀ - 1) (r₀ + 1)
    have hU_sub : U ⊆ F '' K := fun q hq ↦ by
      have hFq : F (e.symm q) = q := e.apply_symm_apply q
      have hsh := abs_le.1 (hF_shift (e.symm q)); rw [hFq] at hsh
      have h2 : (e.symm q).2 = q.2 := by simpa [F] using congrArg Prod.snd hFq
      exact ⟨e.symm q, ⟨⟨by linarith [hq.1.1, hsh.2], by linarith [hq.1.2, hsh.1]⟩,
        ⟨by linarith [hq.2.1, h2], by linarith [hq.2.2, h2]⟩⟩, hFq⟩
    have hcont_on : ContinuousOn e.symm U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp (hK_homeo.symm.continuous.comp
        (continuous_subtypeVal.subtype_mk (fun x : U ↦ hU_sub x.property)))).congr fun _ ↦ rfl
    exact hcont_on.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  exact { toEquiv := e, continuous_toFun := hF_cont, continuous_invFun := hinv_cont }

/-- Unfolding lemma for `stripConvexBlend`. -/
theorem stripConvexBlend_apply (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {B : ℝ}
    (hB : ∀ t, |h t - t| ≤ B) (χ : ℝ → ℝ) (hχ_cont : Continuous χ)
    (hχ_mem : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1) (t r : ℝ) :
    stripConvexBlend h hh hB χ hχ_cont hχ_mem (t, r) = ((1 - χ r) * t + χ r * h t, r) := by rfl

/-- Any continuous `τ`-periodic shift `h (t + τ) = h t + τ` (`τ ≠ 0`) has bounded displacement
`|h t - t| ≤ B`. -/
theorem exists_bound_sub_of_periodic {h : ℝ → ℝ} (hh : Continuous h) {τ : ℝ} (hτ : τ ≠ 0)
    (hper : ∀ t, h (t + τ) = h t + τ) : ∃ B : ℝ, ∀ t, |h t - t| ≤ B := by
  have hper_z : ∀ (n : ℤ) (t : ℝ), h (t + n * τ) - (t + n * τ) = h t - t := fun n ↦ by
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ k ih => intro t; rw [show t + ((k : ℤ) + 1 : ℤ) * τ = (t + (k : ℤ) * τ) + τ by
        push_cast; ring, hper, ← ih t]; ring
    | pred k ih =>
      intro t; have h2 := hper (t + (-(k : ℤ) - 1 : ℤ) * τ); have hih := ih t
      push_cast at h2 hih ⊢
      rw [show t + (-(k : ℝ) - 1) * τ + τ = t + -(k : ℝ) * τ by ring] at h2; linarith
  have habs_pos : 0 < |τ| := abs_pos.2 hτ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |τ|)).exists_bound_of_continuousOn
    (hh.sub continuous_id).continuousOn
  refine ⟨B, fun t ↦ ?_⟩
  let q : ℤ := ⌊t / |τ|⌋
  have hq : t - q * |τ| ∈ Set.Icc (0 : ℝ) |τ| :=
    ⟨by have := Int.floor_le (t / |τ|); rw [le_div_iff₀ habs_pos] at this; linarith,
      by have := Int.lt_floor_add_one (t / |τ|); rw [div_lt_iff₀ habs_pos] at this; linarith⟩
  have hshift : h t - t = h (t - q * |τ|) - (t - q * |τ|) := by
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · simpa [abs_of_neg hneg, show t - (q : ℝ) * -τ + (-q : ℤ) * τ = t by push_cast; ring] using
        hper_z (-q) (t - q * |τ|)
    · simpa [abs_of_pos hpos, show t - (q : ℝ) * τ + (q : ℤ) * τ = t by ring] using
        hper_z q (t - q * |τ|)
  rw [hshift]; simpa [Real.norm_eq_abs] using hB (t - q * |τ|) hq

/-- **Geodesic collar reparametrization**: given a strictly increasing `τ`-periodic boundary
reparametrization `h : ℝ ≃ₜ ℝ`, conjugates `stripConvexBlend` via `fermiCoord g` to a
homeomorphism `ℍ ≃ₜ ℍ` restricting to `geodesicLine g t ↦ geodesicLine g (h t)`, equal to `id`
outside the `w`-collar around `g`, and commuting with `g * dilation τ * g⁻¹`. -/
def geodesicCollarReparam (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ) (hh : StrictMono h)
    {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ) : ℍ ≃ₜ ℍ :=
  let hB := (exists_bound_sub_of_periodic h.continuous hτ hper).choose_spec
  (fermiCoord g).symm.trans
    ((stripConvexBlend h hh hB (collarCutoff w) (continuous_collarCutoff w)
      (collarCutoff_mem_Icc w)).trans (fermiCoord g))

/-- On `g`, `geodesicCollarReparam` acts as `geodesicLine g t ↦ geodesicLine g (h t)`. -/
theorem geodesicCollarReparam_geodesicLine (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ)
    (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ) (t : ℝ) :
    geodesicCollarReparam g w h hh hτ hper (geodesicLine g t) = geodesicLine g (h t) := by
  rw [← fermiCoord_zero_snd g t, ← fermiCoord_zero_snd g (h t)]
  simp only [geodesicCollarReparam, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    stripConvexBlend_apply, collarCutoff_zero, sub_self, zero_mul, one_mul, zero_add]

/-- Outside the `w`-collar around `g`, `geodesicCollarReparam` is the identity. -/
theorem geodesicCollarReparam_eq_self_of_le_infDist (g : PSL(2, ℝ)) {w : ℝ} (hw : 0 < w)
    (h : ℝ ≃ₜ ℝ) (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ)
    {z : ℍ} (hz : w ≤ Metric.infDist z (Set.range (geodesicLine g))) :
    geodesicCollarReparam g w h hh hτ hper z = z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at hz
  simp only [geodesicCollarReparam, Homeomorph.trans_apply, hp, stripConvexBlend_apply,
    collarCutoff_eq_zero_of_le_abs hw hz, sub_zero, one_mul, zero_mul, add_zero, hzeq]

/-- `geodesicCollarReparam` commutes with the deck translation `g * dilation τ * g⁻¹`. -/
theorem geodesicCollarReparam_smul_conj_dilation (g : PSL(2, ℝ)) (w : ℝ) (h : ℝ ≃ₜ ℝ)
    (hh : StrictMono h) {τ : ℝ} (hτ : τ ≠ 0) (hper : ∀ t, h (t + τ) = h t + τ) (z : ℍ) :
    geodesicCollarReparam g w h hh hτ hper ((g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) • geodesicCollarReparam g w h hh hτ hper z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, ← fermiCoord_add_fst]
  simp only [geodesicCollarReparam, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    stripConvexBlend_apply, hper]
  rw [show (1 - collarCutoff w r) * (t + τ) + collarCutoff w r * (h t + τ) =
      ((1 - collarCutoff w r) * t + collarCutoff w r * h t) + τ by ring, fermiCoord_add_fst]

end CollarTwist
end TauCeti.UpperHalfPlane
