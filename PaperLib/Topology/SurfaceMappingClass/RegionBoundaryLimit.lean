module

public import PaperLib.Topology.SurfaceMappingClass.FenchelNielsenTwist

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
import PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.FromTo
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Ray

/-!
# Complementary-Region Ideal Boundary Decomposition, Non-Elementarity, and Endpoint Envelopes

This module establishes the ideal-boundary geometry of complementary regions of a simple closed
geodesic on `ℍ` for marked cocompact Fuchsian surface representations of genus `g ≥ 2`, proved
entirely under standard Lean axioms:

1. **Nonemptiness and lift realization**: `fermiCoord_notMem_liftAxesSet`,
   `exists_notMem_liftAxesSet`, and `exists_complementaryRegion_isBoundaryEdge_of_lift`.
2. **Ideal boundary decomposition and non-elementarity**:
   * `mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge`: every ideal point `ξ ∈ OnePoint ℝ`
     either belongs to `limitSet (regionStabilizer r P)` or lies in `boundaryRightHalfPlane h_e`
     for some boundary edge `h_e` of `P`.
   * `isNonElementary_regionStabilizer` and
     `boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer`.
3. **Boundary shear limits and compact endpoint envelopes**:
   `boundaryRightHalfPlane_tendsto_of_shear`, `boundaryMap_fixedPoints_of_equivariant`,
   `exists_pos_cayley_sep_of_disjoint_closed`, `closure_boundaryRightHalfPlane_eq_union`,
   `endpointEnvelope`, `isClosed_endpointEnvelope`, `map_mem_endpointEnvelope`,
   `endpoint_ne_boundaryEdge_endpoints_of_not_commute`, and `disjoint_endpointEnvelope_iff`.

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric MulAction OnePoint Real Set Subgroup TauCeti TauCeti.SurfaceGroup
  TauCeti.UpperHalfPlane Topology UpperHalfPlane
open TopologicalSpace (cayleyBallHomeomorph cayleyClosedBallHomeo cayleyEmbed
  closure_cayleyEmbed_range_geodesicLine_inter_sphere coe_cayleyBallHomeomorph
  coe_cayleyClosedBallHomeo_ball coe_cayleyClosedBallHomeo_sphere coe_onePointCayleyEquiv_infty
  cayleyEmbed_apply onePointCayleyEquiv)
open scoped MatrixGroups Pointwise Real Topology

namespace Fuchsian

open PaperLib.Fuchsian

namespace TeichmullerSpace

section RegionBoundaryLimit

private lemma rep_torsionFree_rbl {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
  rintro u ⟨a, rfl⟩ n hn hpow; by_cases ha : a = 1
  · subst ha; simp
  · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
      (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
          (r.property.isHyperbolic_of_ne_one ha))

private lemma collarRadius_pos_rbl {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : a ≠ 1) :
    0 < Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) :=
  Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (lengthFn_pos (mk r) ha))))

private lemma collar_disjoint_translate_rbl {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (h_e δ : PSL(2, ℝ))
    (h_e_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))))
    (hδ : δ ∈ r.val.range)
    (hne : δ • Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e)) :
    let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
    let C : Set ℍ := {z : ℍ | ∃ p ∈ Set.range (geodesicLine h_e), dist z p < w}
    Disjoint (δ • C) C := by
  intro w C
  obtain ⟨c, hc⟩ := h_e_lift
  have ha1 := ha.ne_one
  have hrc : r.val (c * a * c⁻¹) ∈ r.val.range := ⟨_, rfl⟩
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦ ha1 (by
    simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hhyp := r.property.isHyperbolic_of_ne_one hcac
  have hsimple : UpperHalfPlane.IsSimpleAxis r.val.range hhyp := by
    have hs := ((isSimpleElt_iff_simpleAxis_rep r (c * a * c⁻¹)).mp
      ((isSimpleElt_conj hg c a).mpr ha)).2
    convert hs
  have hL : Set.range (geodesicLine (hyperbolicAxis hhyp)) = Set.range (geodesicLine h_e) := by
    rw [hc, ← range_geodesicLine_hyperbolicAxis_conj (r.val c)
        (r.property.isHyperbolic_of_ne_one ha1)]
    congr 3; simp [map_mul, map_inv]
  have hw_eq : w = Real.arsinh (1 / Real.sinh
      (Matrix.ProjectiveSpecialLinearGroup.translationLength (r.val (c * a * c⁻¹)) / 2)) := by
    dsimp [w]; rw [← lengthFn_mk_eq_pslTranslationLength r, lengthFn_conj]
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have hdisj := UpperHalfPlane.disjoint_collar_translate_of_isSimpleAxis r.val.range
    (rep_torsionFree_rbl r) hrc hhyp hsimple hδ (by rwa [hL])
  simpa only [← hw_eq, ← hL, w, C] using hdisj

/-- Points in the punctured Fermi collar around any lift of a simple element `a` avoid
`liftAxesSet r a`. -/
theorem fermiCoord_notMem_liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {h_e : PSL(2, ℝ)}
    (h_e_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_e) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))))
    {t s : ℝ} (hs0 : s ≠ 0)
    (hsw : |s| < Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))) :
    fermiCoord h_e (t, s) ∉ liftAxesSet r a := by
  intro hz
  obtain ⟨_, c', p', hp', hzp⟩ := mem_liftAxesSet_iff.mp hz
  obtain ⟨c, hc⟩ := h_e_lift
  let L₀ := Set.range (geodesicLine (hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)))
  by_cases heq : (r.val c') • L₀ = Set.range (geodesicLine h_e)
  · have hp_in : fermiCoord h_e (t, s) ∈ Set.range (geodesicLine h_e) := by
      rw [← hzp, ← heq]; exact Set.smul_mem_smul_set hp'
    have hinf := infDist_fermiCoord_range_geodesicLine h_e t s
    rw [Metric.infDist_zero_of_mem hp_in] at hinf
    exact hs0 (abs_eq_zero.mp hinf.symm)
  · have hne : (r.val (c' * c⁻¹)) • Set.range (geodesicLine h_e) ≠ Set.range
      (geodesicLine h_e) := by
      intro h; apply heq
      rw [hc, map_mul, map_inv, mul_smul, inv_smul_smul, ← hc] at h
      exact h
    have hdisj := collar_disjoint_translate_rbl r ha h_e (r.val (c' * c⁻¹)) ⟨c, hc⟩ ⟨_, rfl⟩ hne
    rw [Set.disjoint_left] at hdisj
    refine hdisj (a := fermiCoord h_e (t, s)) ?_ ?_
    · refine Set.mem_smul_set_iff_inv_smul_mem.mpr
        ⟨(r.val (c' * c⁻¹))⁻¹ • fermiCoord h_e (t, s), ?_, by
          rw [dist_self]; exact collarRadius_pos_rbl r ha.ne_one⟩
      rw [← hzp, ← mul_smul, ← map_inv, ← map_mul, show (c' * c⁻¹)⁻¹ * c' = c by group, hc]
      exact Set.smul_mem_smul_set hp'
    · have hinf : Metric.infDist (fermiCoord h_e (t, s)) (Set.range (geodesicLine h_e)) <
          Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2)) := by
        rw [infDist_fermiCoord_range_geodesicLine]; exact hsw
      exact (Metric.infDist_lt_iff (Set.range_nonempty _)).mp hinf

/-- For every simple element `a`, the complement `(liftAxesSet r a)ᶜ` in `ℍ` is nonempty. -/
theorem exists_notMem_liftAxesSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) :
    ∃ x₀ : ℍ, x₀ ∉ liftAxesSet r a := by
  let h_a := hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw : 0 < w := collarRadius_pos_rbl r ha.ne_one
  refine ⟨fermiCoord h_a (0, w / 2), fermiCoord_notMem_liftAxesSet r ha ⟨1, by simp [h_a]⟩
    (half_pos hw).ne' ?_⟩
  rw [abs_of_pos (half_pos hw)]
  exact half_lt_self hw

/-- Every lift `(r.1 c) • L_a` of a simple element `a` is realized as a boundary edge of some
nonempty complementary region `complementaryRegion r a x₀`. -/
theorem exists_complementaryRegion_isBoundaryEdge_of_lift {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (c : Orientable g 0) :
    ∃ (x₀ : ℍ) (_ : x₀ ∉ liftAxesSet r a) (h_e : PSL(2, ℝ)),
      IsBoundaryEdge r a (complementaryRegion r a x₀) h_e ∧
        Set.range (geodesicLine h_e) =
          (r.val c) • Set.range (geodesicLine (hyperbolicAxis
            (r.property.isHyperbolic_of_ne_one ha.ne_one))) := by
  obtain ⟨x₁, hx₁⟩ := exists_notMem_liftAxesSet r ha
  obtain ⟨h₁, hh₁⟩ := exists_isBoundaryEdge_of_complementaryRegion r ha hx₁
  obtain ⟨c₁, hc₁⟩ := ((isBoundaryEdge_def r a _ _).mp hh₁).2.1
  let d : Orientable g 0 := c * c₁⁻¹
  have hx₀ : r.val d • x₁ ∉ liftAxesSet r a := fun h ↦ hx₁ (by
    rw [← smul_liftAxesSet_eq r a d, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul] at h
    exact h)
  refine ⟨r.val d • x₁, hx₀, r.val d * h₁, ?_, ?_⟩
  · rw [← smul_complementaryRegion r a d x₁]
    exact hh₁.smul d
  · rw [← smul_range_geodesicLine, hc₁, map_mul, map_inv, mul_smul, inv_smul_smul]

private lemma exists_compact_cov_of_fuchsianRep {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ δ ∈ r.val.range, z ∈ δ • K := by
  have : CompactSpace (MulAction.orbitRel.Quotient r.val.range ℍ) :=
    ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.1
  let q : ℍ → MulAction.orbitRel.Quotient r.val.range ℍ :=
    Quotient.mk (MulAction.orbitRel r.val.range ℍ)
  let U : ℕ → Set ℍ := fun n ↦
    (Subtype.val ∘ cayleyBallHomeomorph) ⁻¹' Metric.ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp cayleyBallHomeomorph.continuous)
  have hqU_open : ∀ n, IsOpen (q '' U n) := fun n ↦ by
    change IsOpen (q ⁻¹' (q '' U n))
    have hpre : q ⁻¹' (q '' U n) = ⋃ γ : r.val.range, (γ : PSL(2, ℝ)) • U n := by
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨w, hw, hwz⟩
        obtain ⟨γ, rfl⟩ := Quotient.exact hwz.symm
        exact ⟨γ, w, hw, rfl⟩
      · rintro ⟨γ, w, hw, rfl⟩
        exact ⟨w, hw, (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩)).symm⟩
    rw [hpre]
    exact isOpen_iUnion fun γ : r.val.range ↦ (hU_open n).smul (γ : PSL(2, ℝ))
  have hU_mono : Monotone U := fun m n hmn z hz ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    change dist (cayleyBallHomeomorph z : ℂ) 0 < _ at hz ⊢
    linarith
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient r.val.range ℍ)) ⊆
      ⋃ n : ℕ, q '' U n := by
    intro x _
    rw [Set.mem_iUnion]
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    have hnorm : ‖(cayleyBallHomeomorph z : ℂ)‖ < 1 := by
      have hmem := (cayleyBallHomeomorph z).property
      rwa [Metric.mem_ball, dist_zero_right] at hmem
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖(cayleyBallHomeomorph z : ℂ)‖))
    refine ⟨n, z, ?_, rfl⟩
    change dist (cayleyBallHomeomorph z : ℂ) 0 < 1 - 1 / ((n : ℝ) + 2)
    rw [dist_zero_right]
    have hpos : 0 < 1 - ‖(cayleyBallHomeomorph z : ℂ)‖ := sub_pos.mpr hnorm
    have hdiv : 1 / ((n : ℝ) + 2) < 1 - ‖(cayleyBallHomeomorph z : ℂ)‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hpos).mp hn
      nlinarith
    linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ q '' U n) hqU_open hU_cov
  let N : ℕ := s.sup id
  let rad : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hrad1 : rad < 1 := by
    dsimp [rad]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]
  let Csub : Set (Metric.ball (0 : ℂ) 1) :=
    Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) rad
  have hC_img : Subtype.val '' Csub = Metric.closedBall (0 : ℂ) rad := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hw
      refine ⟨⟨w, ?_⟩, hw, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw' : ‖w‖ ≤ rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact hw'.trans_lt hrad1
  have hC_comp : IsCompact Csub := by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    rw [hC_img]
    exact isCompact_closedBall 0 rad
  refine ⟨cayleyBallHomeomorph.symm '' Csub,
    hC_comp.image cayleyBallHomeomorph.symm.continuous, fun z ↦ ?_⟩
  obtain ⟨m, hm_mem, hqm⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (q z)))
  obtain ⟨y, hyU, hqy⟩ := hqm
  have hyN : y ∈ U N := hU_mono (Finset.le_sup (f := id) hm_mem) hyU
  obtain ⟨⟨δ, hδ⟩, hδy⟩ := Quotient.exact hqy.symm
  change δ • y = z at hδy
  refine ⟨δ, hδ, ?_⟩
  rw [← hδy]
  refine Set.smul_mem_smul_set ⟨cayleyBallHomeomorph y, ?_, cayleyBallHomeomorph.symm_apply_apply y⟩
  exact Metric.ball_subset_closedBall hyN

private lemma finite_complementaryRegions_on_compact {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {K : Set ℍ} (hK : IsCompact K) :
    ({P : Set ℍ | ∃ z ∈ K \ liftAxesSet r a, P = complementaryRegion r a z}).Finite := by
  let w := Real.arsinh (1 / Real.sinh (lengthFn (mk r) a / 2))
  have hw : 0 < w := collarRadius_pos_rbl r ha.ne_one
  have hloc : ∀ y : ℍ, ∃ U : Set ℍ, IsOpen U ∧ y ∈ U ∧
      ({P : Set ℍ | ∃ z ∈ U \ liftAxesSet r a, P = complementaryRegion r a z}).Finite := by
    intro y
    by_cases hy : y ∈ liftAxesSet r a
    · obtain ⟨_, c, hc⟩ := mem_liftAxesSet_iff.mp hy
      let h_y := r.val c * hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)
      have hy_range : y ∈ Set.range (geodesicLine h_y) := by
        simpa [h_y, ← smul_range_geodesicLine] using hc
      obtain ⟨t₀, ht₀⟩ := hy_range
      let U : Set ℍ := fermiCoord h_y '' (Set.univ ×ˢ Set.Ioo (-w) w)
      have hU_open : IsOpen U :=
        (fermiCoord h_y).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      have hyU : y ∈ U := by
        rw [← ht₀, ← fermiCoord_zero_snd h_y t₀]
        exact ⟨(t₀, 0), ⟨trivial, by linarith, by linarith⟩, rfl⟩
      let P_pos := complementaryRegion r a (fermiCoord h_y (0, w / 2))
      let P_neg := complementaryRegion r a (fermiCoord h_y (0, -w / 2))
      have hhlift : ∃ c' : Orientable g 0, Set.range (geodesicLine h_y) =
          (r.val c') • Set.range (geodesicLine (hyperbolicAxis
            (r.property.isHyperbolic_of_ne_one ha.ne_one))) :=
        ⟨c, by simp [h_y, ← smul_range_geodesicLine]⟩
      have hsub_pos : fermiCoord h_y '' (Set.univ ×ˢ Set.Ioo 0 w) ⊆ P_pos := by
        dsimp only [P_pos]
        rw [complementaryRegion_def]
        refine ((convex_univ.prod (convex_Ioo 0 w)).isPreconnected.image _
          (fermiCoord h_y).continuous.continuousOn).subset_connectedComponentIn
          ⟨(0, w / 2), ⟨trivial, half_pos hw, half_lt_self hw⟩, rfl⟩ ?_
        rintro _ ⟨⟨t, s⟩, ⟨_, hs0, hsw⟩, rfl⟩
        exact fermiCoord_notMem_liftAxesSet r ha hhlift hs0.ne' (by rwa [abs_of_pos hs0])
      have hsub_neg : fermiCoord h_y '' (Set.univ ×ˢ Set.Ioo (-w) 0) ⊆ P_neg := by
        dsimp only [P_neg]
        rw [complementaryRegion_def]
        refine ((convex_univ.prod (convex_Ioo (-w) 0)).isPreconnected.image _
          (fermiCoord h_y).continuous.continuousOn).subset_connectedComponentIn
          ⟨(0, -w / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩ ?_
        rintro _ ⟨⟨t, s⟩, ⟨_, hsw, hs0⟩, rfl⟩
        exact fermiCoord_notMem_liftAxesSet r ha hhlift hs0.ne (by rw [abs_of_neg hs0]; linarith)
      refine ⟨U, hU_open, hyU, ({P_pos, P_neg} : Set (Set ℍ)).toFinite.subset ?_⟩
      rintro _ ⟨z, ⟨⟨⟨t, s⟩, ⟨_, hsw1, hsw2⟩, rfl⟩, hnot⟩, rfl⟩
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · right; exact Set.mem_singleton_iff.mpr
          (complementaryRegion_eq_of_mem (hsub_neg ⟨(t, s), ⟨trivial, hsw1, hs⟩, rfl⟩))
      · exfalso; apply hnot
        rw [fermiCoord_zero_snd]
        exact mem_liftAxesSet_iff.mpr ⟨ha.ne_one, c,
          ⟨geodesicLine (hyperbolicAxis _) t, ⟨t, rfl⟩, by rw [← smul_geodesicLine]⟩⟩
      · left; exact complementaryRegion_eq_of_mem (hsub_pos ⟨(t, s), ⟨trivial, hs, hsw2⟩, rfl⟩)
    · refine ⟨complementaryRegion r a y, isOpen_complementaryRegion r ha y,
        mem_complementaryRegion_self hy,
        ({complementaryRegion r a y} : Set (Set ℍ)).toFinite.subset ?_⟩
      rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
      exact Set.mem_singleton_iff.mpr (complementaryRegion_eq_of_mem hz)
  choose U hU_open hyU hU_fin using hloc
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover U fun y _ ↦ (hU_open y).mem_nhds (hyU y)
  refine (s.finite_toSet.biUnion fun y _ ↦ hU_fin y).subset ?_
  rintro _ ⟨z, ⟨hzK, hzc⟩, rfl⟩
  obtain ⟨y, hy_mem, hzU⟩ := Set.mem_iUnion₂.mp (hs.2 hzK)
  exact Set.mem_biUnion hy_mem ⟨z, ⟨hzU, hzc⟩, rfl⟩

private lemma tendsto_cayleyEmbed_geodesicLine_atTop (g₀ : PSL(2, ℝ)) :
    Tendsto (fun s : ℝ ↦ cayleyEmbed (geodesicLine g₀ s)) atTop
      (𝓝 (onePointCayleyEquiv (g₀ • (∞ : OnePoint ℝ)) : ℂ)) := by
  have h1 : Tendsto (fun s : ℝ ↦
      (⟨(cayleyBallHomeomorph (geodesicLine 1 s) : ℂ),
        Metric.ball_subset_closedBall (cayleyBallHomeomorph (geodesicLine 1 s)).property⟩ :
        Metric.closedBall (0 : ℂ) 1))
      atTop (𝓝 ⟨(onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ),
        Metric.sphere_subset_closedBall (onePointCayleyEquiv ∞).property⟩) := by
    refine Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_
    have heq : (fun s : ℝ ↦ (cayleyBallHomeomorph (geodesicLine 1 s) : ℂ)) =
        fun s : ℝ ↦ ((Real.tanh (s / 2) : ℝ) : ℂ) := by
      ext s
      rw [coe_cayleyBallHomeomorph,
        ← discCoordinate_I_eq, discCoordinate_I_geodesicLine_of_smul_I (one_smul _ _) s,
        one_smul, cayleyBoundary_infty, Circle.coe_one, one_mul]
    rw [Function.comp_def]
    simp only [heq, coe_onePointCayleyEquiv_infty]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const zero_lt_two))
  have h2 := ((continuous_subtypeVal.comp (cayleyClosedBallHomeo g₀).continuous).tendsto _).comp h1
  have htarg : ((Subtype.val ∘ cayleyClosedBallHomeo g₀)
      ⟨(onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ),
        Metric.sphere_subset_closedBall (onePointCayleyEquiv ∞).property⟩) =
      (onePointCayleyEquiv (g₀ • (∞ : OnePoint ℝ)) : ℂ) :=
    coe_cayleyClosedBallHomeo_sphere g₀ ∞
  rw [htarg] at h2
  refine h2.congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coe_cayleyClosedBallHomeo_ball, ← cayleyEmbed_apply, smul_geodesicLine, mul_one]

private lemma smul_infty_mem_boundaryRightHalfPlane_of_cross {k : PSL(2, ℝ)} {t₁ : ℝ}
    (ht₁ : 0 < t₁) (h0 : (geodesicLine k 0).re < 0) (ht : (geodesicLine k t₁).re = 0) :
    k • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane 1 := by
  have h_not_i_inf : k • (∞ : OnePoint ℝ) ≠ ∞ := by
    intro hi
    cases h0' : k • ((0 : ℝ) : OnePoint ℝ) using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty 0 (MulAction.injective k (h0'.trans hi.symm))
    | coe e₀ =>
      have hs0 : sideForm k (geodesicLine k 0) = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero k _).mp ⟨0, rfl⟩
      have hst : sideForm k (geodesicLine k t₁) = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero k _).mp ⟨t₁, rfl⟩
      rw [sideForm_eq_of_smul_infty_eq_infty h0' hi, UpperHalfPlane.coe_re] at hs0 hst
      linarith
  have h_not_0_inf : k • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := by
    intro h0i
    cases hi' : k • (∞ : OnePoint ℝ) using OnePoint.rec with
    | infty => exact h_not_i_inf hi'
    | coe e₁ =>
      have hs0 : sideForm k (geodesicLine k 0) = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero k _).mp ⟨0, rfl⟩
      have hst : sideForm k (geodesicLine k t₁) = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero k _).mp ⟨t₁, rfl⟩
      rw [sideForm_eq_of_smul_zero_eq_infty h0i hi', UpperHalfPlane.coe_re] at hs0 hst
      linarith
  cases h0c : k • ((0 : ℝ) : OnePoint ℝ) using OnePoint.rec with
  | infty => exact absurd h0c h_not_0_inf
  | coe e₀ =>
    cases hic : k • (∞ : OnePoint ℝ) using OnePoint.rec with
    | infty => exact absurd hic h_not_i_inf
    | coe e₁ =>
      have he01 : e₀ ≠ e₁ := fun heq ↦
        OnePoint.coe_ne_infty 0 (MulAction.injective k (h0c.trans (heq ▸ hic.symm)))
      have he1_pos : 0 < e₁ := by
        by_contra hle; push Not at hle
        rcases lt_or_gt_of_ne he01 with hlt | hgt
        · have := re_geodesicLine_lt h0c hic hlt t₁
          linarith
        · have hs0 : (k * TauCeti.pslS) • ((0 : ℝ) : OnePoint ℝ) = (e₁ : OnePoint ℝ) := by
            rw [mul_smul, pslS_smul_zero, hic]
          have hsi : (k * TauCeti.pslS) • (∞ : OnePoint ℝ) = (e₀ : OnePoint ℝ) := by
            rw [mul_smul, pslS_smul_infty, h0c]
          let d : ℝ := Real.sqrt (e₀ - e₁)
          have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
          have hd2 : d ^ 2 = e₀ - e₁ := Real.sq_sqrt (sub_pos.mpr hgt).le
          let M : SL(2, ℝ) :=
            ⟨!![e₀ / d, e₁ / d; 1 / d, 1 / d], by
              rw [Matrix.det_fin_two]; dsimp
              have hd0 : d ≠ 0 := hd.ne'
              field_simp; linarith⟩
          have hM0 : (M : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = (e₁ : OnePoint ℝ) := by
            have hd0 : (1 / d : ℝ) ≠ 0 := one_div_ne_zero hd.ne'
            rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff]
            exact ⟨hd0, by dsimp [M]; field_simp⟩
          have hMi : (M : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (e₀ : OnePoint ℝ) := by
            have hd0 : (1 / d : ℝ) ≠ 0 := one_div_ne_zero hd.ne'
            rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
            exact ⟨hd0, by dsimp [M]; field_simp⟩
          obtain ⟨r₀, hr₀⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
            (hM0.trans hs0.symm) (hMi.trans hsi.symm)
          have hre_formula : ∀ s : ℝ, (geodesicLine (k * TauCeti.pslS) s).re =
              (e₀ * Real.exp (2 * (s + r₀)) + e₁) / (Real.exp (2 * (s + r₀)) + 1) := by
            intro s
            rw [hr₀, geodesicLine_mul_dilation, add_comm r₀ s, ← mul_one (M : PSL(2, ℝ)),
              ← smul_geodesicLine, ← UpperHalfPlane.coe_re, UpperHalfPlane.pslMk_smul]
            have hsmul_coe : ((M • geodesicLine (1 : PSL(2, ℝ)) (s + r₀) : ℍ) : ℂ) =
                (((M 0 0 : ℝ) : ℂ) * (geodesicLine (1 : PSL(2, ℝ)) (s + r₀) : ℂ) +
                  ((M 0 1 : ℝ) : ℂ)) /
                (((M 1 0 : ℝ) : ℂ) * (geodesicLine (1 : PSL(2, ℝ)) (s + r₀) : ℂ) +
                  ((M 1 1 : ℝ) : ℂ)) := by
              simpa [Algebra.algebraMap_self] using
                UpperHalfPlane.coe_specialLinearGroup_apply M
                  (geodesicLine (1 : PSL(2, ℝ)) (s + r₀))
            rw [hsmul_coe]
            have hg1 : (geodesicLine (1 : PSL(2, ℝ)) (s + r₀) : ℂ) =
                Complex.I * (Real.exp (s + r₀) : ℂ) := by
              rw [geodesicLine_one_eq_dilation_smul_I]
              have hdil_coe :
                  ((Matrix.SpecialLinearGroup.dilation (s + r₀) • UpperHalfPlane.I : ℍ) : ℂ) =
                    (((Matrix.SpecialLinearGroup.dilation (s + r₀) 0 0 : ℝ) : ℂ) * Complex.I +
                      ((Matrix.SpecialLinearGroup.dilation (s + r₀) 0 1 : ℝ) : ℂ)) /
                    (((Matrix.SpecialLinearGroup.dilation (s + r₀) 1 0 : ℝ) : ℂ) * Complex.I +
                      ((Matrix.SpecialLinearGroup.dilation (s + r₀) 1 1 : ℝ) : ℂ)) := by
                simpa [Algebra.algebraMap_self, UpperHalfPlane.coe_I] using
                  UpperHalfPlane.coe_specialLinearGroup_apply
                    (Matrix.SpecialLinearGroup.dilation (s + r₀)) UpperHalfPlane.I
              rw [hdil_coe]
              simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
                Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
                Complex.ofReal_zero, zero_mul, add_zero, zero_add]
              have hne_exp :
                  ((Real.exp (-((s + r₀) / 2)) : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
              rw [div_eq_iff hne_exp]
              calc ((Real.exp ((s + r₀) / 2) : ℝ) : ℂ) * Complex.I
                  = Complex.I * (((Real.exp ((s + r₀) / 2) * Real.exp ((s + r₀) / 2) : ℝ) : ℂ) *
                      ((Real.exp (-((s + r₀) / 2)) : ℝ) : ℂ)) := by
                        rw [← Complex.ofReal_mul, mul_assoc, ← Real.exp_add, add_neg_cancel,
                          Real.exp_zero, mul_one]; ring
                _ = Complex.I * (Real.exp (s + r₀) : ℂ) *
                      ((Real.exp (-((s + r₀) / 2)) : ℝ) : ℂ) := by
                        rw [← Real.exp_add, add_halves]; ring
            rw [hg1]
            dsimp [M]
            have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
            have hcalc : (((e₀ / d : ℝ) : ℂ) * (Complex.I * (Real.exp (s + r₀) : ℂ)) +
                ((e₁ / d : ℝ) : ℂ)) /
                (((1 / d : ℝ) : ℂ) * (Complex.I * (Real.exp (s + r₀) : ℂ)) + ((1 / d : ℝ) : ℂ)) =
                ((e₀ : ℂ) * (Real.exp (s + r₀) : ℂ) * Complex.I + (e₁ : ℂ)) /
                ((Real.exp (s + r₀) : ℂ) * Complex.I + 1) := by
              push_cast; field_simp [hd0]
            rw [hcalc]
            have hnorm : Complex.normSq ((Real.exp (s + r₀) : ℂ) * Complex.I + 1) =
                Real.exp (2 * (s + r₀)) + 1 := by
              rw [Complex.normSq_apply]
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add, Complex.one_re,
                Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
              rw [show (2 : ℝ) * (s + r₀) = (s + r₀) + (s + r₀) by ring,
                Real.exp_add (s + r₀) (s + r₀)]
              ring
            rw [Complex.div_re, hnorm]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add, Complex.one_re,
              Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
            rw [show (2 : ℝ) * (s + r₀) = (s + r₀) + (s + r₀) by ring,
              Real.exp_add (s + r₀) (s + r₀)]
            ring
          have h0_eq : (geodesicLine k 0).re = (geodesicLine (k * TauCeti.pslS) 0).re := by
            rw [geodesicLine_mul_pslS, neg_zero]
          have ht_eq : (geodesicLine k t₁).re = (geodesicLine (k * TauCeti.pslS) (-t₁)).re := by
            rw [geodesicLine_mul_pslS, neg_neg]
          rw [h0_eq, hre_formula 0] at h0
          rw [ht_eq, hre_formula (-t₁)] at ht
          have hexp_lt : Real.exp (2 * (-t₁ + r₀)) < Real.exp (2 * (0 + r₀)) :=
            Real.exp_lt_exp.mpr (by linarith)
          have hden1 : 0 < Real.exp (2 * (-t₁ + r₀)) + 1 := by positivity
          have hden2 : 0 < Real.exp (2 * (0 + r₀)) + 1 := by positivity
          have hmono : (e₀ * Real.exp (2 * (-t₁ + r₀)) + e₁) / (Real.exp (2 * (-t₁ + r₀)) + 1) <
              (e₀ * Real.exp (2 * (0 + r₀)) + e₁) / (Real.exp (2 * (0 + r₀)) + 1) := by
            rw [div_lt_div_iff₀ hden1 hden2]
            nlinarith
          linarith
      rw [boundaryRightHalfPlane_def, one_mul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS,
        Complex.ofReal_re, neg_lt_zero]
      exact he1_pos

/-- **Ideal boundary decomposition for a complementary region**: for any simple element `a` and
basepoint `x₀ ∉ liftAxesSet r a`, every ideal boundary point `ξ : OnePoint ℝ` either belongs to
`limitSet (regionStabilizer r P)` or lies in `boundaryRightHalfPlane h_e` for some boundary edge
`h_e` of `P = complementaryRegion r a x₀`. -/
theorem mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    (ξ : OnePoint ℝ) :
    ξ ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)) ∨
      ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e ∧
        ξ ∈ boundaryRightHalfPlane h_e := by
  let P := complementaryRegion r a x₀
  let g₀ : PSL(2, ℝ) := UpperHalfPlane.rayToward x₀ (.inr ξ)
  have hg₀_zero : geodesicLine g₀ 0 = x₀ := UpperHalfPlane.geodesicLine_rayToward_zero x₀ (.inr ξ)
  have hg₀_inf : g₀ • (∞ : OnePoint ℝ) = ξ := UpperHalfPlane.rayToward_inr_smul_infty x₀ ξ
  by_cases hhit : ∃ s : ℝ, 0 ≤ s ∧ geodesicLine g₀ s ∈ liftAxesSet r a
  · right
    obtain ⟨s_max, hs_nonneg, hs_mem⟩ := hhit
    let S : Set ℝ := Set.Icc 0 s_max ∩ geodesicLine g₀ ⁻¹' liftAxesSet r a
    have hS_cl : IsClosed S :=
      isClosed_Icc.inter ((isOpen_compl_iff.mp (isOpen_compl_liftAxesSet r ha)).preimage
        (isometry_geodesicLine g₀).continuous)
    have hS_ne : S.Nonempty := ⟨s_max, ⟨hs_nonneg, le_rfl⟩, hs_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦
      hx₀ (hg₀_zero ▸ (h0 ▸ ht₁_mem.2))
    have hIco_sub : geodesicLine g₀ '' Set.Ico 0 t₁ ⊆ P := by
      dsimp only [P]
      rw [complementaryRegion_def]
      refine ((convex_Ico 0 t₁).isPreconnected.image _
        (isometry_geodesicLine g₀).continuous.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, ht₁_pos⟩, hg₀_zero⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ hmem
      exact (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hmem⟩).not_gt ht.2
    have hz₁_cl : geodesicLine g₀ t₁ ∈ closure P := by
      have hdiv : Tendsto (fun n : ℕ ↦ t₁ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ geodesicLine g₀ (t₁ - t₁ / ((n : ℝ) + 2)))
          atTop (𝓝 (geodesicLine g₀ t₁)) :=
        (isometry_geodesicLine g₀).continuous.continuousAt.tendsto.comp
          (by simpa only [sub_zero] using tendsto_const_nhds.sub hdiv)
      refine mem_closure_of_tendsto hlim
        (Filter.Eventually.of_forall fun n ↦ hIco_sub ⟨t₁ - t₁ / ((n : ℝ) + 2), ?_, rfl⟩)
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hle : t₁ / ((n : ℝ) + 2) ≤ t₁ / 2 :=
        div_le_div_of_nonneg_left ht₁_pos.le (by norm_num) hn
      have hpos : 0 < t₁ / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    obtain ⟨_, c, hc_mem⟩ := mem_liftAxesSet_iff.mp ht₁_mem.2
    let h₀ := r.val c * hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)
    have hP_sub : P ⊆ leftHalfPlane h₀ ∪ rightHalfPlane h₀ := by
      intro z hzP
      have hneL : z ∉ Set.range (geodesicLine h₀) := fun hzL ↦
        complementaryRegion_subset_compl r a x₀ hzP (mem_liftAxesSet_iff.mpr ⟨ha.ne_one, c, by
          simpa [h₀, ← smul_range_geodesicLine] using hzL⟩)
      have hu :=
        (Set.ext_iff.mp (rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane h₀) z).mpr
          (Set.mem_univ _)
      rcases hu with (hR | hL) | hL
      · exact Or.inr hR
      · exact absurd hL hneL
      · exact Or.inl hL
    have hP_conn : IsPreconnected P := (isConnected_complementaryRegion r a hx₀).isPreconnected
    have hz₁_L : geodesicLine g₀ t₁ ∈ Set.range (geodesicLine h₀) := by
      simpa [h₀, ← smul_range_geodesicLine] using hc_mem
    obtain ⟨h_e, hbe, hz₁_e⟩ : ∃ h_e : PSL(2, ℝ),
        IsBoundaryEdge r a P h_e ∧ geodesicLine g₀ t₁ ∈ Set.range (geodesicLine h_e) := by
      by_cases hL : (P ∩ leftHalfPlane h₀).Nonempty
      · refine ⟨h₀, (isBoundaryEdge_def r a P h₀).mpr ⟨ha.ne_one,
          ⟨c, by simp [h₀, ← smul_range_geodesicLine]⟩, ?_,
          geodesicLine g₀ t₁, hz₁_L, hz₁_cl⟩, hz₁_L⟩
        exact hP_conn.subset_left_of_subset_union (isOpen_leftHalfPlane h₀)
          (isOpen_rightHalfPlane h₀) (disjoint_rightHalfPlane_leftHalfPlane h₀).symm hP_sub hL
      · have hR : (P ∩ rightHalfPlane h₀).Nonempty := by
          rcases hP_sub (mem_complementaryRegion_self hx₀) with h1 | h2
          · exact False.elim (hL ⟨x₀, mem_complementaryRegion_self hx₀, h1⟩)
          · exact ⟨x₀, mem_complementaryRegion_self hx₀, h2⟩
        refine ⟨h₀ * TauCeti.pslS, (isBoundaryEdge_def r a P (h₀ * TauCeti.pslS)).mpr
          ⟨ha.ne_one, ⟨c, by
            rw [range_geodesicLine_mul_pslS]; simp [h₀, ← smul_range_geodesicLine]⟩, ?_,
          geodesicLine g₀ t₁, by rwa [range_geodesicLine_mul_pslS], hz₁_cl⟩,
          by rwa [range_geodesicLine_mul_pslS]⟩
        rw [leftHalfPlane_mul_pslS]
        exact hP_conn.subset_left_of_subset_union (isOpen_rightHalfPlane h₀)
          (isOpen_leftHalfPlane h₀) (disjoint_rightHalfPlane_leftHalfPlane h₀)
          (fun z hz ↦ (hP_sub hz).symm) hR
    refine ⟨h_e, hbe, ?_⟩
    have hx₀_L : x₀ ∈ leftHalfPlane h_e :=
      hbe.subset_leftHalfPlane (mem_complementaryRegion_self hx₀)
    have h0_re : (geodesicLine (h_e⁻¹ * g₀) 0).re < 0 := by
      rw [← smul_geodesicLine, hg₀_zero]
      have hsm : h_e⁻¹ • leftHalfPlane h_e = leftHalfPlane 1 := by
        rw [smul_leftHalfPlane, inv_mul_cancel]
      have hm : h_e⁻¹ • x₀ ∈ leftHalfPlane 1 := hsm ▸ Set.smul_mem_smul_set hx₀_L
      rwa [mem_leftHalfPlane_iff, inv_one, one_smul] at hm
    have ht_re : (geodesicLine (h_e⁻¹ * g₀) t₁).re = 0 := by
      rw [← smul_geodesicLine]
      have hsm : h_e⁻¹ • Set.range (geodesicLine h_e) = Set.range (geodesicLine 1) := by
        rw [smul_range_geodesicLine, inv_mul_cancel]
      have hm : h_e⁻¹ • geodesicLine g₀ t₁ ∈ Set.range (geodesicLine 1) :=
        hsm ▸ Set.smul_mem_smul_set hz₁_e
      have hsf := (mem_range_geodesicLine_iff_sideForm_eq_zero 1 _).mp hm
      rwa [sideForm_one, UpperHalfPlane.coe_re] at hsf
    have hinf_mem := smul_infty_mem_boundaryRightHalfPlane_of_cross ht₁_pos h0_re ht_re
    have hsmR : h_e • boundaryRightHalfPlane 1 = boundaryRightHalfPlane h_e := by
      rw [smul_boundaryRightHalfPlane, mul_one]
    rw [← hg₀_inf, show g₀ • (∞ : OnePoint ℝ) = h_e • ((h_e⁻¹ * g₀) • (∞ : OnePoint ℝ)) by
      rw [mul_smul, smul_inv_smul], ← hsmR]
    exact Set.smul_mem_smul_set hinf_mem
  · left
    push Not at hhit
    have hray_P : ∀ s : ℝ, 0 ≤ s → geodesicLine g₀ s ∈ P := fun s hs ↦ by
      dsimp only [P]
      rw [complementaryRegion_def]
      refine ((convex_Icc 0 s).isPreconnected.image _
        (isometry_geodesicLine g₀).continuous.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨le_rfl, hs⟩, hg₀_zero⟩ ?_ ⟨s, ⟨hs, le_rfl⟩, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hhit t ht.1
    obtain ⟨K, hK_comp, hK_cov⟩ := exists_compact_cov_of_fuchsianRep r
    have hF_fin := finite_complementaryRegions_on_compact r ha hK_comp
    choose δ hδ_mem hδ_K using fun n : ℕ ↦ hK_cov (geodesicLine g₀ n)
    choose b hb_eq using hδ_mem
    let k : ℕ → ℍ := fun n ↦ (r.val (b n))⁻¹ • geodesicLine g₀ n
    have hk_mem : ∀ n : ℕ, k n ∈ K \ liftAxesSet r a := fun n ↦ by
      refine ⟨?_, fun hm ↦ hhit n (Nat.cast_nonneg n) ?_⟩
      · obtain ⟨y, hyK, hy_eq⟩ := hδ_K n
        have : k n = y := by
          dsimp [k]; rw [hb_eq, ← hy_eq, inv_smul_smul]
        rwa [this]
      · rw [← smul_liftAxesSet_eq r a (b n)]
        exact ⟨k n, hm, by dsimp [k]; rw [smul_inv_smul]⟩
    have hreg_mem : ∀ n : ℕ, (r.val (b n))⁻¹ • P ∈
        {Q : Set ℍ | ∃ z ∈ K \ liftAxesSet r a, Q = complementaryRegion r a z} := fun n ↦ by
      refine ⟨k n, hk_mem n, ?_⟩
      rw [← map_inv, smul_complementaryRegion]
      exact (complementaryRegion_eq_of_mem (z := k n) (by
        rw [← smul_complementaryRegion, map_inv]
        exact Set.smul_mem_smul_set (hray_P n (Nat.cast_nonneg n)))).symm
    have huniv : (⋃ Q ∈ {Q : Set ℍ | ∃ z ∈ K \ liftAxesSet r a, Q = complementaryRegion r a z},
        {n : ℕ | (r.val (b n))⁻¹ • P = Q}) = Set.univ := by
      ext n; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨_, hreg_mem n, rfl⟩
    have hex_inf : ∃ Q₀ ∈ {Q : Set ℍ | ∃ z ∈ K \ liftAxesSet r a, Q = complementaryRegion r a z},
        ({n : ℕ | (r.val (b n))⁻¹ • P = Q₀}).Infinite := by
      by_contra hall
      push Not at hall
      exact Set.infinite_univ (huniv ▸ hF_fin.biUnion fun Q hQ ↦ hall Q hQ)
    obtain ⟨Q₀, _, hinf_fiber⟩ := hex_inf
    obtain ⟨n₀, hn₀⟩ := hinf_fiber.nonempty
    let base : ℍ := r.val (b n₀) • k n₀
    rw [mem_limitSet_iff_mem_closure_orbit _ base, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK_comp.isBounded
    have hC0 : 0 ≤ C := le_trans dist_nonneg (hC (hk_mem 0).1 (hk_mem 0).1)
    have hdiv_lim : Tendsto (fun R : ℝ ↦ Real.sinh (C / 2) / Real.cosh (R / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_cosh_atTop.comp (tendsto_id.atTop_div_const zero_lt_two))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hdiv_lim).2 (ε / 2) (half_pos hε))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by positivity
    have hR_bound : Real.sinh (C / 2) / Real.cosh (R / 2) < ε / 2 := hR₀ R (le_max_left R₀ 1)
    let η_rad : ℝ := min (ε / 2) (1 - Real.tanh (R / 2))
    have hη_pos : 0 < η_rad := lt_min (half_pos hε) (sub_pos.mpr (Real.tanh_lt_one _))
    have hray_lim : Tendsto (fun n : ℕ ↦ cayleyEmbed (geodesicLine g₀ n)) atTop
        (𝓝 (onePointCayleyEquiv ξ : ℂ)) := by
      rw [← hg₀_inf]
      exact (tendsto_cayleyEmbed_geodesicLine_atTop g₀).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hray_lim η_rad hη_pos
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf_fiber.exists_gt N
    have h_close_ray := hN n hn_gt.le
    let γ_n : PSL(2, ℝ) := r.val (b n * (b n₀)⁻¹)
    have hγ_stab : γ_n ∈ regionStabilizer r P := by
      rw [mem_regionStabilizer_iff]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have h1 : (r.val (b n))⁻¹ • P = (r.val (b n₀))⁻¹ • P := hn_mem.trans hn₀.symm
      have h2 := congrArg (r.val (b n) • ·) h1
      simpa [γ_n, map_mul, map_inv, mul_smul, smul_inv_smul] using h2.symm
    have hγ_pt : γ_n • base = r.val (b n) • k n₀ := by
      dsimp [γ_n, base]; rw [map_mul, map_inv, mul_smul, inv_smul_smul]
    have hdist_le : dist (geodesicLine g₀ n) (γ_n • base) ≤ C := by
      have hg_eq : geodesicLine g₀ n = r.val (b n) • k n := by
        dsimp [k]; rw [smul_inv_smul]
      rw [hg_eq, hγ_pt, (isometry_smul ℍ (r.val (b n))).dist_eq]
      exact hC (hk_mem n).1 (hk_mem n₀).1
    have hnorm_ge : Real.tanh (R / 2) < ‖cayleyEmbed (geodesicLine g₀ n)‖ := by
      have h1 : 1 = ‖(onePointCayleyEquiv ξ : ℂ)‖ :=
        (mem_sphere_zero_iff_norm.mp (onePointCayleyEquiv ξ).property).symm
      have htri := norm_le_norm_sub_add (onePointCayleyEquiv ξ : ℂ)
        (cayleyEmbed (geodesicLine g₀ n))
      have hcl_norm : ‖(onePointCayleyEquiv ξ : ℂ) - cayleyEmbed (geodesicLine g₀ n)‖ < η_rad := by
        rw [← Complex.dist_eq, dist_comm]
        exact h_close_ray
      linarith [min_le_right (ε / 2) (1 - Real.tanh (R / 2))]
    have hdist_I : R < dist (geodesicLine g₀ n) UpperHalfPlane.I := by
      have hn : ‖cayleyEmbed (geodesicLine g₀ n)‖ =
          Real.tanh (dist (geodesicLine g₀ n) UpperHalfPlane.I / 2) := by
        rw [cayleyEmbed_apply, coe_cayleyBallHomeomorph, ← discCoordinate_I_eq, norm_discCoordinate]
      rw [hn] at hnorm_ge
      linarith [Real.tanh_lt_tanh_iff.mp hnorm_ge]
    have hstep : dist (cayleyEmbed (geodesicLine g₀ n)) (cayleyEmbed (γ_n • base)) < ε / 2 := by
      rw [Complex.dist_eq, cayleyEmbed_apply, cayleyEmbed_apply, coe_cayleyBallHomeomorph,
        coe_cayleyBallHomeomorph, ← discCoordinate_I_eq, ← discCoordinate_I_eq,
        norm_discCoordinate_I_sub]
      have hnum_le : Real.sinh (dist (geodesicLine g₀ n) (γ_n • base) / 2) ≤
          Real.sinh (C / 2) :=
        Real.sinh_le_sinh.mpr (by linarith)
      have hden_ge : Real.cosh (R / 2) ≤
          Real.cosh (dist (geodesicLine g₀ n) UpperHalfPlane.I / 2) *
            Real.cosh (dist (γ_n • base) UpperHalfPlane.I / 2) := by
        have hc1 : Real.cosh (R / 2) ≤
            Real.cosh (dist (geodesicLine g₀ n) UpperHalfPlane.I / 2) := by
          rw [Real.cosh_le_cosh, abs_of_pos (half_pos hR_pos),
            abs_of_nonneg (div_nonneg dist_nonneg two_pos.le)]
          linarith
        exact hc1.trans (le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))
      exact (div_le_div₀ (Real.sinh_nonneg_iff.mpr (div_nonneg hC0 two_pos.le)) hnum_le
        (Real.cosh_pos _) hden_ge).trans_lt hR_bound
    refine ⟨cayleyEmbed (γ_n • base), ⟨γ_n • base, ⟨⟨γ_n, hγ_stab⟩, rfl⟩, rfl⟩, ?_⟩
    have htri := dist_triangle (onePointCayleyEquiv ξ : ℂ) (cayleyEmbed (geodesicLine g₀ n))
      (cayleyEmbed (γ_n • base))
    rw [dist_comm] at h_close_ray
    linarith [htri, h_close_ray, min_le_left (ε / 2) (1 - Real.tanh (R / 2))]

/-- Every neighborhood of `∞ : OnePoint ℝ` contains all `(y : OnePoint ℝ)` with `B < |y|` for
some `B > 0`. -/
theorem exists_bound_of_mem_nhds_infty {V : Set (OnePoint ℝ)}
    (hV : V ∈ 𝓝 (∞ : OnePoint ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, B < |y| → (y : OnePoint ℝ) ∈ V := by
  obtain ⟨U, hUV, hU_open, hinfU⟩ := mem_nhds_iff.mp hV
  let W : ℕ → Set (OnePoint ℝ) := fun n ↦ (↑) '' Metric.ball (0 : ℝ) ((n : ℝ) + 1)
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hcov : Uᶜ ⊆ ⋃ n : ℕ, W n := fun ξ hξ ↦ by
    rw [Set.mem_iUnion]
    cases ξ using OnePoint.rec with
    | infty => exact False.elim (hξ hinfU)
    | coe z =>
      obtain ⟨n, hn⟩ := exists_nat_gt |z|
      refine ⟨n, z, mem_ball_zero_iff.mpr ?_, rfl⟩
      rw [Real.norm_eq_abs]; linarith
  obtain ⟨s, hs⟩ := hU_open.isClosed_compl.isCompact.elim_finite_subcover W hW_open hcov
  let N_sup : ℕ := s.sup (id : ℕ → ℕ)
  refine ⟨(N_sup : ℝ) + 1, by positivity, fun y hy ↦ hUV ?_⟩
  by_contra hyU
  obtain ⟨i, hi_mem, z, hz_ball, hzy⟩ := Set.mem_iUnion₂.mp (hs hyU)
  have hzy' : z = y := OnePoint.coe_eq_coe.mp hzy
  have hz_lt : |y| < (i : ℝ) + 1 := by
    simpa [hzy', Real.norm_eq_abs] using mem_ball_zero_iff.mp hz_ball
  have hi_le : (i : ℝ) ≤ (N_sup : ℝ) := by exact_mod_cast Finset.le_sup (f := (id : ℕ → ℕ)) hi_mem
  linarith

/-- Closure of `boundaryRightHalfPlane h_e` in `OnePoint ℝ` equals the union with its two ideal
endpoints. -/
theorem closure_boundaryRightHalfPlane_eq_union (h_e : PSL(2, ℝ)) :
    closure (boundaryRightHalfPlane h_e) =
      boundaryRightHalfPlane h_e ∪ {h_e • ((0 : ℝ) : OnePoint ℝ), h_e • ∞} := by
  refine subset_antisymm ?_ (union_subset _root_.subset_closure ?_)
  · have hsub : boundaryRightHalfPlane h_e ⊆ (boundaryLeftHalfPlane h_e)ᶜ :=
      (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h_e).subset_compl_left
    have hcl : closure (boundaryRightHalfPlane h_e) ⊆ (boundaryLeftHalfPlane h_e)ᶜ :=
      (isOpen_boundaryLeftHalfPlane h_e).isClosed_compl.closure_subset_iff.mpr hsub
    intro ξ hξ
    have hnotL := hcl hξ
    have hu := (Set.ext_iff.mp (boundaryLeftHalfPlane_union_boundaryRightHalfPlane h_e) ξ).mpr
      (Set.mem_univ _)
    rcases hu with (hL | hpt) | hR
    · exact absurd hL hnotL
    · exact Or.inr hpt
    · exact Or.inl hR
  · rintro _ (rfl | rfl)
    · have hlim : Tendsto (fun n : ℕ ↦ h_e • ((1 / ((n : ℝ) + 1) : ℝ) : OnePoint ℝ)) atTop
          (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ))) := by
        rw [← pslOnePointHomeomorph_apply]
        exact (((pslOnePointHomeomorph h_e).continuous.tendsto _).comp
          ((OnePoint.continuous_coe.tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat)).congr fun _ ↦ by simp
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [← mul_one h_e, ← smul_boundaryRightHalfPlane, mul_one]
      refine Set.smul_mem_smul_set ?_
      rw [boundaryRightHalfPlane_def, one_mul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS,
        Complex.ofReal_re, neg_lt_zero]
      positivity
    · have hlim : Tendsto (fun n : ℕ ↦ h_e • ((((n : ℝ) + 1) : ℝ) : OnePoint ℝ)) atTop
          (𝓝 (h_e • (∞ : OnePoint ℝ))) := by
        rw [← pslOnePointHomeomorph_apply]
        have hinf : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) : ℝ) : OnePoint ℝ)) atTop (𝓝 ∞) := by
          rw [Filter.tendsto_iff_forall_eventually_mem]
          intro V hV
          obtain ⟨B, _, hB⟩ := exists_bound_of_mem_nhds_infty hV
          filter_upwards [(tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).eventually (eventually_gt_atTop B)] with n hn
          exact hB ((n : ℝ) + 1) (by rwa [abs_of_pos (by positivity)])
        exact (((pslOnePointHomeomorph h_e).continuous.tendsto ∞).comp hinf).congr fun _ ↦ by simp
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [← mul_one h_e, ← smul_boundaryRightHalfPlane, mul_one]
      refine Set.smul_mem_smul_set ?_
      rw [boundaryRightHalfPlane_def, one_mul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS,
        Complex.ofReal_re, neg_lt_zero]
      positivity

/-- **Non-elementarity of complementary-region stabilizers**: for every genus `g ≥ 2`, marked
Fuchsian surface representation `r`, simple element `a`, and `x₀ ∉ liftAxesSet r a`, the stabilizer
`regionStabilizer r (complementaryRegion r a x₀)` is a non-elementary Fuchsian group. -/
theorem isNonElementary_regionStabilizer {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    IsNonElementary (regionStabilizer r (complementaryRegion r a x₀)) := by
  let P := complementaryRegion r a x₀
  let H := regionStabilizer r P
  obtain ⟨h₁, hh₁⟩ := exists_isBoundaryEdge_of_complementaryRegion r ha hx₀
  by_cases htwo : ∃ h₂ : PSL(2, ℝ), IsBoundaryEdge r a P h₂ ∧
      Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₂)
  · obtain ⟨h₂, hh₂, hne⟩ := htwo
    obtain ⟨c₁, hc₁⟩ := ((isBoundaryEdge_def r a _ _).mp hh₁).2.1
    obtain ⟨c₂, hc₂⟩ := ((isBoundaryEdge_def r a _ _).mp hh₂).2.1
    have hcac₁ : c₁ * a * c₁⁻¹ ≠ 1 := fun h ↦
      ha.ne_one (by simpa [mul_assoc] using congrArg (fun x ↦ c₁⁻¹ * x * c₁) h)
    have hcac₂ : c₂ * a * c₂⁻¹ ≠ 1 := fun h ↦
      ha.ne_one (by simpa [mul_assoc] using congrArg (fun x ↦ c₂⁻¹ * x * c₂) h)
    have hmem₁ := (hh₁.edgeStabilizer_mem_regionStabilizer ha hc₁).1
    have hmem₂ := (hh₂.edgeStabilizer_mem_regionStabilizer ha hc₂).1
    have hhyp₁ := r.property.isHyperbolic_of_ne_one hcac₁
    have hhyp₂ := r.property.isHyperbolic_of_ne_one hcac₂
    have hdisj_cl := (hh₁.disjoint_closure_boundaryRightHalfPlane_of_ne ha hh₂ hne).2.symm
    have h_end_sub : ∀ (h_e : PSL(2, ℝ)) (c : Orientable g 0) (hcac : c * a * c⁻¹ ≠ 1),
        Set.range (geodesicLine h_e) =
          (r.val c) • Set.range (geodesicLine (hyperbolicAxis
            (r.property.isHyperbolic_of_ne_one ha.ne_one))) →
        fixedBy (OnePoint ℝ) (r.val (c * a * c⁻¹)) ⊆ closure (boundaryRightHalfPlane h_e) := by
      intro h_e c hcac hc ζ hζ
      have hhyp := r.property.isHyperbolic_of_ne_one hcac
      have hL : Set.range (geodesicLine (hyperbolicAxis hhyp)) = Set.range (geodesicLine h_e) := by
        rw [hc, ← range_geodesicLine_hyperbolicAxis_conj (r.val c)
          (r.property.isHyperbolic_of_ne_one ha.ne_one)]
        congr 3; simp [map_mul, map_inv]
      change r.val (c * a * c⁻¹) • ζ = ζ at hζ
      rw [smul_eq_self_iff_of_isHyperbolic hhyp] at hζ
      have h0_cl : h_e • ((0 : ℝ) : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
        rw [closure_boundaryRightHalfPlane_eq_union]
        exact Or.inr (Or.inl rfl)
      have hi_cl : h_e • (∞ : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
        rw [closure_boundaryRightHalfPlane_eq_union]
        exact Or.inr (Or.inr rfl)
      rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hL with
        ⟨s, hs⟩ | ⟨s, hs⟩
      · have he0 : h_e • ((0 : ℝ) : OnePoint ℝ) = hyperbolicAxis hhyp • ((0 : ℝ) : OnePoint ℝ) := by
          rw [hs, mul_smul, dilation_smul_zero]
        have hei : h_e • (∞ : OnePoint ℝ) = hyperbolicAxis hhyp • (∞ : OnePoint ℝ) := by
          rw [hs, mul_smul, dilation_smul_infty]
        rcases hζ with rfl | rfl
        · rw [← hyperbolicAxis_smul_zero, ← he0]; exact h0_cl
        · rw [← hyperbolicAxis_smul_infty, ← hei]; exact hi_cl
      · have hei : h_e • ((0 : ℝ) : OnePoint ℝ) = hyperbolicAxis hhyp • (∞ : OnePoint ℝ) := by
          rw [hs, mul_smul, mul_smul, dilation_smul_zero, pslS_smul_zero]
        have he0 : h_e • (∞ : OnePoint ℝ) = hyperbolicAxis hhyp • ((0 : ℝ) : OnePoint ℝ) := by
          rw [hs, mul_smul, mul_smul, dilation_smul_infty, pslS_smul_infty]
        rcases hζ with rfl | rfl
        · rw [← hyperbolicAxis_smul_zero, ← he0]; exact hi_cl
        · rw [← hyperbolicAxis_smul_infty, ← hei]; exact h0_cl
    rw [isNonElementary_iff_exists_areIndependentHyperbolic]
    refine ⟨r.val (c₁ * a * c₁⁻¹), hmem₁, r.val (c₂ * a * c₂⁻¹), hmem₂, ?_⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.areIndependentHyperbolic_def]
    exact ⟨isHyperbolic_iff_exists_conj_dilation.mpr
        ((TauCeti.UpperHalfPlane.isHyperbolic_def _).mp hhyp₁),
      isHyperbolic_iff_exists_conj_dilation.mpr
        ((TauCeti.UpperHalfPlane.isHyperbolic_def _).mp hhyp₂),
      hdisj_cl.mono (h_end_sub h₁ c₁ hcac₁ hc₁) (h_end_sub h₂ c₂ hcac₂ hc₂)⟩
  · push Not at htwo
    have hL_sub : boundaryLeftHalfPlane h₁ ⊆ limitSet H := by
      intro ξ hξ
      rcases mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge r ha hx₀ ξ with
        hlim | ⟨h_e, he, hR⟩
      · exact hlim
      · have hsame := htwo h_e he
        rw [← IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
          ⟨x₀, mem_complementaryRegion_self hx₀⟩ hh₁ he hsame] at hR
        exact absurd hR (Set.disjoint_left.mp
          (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h₁) hξ)
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    have : DiscreteTopology H := DiscreteTopology.of_subset inferInstance (regionStabilizer_le r P)
    have : IsMulTorsionFree H := by
      refine IsMulTorsionFree.of_not_isOfFinOrder fun ⟨u, hu⟩ hu_ne hfin ↦ hu_ne ?_
      ext
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact rep_torsionFree_rbl r u (regionStabilizer_le r P hu) n hn
        (by simpa [Subgroup.coe_pow] using congrArg Subtype.val hpow)
    rw [isNonElementary_def, isElementary_iff_isCyclic_of_isMulTorsionFree H]
    intro hcyc
    obtain ⟨u, hu⟩ := hcyc.exists_generator
    have hpt_mem : ∀ x : ℝ, x < 0 → h₁ • (x : OnePoint ℝ) ∈ limitSet H := fun x hx ↦ by
      apply hL_sub
      rw [← mul_one h₁, ← smul_boundaryLeftHalfPlane, mul_one]
      refine Set.smul_mem_smul_set ?_
      rw [boundaryLeftHalfPlane_def, one_smul]
      exact ⟨x, hx, rfl⟩
    by_cases hu1 : (u : PSL(2, ℝ)) = 1
    · have hH_bot : H = ⊥ := by
        ext x; simp only [Subgroup.mem_bot]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ H.one_mem⟩
        obtain ⟨m, hm⟩ := hu ⟨x, hx⟩
        have := congrArg Subtype.val hm
        simpa [Subgroup.coe_zpow, hu1] using this.symm
      have hempty : h₁ • ((-1 : ℝ) : OnePoint ℝ) ∈ (∅ : Set (OnePoint ℝ)) := by
        rw [← limitSet_bot, ← hH_bot]
        exact hpt_mem (-1) (by norm_num)
      exact hempty
    · obtain ⟨b_u, hb_u⟩ := regionStabilizer_le r P u.property
      have hbu1 : b_u ≠ 1 := fun h ↦ hu1 (hb_u ▸ by simp [h])
      have hhyp_u : IsHyperbolic (u : PSL(2, ℝ)) := hb_u ▸ r.property.isHyperbolic_of_ne_one hbu1
      let h_u := hyperbolicAxis hhyp_u
      have horb_sub : MulAction.orbit H (h_u • UpperHalfPlane.I) ⊆
          Set.range (geodesicLine h_u) := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨m, hm⟩ := hu v
        obtain ⟨ℓ, hconj_u⟩ : ∃ ℓ : ℝ, (u : PSL(2, ℝ)) =
            h_u * ↑(Matrix.SpecialLinearGroup.dilation ℓ) * h_u⁻¹ :=
          ⟨TauCeti.UpperHalfPlane.translationLength hhyp_u,
            eq_conj_dilation_translationLength hhyp_u⟩
        have hpow_u : ∀ m : ℤ,
            (h_u * ↑(Matrix.SpecialLinearGroup.dilation ℓ) * h_u⁻¹) ^ m =
              h_u * ↑(Matrix.SpecialLinearGroup.dilation ((m : ℝ) * ℓ)) * h_u⁻¹ := fun m ↦ by
          induction m using Int.induction_on with
          | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
          | succ k ih =>
            rw [zpow_add_one, ih,
              show (((k : ℤ) + 1 : ℤ) : ℝ) * ℓ = ((k : ℤ) : ℝ) * ℓ + ℓ by push_cast; ring,
              Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul]
            group
          | pred k ih =>
            rw [zpow_sub_one, ih,
              show ((-(k : ℤ) - 1 : ℤ) : ℝ) * ℓ = ((-(k : ℤ) : ℤ) : ℝ) * ℓ + (-ℓ) by
                push_cast; ring,
              Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul,
              ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv]
            group
        have hvm : (v : PSL(2, ℝ)) =
            h_u * ↑(Matrix.SpecialLinearGroup.dilation (m * ℓ)) * h_u⁻¹ := by
          have hv_eq : (v : PSL(2, ℝ)) = (u : PSL(2, ℝ)) ^ m := by
            simpa [Subgroup.coe_zpow] using (congrArg Subtype.val hm).symm
          rw [hv_eq, hconj_u, hpow_u m]
        change (v : PSL(2, ℝ)) • (h_u • UpperHalfPlane.I) ∈ Set.range (geodesicLine h_u)
        rw [hvm, mul_assoc, mul_smul, mul_smul, inv_smul_smul, ← geodesicLine_zero,
          smul_geodesicLine, geodesicLine_mul_dilation, add_zero]
        exact ⟨m * ℓ, rfl⟩
      have hlim_sub : limitSet H ⊆ {h_u • ((0 : ℝ) : OnePoint ℝ), h_u • ∞} := by
        intro ξ hξ
        rw [mem_limitSet_iff_mem_closure_orbit H (h_u • UpperHalfPlane.I)] at hξ
        have hmem_inter : (onePointCayleyEquiv ξ : ℂ) ∈
            closure (cayleyEmbed '' Set.range (geodesicLine h_u)) ∩ Metric.sphere (0 : ℂ) 1 :=
          ⟨closure_mono (Set.image_mono horb_sub) hξ, (onePointCayleyEquiv ξ).property⟩
        rw [closure_cayleyEmbed_range_geodesicLine_inter_sphere] at hmem_inter
        rcases hmem_inter with h0 | hi
        · exact Or.inl (onePointCayleyEquiv.injective (Subtype.ext h0))
        · exact Or.inr (onePointCayleyEquiv.injective (Subtype.ext hi))
      let p1 := h₁ • ((-1 : ℝ) : OnePoint ℝ)
      let p2 := h₁ • ((-2 : ℝ) : OnePoint ℝ)
      let p3 := h₁ • ((-3 : ℝ) : OnePoint ℝ)
      have h12 : p1 ≠ p2 := fun h ↦ by
        have := OnePoint.coe_eq_coe.mp (MulAction.injective h₁ h); norm_num at this
      have h13 : p1 ≠ p3 := fun h ↦ by
        have := OnePoint.coe_eq_coe.mp (MulAction.injective h₁ h); norm_num at this
      have h23 : p2 ≠ p3 := fun h ↦ by
        have := OnePoint.coe_eq_coe.mp (MulAction.injective h₁ h); norm_num at this
      rcases hlim_sub (hpt_mem (-1) (by norm_num)) with hp1 | hp1 <;>
        rcases hlim_sub (hpt_mem (-2) (by norm_num)) with hp2 | hp2 <;>
        rcases hlim_sub (hpt_mem (-3) (by norm_num)) with hp3 | hp3
      · exact h12 (hp1.trans hp2.symm)
      · exact h12 (hp1.trans hp2.symm)
      · exact h13 (hp1.trans hp3.symm)
      · exact h23 (hp2.trans hp3.symm)
      · exact h23 (hp2.trans hp3.symm)
      · exact h13 (hp1.trans hp3.symm)
      · exact h12 (hp1.trans hp2.symm)
      · exact h12 (hp1.trans hp2.symm)

/-- Any equivariant boundary homeomorphism intertwining `r` and `r'` that agrees with `r` on
`regionStabilizer r P` fixes `limitSet (regionStabilizer r P)` pointwise. -/
theorem boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer {g : ℕ} {hg : 2 ≤ g}
    {r r' : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hFeq : ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F (r.val b • ξ) = r'.val b • F ξ)
    (hstab : ∀ b : Orientable g 0,
      r.val b ∈ regionStabilizer r (complementaryRegion r a x₀) → r'.val b = r.val b) :
    ∀ ξ ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)), F ξ = ξ := by
  let P := complementaryRegion r a x₀
  let H := regionStabilizer r P
  have hne : IsNonElementary H := isNonElementary_regionStabilizer r ha hx₀
  rw [limitSet_eq_closure_hyperbolicFixedPoints hne]
  have hcl : IsClosed {ξ : OnePoint ℝ | F ξ = ξ} := isClosed_eq F.continuous continuous_id
  refine Set.Subset.trans (hcl.closure_subset_iff.mpr ?_) fun _ h ↦ h
  rintro _ ⟨u, hu_mem, hu_hyp, rfl⟩
  obtain ⟨b, hb⟩ := regionStabilizer_le r P hu_mem
  have hrb : r'.val b = r.val b := hstab b (hb ▸ hu_mem)
  obtain ⟨F₀, _, hF₀eq⟩ := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.2.2
  have hb1 : b ≠ 1 := fun h ↦ by
    have hu1' : u = 1 := by rw [← hb, h, map_one]
    have h4 := (four_lt_pslTraceSq_iff_isHyperbolic (1 : PSL(2, ℝ))).mpr (hu1' ▸ hu_hyp)
    rw [pslTraceSq_one] at h4
    norm_num at h4
  have hγb : IsHyperbolic ((hyperbolicSurfaceGroupMulEquiv hg).symm b : PSL(2, ℝ)) :=
    isHyperbolic_hyperbolicSurfaceGroup hg
      ((map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr hb1)
  have hrb_hyp : IsHyperbolic (r.val b) := hb ▸ hu_hyp
  have hr'b_hyp : IsHyperbolic (r'.val b) := hrb ▸ hrb_hyp
  have hFF₀eq : ∀ (c : Orientable g 0) (ξ : OnePoint ℝ),
      (F₀.trans F) (((hyperbolicSurfaceGroupMulEquiv hg).symm c : PSL(2, ℝ)) • ξ) =
        r'.val c • (F₀.trans F) ξ := fun c ξ ↦ by
    simp only [Homeomorph.trans_apply, hF₀eq, hFeq]
  have h1 := IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hF₀eq hγb hrb_hyp
  have h2 := IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hFF₀eq hγb hr'b_hyp
  simp only [Homeomorph.trans_apply, h1] at h2
  have h_fp_congr : ∀ (x y : PSL(2, ℝ)) (hx : IsHyperbolic x) (hy : IsHyperbolic y),
      x = y → attractingFixedPoint hx = attractingFixedPoint hy := by
    rintro x _ hx hy rfl; rfl
  change F (attractingFixedPoint hu_hyp) = attractingFixedPoint hu_hyp
  exact (congrArg F (h_fp_congr _ _ hu_hyp hrb_hyp hb.symm)).trans
    (h2.trans (h_fp_congr _ _ hr'b_hyp hu_hyp (hrb.trans hb)))

/-- Shear bounds across a boundary edge `h_e` force invariance of `boundaryRightHalfPlane h_e`
and ideal convergence to `h_e • ∞` at `+∞` and `h_e • 0` at `-∞`. -/
theorem boundaryRightHalfPlane_tendsto_of_shear {h_e : PSL(2, ℝ)}
    {F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ)}
    (hF_orient : ∀ t : ℝ, IsOrientationPreservingBoundary (F t))
    (hF0 : ∀ t : ℝ, F t (h_e • ((0 : ℝ) : OnePoint ℝ)) = h_e • ((0 : ℝ) : OnePoint ℝ))
    (hFi : ∀ t : ℝ, F t (h_e • (∞ : OnePoint ℝ)) = h_e • (∞ : OnePoint ℝ))
    (hshear : ∀ x : ℝ, 0 < x →
      (∀ t : ℝ, 0 < t → ∃ y : ℝ, Real.exp t * x ≤ y ∧
        F t (h_e • (x : OnePoint ℝ)) = h_e • (y : OnePoint ℝ)) ∧
      (∀ t : ℝ, t < 0 → ∃ y : ℝ, 0 < y ∧ y ≤ Real.exp t * x ∧
        F t (h_e • (x : OnePoint ℝ)) = h_e • (y : OnePoint ℝ)))
    {ξ : OnePoint ℝ} (hξ : ξ ∈ boundaryRightHalfPlane h_e) :
    (∀ t : ℝ, F t ξ ∈ boundaryRightHalfPlane h_e) ∧
      Tendsto (fun t : ℝ ↦ F t ξ) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
      Tendsto (fun t : ℝ ↦ F t ξ) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ))) := by
  have hmem_t : ∀ t : ℝ, F t ξ ∈ boundaryRightHalfPlane h_e := fun t ↦ by
    rw [← boundaryRightHalfPlane_image_of_eq_endpoints (hF_orient t) (hF0 t) (hFi t)]
    exact ⟨ξ, hξ, rfl⟩
  have h1 : h_e⁻¹ • ξ ∈ boundaryRightHalfPlane 1 := by
    have hsm : h_e⁻¹ • boundaryRightHalfPlane h_e = boundaryRightHalfPlane 1 := by
      rw [smul_boundaryRightHalfPlane, inv_mul_cancel]
    exact hsm ▸ Set.smul_mem_smul_set hξ
  cases hcoe : h_e⁻¹ • ξ using OnePoint.rec with
  | infty =>
    exfalso
    rw [hcoe] at h1
    exact smul_infty_notMem_boundaryRightHalfPlane 1 (by simpa only [one_smul] using h1)
  | coe x =>
    rw [hcoe, boundaryRightHalfPlane_def, one_mul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS,
      Complex.ofReal_re, neg_lt_zero] at h1
    have hξ_eq : ξ = h_e • (x : OnePoint ℝ) := inv_smul_eq_iff.mp hcoe
    obtain ⟨hpos_t, hneg_t⟩ := hshear x h1
    refine ⟨hmem_t, ?_, ?_⟩
    · have htop : Tendsto (fun t : ℝ ↦ h_e⁻¹ • F t ξ) atTop (𝓝 (∞ : OnePoint ℝ)) := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro V hV
        obtain ⟨B, _, hB⟩ := exists_bound_of_mem_nhds_infty hV
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp t * x) atTop atTop :=
          Real.tendsto_exp_atTop.atTop_mul_const h1
        filter_upwards [eventually_gt_atTop (0 : ℝ), hexp.eventually (eventually_gt_atTop B)]
          with t ht0 htB
        obtain ⟨y, hy_ge, hFy⟩ := hpos_t t ht0
        rw [hξ_eq, hFy, inv_smul_smul]
        exact hB y (by linarith [le_abs_self y])
      rw [← pslOnePointHomeomorph_apply]
      exact (((pslOnePointHomeomorph h_e).continuous.tendsto ∞).comp htop).congr fun t ↦ by
        simp [Function.comp_apply, smul_inv_smul]
    · have hbot : Tendsto (fun t : ℝ ↦ h_e⁻¹ • F t ξ) atBot (𝓝 ((0 : ℝ) : OnePoint ℝ)) := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro V hV
        have hV_real : ((↑) ⁻¹' V : Set ℝ) ∈ 𝓝 (0 : ℝ) :=
          OnePoint.continuous_coe.continuousAt hV
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV_real
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp t * x) atBot (𝓝 0) := by
          simpa [zero_mul] using Real.tendsto_exp_atBot.mul_const x
        filter_upwards [eventually_lt_atBot (0 : ℝ), hexp.eventually (Iio_mem_nhds hδ_pos)]
          with t ht0 htδ
        obtain ⟨y, hy0, hy_le, hFy⟩ := hneg_t t ht0
        rw [hξ_eq, hFy, inv_smul_smul]
        apply hδ_sub
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
        exact hy_le.trans_lt htδ
      rw [← pslOnePointHomeomorph_apply]
      exact (((pslOnePointHomeomorph h_e).continuous.tendsto ((0 : ℝ) : OnePoint ℝ)).comp
        hbot).congr fun t ↦ by simp [Function.comp_apply, smul_inv_smul]

/-- Transport of hyperbolic axis endpoints under an equivariant boundary homeomorphism. -/
theorem boundaryMap_fixedPoints_of_equivariant {g : ℕ} {hg : 2 ≤ g}
    {r r' : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hFeq : ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F (r.val b • ξ) = r'.val b • F ξ)
    {b : Orientable g 0} (hb : b ≠ 1) :
    F (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb) • ((0 : ℝ) : OnePoint ℝ)) =
      hyperbolicAxis (r'.property.isHyperbolic_of_ne_one hb) • ((0 : ℝ) : OnePoint ℝ) ∧
    F (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb) • (∞ : OnePoint ℝ)) =
      hyperbolicAxis (r'.property.isHyperbolic_of_ne_one hb) • (∞ : OnePoint ℝ) := by
  obtain ⟨F₀, _, hF₀eq⟩ := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.2.2
  have hγb : IsHyperbolic ((hyperbolicSurfaceGroupMulEquiv hg).symm b : PSL(2, ℝ)) :=
    isHyperbolic_hyperbolicSurfaceGroup hg
      ((map_ne_one_iff _ (hyperbolicSurfaceGroupMulEquiv hg).symm.injective).mpr hb)
  have hFF₀eq : ∀ (c : Orientable g 0) (ξ : OnePoint ℝ),
      (F₀.trans F) (((hyperbolicSurfaceGroupMulEquiv hg).symm c : PSL(2, ℝ)) • ξ) =
        r'.val c • (F₀.trans F) ξ := fun c ξ ↦ by
    simp only [Homeomorph.trans_apply, hF₀eq, hFeq]
  have hr0 := IsFuchsianSurfaceRep.boundaryMap_repellingFixedPoint hF₀eq hγb
    (r.property.isHyperbolic_of_ne_one hb)
  have hr'0 := IsFuchsianSurfaceRep.boundaryMap_repellingFixedPoint hFF₀eq hγb
    (r'.property.isHyperbolic_of_ne_one hb)
  have hri := IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hF₀eq hγb
    (r.property.isHyperbolic_of_ne_one hb)
  have hr'i := IsFuchsianSurfaceRep.boundaryMap_attractingFixedPoint hFF₀eq hγb
    (r'.property.isHyperbolic_of_ne_one hb)
  simp only [Homeomorph.trans_apply, hr0] at hr'0
  simp only [Homeomorph.trans_apply, hri] at hr'i
  rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_zero,
    hyperbolicAxis_smul_infty, hyperbolicAxis_smul_infty]
  exact ⟨hr'0, hr'i⟩

/-- Disjoint closed subsets of `OnePoint ℝ` have uniformly separated Cayley circle images. -/
theorem exists_pos_cayley_sep_of_disjoint_closed {K₁ K₂ : Set (OnePoint ℝ)}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ K₁, ∀ η ∈ K₂,
      δ ≤ ‖(onePointCayleyEquiv ξ : ℂ) - (onePointCayleyEquiv η : ℂ)‖ := by
  let C₁ : Set ℂ := Subtype.val '' (onePointCayleyEquiv '' K₁)
  let C₂ : Set ℂ := Subtype.val '' (onePointCayleyEquiv '' K₂)
  have hC₁_comp : IsCompact C₁ :=
    (hK₁.isCompact.image onePointCayleyEquiv.continuous).image continuous_subtypeVal
  have hC₂_comp : IsCompact C₂ :=
    (hK₂.isCompact.image onePointCayleyEquiv.continuous).image continuous_subtypeVal
  have hC_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ ⟨_, ⟨η, hη, rfl⟩, heq⟩
    exact Set.disjoint_left.mp hdisj hξ
      (onePointCayleyEquiv.injective (Subtype.ext heq.symm) ▸ hη)
  rcases C₁.eq_empty_or_nonempty with h1e | h1ne
  · refine ⟨1, zero_lt_one, fun ξ hξ _ _ ↦ False.elim ?_⟩
    have : (onePointCayleyEquiv ξ : ℂ) ∈ C₁ := ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    rw [h1e] at this; exact this
  · rcases C₂.eq_empty_or_nonempty with h2e | h2ne
    · refine ⟨1, zero_lt_one, fun _ _ η hη ↦ False.elim ?_⟩
      have : (onePointCayleyEquiv η : ℂ) ∈ C₂ := ⟨_, ⟨η, hη, rfl⟩, rfl⟩
      rw [h2e] at this; exact this
    · obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hmin⟩ :=
        (hC₁_comp.prod hC₂_comp).exists_isMinOn (h1ne.prod h2ne)
          (continuous_fst.sub continuous_snd).norm.continuousOn
      have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
        Set.disjoint_left.mp hC_disj hz (heq ▸ hw))
      refine ⟨‖z - w‖, hpos, fun ξ hξ η hη ↦ ?_⟩
      exact hmin (Set.mk_mem_prod ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩ ⟨_, ⟨η, hη, rfl⟩, rfl⟩)

/-- Envelope set of an ideal boundary point `ξ` with respect to a complementary region `P`:
`closure (boundaryRightHalfPlane h_e)` if `ξ ∈ boundaryRightHalfPlane h_e` for a boundary edge
`h_e` of `P`, and `{ξ}` otherwise. -/
def endpointEnvelope {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (P : Set ℍ) (ξ : OnePoint ℝ) : Set (OnePoint ℝ) := by
  classical
  exact if h : ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e ∧ ξ ∈ boundaryRightHalfPlane h_e
    then closure (boundaryRightHalfPlane h.choose)
    else {ξ}

/-- Definitional unfolding of `endpointEnvelope`. -/
theorem endpointEnvelope_def {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (P : Set ℍ) (ξ : OnePoint ℝ) :
    endpointEnvelope r a P ξ = by
      classical
      exact if h : ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e ∧ ξ ∈ boundaryRightHalfPlane h_e
        then closure (boundaryRightHalfPlane h.choose)
        else {ξ} := by rfl

/-- `endpointEnvelope r a P ξ` is closed in `OnePoint ℝ`. -/
theorem isClosed_endpointEnvelope {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (P : Set ℍ) (ξ : OnePoint ℝ) :
    IsClosed (endpointEnvelope r a P ξ) := by
  rw [endpointEnvelope_def]
  split_ifs
  · exact isClosed_closure
  · exact isClosed_singleton

/-- Any orientation-preserving boundary homeomorphism fixing `limitSet (regionStabilizer r P)` maps
`ξ` into `endpointEnvelope r a P ξ`. -/
theorem map_mem_endpointEnvelope {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {F : OnePoint ℝ ≃ₜ OnePoint ℝ} (hForient : IsOrientationPreservingBoundary F)
    (hfix : ∀ ζ ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)), F ζ = ζ)
    (ξ : OnePoint ℝ) :
    F ξ ∈ endpointEnvelope r a (complementaryRegion r a x₀) ξ := by
  rw [endpointEnvelope_def]
  split_ifs with hex
  · have h_e_spec := hex.choose_spec
    obtain ⟨c, hc⟩ := ((isBoundaryEdge_def r a _ _).mp h_e_spec.1).2.1
    obtain ⟨_, h0_lim, hi_lim⟩ := h_e_spec.1.edgeStabilizer_mem_regionStabilizer ha hc
    apply _root_.subset_closure
    rw [← boundaryRightHalfPlane_image_of_eq_endpoints hForient (hfix _ h0_lim) (hfix _ hi_lim)]
    exact ⟨ξ, h_e_spec.2, rfl⟩
  · rcases mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge r ha hx₀ ξ with hlim | hex'
    · exact Set.mem_singleton_iff.mpr (hfix ξ hlim)
    · exact absurd hex' hex

/-- If `b ≠ 1` commutes with no conjugate of `a`, then neither endpoint of `b`'s axis coincides
with either endpoint of a boundary edge `h_e` of `P`. -/
theorem endpoint_ne_boundaryEdge_endpoints_of_not_commute {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a b : Orientable g 0} (ha : a ≠ 1) (hb : b ≠ 1)
    (hnc : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b)
    {P : Set ℍ} {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a P h_e)
    {ξ : OnePoint ℝ}
    (hξ : ξ = hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb) • ((0 : ℝ) : OnePoint ℝ) ∨
      ξ = hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb) • (∞ : OnePoint ℝ)) :
    ξ ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ ξ ≠ h_e • (∞ : OnePoint ℝ) := by
  obtain ⟨c, hc⟩ := ((isBoundaryEdge_def r a _ _).mp he).2.1
  have hcac : c * a * c⁻¹ ≠ 1 := fun h ↦
    ha (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  obtain ⟨s, _, htw⟩ := IsBoundaryEdge.edgeStabilizer_eq_twistShear ha hc
  have hfix_b : r.val b • ξ = ξ := by
    rw [smul_eq_self_iff_of_isHyperbolic (r.property.isHyperbolic_of_ne_one hb)]
    rcases hξ with rfl | rfl
    · exact Or.inl (hyperbolicAxis_smul_zero _)
    · exact Or.inr (hyperbolicAxis_smul_infty _)
  have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
  have : IsCancelSMul r.val.range ℍ := r.property.isCancelSMul
  have : CompactSpace (MulAction.orbitRel.Quotient r.val.range ℍ) :=
    ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.1
  have hinj : Function.Injective r.val := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
  let γ₁ : r.val.range := ⟨r.val (c * a * c⁻¹), ⟨_, rfl⟩⟩
  let γ₂ : r.val.range := ⟨r.val b, ⟨_, rfl⟩⟩
  have hγ₁1 : γ₁ ≠ 1 := fun h ↦ hcac (hinj (by simpa [γ₁] using congrArg Subtype.val h))
  have hγ₂1 : γ₂ ≠ 1 := fun h ↦ hb (hinj (by simpa [γ₂] using congrArg Subtype.val h))
  have h_not_fix : (γ₁ : PSL(2, ℝ)) • ξ ≠ ξ := fun hfix₁ ↦ by
    have hcomm := (commute_and_eq_fixedPoints_of_shared_fixedPoint r.val.range hγ₁1 hγ₂1
      hfix₁ hfix_b).1
    apply hnc c
    exact hinj (by simpa [γ₁, γ₂, map_mul] using congrArg Subtype.val hcomm)
  refine ⟨fun h0 ↦ h_not_fix ?_, fun hi ↦ h_not_fix ?_⟩
  · change r.val (c * a * c⁻¹) • ξ = ξ; rw [htw, h0, twistShear_smul_zero]
  · change r.val (c * a * c⁻¹) • ξ = ξ; rw [htw, hi, twistShear_smul_infty]

/-- Two distinct ideal points avoiding boundary-edge endpoints have overlapping `endpointEnvelope`s
only when both lie in `boundaryRightHalfPlane h_e` for a common boundary edge `h_e` of `P`. -/
theorem disjoint_endpointEnvelope_iff {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {ξ η : OnePoint ℝ} (hne : ξ ≠ η)
    (hξ_end : ∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e →
      ξ ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ ξ ≠ h_e • (∞ : OnePoint ℝ))
    (hη_end : ∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e →
      η ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ η ≠ h_e • (∞ : OnePoint ℝ)) :
    ¬ Disjoint (endpointEnvelope r a (complementaryRegion r a x₀) ξ)
        (endpointEnvelope r a (complementaryRegion r a x₀) η) →
      ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e ∧
        ξ ∈ boundaryRightHalfPlane h_e ∧ η ∈ boundaryRightHalfPlane h_e := by
  intro hnd
  rw [endpointEnvelope_def, endpointEnvelope_def] at hnd
  split_ifs at hnd with hex₁ hex₂ hex₂
  · obtain ⟨he₁, hξR⟩ := hex₁.choose_spec
    obtain ⟨he₂, hηR⟩ := hex₂.choose_spec
    by_cases hrange : Set.range (geodesicLine hex₁.choose) = Set.range (geodesicLine hex₂.choose)
    · refine ⟨hex₁.choose, he₁, hξR, ?_⟩
      rwa [IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
        ⟨x₀, mem_complementaryRegion_self hx₀⟩ he₁ he₂ hrange]
    · exact False.elim
        (hnd (he₁.disjoint_closure_boundaryRightHalfPlane_of_ne ha he₂ hrange).2.symm)
  · exfalso; apply hnd
    rw [Set.disjoint_singleton_right, closure_boundaryRightHalfPlane_eq_union]
    rintro (hR | h0 | hi)
    · exact hex₂ ⟨hex₁.choose, hex₁.choose_spec.1, hR⟩
    · exact (hη_end _ hex₁.choose_spec.1).1 h0
    · exact (hη_end _ hex₁.choose_spec.1).2 hi
  · exfalso; apply hnd
    rw [Set.disjoint_singleton_left, closure_boundaryRightHalfPlane_eq_union]
    rintro (hR | h0 | hi)
    · exact hex₁ ⟨hex₂.choose, hex₂.choose_spec.1, hR⟩
    · exact (hξ_end _ hex₂.choose_spec.1).1 h0
    · exact (hξ_end _ hex₂.choose_spec.1).2 hi
  · exact False.elim (hnd (Set.disjoint_singleton.mpr hne))

/-- For any open half-plane `leftHalfPlane h_e` containing `P`, if `y ∈ closure P` lies on a
geodesic `geodesicLine k`, then `k` cannot have both ideal endpoints in
`boundaryRightHalfPlane h_e`. -/
theorem not_both_endpoints_mem_boundaryRightHalfPlane_of_mem_closure {P : Set ℍ} {h_e k : PSL(2, ℝ)}
    (hP_sub : P ⊆ leftHalfPlane h_e) {y : ℍ} (hy_cl : y ∈ closure P)
    (hy_k : y ∈ Set.range (geodesicLine k)) :
    ¬ (k • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h_e ∧
      k • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h_e) := by
  rintro ⟨hk0, hki⟩
  have hsubR := range_geodesicLine_subset_rightHalfPlane_of_endpoints hk0 hki hy_k
  exact Set.disjoint_left.mp
    ((disjoint_rightHalfPlane_leftHalfPlane h_e).closure_right (isOpen_rightHalfPlane h_e))
    hsubR (closure_mono hP_sub hy_cl)

/-- Disjointness of boundary-edge closure from any `endpointEnvelope` of a left-half-plane point
avoiding boundary-edge endpoints. -/
theorem disjoint_endpointEnvelope_boundaryEdge_endpoints {g : ℕ} {hg : 2 ≤ g}
    {r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a)
    {h_e : PSL(2, ℝ)} (he : IsBoundaryEdge r a (complementaryRegion r a x₀) h_e)
    {ξ : OnePoint ℝ} (hξL : ξ ∈ boundaryLeftHalfPlane h_e)
    (hξ_end : ξ ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ ξ ≠ h_e • (∞ : OnePoint ℝ)) :
    Disjoint (endpointEnvelope r a (complementaryRegion r a x₀) ξ)
      ({h_e • ((0 : ℝ) : OnePoint ℝ), h_e • ∞} : Set (OnePoint ℝ)) := by
  rw [endpointEnvelope_def]
  split_ifs with hex
  · obtain ⟨he₂, hξR₂⟩ := hex.choose_spec
    have hne₂ : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine hex.choose) :=
      fun heq ↦ Set.disjoint_left.mp
        (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h_e) hξL
        ((IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
          ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he₂ heq) ▸ hξR₂)
    exact (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he₂ hne₂).2.mono_right
      (by rw [closure_boundaryRightHalfPlane_eq_union]; exact Set.subset_union_right)
  · rw [Set.disjoint_singleton_left, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact hξ_end

end RegionBoundaryLimit

end TeichmullerSpace

end Fuchsian
