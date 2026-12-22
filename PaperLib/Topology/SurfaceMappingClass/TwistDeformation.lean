module

public import PaperLib.LowDimTopology.MappingClassGroup.FenchelNielsenCoordinates
public import PaperLib.Topology.SurfaceMappingClass.RegionBoundaryLimit
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.Complex.Fuchsian.NonElementary
import PaperLib.Analysis.Complex.Fuchsian.TwoGeneratorFree
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.LowDimTopology.MappingClassGroup.EarthquakeBoundaryShear
import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Fenchel–Nielsen Twist Deformations, Limit-Set Convergence, and Intersection Angle Variation

This module develops Kerckhoff–Wolpert Fenchel–Nielsen twist deformations along simple closed
geodesics on `Fuchsian.TeichmullerSpace` for closed orientable hyperbolic surfaces of genus
`g ≥ 2`, proving every result unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Base-case and hypothesis-sharpness witnesses**:
   * `tendsto_twistShear_smul_atTop_and_atBot`, `kerckhoff_twist_at_zero_witness`, and
     `not_exists_lengthPreserving_angle_tendsto_of_not_isSimpleElt`.
2. **Kerckhoff–Wolpert Fenchel–Nielsen twist theorem**:
   * `kerckhoff_fenchelNielsenTwist`: continuous 1-parameter Fenchel–Nielsen left-twist curve on
     `TeichmullerSpace hg` along a simple element `a`, together with lifted representations and
     orientation-preserving equivariant boundary homeomorphisms fixing `regionStabilizer r P` and
     shearing every boundary edge of `P` (proved via the collar-smoothed earthquake construction in
     `PaperLib.LowDimTopology.MappingClassGroup.EarthquakeBoundaryShear`).
3. **Geometric corollaries**:
   * `fnTwist`, `fnTwist_zero`, `continuous_fnTwist`, `exists_lift_fnTwist`,
     `lengthFn_fnTwist_self`.
   * Ideal boundary convergence (`fnTwist_boundaryMap_eq_and_tendsto_limitSet`) and uniform
     hyperbolic distance divergence for separated geodesics
     (`fnTwist_tendsto_dist_of_areSeparatedGeodesics`).
   * Full `(0, π)` angle range when twisting along an intersecting simple geodesic
     (`tendsto_unorientedAngleFn_fnTwist_zero_and_pi`, `range_unorientedAngleFn_fnTwist_eq_Ioo`,
     `range_unorientedAngleFn_eq_Ioo_of_isSimpleElt`).
   * Generic intersection oscillation bound (`fnTwist_unorientedAngleFn_bounded_away_pi_or_zero`,
     `fnTwist_unorientedAngleFn_bounded_away_pi_up_to_inv`) and single-intersection rigidity
     (`eq_zero_and_simultaneous_conj_of_unorientedAngleFn_sub_const`).

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric MulAction OnePoint Real Set Subgroup TauCeti
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open TopologicalSpace (onePointCayleyEquiv)
open scoped commutatorElement MatrixGroups Pointwise Real Topology

namespace Fuchsian

open PaperLib.Fuchsian

namespace TeichmullerSpace

/-! ### 1. Base-Case and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section StandardWitnesses

private lemma rep_torsionFree_td {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) :
    ∀ u ∈ r.val.range, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
  rintro u ⟨a, rfl⟩ n hn hpow; by_cases ha : a = 1
  · subst ha; simp
  · exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
      (TauCeti.UpperHalfPlane.not_isOfFinOrder_of_isHyperbolic
          (r.property.isHyperbolic_of_ne_one ha))

/-- Pure hyperbolic twist shears send every `ξ ∈ boundaryRightHalfPlane h_e` to `h_e • ∞` as
`t → +∞` and to `h_e • 0` as `t → -∞`. -/
theorem tendsto_twistShear_smul_atTop_and_atBot (h_e : PSL(2, ℝ)) {ξ : OnePoint ℝ}
    (hξ : ξ ∈ boundaryRightHalfPlane h_e) :
    Tendsto (fun t : ℝ ↦ twistShear h_e t • ξ) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
      Tendsto (fun t : ℝ ↦ twistShear h_e t • ξ) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ))) := by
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
    rw [hξ_eq]
    simp only [twistShear_smul_coe]
    refine ⟨?_, ?_⟩
    · rw [← pslOnePointHomeomorph_apply]
      have hinf : Tendsto (fun t : ℝ ↦ ((Real.exp t * x : ℝ) : OnePoint ℝ)) atTop (𝓝 ∞) := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro V hV
        obtain ⟨B, _, hB⟩ := exists_bound_of_mem_nhds_infty hV
        filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const h1).eventually
          (eventually_gt_atTop B)] with t ht
        exact hB (Real.exp t * x) (ht.trans_le (le_abs_self _))
      exact (((pslOnePointHomeomorph h_e).continuous.tendsto ∞).comp hinf).congr fun _ ↦ by simp
    · rw [← pslOnePointHomeomorph_apply]
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp t * x) atBot (𝓝 0) := by
        simpa [zero_mul] using Real.tendsto_exp_atBot.mul_const x
      exact (((pslOnePointHomeomorph h_e).continuous.tendsto _).comp
        ((OnePoint.continuous_coe.tendsto 0).comp h0)).congr fun _ ↦ by simp

/-- **Unconditional base case (`t = 0`)**: at twist parameter `t = 0`, `(r, Homeomorph.refl _)`
satisfies the equivariance, complementary-region stabilizer fixation, and boundary-edge shear
bounds unconditionally under standard Lean axioms. -/
theorem kerckhoff_twist_at_zero_witness {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    (a : Orientable g 0) (x₀ : ℍ) :
    let F₀ : OnePoint ℝ ≃ₜ OnePoint ℝ := Homeomorph.refl (OnePoint ℝ)
    IsOrientationPreservingBoundary F₀ ∧
      (∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F₀ (r.val b • ξ) = r.val b • F₀ ξ) ∧
      (∀ b : Orientable g 0,
        r.val b ∈ regionStabilizer r (complementaryRegion r a x₀) → r.val b = r.val b) ∧
      (∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e →
        ∀ x : ℝ, 0 < x →
          ∃ y : ℝ, Real.exp 0 * x ≤ y ∧ y ≤ Real.exp 0 * x ∧
            F₀ (h_e • (x : OnePoint ℝ)) = h_e • (y : OnePoint ℝ)) :=
  ⟨isOrientationPreservingBoundary_refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ x _ ↦ ⟨x, by simp, by simp, rfl⟩⟩

/-- **Hypothesis sharpness (`IsSimpleElt` is essential)**: if `a ≠ 1` is *not* simple
(`¬ IsSimpleElt hg a`), then `a` admits a conjugate `c * a * c⁻¹` intersecting `a`, and no family
`γ : ℝ → TeichmullerSpace hg` preserving `lengthFn · a` can send `unorientedAngleFn (γ t) a
(c * a * c⁻¹)` to `0` as `t → +∞`. -/
theorem not_exists_lengthPreserving_angle_tendsto_of_not_isSimpleElt {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) {a : Orientable g 0} (ha1 : a ≠ 1) (hns : ¬ IsSimpleElt hg a) :
    ∃ c : Orientable g 0, axesIntersect X a (c * a * c⁻¹) ∧
      ¬ ∃ γ : ℝ → TeichmullerSpace hg,
        (∀ t : ℝ, lengthFn (γ t) a = lengthFn X a) ∧
        Tendsto (fun t : ℝ ↦ unorientedAngleFn (γ t) a (c * a * c⁻¹)) atTop (𝓝 0) := by
  obtain ⟨r, rfl⟩ := exists_rep X
  have hnot_simp : ¬ UpperHalfPlane.IsSimpleAxis r.val.range
      (r.property.isHyperbolic_of_ne_one ha1) :=
    fun hs ↦ hns ((isSimpleElt_iff_simpleAxis_rep r a).mpr ⟨ha1, hs⟩)
  rw [isSimpleAxis_iff] at hnot_simp
  push Not at hnot_simp
  obtain ⟨δ, ⟨c, rfl⟩, hne, hndisj⟩ := hnot_simp
  have hcac1 : c * a * c⁻¹ ≠ 1 := fun h ↦
    ha1 (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
  have hconj_ax : Set.range (geodesicLine (hyperbolicAxis
      (r.property.isHyperbolic_of_ne_one hcac1))) =
      r.val c • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha1))) := by
    convert range_geodesicLine_hyperbolicAxis_conj (r.val c) (r.property.isHyperbolic_of_ne_one ha1)
    simp [map_mul, map_inv]
  have hinter : axesIntersect (mk r) a (c * a * c⁻¹) := by
    rw [axesIntersect_mk, Fuchsian.axesIntersect_iff (r.property.isHyperbolic_of_ne_one ha1)
      (r.property.isHyperbolic_of_ne_one hcac1), hconj_ax]
    exact ⟨hne.symm, Set.not_disjoint_iff_nonempty_inter.mp fun h ↦ hndisj h.symm⟩
  refine ⟨c, hinter, ?_⟩
  rintro ⟨γ, hlen, hlim⟩
  have hpos_tr : 0 < traceSq (mk r) a - 4 := sub_pos.mpr (four_lt_traceSq (mk r) ha1)
  have hlb : ∀ t : ℝ, 16 / (traceSq (mk r) a - 4) ^ 2 ≤
      Real.sin (unorientedAngleFn (γ t) a (c * a * c⁻¹)) ^ 2 := by
    intro t
    have hint_t : axesIntersect (γ t) a (c * a * c⁻¹) :=
      (axesIntersect_iff_const (γ t) (mk r) _ _).mpr hinter
    have htr_eq : traceSq (γ t) a = traceSq (mk r) a := by
      rw [traceSq_eq_four_mul_cosh_sq_half_lengthFn (γ t) a,
        traceSq_eq_four_mul_cosh_sq_half_lengthFn (mk r) a, hlen t]
    have htr_c : traceSq (γ t) (c * a * c⁻¹) = traceSq (mk r) a := by
      rw [traceSq_conj, htr_eq]
    have hcomm_le : commutatorTraceFn (γ t) a (c * a * c⁻¹) ≤ -2 := by
      obtain ⟨rt, hrt⟩ := exists_rep (γ t)
      rw [← hrt, commutatorTraceFn_mk]
      obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective (rt.val a)
      obtain ⟨A₂, hA₂⟩ := QuotientGroup.mk_surjective (rt.val (c * a * c⁻¹))
      have hint_rt : AxesIntersect (A₁ : PSL(2, ℝ)) (A₂ : PSL(2, ℝ)) := by
        rw [hA₁, hA₂, ← axesIntersect_mk, hrt]; exact hint_t
      obtain ⟨hh₁, hh₂, hne_rt, z, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
        (Fuchsian.axesIntersect_def _ _).mp hint_rt
      have : DiscreteTopology rt.val.range :=
          ((isFuchsianSurfaceRep_def hg rt.val).mp rt.property).1
      have hcomm_mem : ((⁅A₁, A₂⁆ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ rt.val.range := by
        rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hA₁, hA₂]
        exact ⟨⁅a, c * a * c⁻¹⁆, by simp [commutatorElement_def]⟩
      have h2le := Fuchsian.two_le_abs_trace_of_discrete_torsionFree rt.val.range
        (rep_torsionFree_td rt) hcomm_mem
      have hlt2 := UpperHalfPlane.trace_commutator_lt_two_of_axes_inter hh₁ hh₂
        (hs₁.trans hs₂.symm) hne_rt
      rw [← hA₁, ← hA₂, pslCommutatorTrace_mk]
      rcases le_or_gt 0 (Matrix.trace (↑⁅A₁, A₂⁆ : Matrix (Fin 2) (Fin 2) ℝ)) with hnn | hneg
      · rw [abs_of_nonneg hnn] at h2le; linarith
      · rw [abs_of_neg hneg] at h2le; linarith
    rw [sin_sq_unorientedAngleFn_eq_commutatorTraceFn hint_t, htr_eq, htr_c, ← sq]
    exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hpos_tr).le
  have hsin_lim : Tendsto (fun t : ℝ ↦ Real.sin (unorientedAngleFn (γ t) a (c * a * c⁻¹)) ^ 2)
      atTop (𝓝 0) := by
    simpa [Real.sin_zero] using (Real.continuous_sin.continuousAt.tendsto.comp hlim).pow 2
  have hc_pos : 0 < 16 / (traceSq (mk r) a - 4) ^ 2 := by positivity
  obtain ⟨t₀, ht₀⟩ := (hsin_lim.eventually (Iio_mem_nhds hc_pos)).exists
  linarith [hlb t₀, Set.mem_Iio.mp ht₀]

end StandardWitnesses

/-! ### 2. Kerckhoff–Wolpert Fenchel–Nielsen Twist Deformation Theorem -/

section KerckhoffPillar

/-- **Kerckhoff–Wolpert Fenchel–Nielsen twist deformation theorem**: for every closed orientable
hyperbolic surface of genus `g ≥ 2`, marked point `X : TeichmullerSpace hg`, and simple closed
geodesic element `a : Orientable g 0` (`IsSimpleElt hg a`), there exists a continuous 1-parameter
Fenchel–Nielsen left-twist curve `γ : C(ℝ, TeichmullerSpace hg)` (`γ 0 = X`) such that for every
marked representation `r` with `mk r = X` and every basepoint `x₀ ∉ liftAxesSet r a`, `γ` lifts to
representations `r_t` and orientation-preserving equivariant boundary homeomorphisms
`F t : OnePoint ℝ ≃ₜ OnePoint ℝ` fixing `regionStabilizer r (complementaryRegion r a x₀)` and
shearing every boundary edge `h_e` of `complementaryRegion r a x₀` monotonically (`0 ≤ t * (y -
e^t x)` for `y > 0`, i.e., `y ≥ e^t x` for `t > 0` and `0 < y ≤ e^t x` for `t < 0`).

**Published references**:
* S. P. Kerckhoff (1983), *The Nielsen realization problem*, Ann. of Math. (2) **117**(2),
  235–265, Section 3 (pp. 244–250).
* S. Wolpert (1982), *The Fenchel–Nielsen deformation*, Ann. of Math. (2) **115**, 501–528. -/
theorem kerckhoff_fenchelNielsenTwist {g : ℕ} (hg : 2 ≤ g)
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
              F t (h_e • (x : OnePoint ℝ)) = h_e • ((y : ℝ) : OnePoint ℝ))) :=
  PaperLib.Fuchsian.TeichmullerSpace.kerckhoff_fenchelNielsenTwist_proof hg X ha

end KerckhoffPillar

/-! ### 3. Fenchel–Nielsen Twist Orbit, Separated Geodesics & Intersection Angle Bounds -/

section TwistCorollaries

/-- The canonical Fenchel–Nielsen left-twist orbit `fnTwist X a t : TeichmullerSpace hg` along a
simple element `a` (equal to `X` if `a` is not simple). -/
def fnTwist {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) (t : ℝ) :
    TeichmullerSpace hg := by
  classical
  exact if ha : IsSimpleElt hg a then (kerckhoff_fenchelNielsenTwist hg X ha).choose t else X

/-- Definitional unfolding of `fnTwist`. -/
theorem fnTwist_def {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) (t : ℝ) :
    fnTwist X a t = by
      classical
      exact if ha : IsSimpleElt hg a
        then (kerckhoff_fenchelNielsenTwist hg X ha).choose t else X := by
  rfl

/-- At `t = 0`, `fnTwist X a 0 = X`. -/
theorem fnTwist_zero {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    fnTwist X a 0 = X := by
  rw [fnTwist_def]
  split_ifs with ha
  · exact (kerckhoff_fenchelNielsenTwist hg X ha).choose_spec.1
  · rfl

/-- Continuity of `t ↦ fnTwist X a t`. -/
theorem continuous_fnTwist {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg) (a : Orientable g 0) :
    Continuous (fun t : ℝ ↦ fnTwist X a t) := by
  dsimp [fnTwist]
  split_ifs with ha
  · exact (kerckhoff_fenchelNielsenTwist hg X ha).choose.continuous
  · exact continuous_const

/-- Existence of lifted representations and equivariant boundary homeomorphisms realizing
`fnTwist X a` relative to any complementary region `complementaryRegion r a x₀`. -/
theorem exists_lift_fnTwist {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    ∃ (r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
      (F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ)),
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ t : ℝ, IsOrientationPreservingBoundary (F t) ∧
        ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F t (r.val b • ξ) = (r_t t).val b • F t ξ) ∧
      (∀ (t : ℝ) (b : Orientable g 0),
        r.val b ∈ regionStabilizer r (complementaryRegion r a x₀) → (r_t t).val b = r.val b) ∧
      (∀ (h_e : PSL(2, ℝ)), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e →
        ∀ x : ℝ, 0 < x →
          (∀ t : ℝ, 0 < t → ∃ y : ℝ, Real.exp t * x ≤ y ∧
            F t (h_e • (x : OnePoint ℝ)) = h_e • (y : OnePoint ℝ)) ∧
          (∀ t : ℝ, t < 0 → ∃ y : ℝ, 0 < y ∧ y ≤ Real.exp t * x ∧
            F t (h_e • (x : OnePoint ℝ)) = h_e • (y : OnePoint ℝ))) := by
  obtain ⟨r_t, F, hmk, horient, heq, hstab, hshear⟩ :=
    (kerckhoff_fenchelNielsenTwist hg (mk r) ha).choose_spec.2 r rfl x₀ hx₀
  refine ⟨r_t, F, fun t ↦ ?_, fun t ↦ ⟨horient t, heq t⟩, hstab, fun h_e he x hx ↦ ⟨?_, ?_⟩⟩
  · simpa [fnTwist, ha] using hmk t
  · intro t ht
    obtain ⟨y, hy, hFy⟩ := hshear h_e he x hx t
    have hsub : 0 ≤ (y : ℝ) - Real.exp t * x :=
      nonneg_of_mul_nonneg_right hy ht
    exact ⟨y, sub_nonneg.mp hsub, hFy⟩
  · intro t ht
    obtain ⟨y, hy, hFy⟩ := hshear h_e he x hx t
    have hsub : (y : ℝ) - Real.exp t * x ≤ 0 :=
      nonpos_of_mul_nonneg_right hy ht
    exact ⟨y, y.property, sub_nonpos.mp hsub, hFy⟩

/-- Fenchel–Nielsen twisting along `a` preserves `lengthFn · a`. -/
theorem lengthFn_fnTwist_self {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a : Orientable g 0) (t : ℝ) :
    lengthFn (fnTwist X a t) a = lengthFn X a := by
  by_cases ha : IsSimpleElt hg a
  · obtain ⟨r, rfl⟩ := exists_rep X
    obtain ⟨x₀, hx₀⟩ := exists_notMem_liftAxesSet r ha
    obtain ⟨h_e, he⟩ := exists_isBoundaryEdge_of_complementaryRegion r ha hx₀
    obtain ⟨c, hc⟩ := ((isBoundaryEdge_def r a _ _).mp he).2.1
    have hmem := (he.edgeStabilizer_mem_regionStabilizer ha hc).1
    obtain ⟨r_t, _, hmk, _, hstab, _⟩ := exists_lift_fnTwist r ha hx₀
    rw [← hmk t, ← lengthFn_conj (mk (r_t t)) c a, ← lengthFn_conj (mk r) c a,
      lengthFn_mk_eq_pslTranslationLength, lengthFn_mk_eq_pslTranslationLength, hstab t _ hmem]
  · simp [fnTwist, ha]

/-- **Convergence to the complementary-region limit set under Fenchel–Nielsen twisting**: for any
representative `r`, simple element `a`, and `x₀ ∉ liftAxesSet r a`, the lifted boundary
homeomorphisms `F t` fix `limitSet (regionStabilizer r P)` pointwise, while for every
`w ∉ limitSet (regionStabilizer r P)` there is a boundary edge `h_e` of `P` with
`h_e • 0, h_e • ∞ ∈ limitSet (regionStabilizer r P)` such that `F t w → h_e • ∞` as `t → +∞`
and `F t w → h_e • 0` as `t → -∞`. -/
theorem fnTwist_boundaryMap_eq_and_tendsto_limitSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    let P := complementaryRegion r a x₀
    ∃ (r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
      (F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ)),
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ t : ℝ, IsOrientationPreservingBoundary (F t) ∧
        ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F t (r.val b • ξ) = (r_t t).val b • F t ξ) ∧
      (∀ (t : ℝ) (ξ : OnePoint ℝ), ξ ∈ limitSet (regionStabilizer r P) → F t ξ = ξ) ∧
      (∀ w : OnePoint ℝ, w ∉ limitSet (regionStabilizer r P) →
        ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e ∧
          h_e • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet (regionStabilizer r P) ∧
          h_e • (∞ : OnePoint ℝ) ∈ limitSet (regionStabilizer r P) ∧
          (∀ t : ℝ, F t w ∈ boundaryRightHalfPlane h_e) ∧
          Tendsto (fun t : ℝ ↦ F t w) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
          Tendsto (fun t : ℝ ↦ F t w) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ)))) := by
  intro P
  obtain ⟨r_t, F, hmk, hFeq, hstab, hshear⟩ := exists_lift_fnTwist r ha hx₀
  have hfix : ∀ (t : ℝ) (ξ : OnePoint ℝ), ξ ∈ limitSet (regionStabilizer r P) → F t ξ = ξ :=
    fun t ↦ boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer ha hx₀ (hFeq t).2 (hstab t)
  refine ⟨r_t, F, hmk, hFeq, hfix, fun w hw ↦ ?_⟩
  rcases mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge r ha hx₀ w with
    hlim | ⟨h_e, he, hwR⟩
  · exact absurd hlim hw
  · obtain ⟨c, hc⟩ := ((isBoundaryEdge_def r a _ _).mp he).2.1
    obtain ⟨_, h0_lim, hi_lim⟩ := he.edgeStabilizer_mem_regionStabilizer ha hc
    obtain ⟨hmem_t, htop, hbot⟩ := boundaryRightHalfPlane_tendsto_of_shear
      (fun t ↦ (hFeq t).1) (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim)
      (hshear h_e he) hwR
    exact ⟨h_e, he, h0_lim, hi_lim, hmem_t, htop, hbot⟩

/-- **Separated geodesics diverge under Fenchel–Nielsen twisting**: if `b₁, b₂ ≠ 1` have lifts
under `r` separated by a lift `(r.1 c) • L_a` of a simple element `a`, then along the lifted
Fenchel–Nielsen twist representations `r_t`, the hyperbolic distance between the axes of
`(r_t t).1 b₁` and `(r_t t).1 b₂` diverges uniformly to `+∞` as `t → +∞` and as `t → -∞`. -/
theorem fnTwist_tendsto_dist_of_areSeparatedGeodesics {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a b₁ b₂ : Orientable g 0} (ha : IsSimpleElt hg a) (hb₁ : b₁ ≠ 1) (hb₂ : b₂ ≠ 1)
    {h_sep : PSL(2, ℝ)}
    (h_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_sep) =
      (r.val c) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))))
    (hsep : AreSeparatedGeodesics
      (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb₁))
      (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb₂)) h_sep) :
    ∃ r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ R : ℝ, ∀ᶠ t in atTop,
        ∀ p₁ ∈ Set.range (geodesicLine (hyperbolicAxis
            ((r_t t).property.isHyperbolic_of_ne_one hb₁))),
        ∀ p₂ ∈ Set.range (geodesicLine (hyperbolicAxis
            ((r_t t).property.isHyperbolic_of_ne_one hb₂))),
          R ≤ dist p₁ p₂) ∧
      (∀ R : ℝ, ∀ᶠ t in atBot,
        ∀ p₁ ∈ Set.range (geodesicLine (hyperbolicAxis
            ((r_t t).property.isHyperbolic_of_ne_one hb₁))),
        ∀ p₂ ∈ Set.range (geodesicLine (hyperbolicAxis
            ((r_t t).property.isHyperbolic_of_ne_one hb₂))),
          R ≤ dist p₁ p₂) := by
  obtain ⟨c, hc⟩ := h_lift
  obtain ⟨x₀, hx₀, h_e, he, h_e_range⟩ := exists_complementaryRegion_isBoundaryEdge_of_lift r ha c
  have hrange_eq : Set.range (geodesicLine h_sep) = Set.range (geodesicLine h_e) :=
    hc.trans h_e_range.symm
  have hsep_e : AreSeparatedGeodesics
      (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb₁))
      (hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb₂)) h_e := by
    rw [areSeparatedGeodesics_def] at hsep ⊢
    rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange_eq with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]
      simpa [boundaryLeftHalfPlane_mul_dilation, boundaryRightHalfPlane_mul_dilation] using hsep
    · rw [hs, boundaryLeftHalfPlane_mul_dilation, boundaryRightHalfPlane_mul_dilation,
        boundaryLeftHalfPlane_mul_pslS, boundaryRightHalfPlane_mul_pslS]
      rcases hsep with ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
      · exact Or.inr ⟨h20, h2i, h10, h1i⟩
      · exact Or.inl ⟨h10, h1i, h20, h2i⟩
  obtain ⟨_, h0_lim, hi_lim⟩ := he.edgeStabilizer_mem_regionStabilizer ha h_e_range
  obtain ⟨r_t, F, hmk, hFeq, hstab, hshear⟩ := exists_lift_fnTwist r ha hx₀
  have hfix : ∀ (t : ℝ) (ξ : OnePoint ℝ),
      ξ ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)) → F t ξ = ξ :=
    fun t ↦ boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer ha hx₀ (hFeq t).2 (hstab t)
  have hR_lim : ∀ {ξ : OnePoint ℝ}, ξ ∈ boundaryRightHalfPlane h_e →
      Tendsto (fun t : ℝ ↦ F t ξ) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ))) := fun hξ ↦ by
    have h := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
      (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim) (hshear h_e he) hξ
    exact ⟨h.2.1, h.2.2⟩
  have hL_lim : ∀ {ξ : OnePoint ℝ}, ξ ∈ boundaryLeftHalfPlane h_e →
      ∃ η_top η_bot : OnePoint ℝ,
        η_top ≠ h_e • (∞ : OnePoint ℝ) ∧ η_bot ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atTop (𝓝 η_top) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atBot (𝓝 η_bot) := by
    intro ξ hξL
    rcases mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge r ha hx₀ ξ with
      hlim | ⟨h₂, he₂, hξR₂⟩
    · refine ⟨ξ, ξ, ?_, ?_, ?_, ?_⟩
      · intro heq; rw [heq] at hξL; exact smul_infty_notMem_boundaryLeftHalfPlane h_e hξL
      · intro heq; rw [heq] at hξL; exact smul_zero_notMem_boundaryLeftHalfPlane h_e hξL
      · exact tendsto_const_nhds.congr fun t ↦ (hfix t ξ hlim).symm
      · exact tendsto_const_nhds.congr fun t ↦ (hfix t ξ hlim).symm
    · have hne₂ : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h₂) := fun heq ↦ by
        rw [← IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
          ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he₂ heq] at hξR₂
        exact Set.disjoint_left.mp (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h_e)
          hξL hξR₂
      have hdisj := (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he₂ hne₂).2
      obtain ⟨c₂, hc₂⟩ := ((isBoundaryEdge_def r a _ _).mp he₂).2.1
      obtain ⟨_, h0₂, hi₂⟩ := he₂.edgeStabilizer_mem_regionStabilizer ha hc₂
      have hconv₂ := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
        (fun t ↦ hfix t _ h0₂) (fun t ↦ hfix t _ hi₂) (hshear h₂ he₂) hξR₂
      have h_cl_sub₂ := closure_boundaryRightHalfPlane_eq_union h₂
      have h_cl_sub₁ := closure_boundaryRightHalfPlane_eq_union h_e
      refine ⟨h₂ • ∞, h₂ • ((0 : ℝ) : OnePoint ℝ), ?_, ?_, hconv₂.2.1, hconv₂.2.2⟩
      · intro heq
        have hm₂ : h₂ • (∞ : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h₂) := by
          rw [h_cl_sub₂]; exact Or.inr (Or.inr rfl)
        have hm₁ : h₂ • (∞ : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
          rw [heq, h_cl_sub₁]; exact Or.inr (Or.inr rfl)
        exact Set.disjoint_left.mp hdisj hm₂ hm₁
      · intro heq
        have hm₂ : h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h₂) := by
          rw [h_cl_sub₂]; exact Or.inr (Or.inl rfl)
        have hm₁ : h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
          rw [heq, h_cl_sub₁]; exact Or.inr (Or.inl rfl)
        exact Set.disjoint_left.mp hdisj hm₂ hm₁
  refine ⟨r_t, hmk, ?_, ?_⟩
  · rcases (areSeparatedGeodesics_def _ _ _).mp hsep_e with
      ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
    · obtain ⟨η₁0, _, h10_ne, _, h10_top, _⟩ := hL_lim h10
      obtain ⟨η₁i, _, h1i_ne, _, h1i_top, _⟩ := hL_lim h1i
      exact tendsto_dist_geodesicLine_of_endpoints_tendsto h10_ne h1i_ne
        (h10_top.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).1)
        (h1i_top.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).2)
        ((hR_lim h20).1.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).1)
        ((hR_lim h2i).1.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).2)
    · obtain ⟨η₂0, _, h20_ne, _, h20_top, _⟩ := hL_lim h20
      obtain ⟨η₂i, _, h2i_ne, _, h2i_top, _⟩ := hL_lim h2i
      intro R
      filter_upwards [tendsto_dist_geodesicLine_of_endpoints_tendsto h20_ne h2i_ne
        (h20_top.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).1)
        (h2i_top.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).2)
        ((hR_lim h10).1.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).1)
        ((hR_lim h1i).1.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).2) R]
        with t ht p₁ hp₁ p₂ hp₂
      rw [dist_comm]
      exact ht p₂ hp₂ p₁ hp₁
  · rcases (areSeparatedGeodesics_def _ _ _).mp hsep_e with
      ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
    · obtain ⟨_, η₁0, _, h10_ne, _, h10_bot⟩ := hL_lim h10
      obtain ⟨_, η₁i, _, h1i_ne, _, h1i_bot⟩ := hL_lim h1i
      exact tendsto_dist_geodesicLine_of_endpoints_tendsto h10_ne h1i_ne
        (h10_bot.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).1)
        (h1i_bot.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).2)
        ((hR_lim h20).2.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).1)
        ((hR_lim h2i).2.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).2)
    · obtain ⟨_, η₂0, _, h20_ne, _, h20_bot⟩ := hL_lim h20
      obtain ⟨_, η₂i, _, h2i_ne, _, h2i_bot⟩ := hL_lim h2i
      intro R
      filter_upwards [tendsto_dist_geodesicLine_of_endpoints_tendsto h20_ne h2i_ne
        (h20_bot.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).1)
        (h2i_bot.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂).2)
        ((hR_lim h10).2.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).1)
        ((hR_lim h1i).2.congr fun t ↦ (boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁).2) R]
        with t ht p₁ hp₁ p₂ hp₂
      rw [dist_comm]
      exact ht p₂ hp₂ p₁ hp₁

/-- **Endpoint degeneration along a Fenchel–Nielsen twist**: if `a` is simple and `axesIntersect X
a b`, then along `t ↦ fnTwist X a t`, `unorientedAngleFn (fnTwist X a t) a b` converges to `0` at
one end of `ℝ` (`atTop` or `atBot`) and to `π` at the opposite end. -/
theorem tendsto_unorientedAngleFn_fnTwist_zero_and_pi {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a b : Orientable g 0}
    (ha : IsSimpleElt hg a) (hinter : axesIntersect X a b) :
    (Tendsto (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) atBot (𝓝 π)) ∨
    (Tendsto (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) atTop (𝓝 π) ∧
      Tendsto (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) atBot (𝓝 0)) := by
  obtain ⟨r, rfl⟩ := exists_rep X
  have hb1 : b ≠ 1 := axesIntersect_ne_one_right hinter
  obtain ⟨x₀, hx₀, h_e, he, h_e_range⟩ := exists_complementaryRegion_isBoundaryEdge_of_lift r ha 1
  rw [map_one, one_smul] at h_e_range
  obtain ⟨r_t, F, hmk, hFeq, hstab, hshear⟩ := exists_lift_fnTwist r ha hx₀
  let P := complementaryRegion r a x₀
  have hfix : ∀ (t : ℝ) (ξ : OnePoint ℝ), ξ ∈ limitSet (regionStabilizer r P) → F t ξ = ξ :=
    fun t ↦ boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer ha hx₀ (hFeq t).2 (hstab t)
  have he_lift1 : Set.range (geodesicLine h_e) =
      (r.val 1) • Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one ha.ne_one))) :=
    by simpa using h_e_range
  obtain ⟨hmem_a, h0_lim, hi_lim⟩ := he.edgeStabilizer_mem_regionStabilizer ha he_lift1
  simp only [one_mul, mul_one, inv_one] at hmem_a
  have hra_eq : ∀ t : ℝ, (r_t t).val a = r.val a := fun t ↦ hstab t a hmem_a
  let h_a := hyperbolicAxis (r.property.isHyperbolic_of_ne_one ha.ne_one)
  let h_b := hyperbolicAxis (r.property.isHyperbolic_of_ne_one hb1)
  have hinter_r : AxesIntersect (r.val a) (r.val b) := (axesIntersect_mk r a b).mp hinter
  obtain ⟨_, _, hne_ab, z_int, hz_a, hz_b⟩ := (Fuchsian.axesIntersect_def _ _).mp hinter_r
  have hsides := axesIntersect_boundary_sides (h₁ := h_e) (h₂ := h_b)
    (by rwa [h_e_range]) (by rw [h_e_range]; exact ⟨z_int, hz_a, hz_b⟩)
  have hnc_ab : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b := by
    intro c hcomm
    have hcac1 : c * a * c⁻¹ ≠ 1 := fun h ↦
      ha.ne_one (by simpa [mul_assoc] using congrArg (fun x ↦ c⁻¹ * x * c) h)
    have hneq_c : Set.range (geodesicLine (hyperbolicAxis
        (r.property.isHyperbolic_of_ne_one hcac1))) ≠
        Set.range (geodesicLine h_b) := by
      intro heq
      have hL : Set.range (geodesicLine (hyperbolicAxis
          (r.property.isHyperbolic_of_ne_one hcac1))) =
          r.val c • Set.range (geodesicLine h_a) := by
        convert range_geodesicLine_hyperbolicAxis_conj (r.val c)
          (r.property.isHyperbolic_of_ne_one ha.ne_one); simp [map_mul, map_inv]
      have hsim := ((isSimpleElt_iff_simpleAxis_rep r a).mp ha).2
      rcases (isSimpleAxis_iff r.val.range _).mp hsim (r.val c) ⟨c, rfl⟩ with hsame | hdisj
      · exact hne_ab (hsame.symm.trans (hL.symm.trans heq))
      · exact Set.disjoint_left.mp hdisj (hL ▸ heq.symm ▸ hz_b) hz_a
    exact UpperHalfPlane.not_commute_of_axes_inter (r.property.isHyperbolic_of_ne_one hcac1)
      (r.property.isHyperbolic_of_ne_one hb1) hneq_c
          (by simpa [map_mul] using congrArg r.val hcomm.eq)
  have hL_sep : ∀ {ξ : OnePoint ℝ}, ξ ∈ boundaryLeftHalfPlane h_e →
      (ξ = h_b • ((0 : ℝ) : OnePoint ℝ) ∨ ξ = h_b • (∞ : OnePoint ℝ)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
        δ ≤ ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
              (onePointCayleyEquiv (h_a • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖ ∧
        δ ≤ ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
              (onePointCayleyEquiv (h_a • (∞ : OnePoint ℝ)) : ℂ)‖ := by
    intro ξ hξL hξb
    have hdisj_K := disjoint_endpointEnvelope_boundaryEdge_endpoints ha hx₀ he hξL
      (endpoint_ne_boundaryEdge_endpoints_of_not_commute r ha.ne_one hb1 hnc_ab he hξb)
    have ha_pair : ({h_a • ((0 : ℝ) : OnePoint ℝ), h_a • ∞} : Set (OnePoint ℝ)) =
        {h_e • ((0 : ℝ) : OnePoint ℝ), h_e • ∞} := by
      rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq h_e_range.symm with
        ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty]
      · rw [hs, mul_smul, mul_smul, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty,
          pslS_smul_zero, pslS_smul_infty, Set.pair_comm]
    rw [← ha_pair] at hdisj_K
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_cayley_sep_of_disjoint_closed
      (isClosed_endpointEnvelope r a P ξ)
      (Set.toFinite _).isClosed hdisj_K
    refine ⟨δ, hδ, fun t ↦ ⟨?_, ?_⟩⟩
    · exact hsep _ (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) ξ) _ (Or.inl rfl)
    · exact hsep _ (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) ξ) _ (Or.inr rfl)
  have h_angle_eq : ∀ t : ℝ, unorientedAngleFn (fnTwist (mk r) a t) a b =
      geodesicAxisUnorientedAngle ((r_t t).val a) ((r_t t).val b) := fun t ↦ by
    rw [← hmk t, unorientedAngleFn_mk]
  have hinter_t : ∀ t : ℝ, AxesIntersect ((r_t t).val a) ((r_t t).val b) := fun t ↦ by
    rw [← axesIntersect_mk]
    exact (axesIntersect_iff_const (mk (r_t t)) (mk r) a b).mpr hinter
  have ha_ax_t : ∀ (t : ℝ),
      hyperbolicAxis ((r_t t).property.isHyperbolic_of_ne_one ha.ne_one) • ((0 : ℝ) : OnePoint ℝ) =
        h_a • ((0 : ℝ) : OnePoint ℝ) ∧
      hyperbolicAxis ((r_t t).property.isHyperbolic_of_ne_one ha.ne_one) • (∞ : OnePoint ℝ) =
        h_a • (∞ : OnePoint ℝ) := fun t ↦ by
    have hfp : ∀ {x y : PSL(2, ℝ)} (hx : TauCeti.UpperHalfPlane.IsHyperbolic x)
        (hy : TauCeti.UpperHalfPlane.IsHyperbolic y), x = y →
        repellingFixedPoint hx = repellingFixedPoint hy ∧
          attractingFixedPoint hx = attractingFixedPoint hy := by
      rintro x _ hx hy rfl; exact ⟨rfl, rfl⟩
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, h_a] using
      hfp ((r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (r.property.isHyperbolic_of_ne_one ha.ne_one)
        (hra_eq t)
  have hb_ax_t : ∀ t : ℝ,
      hyperbolicAxis ((r_t t).property.isHyperbolic_of_ne_one hb1) • ((0 : ℝ) : OnePoint ℝ) =
        F t (h_b • ((0 : ℝ) : OnePoint ℝ)) ∧
      hyperbolicAxis ((r_t t).property.isHyperbolic_of_ne_one hb1) • (∞ : OnePoint ℝ) =
        F t (h_b • (∞ : OnePoint ℝ)) := fun t ↦ by
    obtain ⟨h0, hi⟩ := boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb1
    exact ⟨h0.symm, hi.symm⟩
  have he_ends : (h_e • ((0 : ℝ) : OnePoint ℝ) = h_a • ((0 : ℝ) : OnePoint ℝ) ∧
      h_e • (∞ : OnePoint ℝ) = h_a • (∞ : OnePoint ℝ)) ∨
    (h_e • ((0 : ℝ) : OnePoint ℝ) = h_a • (∞ : OnePoint ℝ) ∧
      h_e • (∞ : OnePoint ℝ) = h_a • ((0 : ℝ) : OnePoint ℝ)) := by
    rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq h_e_range.symm with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · left
      rw [hs, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty]
      exact ⟨rfl, rfl⟩
    · right
      rw [hs, mul_smul, mul_smul, mul_smul, mul_smul, dilation_smul_zero, dilation_smul_infty,
        pslS_smul_zero, pslS_smul_infty]
      exact ⟨rfl, rfl⟩
  have hprod_zero_left : ∀ {l : Filter ℝ} {u v : ℝ → OnePoint ℝ} {ζ η : OnePoint ℝ},
      Tendsto u l (𝓝 ζ) →
      Tendsto (fun t : ℝ ↦
        ‖(onePointCayleyEquiv (u t) : ℂ) - (onePointCayleyEquiv ζ : ℂ)‖ *
        ‖(onePointCayleyEquiv (v t) : ℂ) - (onePointCayleyEquiv η : ℂ)‖) l (𝓝 0) := by
    intro l u v ζ η hu
    have hu0 : Tendsto (fun t : ℝ ↦
        ‖(onePointCayleyEquiv (u t) : ℂ) - (onePointCayleyEquiv ζ : ℂ)‖) l (𝓝 0) := by
      simpa [sub_self, norm_zero] using
        (((continuous_subtypeVal.comp onePointCayleyEquiv.continuous).tendsto ζ).comp hu
          |>.sub_const (onePointCayleyEquiv ζ : ℂ)).norm
    refine squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun t ↦ ?_)
      (by simpa [zero_mul] using hu0.mul_const (2 : ℝ))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖(onePointCayleyEquiv (v t) : ℂ) - (onePointCayleyEquiv η : ℂ)‖
        ≤ ‖(onePointCayleyEquiv (v t) : ℂ)‖ + ‖(onePointCayleyEquiv η : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num
  have hprod_zero_right : ∀ {l : Filter ℝ} {u v : ℝ → OnePoint ℝ} {ζ η : OnePoint ℝ},
      Tendsto v l (𝓝 ζ) →
      Tendsto (fun t : ℝ ↦
        ‖(onePointCayleyEquiv (u t) : ℂ) - (onePointCayleyEquiv η : ℂ)‖ *
        ‖(onePointCayleyEquiv (v t) : ℂ) - (onePointCayleyEquiv ζ : ℂ)‖) l (𝓝 0) := by
    intro l u v ζ η hv
    simpa only [mul_comm] using hprod_zero_left (v := u) hv
  have hsep_R : ∀ {ξ : OnePoint ℝ} (hξR : ξ ∈ boundaryRightHalfPlane h_e),
      (∃ δtop : ℝ, 0 < δtop ∧ ∀ᶠ t in atTop,
        δtop ≤ ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
          (onePointCayleyEquiv (h_e • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) ∧
      (∃ δbot : ℝ, 0 < δbot ∧ ∀ᶠ t in atBot,
        δbot ≤ ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
          (onePointCayleyEquiv (h_e • (∞ : OnePoint ℝ)) : ℂ)‖) := by
    intro ξ hξR
    have hconv := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
      (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim) (hshear h_e he) hξR
    let d0 : ℝ := ‖(onePointCayleyEquiv (h_e • (∞ : OnePoint ℝ)) : ℂ) -
      (onePointCayleyEquiv (h_e • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖
    have hd0 : 0 < d0 := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
      OnePoint.coe_ne_infty 0 (MulAction.injective h_e
        (onePointCayleyEquiv.injective (Subtype.ext heq.symm))))
    have htop_norm : Tendsto (fun t : ℝ ↦
        ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
          (onePointCayleyEquiv (h_e • ((0 : ℝ) : OnePoint ℝ)) : ℂ)‖) atTop (𝓝 d0) :=
      ((((continuous_subtypeVal.comp onePointCayleyEquiv.continuous).tendsto _).comp hconv.2.1)
        |>.sub_const _).norm
    have hbot_norm : Tendsto (fun t : ℝ ↦
        ‖(onePointCayleyEquiv (F t ξ) : ℂ) -
          (onePointCayleyEquiv (h_e • (∞ : OnePoint ℝ)) : ℂ)‖) atBot (𝓝 d0) := by
      have hd0' : ‖(onePointCayleyEquiv (h_e • ((0 : ℝ) : OnePoint ℝ)) : ℂ) -
          (onePointCayleyEquiv (h_e • (∞ : OnePoint ℝ)) : ℂ)‖ = d0 := norm_sub_rev _ _
      rw [← hd0']
      exact ((((continuous_subtypeVal.comp onePointCayleyEquiv.continuous).tendsto _).comp
        hconv.2.2) |>.sub_const _).norm
    exact ⟨⟨d0 / 2, half_pos hd0, htop_norm.eventually (eventually_ge_nhds (half_lt_self hd0))⟩,
      ⟨d0 / 2, half_pos hd0, hbot_norm.eventually (eventually_ge_nhds (half_lt_self hd0))⟩⟩
  rcases hsides with ⟨hb0_L, hbi_R⟩ | ⟨hb0_R, hbi_L⟩
  · obtain ⟨δL, hδL, hsepL⟩ := hL_sep hb0_L (Or.inl rfl)
    have hconvR := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
      (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim) (hshear h_e he) hbi_R
    obtain ⟨⟨δtop, hδtop, hsep_top⟩, ⟨δbot, hδbot, hsep_bot⟩⟩ := hsep_R hbi_R
    rcases he_ends with ⟨he0, hei⟩ | ⟨he0, hei⟩
    · left
      refine ⟨?_, ?_⟩
      · refine (tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδtop) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_left (hei ▸ hconvR.2.1)
        · filter_upwards [hsep_top] with t ht
          rw [(ha_ax_t t).1, (hb_ax_t t).2, ← he0]
          exact (min_le_right _ _).trans ht
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).2, (hb_ax_t t).1]
            exact (min_le_left _ _).trans (hsepL t).2
      · refine (tendsto_geodesicAxisUnorientedAngle_pi_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδbot) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_left (he0 ▸ hconvR.2.2)
        · filter_upwards [hsep_bot] with t ht
          rw [(ha_ax_t t).2, (hb_ax_t t).2, ← hei]
          exact (min_le_right _ _).trans ht
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).1, (hb_ax_t t).1]
            exact (min_le_left _ _).trans (hsepL t).1
    · right
      refine ⟨?_, ?_⟩
      · refine (tendsto_geodesicAxisUnorientedAngle_pi_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδtop) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_left (hei ▸ hconvR.2.1)
        · filter_upwards [hsep_top] with t ht
          rw [(ha_ax_t t).2, (hb_ax_t t).2, ← he0]
          exact (min_le_right _ _).trans ht
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).1, (hb_ax_t t).1]
            exact (min_le_left _ _).trans (hsepL t).1
      · refine (tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδbot) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_left (he0 ▸ hconvR.2.2)
        · filter_upwards [hsep_bot] with t ht
          rw [(ha_ax_t t).1, (hb_ax_t t).2, ← hei]
          exact (min_le_right _ _).trans ht
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).2, (hb_ax_t t).1]
            exact (min_le_left _ _).trans (hsepL t).2
  · obtain ⟨δL, hδL, hsepL⟩ := hL_sep hbi_L (Or.inr rfl)
    have hconvR := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
      (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim) (hshear h_e he) hb0_R
    obtain ⟨⟨δtop, hδtop, hsep_top⟩, ⟨δbot, hδbot, hsep_bot⟩⟩ := hsep_R hb0_R
    rcases he_ends with ⟨he0, hei⟩ | ⟨he0, hei⟩
    · right
      refine ⟨?_, ?_⟩
      · refine (tendsto_geodesicAxisUnorientedAngle_pi_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδtop) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_right (hei ▸ hconvR.2.1)
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).2, (hb_ax_t t).2]
            exact (min_le_left _ _).trans (hsepL t).2
        · filter_upwards [hsep_top] with t ht
          rw [(ha_ax_t t).1, (hb_ax_t t).1, ← he0]
          exact (min_le_right _ _).trans ht
      · refine (tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδbot) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_right (he0 ▸ hconvR.2.2)
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).1, (hb_ax_t t).2]
            exact (min_le_left _ _).trans (hsepL t).1
        · filter_upwards [hsep_bot] with t ht
          rw [(ha_ax_t t).2, (hb_ax_t t).1, ← hei]
          exact (min_le_right _ _).trans ht
    · left
      refine ⟨?_, ?_⟩
      · refine (tendsto_geodesicAxisUnorientedAngle_zero_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδtop) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_right (hei ▸ hconvR.2.1)
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).1, (hb_ax_t t).2]
            exact (min_le_left _ _).trans (hsepL t).1
        · filter_upwards [hsep_top] with t ht
          rw [(ha_ax_t t).2, (hb_ax_t t).1, ← he0]
          exact (min_le_right _ _).trans ht
      · refine (tendsto_geodesicAxisUnorientedAngle_pi_of_endpoints_tendsto
          (hg₁ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one ha.ne_one)
          (hg₂ := fun t ↦ (r_t t).property.isHyperbolic_of_ne_one hb1) hinter_t ?_
          (lt_min hδL hδbot) ?_ ?_).congr fun t ↦ (h_angle_eq t).symm
        · simp only [ha_ax_t, hb_ax_t]
          exact hprod_zero_right (he0 ▸ hconvR.2.2)
        · exact Eventually.of_forall fun t ↦ by
            rw [(ha_ax_t t).2, (hb_ax_t t).2]
            exact (min_le_left _ _).trans (hsepL t).2
        · filter_upwards [hsep_bot] with t ht
          rw [(ha_ax_t t).1, (hb_ax_t t).1, ← hei]
          exact (min_le_right _ _).trans ht

/-- **Full `(0, π)` range along a Fenchel–Nielsen twist**: if `a` is simple and
`axesIntersect X a b`, then `Set.range (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) =
Set.Ioo 0 π`. -/
theorem range_unorientedAngleFn_fnTwist_eq_Ioo {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a b : Orientable g 0}
    (ha : IsSimpleElt hg a) (hinter : axesIntersect X a b) :
    Set.range (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) = Set.Ioo 0 π := by
  let f : ℝ → ℝ := fun t ↦ unorientedAngleFn (fnTwist X a t) a b
  have hf_cont : Continuous f :=
    (continuous_unorientedAngleFn hg a b).comp (continuous_fnTwist X a)
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact unorientedAngleFn_mem_Ioo ((axesIntersect_iff_const (fnTwist X a t) X a b).mpr hinter)
  · intro θ hθ
    rcases tendsto_unorientedAngleFn_fnTwist_zero_and_pi ha hinter with ⟨htop, hbot⟩ | ⟨htop, hbot⟩
    · obtain ⟨t₂, ht₂⟩ := (htop.eventually (Iio_mem_nhds hθ.1)).exists
      obtain ⟨t₁, ht₁⟩ := (hbot.eventually (Ioi_mem_nhds hθ.2)).exists
      by_cases horder : t₁ ≤ t₂
      · obtain ⟨t, _, hft⟩ := intermediate_value_Icc' (a := t₁) (b := t₂) horder
          hf_cont.continuousOn ⟨(Set.mem_Iio.mp ht₂).le, (Set.mem_Ioi.mp ht₁).le⟩
        exact ⟨t, hft⟩
      · push Not at horder
        obtain ⟨t, _, hft⟩ := intermediate_value_Icc (a := t₂) (b := t₁) horder.le
          hf_cont.continuousOn ⟨(Set.mem_Iio.mp ht₂).le, (Set.mem_Ioi.mp ht₁).le⟩
        exact ⟨t, hft⟩
    · obtain ⟨t₂, ht₂⟩ := (htop.eventually (Ioi_mem_nhds hθ.2)).exists
      obtain ⟨t₁, ht₁⟩ := (hbot.eventually (Iio_mem_nhds hθ.1)).exists
      by_cases horder : t₁ ≤ t₂
      · obtain ⟨t, _, hft⟩ := intermediate_value_Icc (a := t₁) (b := t₂) horder
          hf_cont.continuousOn ⟨(Set.mem_Iio.mp ht₁).le, (Set.mem_Ioi.mp ht₂).le⟩
        exact ⟨t, hft⟩
      · push Not at horder
        obtain ⟨t, _, hft⟩ := intermediate_value_Icc' (a := t₂) (b := t₁) horder.le
          hf_cont.continuousOn ⟨(Set.mem_Iio.mp ht₁).le, (Set.mem_Ioi.mp ht₂).le⟩
        exact ⟨t, hft⟩

/-- **Full `(0, π)` range over Teichmüller space**: if `a` is simple and
`axesIntersect (basepoint hg) a b`, then `Set.range (fun Y ↦ unorientedAngleFn Y a b) =
Set.Ioo 0 π`. -/
theorem range_unorientedAngleFn_eq_Ioo_of_isSimpleElt {g : ℕ} {hg : 2 ≤ g}
    {a b : Orientable g 0} (ha : IsSimpleElt hg a) (hinter : axesIntersect (basepoint hg) a b) :
    Set.range (fun Y : TeichmullerSpace hg ↦ unorientedAngleFn Y a b) = Set.Ioo 0 π := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨Y, rfl⟩
    exact unorientedAngleFn_mem_Ioo ((axesIntersect_iff_const Y (basepoint hg) a b).mpr hinter)
  · rw [← range_unorientedAngleFn_fnTwist_eq_Ioo ha hinter]
    rintro _ ⟨t, rfl⟩
    exact ⟨fnTwist (basepoint hg) a t, rfl⟩

/-- **Generic intersection oscillation bound along a Fenchel–Nielsen twist**: for any simple
element `a` and any intersecting elements `b₁, b₂` (`axesIntersect X b₁ b₂`) neither of which
commutes with any conjugate of `a`, along `t ↦ fnTwist X a t` the intersection angle
`unorientedAngleFn (fnTwist X a t) b₁ b₂` is either uniformly bounded away from `π` or uniformly
bounded away from `0`. -/
theorem fnTwist_unorientedAngleFn_bounded_away_pi_or_zero {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a b₁ b₂ : Orientable g 0}
    (ha : IsSimpleElt hg a) (hinter : axesIntersect X b₁ b₂)
    (hb₁ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₁)
    (hb₂ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₂) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, unorientedAngleFn (fnTwist X a t) b₁ b₂ ≤ π - ε) ∨
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ε ≤ unorientedAngleFn (fnTwist X a t) b₁ b₂) := by
  obtain ⟨r, rfl⟩ := exists_rep X
  have hb₁1 : b₁ ≠ 1 := axesIntersect_ne_one_left hinter
  have hb₂1 : b₂ ≠ 1 := axesIntersect_ne_one_right hinter
  have hinter_r : AxesIntersect (r.val b₁) (r.val b₂) := (axesIntersect_mk r b₁ b₂).mp hinter
  obtain ⟨hh₁, hh₂, hne₁₂, y, hy₁, hy₂⟩ := (Fuchsian.axesIntersect_def _ _).mp hinter_r
  let h₁ := hyperbolicAxis hh₁
  let h₂ := hyperbolicAxis hh₂
  let z₁ := h₁ • (∞ : OnePoint ℝ)
  let w₁ := h₁ • ((0 : ℝ) : OnePoint ℝ)
  let z₂ := h₂ • (∞ : OnePoint ℝ)
  let w₂ := h₂ • ((0 : ℝ) : OnePoint ℝ)
  have hfp_disj : Disjoint ({w₁, z₁} : Set (OnePoint ℝ)) {w₂, z₂} := by
    rw [Set.disjoint_left]; intro ξ hξ₁ hξ₂
    have : DiscreteTopology r.val.range := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).1
    have : IsCancelSMul r.val.range ℍ := r.property.isCancelSMul
    have : CompactSpace (MulAction.orbitRel.Quotient r.val.range ℍ) :=
      ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.2.1
    have hinj : Function.Injective r.val := ((isFuchsianSurfaceRep_def hg r.val).mp r.property).2.1
    let γ₁ : r.val.range := ⟨r.val b₁, ⟨_, rfl⟩⟩
    let γ₂ : r.val.range := ⟨r.val b₂, ⟨_, rfl⟩⟩
    have hγ₁1 : γ₁ ≠ 1 := fun h ↦ hb₁1 (hinj (by simpa [γ₁] using congrArg Subtype.val h))
    have hγ₂1 : γ₂ ≠ 1 := fun h ↦ hb₂1 (hinj (by simpa [γ₂] using congrArg Subtype.val h))
    have hfix₁ : (γ₁ : PSL(2, ℝ)) • ξ = ξ := by
      change r.val b₁ • ξ = ξ
      rw [smul_eq_self_iff_of_isHyperbolic hh₁]
      rcases Set.mem_insert_iff.mp hξ₁ with rfl | hmem
      · exact Or.inl (hyperbolicAxis_smul_zero hh₁)
      · rw [Set.mem_singleton_iff.mp hmem]; exact Or.inr (hyperbolicAxis_smul_infty hh₁)
    have hfix₂ : (γ₂ : PSL(2, ℝ)) • ξ = ξ := by
      change r.val b₂ • ξ = ξ
      rw [smul_eq_self_iff_of_isHyperbolic hh₂]
      rcases Set.mem_insert_iff.mp hξ₂ with rfl | hmem
      · exact Or.inl (hyperbolicAxis_smul_zero hh₂)
      · rw [Set.mem_singleton_iff.mp hmem]; exact Or.inr (hyperbolicAxis_smul_infty hh₂)
    have hcomm :=
      (commute_and_eq_fixedPoints_of_shared_fixedPoint r.val.range hγ₁1 hγ₂1 hfix₁ hfix₂).1
    exact UpperHalfPlane.not_commute_of_axes_inter hh₁ hh₂ hne₁₂
      (by simpa [γ₁, γ₂] using congrArg Subtype.val hcomm)
  obtain ⟨x₀, hx₀, h_no_both⟩ : ∃ (x₀ : ℍ) (_ : x₀ ∉ liftAxesSet r a),
      ∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a (complementaryRegion r a x₀) h_e →
        ¬ (w₁ ∈ boundaryRightHalfPlane h_e ∧ z₁ ∈ boundaryRightHalfPlane h_e) ∧
        ¬ (w₂ ∈ boundaryRightHalfPlane h_e ∧ z₂ ∈ boundaryRightHalfPlane h_e) := by
    by_cases hy : y ∈ liftAxesSet r a
    · obtain ⟨_, c₀, hc₀⟩ := mem_liftAxesSet_iff.mp hy
      obtain ⟨x₀, hx₀, h₀, he₀, h₀_range⟩ :=
        exists_complementaryRegion_isBoundaryEdge_of_lift r ha c₀
      have hy_cl : y ∈ closure (complementaryRegion r a x₀) :=
        he₀.range_subset_closure ha (h₀_range ▸ hc₀)
      exact ⟨x₀, hx₀, fun h_e he ↦
        ⟨not_both_endpoints_mem_boundaryRightHalfPlane_of_mem_closure he.subset_leftHalfPlane
          hy_cl hy₁,
         not_both_endpoints_mem_boundaryRightHalfPlane_of_mem_closure he.subset_leftHalfPlane
          hy_cl hy₂⟩⟩
    · have hy_cl : y ∈ closure (complementaryRegion r a y) :=
        _root_.subset_closure (mem_complementaryRegion_self hy)
      exact ⟨y, hy, fun h_e he ↦
        ⟨not_both_endpoints_mem_boundaryRightHalfPlane_of_mem_closure he.subset_leftHalfPlane
          hy_cl hy₁,
         not_both_endpoints_mem_boundaryRightHalfPlane_of_mem_closure he.subset_leftHalfPlane
          hy_cl hy₂⟩⟩
  let P := complementaryRegion r a x₀
  obtain ⟨r_t, F, hmk, hFeq, hstab, _⟩ := exists_lift_fnTwist r ha hx₀
  have hfix : ∀ (t : ℝ) (ξ : OnePoint ℝ), ξ ∈ limitSet (regionStabilizer r P) → F t ξ = ξ :=
    fun t ↦ boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer ha hx₀ (hFeq t).2 (hstab t)
  have hinter_t : ∀ t : ℝ, AxesIntersect ((r_t t).val b₁) ((r_t t).val b₂) := fun t ↦ by
    rw [← axesIntersect_mk]
    exact (axesIntersect_iff_const (mk (r_t t)) (mk r) b₁ b₂).mpr hinter
  have hb₁_end : ∀ {ξ : OnePoint ℝ}, (ξ = w₁ ∨ ξ = z₁) →
      ∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e →
        ξ ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ ξ ≠ h_e • (∞ : OnePoint ℝ) :=
    fun hξ _ he ↦ endpoint_ne_boundaryEdge_endpoints_of_not_commute r ha.ne_one hb₁1 hb₁ he hξ
  have hb₂_end : ∀ {ξ : OnePoint ℝ}, (ξ = w₂ ∨ ξ = z₂) →
      ∀ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e →
        ξ ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧ ξ ≠ h_e • (∞ : OnePoint ℝ) :=
    fun hξ _ he ↦ endpoint_ne_boundaryEdge_endpoints_of_not_commute r ha.ne_one hb₂1 hb₂ he hξ
  have hne_pair : ∀ {ξ η : OnePoint ℝ}, (ξ = w₁ ∨ ξ = z₁) → (η = w₂ ∨ η = z₂) → ξ ≠ η := by
    intro ξ η hξ hη heq
    subst heq
    have hm₁ : ξ ∈ ({w₁, z₁} : Set (OnePoint ℝ)) := by simpa using hξ
    have hm₂ : ξ ∈ ({w₂, z₂} : Set (OnePoint ℝ)) := by simpa using hη
    exact Set.disjoint_left.mp hfp_disj hm₁ hm₂
  by_cases hopp : Disjoint (endpointEnvelope r a P z₂) (endpointEnvelope r a P w₁) ∧
      Disjoint (endpointEnvelope r a P w₂) (endpointEnvelope r a P z₁)
  · left
    obtain ⟨δ₁, hδ₁, hsep₁⟩ := exists_pos_cayley_sep_of_disjoint_closed
      (isClosed_endpointEnvelope r a P z₂) (isClosed_endpointEnvelope r a P w₁) hopp.1
    obtain ⟨δ₂, hδ₂, hsep₂⟩ := exists_pos_cayley_sep_of_disjoint_closed
      (isClosed_endpointEnvelope r a P w₂) (isClosed_endpointEnvelope r a P z₁) hopp.2
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨2 * Real.arctan (δ / 2),
      mul_pos zero_lt_two (Real.arctan_pos.mpr (half_pos hδ)), fun t ↦ ?_⟩
    rw [← hmk t, unorientedAngleFn_mk]
    have hb1_ft := boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁1
    have hb2_ft := boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂1
    exact geodesicAxisUnorientedAngle_le_of_endpoints_sep (hinter_t t) hδ
      (by
        rw [← hb2_ft.2, ← hb1_ft.1]
        exact (min_le_left _ _).trans (hsep₁ _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) z₂) _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) w₁)))
      (by
        rw [← hb2_ft.1, ← hb1_ft.2]
        exact (min_le_right _ _).trans (hsep₂ _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) w₂) _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) z₁)))
  · right
    have hsame : Disjoint (endpointEnvelope r a P z₂) (endpointEnvelope r a P z₁) ∧
        Disjoint (endpointEnvelope r a P w₂) (endpointEnvelope r a P w₁) := by
      have hor : ¬ Disjoint (endpointEnvelope r a P z₂) (endpointEnvelope r a P w₁) ∨
          ¬ Disjoint (endpointEnvelope r a P w₂) (endpointEnvelope r a P z₁) := by tauto
      rcases hor with hnd1 | hnd2
      · obtain ⟨h_e, he, hz₂R, hw₁R⟩ := disjoint_endpointEnvelope_iff ha hx₀
          (hne_pair (Or.inl rfl) (Or.inr rfl)).symm
          (hb₂_end (Or.inr rfl)) (hb₁_end (Or.inl rfl)) hnd1
        refine ⟨by_contra fun hnd ↦ ?_, by_contra fun hnd ↦ ?_⟩
        · obtain ⟨h_e', he', hz₂R', hz₁R'⟩ := disjoint_endpointEnvelope_iff ha hx₀
            (hne_pair (Or.inr rfl) (Or.inr rfl)).symm
            (hb₂_end (Or.inr rfl)) (hb₁_end (Or.inr rfl)) hnd
          have hsame_e : boundaryRightHalfPlane h_e = boundaryRightHalfPlane h_e' := by
            by_contra hneq
            have hne_r : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e') :=
              fun hr ↦ hneq (IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
                ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he' hr)
            exact Set.disjoint_left.mp
              (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he' hne_r).2
              (_root_.subset_closure hz₂R') (_root_.subset_closure hz₂R)
          exact (h_no_both h_e he).1 ⟨hw₁R, hsame_e ▸ hz₁R'⟩
        · obtain ⟨h_e', he', hw₂R', hw₁R'⟩ := disjoint_endpointEnvelope_iff ha hx₀
            (hne_pair (Or.inl rfl) (Or.inl rfl)).symm
            (hb₂_end (Or.inl rfl)) (hb₁_end (Or.inl rfl)) hnd
          have hsame_e : boundaryRightHalfPlane h_e = boundaryRightHalfPlane h_e' := by
            by_contra hneq
            have hne_r : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e') :=
              fun hr ↦ hneq (IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
                ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he' hr)
            exact Set.disjoint_left.mp
              (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he' hne_r).2
              (_root_.subset_closure hw₁R') (_root_.subset_closure hw₁R)
          exact (h_no_both h_e he).2 ⟨hsame_e ▸ hw₂R', hz₂R⟩
      · obtain ⟨h_e, he, hw₂R, hz₁R⟩ := disjoint_endpointEnvelope_iff ha hx₀
          (hne_pair (Or.inr rfl) (Or.inl rfl)).symm
          (hb₂_end (Or.inl rfl)) (hb₁_end (Or.inr rfl)) hnd2
        refine ⟨by_contra fun hnd ↦ ?_, by_contra fun hnd ↦ ?_⟩
        · obtain ⟨h_e', he', hz₂R', hz₁R'⟩ := disjoint_endpointEnvelope_iff ha hx₀
            (hne_pair (Or.inr rfl) (Or.inr rfl)).symm
            (hb₂_end (Or.inr rfl)) (hb₁_end (Or.inr rfl)) hnd
          have hsame_e : boundaryRightHalfPlane h_e = boundaryRightHalfPlane h_e' := by
            by_contra hneq
            have hne_r : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e') :=
              fun hr ↦ hneq (IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
                ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he' hr)
            exact Set.disjoint_left.mp
              (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he' hne_r).2
              (_root_.subset_closure hz₁R') (_root_.subset_closure hz₁R)
          exact (h_no_both h_e he).2 ⟨hw₂R, hsame_e ▸ hz₂R'⟩
        · obtain ⟨h_e', he', hw₂R', hw₁R'⟩ := disjoint_endpointEnvelope_iff ha hx₀
            (hne_pair (Or.inl rfl) (Or.inl rfl)).symm
            (hb₂_end (Or.inl rfl)) (hb₁_end (Or.inl rfl)) hnd
          have hsame_e : boundaryRightHalfPlane h_e = boundaryRightHalfPlane h_e' := by
            by_contra hneq
            have hne_r : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h_e') :=
              fun hr ↦ hneq (IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
                ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he' hr)
            exact Set.disjoint_left.mp
              (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he' hne_r).2
              (_root_.subset_closure hw₂R') (_root_.subset_closure hw₂R)
          exact (h_no_both h_e he).1 ⟨hsame_e ▸ hw₁R', hz₁R⟩
    obtain ⟨δ₁, hδ₁, hsep₁⟩ := exists_pos_cayley_sep_of_disjoint_closed
      (isClosed_endpointEnvelope r a P z₂) (isClosed_endpointEnvelope r a P z₁) hsame.1
    obtain ⟨δ₂, hδ₂, hsep₂⟩ := exists_pos_cayley_sep_of_disjoint_closed
      (isClosed_endpointEnvelope r a P w₂) (isClosed_endpointEnvelope r a P w₁) hsame.2
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨2 * Real.arctan (δ / 2),
      mul_pos zero_lt_two (Real.arctan_pos.mpr (half_pos hδ)), fun t ↦ ?_⟩
    rw [← hmk t, unorientedAngleFn_mk]
    have hb1_ft := boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₁1
    have hb2_ft := boundaryMap_fixedPoints_of_equivariant (hFeq t).2 hb₂1
    exact le_geodesicAxisUnorientedAngle_of_endpoints_sep (hinter_t t) hδ
      (by
        rw [← hb2_ft.2, ← hb1_ft.2]
        exact (min_le_left _ _).trans (hsep₁ _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) z₂) _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) z₁)))
      (by
        rw [← hb2_ft.1, ← hb1_ft.1]
        exact (min_le_right _ _).trans (hsep₂ _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) w₂) _
          (map_mem_endpointEnvelope ha hx₀ (hFeq t).1 (hfix t) w₁)))

/-- **Generic intersection bound up to unoriented curve orientation**: under the hypotheses of
`fnTwist_unorientedAngleFn_bounded_away_pi_or_zero`, there is a choice of orientation
`b₂' ∈ {b₂, b₂⁻¹}` (representing the same unoriented closed geodesic on `Σ_g`) such that
`unorientedAngleFn (fnTwist X a t) b₁ b₂'` is uniformly bounded away from `π` for all `t : ℝ`. -/
theorem fnTwist_unorientedAngleFn_bounded_away_pi_up_to_inv {g : ℕ} {hg : 2 ≤ g}
    {X : TeichmullerSpace hg} {a b₁ b₂ : Orientable g 0}
    (ha : IsSimpleElt hg a) (hinter : axesIntersect X b₁ b₂)
    (hb₁ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₁)
    (hb₂ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₂) :
    ∃ b₂' : Orientable g 0, (b₂' = b₂ ∨ b₂' = b₂⁻¹) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, unorientedAngleFn (fnTwist X a t) b₁ b₂' ≤ π - ε := by
  rcases fnTwist_unorientedAngleFn_bounded_away_pi_or_zero ha hinter hb₁ hb₂ with
    ⟨ε, hε, hub⟩ | ⟨ε, hε, hlb⟩
  · exact ⟨b₂, Or.inl rfl, ε, hε, hub⟩
  · refine ⟨b₂⁻¹, Or.inr rfl, ε, hε, fun t ↦ ?_⟩
    have hint_t : axesIntersect (fnTwist X a t) b₁ b₂ :=
      (axesIntersect_iff_const (fnTwist X a t) X b₁ b₂).mpr hinter
    rw [unorientedAngleFn_inv_right hint_t]
    linarith [hlb t]

private lemma eq_or_eq_inv_of_commute_primitive {g : ℕ} (hg : 2 ≤ g)
    {a b : Orientable g 0} (ha : ¬ IsProperPower a) (hb : ¬ IsProperPower b)
    (hcomm : Commute a b) :
    b = a ∨ b = a⁻¹ := by
  let r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩
  have ha1 := ne_one_of_not_isProperPower ha
  have hb1 := ne_one_of_not_isProperPower hb
  apply eq_or_eq_inv_of_range_geodesicLine_eq r ha hb
  by_contra hne
  exact UpperHalfPlane.not_commute_of_axes_inter
    (r.property.isHyperbolic_of_ne_one ha1) (r.property.isHyperbolic_of_ne_one hb1) hne
    (by simpa [map_mul] using congrArg r.val hcomm.eq)

private lemma axesIntersect_conj_teich {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (c a₁ a₂ : Orientable g 0) :
    axesIntersect X (c * a₁ * c⁻¹) (c * a₂ * c⁻¹) ↔ axesIntersect X a₁ a₂ := by
  rw [axesIntersect_iff_basepoint, axesIntersect_iff_basepoint]
  simpa only [map_mul, map_inv] using
    Fuchsian.axesIntersect_conj (basepointRep hg c) (basepointRep hg a₁) (basepointRep hg a₂)

private lemma not_axesIntersect_self_conj_of_isSimpleElt {g : ℕ} {hg : 2 ≤ g}
    {a : Orientable g 0} (ha : IsSimpleElt hg a) (d₁ d₂ : Orientable g 0) :
    ¬ axesIntersect (basepoint hg) (d₂ * a * d₂⁻¹) (d₁ * a * d₁⁻¹) := by
  intro hint
  let r0 : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ } :=
    ⟨basepointRep hg, isFuchsianSurfaceRep_basepoint hg⟩
  obtain ⟨_, _, hne_ax, z, hz1, hz2⟩ := (Fuchsian.axesIntersect_def _ _).mp
    ((axesIntersect_iff_basepoint (basepoint hg) _ _).mp hint)
  have hs_rep := ((isSimpleElt_iff_simpleAxis_rep r0 a).mp ha).2
  have hL1 : Set.range (geodesicLine (hyperbolicAxis (r0.property.isHyperbolic_of_ne_one
      (axesIntersect_ne_one_left hint)))) =
      r0.val d₂ • Set.range (geodesicLine (hyperbolicAxis
        (r0.property.isHyperbolic_of_ne_one ha.ne_one))) := by
    convert range_geodesicLine_hyperbolicAxis_conj (r0.val d₂)
      (r0.property.isHyperbolic_of_ne_one ha.ne_one); simp [map_mul, map_inv]
  have hL2 : Set.range (geodesicLine (hyperbolicAxis (r0.property.isHyperbolic_of_ne_one
      (axesIntersect_ne_one_right hint)))) =
      r0.val d₁ • Set.range (geodesicLine (hyperbolicAxis
        (r0.property.isHyperbolic_of_ne_one ha.ne_one))) := by
    convert range_geodesicLine_hyperbolicAxis_conj (r0.val d₁)
      (r0.property.isHyperbolic_of_ne_one ha.ne_one); simp [map_mul, map_inv]
  rcases (isSimpleAxis_iff r0.val.range _).mp hs_rep (r0.val (d₂⁻¹ * d₁)) ⟨_, rfl⟩ with
    hsame | hdisj
  · apply hne_ax
    rw [hL1, hL2]
    have := congrArg (r0.val d₂ • ·) hsame
    simpa [map_mul, map_inv, mul_smul, smul_inv_smul] using this.symm
  · have hz2' : (r0.val d₂)⁻¹ • z ∈ r0.val (d₂⁻¹ * d₁) •
        Set.range (geodesicLine (hyperbolicAxis
            (r0.property.isHyperbolic_of_ne_one ha.ne_one))) := by
      rw [hL2] at hz2
      simpa [map_mul, map_inv, mul_smul] using
        Set.smul_mem_smul_set (a := (r0.val d₂)⁻¹) hz2
    have hz1' : (r0.val d₂)⁻¹ • z ∈
        Set.range (geodesicLine (hyperbolicAxis
            (r0.property.isHyperbolic_of_ne_one ha.ne_one))) := by
      rw [hL1] at hz1
      simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := (r0.val d₂)⁻¹) hz1
    exact Set.disjoint_left.mp hdisj hz2' hz1'

/-- **Rigidity of constant angle differences for single-intersection simple pairs**: if `(a₁, a₂)`
is a `SingleIntersectionPair` in `Orientable g 0`, `b₁, b₂` are primitive elements with
`axesIntersect (basepoint hg) b₁ b₂`, and `unorientedAngleFn X a₁ a₂ - unorientedAngleFn X b₁ b₂ =
C` for all `X : TeichmullerSpace hg`, then `C = 0` and `(b₁, b₂)` is simultaneously conjugate in
`Orientable g 0` to `(a₁, a₂)`, `(a₁⁻¹, a₂⁻¹)`, `(a₂, a₁)`, or `(a₂⁻¹, a₁⁻¹)`. -/
theorem eq_zero_and_simultaneous_conj_of_unorientedAngleFn_sub_const {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ b₁ b₂ : Orientable g 0} (hpair : SingleIntersectionPair hg a₁ a₂)
    (hb₁_prim : ¬ IsProperPower b₁) (hb₂_prim : ¬ IsProperPower b₂)
    (hb_inter : axesIntersect (basepoint hg) b₁ b₂) {C : ℝ}
    (hconst : ∀ X : TeichmullerSpace hg,
      unorientedAngleFn X a₁ a₂ - unorientedAngleFn X b₁ b₂ = C) :
    C = 0 ∧ ∃ c : Orientable g 0,
      ((b₁ = c * a₁ * c⁻¹ ∧ b₂ = c * a₂ * c⁻¹) ∨
        (b₁ = c * a₁⁻¹ * c⁻¹ ∧ b₂ = c * a₂⁻¹ * c⁻¹) ∨
        (b₁ = c * a₂ * c⁻¹ ∧ b₂ = c * a₁ * c⁻¹) ∨
        (b₁ = c * a₂⁻¹ * c⁻¹ ∧ b₂ = c * a₁⁻¹ * c⁻¹)) := by
  obtain ⟨hs₁, hs₂, hp₁, hp₂, ha_inter, _⟩ := (singleIntersectionPair_def hg a₁ a₂).mp hpair
  have hrange₁ := range_unorientedAngleFn_fnTwist_eq_Ioo hs₁ ha_inter
  have hC0 : C = 0 := by
    rcases lt_trichotomy C 0 with hneg | rfl | hpos
    · exfalso
      let θ₀ := max (π / 2) (π + C / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_lt (by linarith [Real.pi_pos]) (by linarith)⟩
      rw [← hrange₁] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have hmem_b := unorientedAngleFn_mem_Ioo
        ((axesIntersect_iff_const (fnTwist (basepoint hg) a₁ t) (basepoint hg) b₁ b₂).mpr hb_inter)
      have hsub := hconst (fnTwist (basepoint hg) a₁ t)
      linarith [le_max_right (π / 2) (π + C / 2), hmem_b.2]
    · rfl
    · exfalso
      let θ₀ := min (π / 2) (C / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_min (by positivity) (half_pos hpos),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])⟩
      rw [← hrange₁] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have hmem_b := unorientedAngleFn_mem_Ioo
        ((axesIntersect_iff_const (fnTwist (basepoint hg) a₁ t) (basepoint hg) b₁ b₂).mpr hb_inter)
      have hsub := hconst (fnTwist (basepoint hg) a₁ t)
      linarith [min_le_right (π / 2) (C / 2), hmem_b.1]
  have heq_ang : ∀ X : TeichmullerSpace hg, unorientedAngleFn X b₁ b₂ = unorientedAngleFn X a₁ a₂ :=
    fun X ↦ by linarith [hconst X]
  have hcomm₁ : (∃ c : Orientable g 0, Commute (c * a₁ * c⁻¹) b₁) ∨
      (∃ c : Orientable g 0, Commute (c * a₁ * c⁻¹) b₂) := by
    by_contra hnone; push Not at hnone
    rcases fnTwist_unorientedAngleFn_bounded_away_pi_or_zero hs₁ hb_inter hnone.1 hnone.2 with
      ⟨ε, hε, hub⟩ | ⟨ε, hε, hlb⟩
    · let θ₀ := max (π / 2) (π - ε / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_lt (by linarith [Real.pi_pos]) (by linarith)⟩
      rw [← hrange₁] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have := hub t; rw [heq_ang] at this
      linarith [le_max_right (π / 2) (π - ε / 2)]
    · let θ₀ := min (π / 2) (ε / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_min (by positivity) (half_pos hε),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])⟩
      rw [← hrange₁] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have := hlb t; rw [heq_ang] at this
      linarith [min_le_right (π / 2) (ε / 2)]
  have hrange₂ : Set.range (fun t : ℝ ↦ unorientedAngleFn (fnTwist (basepoint hg) a₂ t) a₁ a₂) =
      Set.Ioo 0 π := by
    simpa only [unorientedAngleFn_comm _ a₂ a₁] using
      range_unorientedAngleFn_fnTwist_eq_Ioo hs₂ (axesIntersect_symm ha_inter)
  have hcomm₂ : (∃ c : Orientable g 0, Commute (c * a₂ * c⁻¹) b₁) ∨
      (∃ c : Orientable g 0, Commute (c * a₂ * c⁻¹) b₂) := by
    by_contra hnone; push Not at hnone
    rcases fnTwist_unorientedAngleFn_bounded_away_pi_or_zero hs₂ hb_inter hnone.1 hnone.2 with
      ⟨ε, hε, hub⟩ | ⟨ε, hε, hlb⟩
    · let θ₀ := max (π / 2) (π - ε / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_lt (by linarith [Real.pi_pos]) (by linarith)⟩
      rw [← hrange₂] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have := hub t; rw [heq_ang] at this
      linarith [le_max_right (π / 2) (π - ε / 2)]
    · let θ₀ := min (π / 2) (ε / 2)
      have hθ₀ : θ₀ ∈ Set.Ioo 0 π :=
        ⟨lt_min (by positivity) (half_pos hε),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])⟩
      rw [← hrange₂] at hθ₀
      obtain ⟨t, ht⟩ := hθ₀
      have := hlb t; rw [heq_ang] at this
      linarith [min_le_right (π / 2) (ε / 2)]
  have h_not_same : ∀ d₁ d₂ : Orientable g 0,
      ¬ ((d₁ * a₁ * d₁⁻¹ = d₂ * a₂ * d₂⁻¹) ∨ (d₁ * a₁ * d₁⁻¹ = (d₂ * a₂ * d₂⁻¹)⁻¹)) := by
    intro d₁ d₂ heq
    have hint' : axesIntersect (basepoint hg) (d₂ * a₁ * d₂⁻¹) (d₂ * a₂ * d₂⁻¹) :=
      (axesIntersect_conj_teich (basepoint hg) d₂ a₁ a₂).mpr ha_inter
    rcases heq with h | h
    · rw [← h] at hint'
      exact not_axesIntersect_self_conj_of_isSimpleElt hs₁ d₁ d₂ hint'
    · have hint_i := (axesIntersect_inv_right (basepoint hg) (d₂ * a₁ * d₂⁻¹)
        (d₂ * a₂ * d₂⁻¹)).mpr hint'
      rw [← h] at hint_i
      exact not_axesIntersect_self_conj_of_isSimpleElt hs₁ d₁ d₂ hint_i
  have hprim_conj : ∀ {x : Orientable g 0}, ¬ IsProperPower x →
      ∀ c : Orientable g 0, ¬ IsProperPower (c * x * c⁻¹) :=
    fun hx c hpow ↦ hx (by
      simpa [mul_assoc] using hpow.map (MulAut.conj c⁻¹).toMonoidHom)
  have h_not_pi_sub : ¬ ∀ X : TeichmullerSpace hg,
      unorientedAngleFn X a₁ a₂ = π - unorientedAngleFn X a₁ a₂ := by
    intro hpi
    have hmem : (π / 4 : ℝ) ∈ Set.Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [← hrange₁] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h1 := hpi (fnTwist (basepoint hg) a₁ t)
    dsimp at ht; rw [ht] at h1
    linarith [Real.pi_pos]
  refine ⟨hC0, ?_⟩
  rcases hcomm₁ with ⟨c₁, hc₁⟩ | ⟨c₁, hc₁⟩ <;> rcases hcomm₂ with ⟨c₂, hc₂⟩ | ⟨c₂, hc₂⟩
  · exfalso
    have h1 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₁ c₁) hb₁_prim hc₁
    have h2 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₂ c₂) hb₁_prim hc₂
    rcases h1 with hb1_eq | hb1_eq <;> rcases h2 with hb1_eq' | hb1_eq'
    · exact h_not_same c₁ c₂ (Or.inl (hb1_eq.symm.trans hb1_eq'))
    · exact h_not_same c₁ c₂ (Or.inr (hb1_eq.symm.trans hb1_eq'))
    · exact h_not_same c₁ c₂ (Or.inr (by
        have := congrArg Inv.inv (hb1_eq.symm.trans hb1_eq'); simpa using this))
    · exact h_not_same c₁ c₂ (Or.inl (inv_injective (hb1_eq.symm.trans hb1_eq')))
  · have h1 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₁ c₁) hb₁_prim hc₁
    have h2 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₂ c₂) hb₂_prim hc₂
    rcases h1 with hb1_eq | hb1_eq <;> rcases h2 with hb2_eq | hb2_eq
    · obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect (basepoint hg)
        (hb1_eq ▸ hb2_eq ▸ hb_inter)
      exact ⟨c, Or.inl ⟨hb1_eq.trans hc_a1, hb2_eq.trans hc_a2⟩⟩
    · exfalso; apply h_not_pi_sub; intro X
      have hint_X := (axesIntersect_iff_const X (basepoint hg) b₁ b₂).mpr hb_inter
      rw [hb1_eq, hb2_eq] at hint_X
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect X
        ((axesIntersect_inv_right X _ _).mp hint_X)
      have hX := heq_ang X
      rw [hb1_eq, hb2_eq, hc_a1, hc_a2,
        unorientedAngleFn_inv_right ((axesIntersect_conj_teich X c a₁ a₂).mpr
          ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr ha_inter)),
        unorientedAngleFn_conj] at hX
      exact hX.symm
    · exfalso; apply h_not_pi_sub; intro X
      have hint_X := (axesIntersect_iff_const X (basepoint hg) b₁ b₂).mpr hb_inter
      rw [hb1_eq, hb2_eq] at hint_X
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect X
        ((axesIntersect_inv_left X _ _).mp hint_X)
      have hX := heq_ang X
      rw [hb1_eq, hb2_eq, hc_a1, hc_a2, unorientedAngleFn_inv_left
        ((axesIntersect_conj_teich X c a₁ a₂).mpr
          ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr ha_inter)),
        unorientedAngleFn_conj] at hX
      exact hX.symm
    · have hint_i : axesIntersect (basepoint hg) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) := by
        have h := hb_inter; rw [hb1_eq, hb2_eq] at h
        rwa [axesIntersect_inv_left, axesIntersect_inv_right] at h
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect (basepoint hg) hint_i
      refine ⟨c, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · rw [hb1_eq, hc_a1]; group
      · rw [hb2_eq, hc_a2]; group
  · have h1 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₁ c₁) hb₂_prim hc₁
    have h2 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₂ c₂) hb₁_prim hc₂
    rcases h1 with hb2_eq | hb2_eq <;> rcases h2 with hb1_eq | hb1_eq
    · obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect (basepoint hg)
        (axesIntersect_symm (hb1_eq ▸ hb2_eq ▸ hb_inter))
      exact ⟨c, Or.inr (Or.inr (Or.inl ⟨hb1_eq.trans hc_a2, hb2_eq.trans hc_a1⟩))⟩
    · exfalso; apply h_not_pi_sub; intro X
      have hint_X := axesIntersect_symm
        ((axesIntersect_iff_const X (basepoint hg) b₁ b₂).mpr hb_inter)
      rw [hb1_eq, hb2_eq] at hint_X
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect X
        ((axesIntersect_inv_right X _ _).mp hint_X)
      have hX := heq_ang X
      rw [unorientedAngleFn_comm X b₁ b₂, hb1_eq, hb2_eq, hc_a1, hc_a2,
        unorientedAngleFn_inv_right ((axesIntersect_conj_teich X c a₁ a₂).mpr
          ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr ha_inter)),
        unorientedAngleFn_conj] at hX
      exact hX.symm
    · exfalso; apply h_not_pi_sub; intro X
      have hint_X := axesIntersect_symm
        ((axesIntersect_iff_const X (basepoint hg) b₁ b₂).mpr hb_inter)
      rw [hb1_eq, hb2_eq] at hint_X
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect X
        ((axesIntersect_inv_left X _ _).mp hint_X)
      have hX := heq_ang X
      rw [unorientedAngleFn_comm X b₁ b₂, hb1_eq, hb2_eq, hc_a1, hc_a2,
        unorientedAngleFn_inv_left ((axesIntersect_conj_teich X c a₁ a₂).mpr
          ((axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr ha_inter)),
        unorientedAngleFn_conj] at hX
      exact hX.symm
    · have hint_i : axesIntersect (basepoint hg) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) := by
        have h := axesIntersect_symm hb_inter; rw [hb1_eq, hb2_eq] at h
        rwa [axesIntersect_inv_left, axesIntersect_inv_right] at h
      obtain ⟨c, hc_a1, hc_a2⟩ := hpair.conj_of_axesIntersect (basepoint hg) hint_i
      refine ⟨c, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · rw [hb1_eq, hc_a2]; group
      · rw [hb2_eq, hc_a1]; group
  · exfalso
    have h1 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₁ c₁) hb₂_prim hc₁
    have h2 := eq_or_eq_inv_of_commute_primitive hg (hprim_conj hp₂ c₂) hb₂_prim hc₂
    rcases h1 with hb2_eq | hb2_eq <;> rcases h2 with hb2_eq' | hb2_eq'
    · exact h_not_same c₁ c₂ (Or.inl (hb2_eq.symm.trans hb2_eq'))
    · exact h_not_same c₁ c₂ (Or.inr (hb2_eq.symm.trans hb2_eq'))
    · exact h_not_same c₁ c₂ (Or.inr (by
        have := congrArg Inv.inv (hb2_eq.symm.trans hb2_eq'); simpa using this))
    · exact h_not_same c₁ c₂ (Or.inl (inv_injective (hb2_eq.symm.trans hb2_eq')))

end TwistCorollaries

end TeichmullerSpace

end Fuchsian
