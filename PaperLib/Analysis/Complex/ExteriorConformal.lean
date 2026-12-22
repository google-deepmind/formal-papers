/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Analysis.Complex.Conformal.Jordan.Complement

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Normed.Field.Inversion

/-!
# Normalized Exterior Conformal Mappings and Exterior Boundary Univalence

This module develops the theory of normalized exterior conformal mappings for planar Jordan domains,
the exterior maximum modulus principle, and the exterior boundary univalence criterion.

For any planar Jordan domain $D \subseteq \mathbb{C}$, there is a unique exterior conformal mapping
$\varphi \colon \mathbb{C} \setminus D \to \mathbb{C} \setminus \mathbb{D}$ that is holomorphic on
$\mathbb{C} \setminus \overline{D}$, continuous on $\mathbb{C} \setminus D$, maps
$\mathbb{C} \setminus \overline{D}$ bijectively onto $\mathbb{C} \setminus \overline{\mathbb{D}}$
and $\partial D$ bijectively onto $\partial \mathbb{D}$, and satisfies the normalization
$\lim_{z \to \infty} \varphi(z)/z = c$ for some real $c > 0$. Its inverse
$\psi = \varphi^{-1} \colon \mathbb{C} \setminus \mathbb{D} \to \mathbb{C} \setminus D$ is a
homeomorphism with $\lim_{w \to \infty} \psi(w)/w = c^{-1} > 0$, and the image of every concentric
circle $|w| = r > 1$ (as well as the boundary $\partial\mathbb{D}$ when $\psi$ is $C^1$ there) has
winding number $+1$ about every point of $D$.

For a function $f$ holomorphic in a neighborhood of $\mathbb{C} \setminus \mathbb{D}$ that is
injective on $\partial \mathbb{D}$, positively oriented there, and satisfies
$f(z) = a z + O(1)$ as $z \to \infty$ with $a \neq 0$, an argument-principle inversion argument
establishes that $f$ is injective on $\mathbb{C} \setminus \mathbb{D}$, maps
$\mathbb{C} \setminus \overline{\mathbb{D}}$ biholomorphically onto the unbounded complementary
component of $f(\partial \mathbb{D})$, and satisfies $f'(z) \neq 0$ for all $|z| > 1$.

## Main declarations

* `Complex.IsNormalizedExteriorConformal`, `Complex.isNormalizedExteriorConformal_def`,
  `Complex.isNormalizedExteriorConformal_iff`, `Complex.exists_normalizedExteriorConformal`,
  `Complex.unique_normalizedExteriorConformal`: normalized exterior conformal mapping predicate,
  existence, and uniqueness on any planar Jordan domain.
* `Complex.exteriorConformalMap`, `Complex.exteriorConformalMap_def`,
  `Complex.exteriorConformalInv`, `Complex.exteriorConformalInv_def`,
  `Complex.exteriorConformalHomeomorph`, `Complex.exteriorConformalMap_spec`,
  `Complex.exteriorConformalMap_bijOn_compl_closure`, `Complex.exteriorConformalMap_bijOn_frontier`,
  `Complex.exteriorConformalMap_continuousOn`, `Complex.exteriorConformalMap_differentiableOn`,
  `Complex.exteriorConformalMap_tendsto_div_id`, `Complex.exteriorConformalMap_deriv_ne_zero`,
  `Complex.exteriorConformalInv_leftInvOn`, `Complex.exteriorConformalInv_rightInvOn`,
  `Complex.exteriorConformalInv_bijOn_compl_closedBall`,
  `Complex.exteriorConformalInv_bijOn_sphere`, `Complex.exteriorConformalInv_continuousOn`,
  `Complex.exteriorConformalInv_differentiableOn`, `Complex.exteriorConformalInv_tendsto_div_id`,
  `Complex.exteriorConformalInv_deriv_ne_zero`: canonical exterior conformal map, its inverse, and
  their boundary, regularity, asymptotic, and homeomorphism API.
* `Complex.norm_le_of_forall_sphere_norm_le_exterior`,
  `Complex.norm_le_of_forall_frontier_norm_le_exterior`: exterior maximum modulus principle on
  `(ball 0 r)ᶜ` and on `Dᶜ` for any Jordan domain `D`.
* `Complex.isJordanCurve_image_sphere_of_injOn`,
  `Complex.isJordanDomain_inside_image_sphere_of_injOn`,
  `Complex.injOn_compl_ball_of_unitCircleWindingNumber_eq_one`,
  `Complex.image_compl_closedBall_eq_compl_filledHull`,
  `Complex.bijOn_compl_closedBall_compl_filledHull`,
  `Complex.deriv_ne_zero_of_unitCircleWindingNumber_eq_one`: exterior boundary univalence lemma
  and biholomorphic mapping onto the unbounded component.
* `Complex.unitCircleWindingNumber_exteriorConformalInv_mul`,
  `Complex.unitCircleWindingNumber_exteriorConformalInv`: positive orientation (winding number `1`)
  of exterior conformal level curves and `C¹` boundary curves.
* `Complex.isNormalizedExteriorConformal_id_unitBall`,
  `Complex.not_isNormalizedExteriorConformal_neg_unitBall`: positive and negative witnesses.

## References

* Lloyd N. Trefethen, *Rational approximation*, arXiv:2501.00902 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped Interval Real Topology

namespace Complex

/-! ### Section 1: Private topological and analytic helpers -/

private lemma compl_ball_eq_compl_closedBall_union_sphere (r : ℝ) :
    (ball (0 : ℂ) r)ᶜ = (closedBall (0 : ℂ) r)ᶜ ∪ sphere (0 : ℂ) r := by
  ext z
  simp only [mem_compl_iff, mem_ball_zero_iff, mem_union, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm, not_lt, not_le]
  exact ⟨fun h ↦ (lt_or_eq_of_le h).imp id Eq.symm, fun h ↦ h.elim le_of_lt ge_of_eq⟩

private lemma compl_closedBall_subset_compl_ball (r : ℝ) :
    (closedBall (0 : ℂ) r)ᶜ ⊆ (ball (0 : ℂ) r)ᶜ :=
  compl_subset_compl.mpr ball_subset_closedBall

private lemma sphere_subset_compl_ball (r : ℝ) :
    sphere (0 : ℂ) r ⊆ (ball (0 : ℂ) r)ᶜ := fun _ hz ↦ by
  simpa [mem_compl_iff, mem_ball_zero_iff] using (mem_sphere_zero_iff_norm.mp hz).ge

private lemma compl_eq_compl_closure_union_frontier {D : Set ℂ} (hD : IsOpen D) :
    Dᶜ = (closure D)ᶜ ∪ frontier D := by
  ext z
  simp only [mem_compl_iff, mem_union, frontier, hD.interior_eq, Set.mem_sdiff]
  by_cases h : z ∈ closure D
  · simp [h]
  · exact iff_of_true (fun hz ↦ h (subset_closure hz)) (Or.inl h)

private lemma isJordanDomain_filledHull_frontier {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    TauCeti.filledHull (frontier D) = closure D := by
  rw [← hD.isJordanCurve_frontier.closure_jordanInside, hD.jordanInside_frontier]

private lemma isJordanDomain_filledHull_sdiff_frontier {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    TauCeti.filledHull (frontier D) \ frontier D = D := by
  rw [← TauCeti.jordanInside_def, hD.jordanInside_frontier]

private lemma inv_mem_compl_closedBall_iff {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    ζ⁻¹ ∈ (closedBall (0 : ℂ) r)ᶜ ↔ ζ ∈ ball (0 : ℂ) r⁻¹ := by
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_ball_zero_iff, norm_inv]
  exact lt_inv_comm₀ hr (norm_pos_iff.mpr hζ0)

private lemma inv_mem_compl_ball_iff {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ0 : ζ ≠ 0) :
    ζ⁻¹ ∈ (ball (0 : ℂ) r)ᶜ ↔ ζ ∈ closedBall (0 : ℂ) r⁻¹ := by
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_closedBall_zero_iff, norm_inv]
  exact le_inv_comm₀ hr (norm_pos_iff.mpr hζ0)

private lemma bijOn_inv_compl_closedBall_ball_sdiff (r : ℝ) (hr : 0 < r) :
    BijOn (fun w : ℂ ↦ w⁻¹) (closedBall (0 : ℂ) r)ᶜ (ball (0 : ℂ) r⁻¹ \ {0}) := by
  refine ⟨fun w hw ↦ ?_, inv_injective.injOn,
    fun ζ ⟨hζb, hζ0⟩ ↦ ⟨ζ⁻¹, (inv_mem_compl_closedBall_iff hr hζ0).mpr hζb, inv_inv ζ⟩⟩
  have hw_gt : r < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_gt; linarith
  exact ⟨(inv_mem_compl_closedBall_iff hr (inv_ne_zero hw_ne)).mp (by rwa [inv_inv]),
    inv_ne_zero hw_ne⟩

private lemma eventually_mem_compl_closedBall (r : ℝ) :
    ∀ᶠ z in cobounded ℂ, z ∈ (closedBall (0 : ℂ) r)ᶜ :=
  isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := r))

private lemma eventually_le_norm_cobounded (r : ℝ) : ∀ᶠ z : ℂ in cobounded ℂ, r ≤ ‖z‖ := by
  filter_upwards [eventually_mem_compl_closedBall r] with z hz
  exact (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz : r < ‖z‖).le

private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_mem_compl_closedBall 0] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz

private lemma tendsto_cobounded_of_tendsto_div_id {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun z ↦ f z / z) (cobounded ℂ) (nhds c)) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
  intro R _
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 : ∀ᶠ z in cobounded ℂ, ‖c‖ / 2 ≤ ‖f z / z‖ :=
    ht.norm.eventually (le_mem_nhds (half_lt_self hc_pos))
  filter_upwards [h1, eventually_le_norm_cobounded (max (2 * R / ‖c‖) 1)] with z hz1 hz2
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz2)
  rw [norm_div] at hz1
  calc R = (‖c‖ / 2) * (2 * R / ‖c‖) := by field_simp [hc_pos.ne']
    _ ≤ (‖c‖ / 2) * ‖z‖ := by gcongr; exact (le_max_left _ _).trans hz2
    _ ≤ (‖f z‖ / ‖z‖) * ‖z‖ := by gcongr
    _ = ‖f z‖ := div_mul_cancel₀ _ hz_pos.ne'

/-! ### Section 2: Exterior maximum modulus principle -/

/-- **Exterior maximum modulus principle on the exterior of a disc.**
If `f : ℂ → ℂ` is continuous on `(ball 0 r)ᶜ`, holomorphic on `(closedBall 0 r)ᶜ` (`0 < r`),
bounded near infinity (`IsBoundedUnder (· ≤ ·) (cobounded ℂ) (‖f ·‖)`), and satisfies
`‖f ζ‖ ≤ M` for all `ζ ∈ sphere 0 r`, then `‖f z‖ ≤ M` for all `z` with `r ≤ ‖z‖`. -/
theorem norm_le_of_forall_sphere_norm_le_exterior {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (ball (0 : ℂ) r)ᶜ) (hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) r)ᶜ)
    (hb : IsBoundedUnder (· ≤ ·) (cobounded ℂ) fun z ↦ ‖f z‖)
    (hM : ∀ ζ ∈ sphere (0 : ℂ) r, ‖f ζ‖ ≤ M) :
    ∀ z : ℂ, r ≤ ‖z‖ → ‖f z‖ ≤ M := by
  let g : ℂ → ℂ := fun ζ ↦ f ζ⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) r⁻¹ \ {0}) :=
    hd.comp (differentiableOn_inv.mono fun _ hζ ↦ hζ.2) fun _ hζ ↦
      (inv_mem_compl_closedBall_iff hr hζ.2).mpr hζ.1
  have hg_bdd : BddAbove (norm ∘ g '' (ball (0 : ℂ) r⁻¹ \ {0})) := by
    obtain ⟨B, hB⟩ := hb
    rw [eventually_map, Filter.hasBasis_cobounded_norm.eventually_iff] at hB
    obtain ⟨R, -, hR⟩ := hB
    let R' : ℝ := max (max R r) 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    let K : Set ℂ := closedBall (0 : ℂ) r⁻¹ \ ball (0 : ℂ) R'⁻¹
    have hK_ne : ∀ ζ ∈ K, ζ ≠ 0 := fun ζ hζ h0 ↦ by
      have : R'⁻¹ ≤ ‖ζ‖ := by simpa [K, Set.mem_sdiff, mem_ball_zero_iff] using hζ.2
      rw [h0, norm_zero] at this; linarith [inv_pos.mpr hR'_pos]
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) r⁻¹).diff isOpen_ball)
      |>.exists_bound_of_continuousOn
        (hc.comp (continuousOn_inv₀.mono hK_ne) fun ζ hζ ↦
          (inv_mem_compl_ball_iff hr (hK_ne ζ hζ)).mpr hζ.1)
    refine ⟨max B C, ?_⟩
    rintro _ ⟨ζ, ⟨hζb, hζ0⟩, rfl⟩
    by_cases hlt : ‖ζ‖ < R'⁻¹
    · have hgt : R' < ‖ζ⁻¹‖ := by
        rw [norm_inv]; exact (lt_inv_comm₀ hR'_pos (norm_pos_iff.mpr hζ0)).mpr hlt
      exact (hR (((le_max_left R r).trans (le_max_left _ _)).trans hgt.le)).trans (le_max_left B C)
    · exact (hC ζ ⟨ball_subset_closedBall hζb,
        by simpa [mem_ball_zero_iff, not_lt] using not_lt.mp hlt⟩).trans (le_max_right B C)
  let G : ℂ → ℂ := Function.update g 0 (limUnder (𝓝[≠] 0) g)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r⁻¹) :=
    differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hr))) hg_diff hg_bdd
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) r⁻¹) := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · exact (hG_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hr)))).continuousAt.continuousWithinAt
    · have hG_eq : G =ᶠ[𝓝[closedBall (0 : ℂ) r⁻¹] ζ] g :=
        Filter.mem_of_superset (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζ0)) fun _ hw ↦
          Function.update_of_ne hw _ _
      have hg_cw : ContinuousWithinAt g (closedBall (0 : ℂ) r⁻¹ \ {0}) ζ :=
        (hc ζ⁻¹ ((inv_mem_compl_ball_iff hr hζ0).mpr hζ)).comp
          (continuousAt_inv₀ hζ0).continuousWithinAt fun _ hw ↦
            (inv_mem_compl_ball_iff hr hw.2).mpr hw.1
      have hg_cw' : ContinuousWithinAt g (closedBall (0 : ℂ) r⁻¹) ζ := by
        rwa [ContinuousWithinAt, hζ0.nhdsWithin_sdiff_singleton] at hg_cw
      exact hg_cw'.congr_of_eventuallyEq hG_eq (Function.update_of_ne hζ0 _ _)
  intro z hz
  rcases eq_or_lt_of_le hz with hzeq | hzlt
  · exact hM z (mem_sphere_zero_iff_norm.mpr hzeq.symm)
  · have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzlt; linarith
    have hzinv_mem : z⁻¹ ∈ closure (ball (0 : ℂ) r⁻¹) := by
      rw [closure_ball 0 (inv_pos.mpr hr).ne', mem_closedBall_zero_iff, norm_inv]
      exact inv_anti₀ hr hz
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := r⁻¹))
      ⟨hG_diff, by rwa [closure_ball 0 (inv_pos.mpr hr).ne']⟩ (C := M) (fun ζ hζ ↦ ?_) hzinv_mem
    · simpa [G, g, inv_ne_zero hz0] using hbound
    · rw [frontier_ball 0 (inv_pos.mpr hr).ne'] at hζ
      have hζ0 : ζ ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp hζ; rw [h0, norm_zero] at this
        linarith [inv_pos.mpr hr]
      simpa [G, g, hζ0] using hM ζ⁻¹ (by
        rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hζ, inv_inv])

/-! ### Section 3: Normalized exterior conformal mapping — definition, existence, and uniqueness -/

/-- A function `φ : ℂ → ℂ` is a **normalized exterior conformal mapping** for a planar domain
`D ⊆ ℂ` if it is holomorphic on `(closure D)ᶜ`, continuous on `Dᶜ`, maps `(closure D)ᶜ` bijectively
onto `(closedBall 0 1)ᶜ` and `frontier D` bijectively onto `sphere 0 1`, and satisfies
`φ z / z → c` as `z → ∞` for some strictly positive real constant `c > 0`. -/
def IsNormalizedExteriorConformal (D : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (closure D)ᶜ ∧
  ContinuousOn φ Dᶜ ∧
  BijOn φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ ∧
  BijOn φ (frontier D) (sphere (0 : ℂ) 1) ∧
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (nhds (c : ℂ))

/-- Definitional unfolding of `Complex.IsNormalizedExteriorConformal`. -/
theorem isNormalizedExteriorConformal_def (D : Set ℂ) (φ : ℂ → ℂ) :
    IsNormalizedExteriorConformal D φ ↔
      DifferentiableOn ℂ φ (closure D)ᶜ ∧
      ContinuousOn φ Dᶜ ∧
      BijOn φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ ∧
      BijOn φ (frontier D) (sphere (0 : ℂ) 1) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (nhds (c : ℂ)) := Iff.rfl

/-- Characterization of `Complex.IsNormalizedExteriorConformal`. -/
@[simp, grind =]
theorem isNormalizedExteriorConformal_iff {D : Set ℂ} {φ : ℂ → ℂ} :
    IsNormalizedExteriorConformal D φ ↔
      DifferentiableOn ℂ φ (closure D)ᶜ ∧
      ContinuousOn φ Dᶜ ∧
      BijOn φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ ∧
      BijOn φ (frontier D) (sphere (0 : ℂ) 1) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (nhds (c : ℂ)) := Iff.rfl

/-- Positive non-vacuity witness: the identity map is the normalized exterior conformal mapping
of the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedExteriorConformal_id_unitBall :
    IsNormalizedExteriorConformal (ball (0 : ℂ) 1) id := by
  refine ⟨differentiableOn_id, continuousOn_id, ?_, ?_, 1, one_pos, ?_⟩
  · rw [closure_ball (0 : ℂ) one_ne_zero]; exact bijOn_id _
  · rw [frontier_ball (0 : ℂ) one_ne_zero]; exact bijOn_id _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with z hz
    simp [div_self hz]

/-- Negative non-tautology witness: negation `z ↦ -z` is not a normalized exterior conformal
mapping of `Metric.ball (0 : ℂ) 1` because its leading coefficient at infinity is `-1 < 0`. -/
theorem not_isNormalizedExteriorConformal_neg_unitBall :
    ¬ IsNormalizedExteriorConformal (ball (0 : ℂ) 1) (fun z ↦ -z) := by
  rintro ⟨_, _, _, _, c, hc, hlim⟩
  have hneg : Tendsto (fun z : ℂ ↦ (-z) / z) (cobounded ℂ) (nhds (-1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with z hz
    rw [neg_div, div_self hz]
  have heq : (c : ℂ) = -1 := tendsto_nhds_unique hlim hneg
  have hre : c = -1 := by simpa using congrArg Complex.re heq
  linarith

/-- If `h` is holomorphic and injective on `(closedBall 0 1)ᶜ` and tends to `∞` at `∞`, then
`w ↦ h w / w` tends to a nonzero complex limit `a` as `w → ∞`. -/
private lemma exists_ne_zero_tendsto_div_id_of_injOn_compl_closedBall {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (closedBall (0 : ℂ) 1)ᶜ)
    (hinj : InjOn h (closedBall (0 : ℂ) 1)ᶜ)
    (htend : Tendsto h (cobounded ℂ) (cobounded ℂ)) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun w ↦ h w / w) (cobounded ℂ) (nhds a) := by
  have hne_ev := htend.eventually eventually_ne_zero_cobounded
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hne_ev
  obtain ⟨R₀, -, hR₀⟩ := hne_ev
  let R : ℝ := max R₀ 2
  have hR_pos : 0 < R := by positivity
  have hR_gt_one : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_right R₀ 2)
  have hmem_ext : ∀ ζ : ℂ, ζ ∈ ball (0 : ℂ) R⁻¹ → ζ ≠ 0 →
      ζ⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ ∧ h ζ⁻¹ ≠ 0 := fun ζ hζ hζ0 ↦ by
    have hgt : R < ‖ζ⁻¹‖ := by
      simpa [mem_compl_iff, mem_closedBall_zero_iff] using
        (inv_mem_compl_closedBall_iff hR_pos hζ0).mpr hζ
    exact ⟨by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith,
      hR₀ ((le_max_left R₀ 2).trans hgt.le)⟩
  let g : ℂ → ℂ := fun ζ ↦ if ζ = 0 then 0 else (h ζ⁻¹)⁻¹
  have hg_diff_punct : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹ \ {0}) := by
    have hinv : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ⁻¹) (ball (0 : ℂ) R⁻¹ \ {0}) :=
      differentiableOn_inv.mono fun _ hζ ↦ hζ.2
    exact ((hd.comp hinv fun ζ hζ ↦ (hmem_ext ζ hζ.1 hζ.2).1).inv
      fun ζ hζ ↦ (hmem_ext ζ hζ.1 hζ.2).2).congr fun _ hζ ↦ ite_eq_right hζ.2
  have hg_cont0 : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hcomp : Tendsto (fun ζ : ℂ ↦ (h ζ⁻¹)⁻¹) (𝓝[≠] 0) (nhds 0) :=
      tendsto_inv₀_cobounded.comp (htend.comp tendsto_inv₀_nhdsNE_zero)
    simpa [g] using hcomp.congr'
      (eventually_nhdsWithin_of_forall fun _ (hζ : _ ≠ 0) ↦ (ite_eq_right hζ).symm)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR_pos)))).mp ⟨hg_diff_punct, hg_cont0⟩
  have hg_inj : InjOn g (ball (0 : ℂ) R⁻¹) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
    rcases eq_or_ne ζ₁ 0 with rfl | h1 <;> rcases eq_or_ne ζ₂ 0 with rfl | h2
    · rfl
    · simp only [g, ↓reduceIte, h2] at heq
      exact absurd heq.symm (inv_ne_zero (hmem_ext ζ₂ hζ₂ h2).2)
    · simp only [g, h1, ↓reduceIte] at heq
      exact absurd heq (inv_ne_zero (hmem_ext ζ₁ hζ₁ h1).2)
    · simp only [g, h1, h2, ↓reduceIte] at heq
      exact inv_injective (hinj (hmem_ext ζ₁ hζ₁ h1).1 (hmem_ext ζ₂ hζ₂ h2).1 (inv_injective heq))
  have hd0 : deriv g 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hg_diff isOpen_ball hg_inj (mem_ball_self (inv_pos.mpr hR_pos))
  have hslope : Tendsto (fun ζ : ℂ ↦ g ζ / ζ) (𝓝[≠] 0) (nhds (deriv g 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hg_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR_pos)))).hasDerivAt
    exact hs.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field, g])
  have hinv_slope : Tendsto (fun w : ℂ ↦ (h w / w)⁻¹) (cobounded ℂ) (nhds (deriv g 0)) := by
    refine (hslope.comp tendsto_inv₀_cobounded').congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with w hw
    simp [g, inv_ne_zero hw, div_eq_mul_inv, mul_comm]
  refine ⟨(deriv g 0)⁻¹, inv_ne_zero hd0, ?_⟩
  exact ((continuousAt_inv₀ hd0).tendsto.comp hinv_slope).congr fun _ ↦ by simp

/-- Internal construction producing both a normalized exterior conformal mapping `φ` and its
continuous inverse `ψ` on any Jordan domain `D`. -/
private theorem exists_normalizedExteriorConformal_pair {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    ∃ (φ ψ : ℂ → ℂ), IsNormalizedExteriorConformal D φ ∧
      ContinuousOn ψ (ball (0 : ℂ) 1)ᶜ ∧
      LeftInvOn φ ψ (ball (0 : ℂ) 1)ᶜ ∧
      RightInvOn φ ψ Dᶜ := by
  obtain ⟨h, hhc, hhd, hhbij_ext, hhbij_sph, hhtend, e, he⟩ :=
    hD.isJordanCurve_frontier.exists_homeomorph_compl_ball_compl_filledHull_sdiff
  rw [isJordanDomain_filledHull_frontier hD] at hhbij_ext
  obtain ⟨a, ha0, ha_lim⟩ :=
    exists_ne_zero_tendsto_div_id_of_injOn_compl_closedBall hhd hhbij_ext.injOn hhtend
  let u : ℂ := (‖a‖ : ℂ) / a
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_pos_iff.mpr ha0).ne'
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let ψ : ℂ → ℂ := fun w ↦ h (u * w)
  have hrot_ext : BijOn (fun w : ℂ ↦ u * w) (closedBall (0 : ℂ) 1)ᶜ (closedBall (0 : ℂ) 1)ᶜ :=
    ⟨fun _ hw ↦ by simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, hu_norm] using hw,
      (mul_right_injective₀ hu0).injOn, fun w hw ↦ ⟨u⁻¹ * w, by
        simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, norm_inv, hu_norm] using hw,
        mul_inv_cancel_left₀ hu0 w⟩⟩
  have hrot_sph : BijOn (fun w : ℂ ↦ u * w) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
    ⟨fun _ hw ↦ by simpa [mem_sphere_zero_iff_norm, norm_mul, hu_norm] using hw,
      (mul_right_injective₀ hu0).injOn, fun w hw ↦ ⟨u⁻¹ * w, by
        simpa [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hu_norm] using hw,
        mul_inv_cancel_left₀ hu0 w⟩⟩
  have hrot_ballc : MapsTo (fun w : ℂ ↦ u * w) (ball (0 : ℂ) 1)ᶜ (ball (0 : ℂ) 1)ᶜ := fun _ hw ↦ by
    simpa [mem_compl_iff, mem_ball_zero_iff, norm_mul, hu_norm] using hw
  have hrot_inv_ballc : MapsTo (fun w : ℂ ↦ u⁻¹ * w) (ball (0 : ℂ) 1)ᶜ (ball (0 : ℂ) 1)ᶜ :=
    fun _ hw ↦ by simpa [mem_compl_iff, mem_ball_zero_iff, norm_mul, norm_inv, hu_norm] using hw
  have hψ_ext : BijOn ψ (closedBall (0 : ℂ) 1)ᶜ (closure D)ᶜ := hhbij_ext.comp hrot_ext
  have hψ_sph : BijOn ψ (sphere (0 : ℂ) 1) (frontier D) := hhbij_sph.comp hrot_sph
  have hψ_diff : DifferentiableOn ℂ ψ (closedBall (0 : ℂ) 1)ᶜ :=
    hhd.comp (differentiableOn_const u |>.mul differentiableOn_id) hrot_ext.mapsTo
  have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) 1)ᶜ :=
    hhc.comp (continuousOn_const.mul continuousOn_id) hrot_ballc
  let e_rot : ((ball (0 : ℂ) 1)ᶜ : Set ℂ) ≃ₜ ((ball (0 : ℂ) 1)ᶜ : Set ℂ) :=
    { toFun := fun w ↦ ⟨u * w.val, hrot_ballc w.property⟩
      invFun := fun w ↦ ⟨u⁻¹ * w.val, hrot_inv_ballc w.property⟩
      left_inv := fun w ↦ Subtype.ext (inv_mul_cancel_left₀ hu0 w.val)
      right_inv := fun w ↦ Subtype.ext (mul_inv_cancel_left₀ hu0 w.val)
      continuous_toFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _ }
  let E : ((ball (0 : ℂ) 1)ᶜ : Set ℂ) ≃ₜ (Dᶜ : Set ℂ) :=
    (e_rot.trans e).trans (Homeomorph.setCongr (by
      rw [isJordanDomain_filledHull_sdiff_frontier hD]))
  have hE_apply : ∀ w : ((ball (0 : ℂ) 1)ᶜ : Set ℂ), (E w : ℂ) = ψ w := fun w ↦ he ⟨u * w.val, _⟩
  classical
  let φ : ℂ → ℂ := fun z ↦ if hz : z ∈ Dᶜ then (E.symm ⟨z, hz⟩ : ℂ) else 0
  have hφ_apply : ∀ {z : ℂ} (hz : z ∈ Dᶜ), φ z = (E.symm ⟨z, hz⟩ : ℂ) := fun hz ↦ dite_eq_left hz
  have hφ_left : LeftInvOn φ ψ (ball (0 : ℂ) 1)ᶜ := fun w hw ↦ by
    have hψw : ψ w ∈ Dᶜ := by rw [← hE_apply ⟨w, hw⟩]; exact (E ⟨w, hw⟩).property
    rw [hφ_apply hψw, ← show E ⟨w, hw⟩ = ⟨ψ w, hψw⟩ from Subtype.ext (hE_apply ⟨w, hw⟩),
      E.symm_apply_apply]
  have hφ_right : RightInvOn φ ψ Dᶜ := fun z hz ↦ by
    rw [hφ_apply hz]; simpa [E.apply_symm_apply] using (hE_apply (E.symm ⟨z, hz⟩)).symm
  have hφ_cont : ContinuousOn φ Dᶜ := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (Dᶜ : Set ℂ).domRestrict φ = fun z : (Dᶜ : Set ℂ) ↦ (E.symm z : ℂ) from
        funext fun z ↦ hφ_apply z.property]
    exact continuous_subtypeVal.comp E.symm.continuous
  have hφ_bij_ext : BijOn φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ :=
    hψ_ext.symm ⟨hφ_right.mono (compl_subset_compl.mpr subset_closure),
      hφ_left.mono (compl_closedBall_subset_compl_ball 1)⟩
  have hφ_bij_sph : BijOn φ (frontier D) (sphere (0 : ℂ) 1) :=
    hψ_sph.symm ⟨hφ_right.mono fun _ hz ↦ by rw [frontier, hD.isOpen.interior_eq] at hz; exact hz.2,
      hφ_left.mono (sphere_subset_compl_ball 1)⟩
  have hφ_diff : DifferentiableOn ℂ φ (closure D)ᶜ := by
    have hinv := DifferentiableOn.invFunOn hψ_diff isClosed_closedBall.isOpen_compl hψ_ext.injOn
    rw [hψ_ext.image_eq] at hinv
    refine hinv.congr fun z hz ↦ ?_
    obtain ⟨w, hw, rfl⟩ := hψ_ext.surjOn hz
    rw [hφ_left (compl_closedBall_subset_compl_ball 1 hw), hψ_ext.injOn.leftInvOn_invFunOn hw]
  have hψ_lim : Tendsto (fun w ↦ ψ w / w) (cobounded ℂ) (nhds (‖a‖ : ℂ)) := by
    have hmul_cb : Tendsto (fun w : ℂ ↦ u * w) (cobounded ℂ) (cobounded ℂ) := by
      rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
      intro R _
      filter_upwards [eventually_le_norm_cobounded R] with w hw
      simpa [norm_mul, hu_norm] using hw
    have h1 : Tendsto (fun w : ℂ ↦ (h (u * w) / (u * w)) * u) (cobounded ℂ) (nhds (a * u)) :=
      (ha_lim.comp hmul_cb).mul tendsto_const_nhds
    rw [mul_div_cancel₀ _ ha0] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with w hw
    simp only [ψ]; field_simp [hu0, hw]
  have hφ_cb : Tendsto φ (cobounded ℂ) (cobounded ℂ) := by
    rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
    intro R _
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (max R 1)).diff isOpen_ball)
      |>.exists_bound_of_continuousOn (hψ_cont.mono fun _ hw ↦ hw.2)
    obtain ⟨M_D, hM_D⟩ := hD.isBounded.subset_closedBall 0
    filter_upwards [eventually_mem_compl_closedBall (max M M_D)] with z hz
    have hz_gt : max M M_D < ‖z‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
    have hz_compl : z ∈ Dᶜ := fun hzD ↦ by
      linarith [mem_closedBall_zero_iff.mp (hM_D hzD), le_max_right M M_D]
    by_contra hlt; push Not at hlt
    have hleM := hM (φ z) ⟨mem_closedBall_zero_iff.mpr (hlt.le.trans (le_max_left R 1)),
      by rw [hφ_apply hz_compl]; exact (E.symm ⟨z, hz_compl⟩).property⟩
    rw [hφ_right hz_compl] at hleM; linarith [le_max_left M M_D]
  have hφ_lim : Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (nhds ((‖a‖⁻¹ : ℝ) : ℂ)) := by
    have hcomp := (continuousAt_inv₀ (ofReal_ne_zero.mpr (norm_pos_iff.mpr ha0).ne')).tendsto.comp
      (hψ_lim.comp hφ_cb)
    rw [← ofReal_inv] at hcomp
    refine hcomp.congr' ?_
    obtain ⟨M_D, hM_D⟩ := hD.isBounded.subset_closedBall 0
    filter_upwards [eventually_mem_compl_closedBall M_D] with z hz
    have hz_gt : M_D < ‖z‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
    have hz_compl : z ∈ Dᶜ := fun hzD ↦ not_lt.mpr (mem_closedBall_zero_iff.mp (hM_D hzD)) hz_gt
    change (ψ (φ z) / φ z)⁻¹ = φ z / z
    rw [hφ_right hz_compl, inv_div]
  exact ⟨φ, ψ, ⟨hφ_diff, hφ_cont, hφ_bij_ext, hφ_bij_sph, ‖a‖⁻¹,
    inv_pos.mpr (norm_pos_iff.mpr ha0), hφ_lim⟩, hψ_cont, hφ_left, hφ_right⟩

/-- **Existence of a normalized exterior conformal mapping** for every planar Jordan domain `D`. -/
theorem exists_normalizedExteriorConformal {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ∃ φ : ℂ → ℂ, IsNormalizedExteriorConformal D φ := by
  obtain ⟨φ, -, hφ, -, -, -⟩ := exists_normalizedExteriorConformal_pair hD
  exact ⟨φ, hφ⟩

/-- **Uniqueness of the normalized exterior conformal mapping.** Any two normalized exterior
conformal mappings for the same planar Jordan domain `D` coincide identically on `Dᶜ`. -/
theorem unique_normalizedExteriorConformal {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {φ₁ φ₂ : ℂ → ℂ} (h₁ : IsNormalizedExteriorConformal D φ₁)
    (h₂ : IsNormalizedExteriorConformal D φ₂) :
    EqOn φ₁ φ₂ Dᶜ := by
  obtain ⟨h₁d, h₁c, h₁ext, -, c₁, hc₁, h₁lim⟩ := h₁
  obtain ⟨h₂d, h₂c, h₂ext, -, c₂, hc₂, h₂lim⟩ := h₂
  obtain ⟨p, hp⟩ := hD.nonempty
  have hFH := isJordanDomain_filledHull_frontier hD
  have hp_in : p ∈ TauCeti.filledHull (frontier D) \ frontier D := by
    rwa [isJordanDomain_filledHull_sdiff_frontier hD]
  let W : Set ℂ := insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ)
  have hW_open : IsOpen W := by
    have hW_eq : W = insert 0 ((fun z : ℂ ↦ (z - p)⁻¹) '' (TauCeti.filledHull (frontier D))ᶜ) := by
      simp [W, hFH]
    rw [hW_eq]
    exact (hD.isJordanCurve_frontier.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull
      hp_in).isOpen
  let mkInv : (ℂ → ℂ) → (ℂ → ℂ) := fun φ w ↦ if w = 0 then 0 else (φ (p + w⁻¹))⁻¹
  have hmk_props : ∀ {φ : ℂ → ℂ} {c : ℝ}, DifferentiableOn ℂ φ (closure D)ᶜ →
      BijOn φ (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ → 0 < c →
      Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (nhds (c : ℂ)) →
      DifferentiableOn ℂ (mkInv φ) W ∧ InjOn (mkInv φ) W ∧
        mkInv φ '' W = ball (0 : ℂ) 1 ∧ mkInv φ 0 = 0 := by
    intro φ c hd hext hc hlim
    have hbij_W : BijOn (fun w : ℂ ↦ p + w⁻¹) (W \ {0}) (closure D)ᶜ := by
      rw [show W \ {0} = (fun z : ℂ ↦ (z - p)⁻¹) '' (closure D)ᶜ from
        insert_sdiff_self_of_notMem fun ⟨z, hz, h0⟩ ↦ by
          rw [inv_eq_zero, sub_eq_zero] at h0; exact hz (h0 ▸ subset_closure hp)]
      exact TauCeti.bijOn_add_inv_image_inv_sub _
    have hdiff_punct : DifferentiableOn ℂ (mkInv φ) (W \ {0}) := by
      have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) (W \ {0}) :=
        differentiableOn_inv.mono fun _ hw ↦ hw.2
      have hraw : DifferentiableOn ℂ (fun w : ℂ ↦ (φ (p + w⁻¹))⁻¹) (W \ {0}) :=
        (hd.comp ((differentiableOn_const p).add hinv) hbij_W.mapsTo).inv fun w hw h0 ↦ by
          have := hext.mapsTo (hbij_W.mapsTo hw)
          change φ (p + w⁻¹) = 0 at h0
          simp [mem_compl_iff, h0] at this
      exact hraw.congr fun _ hw ↦ ite_eq_right hw.2
    have hcont0 : ContinuousAt (mkInv φ) 0 := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have hraw := tendsto_inv₀_cobounded.comp
        ((tendsto_cobounded_of_tendsto_div_id (ofReal_ne_zero.mpr hc.ne') hlim).comp
          ((tendsto_const_add_cobounded p).comp tendsto_inv₀_nhdsNE_zero))
      have htend : Tendsto (mkInv φ) (𝓝[≠] 0) (nhds 0) :=
        hraw.congr' (eventually_nhdsWithin_of_forall fun _ (hw : _ ≠ 0) ↦ (ite_eq_right hw).symm)
      simpa [mkInv] using htend
    have hdiff : DifferentiableOn ℂ (mkInv φ) W :=
      (differentiableOn_compl_singleton_and_continuousAt_iff
        (hW_open.mem_nhds (mem_insert 0 _))).mp ⟨hdiff_punct, hcont0⟩
    have hbij_punct : BijOn (mkInv φ) (W \ {0}) (ball (0 : ℂ) 1 \ {0}) := by
      have hcomp := (bijOn_inv_compl_closedBall_ball_sdiff 1 one_pos).comp (hext.comp hbij_W)
      rw [inv_one] at hcomp; exact hcomp.congr fun _ hw ↦ (ite_eq_right hw.2).symm
    have hbij_all : BijOn (mkInv φ) W (ball (0 : ℂ) 1) :=
      ⟨fun w hw ↦ by rcases eq_or_ne w 0 with rfl | h0; · simp [mkInv]
                     · exact (hbij_punct.mapsTo ⟨hw, h0⟩).1,
       fun w₁ hw₁ w₂ hw₂ heq ↦ by
        rcases eq_or_ne w₁ 0 with rfl | h1 <;> rcases eq_or_ne w₂ 0 with rfl | h2
        · rfl
        · exact absurd (by simpa [mkInv] using heq.symm) (hbij_punct.mapsTo ⟨hw₂, h2⟩).2
        · exact absurd (by simpa [mkInv] using heq) (hbij_punct.mapsTo ⟨hw₁, h1⟩).2
        · exact hbij_punct.injOn ⟨hw₁, h1⟩ ⟨hw₂, h2⟩ heq,
       fun ζ hζ ↦ by rcases eq_or_ne ζ 0 with rfl | h0
                     · exact ⟨0, mem_insert 0 _, by simp [mkInv]⟩
                     · obtain ⟨w, hw, rfl⟩ := hbij_punct.surjOn ⟨hζ, h0⟩; exact ⟨w, hw.1, rfl⟩⟩
    exact ⟨hdiff, hbij_all.injOn, hbij_all.image_eq, by simp [mkInv]⟩
  obtain ⟨hg₁d, hg₁i, hg₁img, hg₁0⟩ := hmk_props h₁d h₁ext hc₁ h₁lim
  obtain ⟨hg₂d, hg₂i, hg₂img, hg₂0⟩ := hmk_props h₂d h₂ext hc₂ h₂lim
  obtain ⟨u, hu_eq⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    hW_open hg₁d hg₂d hg₁i hg₂i hg₁img hg₂img (mem_insert 0 _) hg₁0 hg₂0
  have hrel : ∀ z ∈ (closure D)ᶜ, φ₂ z = (u : ℂ)⁻¹ * φ₁ z := fun z hz ↦ by
    have h0 : (z - p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun h ↦ hz (h ▸ subset_closure hp))
    have h := hu_eq (mem_insert_of_mem 0 ⟨z, hz, rfl⟩)
    simp only [mkInv, h0, ↓reduceIte, inv_inv, add_sub_cancel] at h
    simpa [mul_inv, mul_comm] using congrArg Inv.inv h
  have hlim_rel : Tendsto (fun z ↦ φ₂ z / z) (cobounded ℂ) (nhds ((u : ℂ)⁻¹ * (c₁ : ℂ))) := by
    refine (h₁lim.const_mul (u : ℂ)⁻¹).congr' ?_
    obtain ⟨M_D, hM_D⟩ := hD.isBounded.subset_closedBall 0
    have hcl_bdd := closure_minimal hM_D isClosed_closedBall
    filter_upwards [eventually_mem_compl_closedBall M_D] with z hz
    rw [hrel z fun h ↦ hz (hcl_bdd h), mul_div_assoc]
  have huc : (c₂ : ℂ) = (u : ℂ)⁻¹ * (c₁ : ℂ) := tendsto_nhds_unique h₂lim hlim_rel
  have hc_eq : c₂ = c₁ := by
    have hnorm := congrArg norm huc
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hc₂,
      Circle.norm_coe u] using hnorm
  have hu_one : (u : ℂ) = 1 := by
    rw [hc_eq] at huc
    have hinv1 : (u : ℂ)⁻¹ = 1 := mul_right_cancel₀ (ofReal_ne_zero.mpr hc₁.ne')
      (huc.symm.trans (one_mul _).symm)
    simpa using congrArg Inv.inv hinv1
  have heq_ext : EqOn φ₁ φ₂ (closure D)ᶜ := fun z hz ↦ by
    rw [hrel z hz, hu_one, inv_one, one_mul]
  have hcl_ext : closure (closure D)ᶜ = Dᶜ := by
    rw [← hFH, ← TauCeti.jordanOutside_def, hD.isJordanCurve_frontier.closure_jordanOutside,
      hD.jordanInside_frontier]
  exact heq_ext.of_subset_closure h₁c h₂c (compl_subset_compl.mpr subset_closure) hcl_ext.ge

/-! ### Section 4: Canonical exterior conformal mapping and its inverse -/

/-- The canonical normalized exterior conformal mapping `φ : ℂ → ℂ` for a planar set `D`, chosen
as the unique normalized exterior conformal mapping when `TauCeti.IsJordanDomain D` and `id`
otherwise. -/
noncomputable def exteriorConformalMap (D : Set ℂ) : ℂ → ℂ :=
  @dite (ℂ → ℂ) (TauCeti.IsJordanDomain D) (Classical.propDecidable _)
    (fun hD ↦ (exists_normalizedExteriorConformal hD).choose) (fun _ ↦ id)

/-- Definitional unfolding of `Complex.exteriorConformalMap`. -/
theorem exteriorConformalMap_def (D : Set ℂ) :
    exteriorConformalMap D =
      @dite (ℂ → ℂ) (TauCeti.IsJordanDomain D) (Classical.propDecidable _)
        (fun hD ↦ (exists_normalizedExteriorConformal hD).choose) (fun _ ↦ id) := rfl

/-- The canonical exterior conformal map satisfies `IsNormalizedExteriorConformal` on every
planar Jordan domain. -/
theorem exteriorConformalMap_spec {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    IsNormalizedExteriorConformal D (exteriorConformalMap D) := by
  have hEq : exteriorConformalMap D = (exists_normalizedExteriorConformal hD).choose := by
    rw [exteriorConformalMap_def, dite_eq_left hD]
  rw [hEq]
  exact (exists_normalizedExteriorConformal hD).choose_spec

/-- Any normalized exterior conformal mapping on a Jordan domain agrees with
`Complex.exteriorConformalMap D` on `Dᶜ`. -/
theorem eqOn_exteriorConformalMap {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) {φ : ℂ → ℂ}
    (hφ : IsNormalizedExteriorConformal D φ) :
    EqOn φ (exteriorConformalMap D) Dᶜ :=
  unique_normalizedExteriorConformal hD hφ (exteriorConformalMap_spec hD)

/-- `Complex.exteriorConformalMap D` is holomorphic on `(closure D)ᶜ`. -/
theorem exteriorConformalMap_differentiableOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    DifferentiableOn ℂ (exteriorConformalMap D) (closure D)ᶜ :=
  (exteriorConformalMap_spec hD).1

/-- `Complex.exteriorConformalMap D` is continuous on `Dᶜ`. -/
theorem exteriorConformalMap_continuousOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ContinuousOn (exteriorConformalMap D) Dᶜ :=
  (exteriorConformalMap_spec hD).2.1

/-- `Complex.exteriorConformalMap D` maps `(closure D)ᶜ` bijectively onto `(closedBall 0 1)ᶜ`. -/
theorem exteriorConformalMap_bijOn_compl_closure {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalMap D) (closure D)ᶜ (closedBall (0 : ℂ) 1)ᶜ :=
  (exteriorConformalMap_spec hD).2.2.1

/-- `Complex.exteriorConformalMap D` maps `frontier D` bijectively onto `sphere 0 1`. -/
theorem exteriorConformalMap_bijOn_frontier {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalMap D) (frontier D) (sphere (0 : ℂ) 1) :=
  (exteriorConformalMap_spec hD).2.2.2.1

/-- `Complex.exteriorConformalMap D` maps `Dᶜ` bijectively onto `(ball 0 1)ᶜ`. -/
theorem exteriorConformalMap_bijOn_compl {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalMap D) Dᶜ (ball (0 : ℂ) 1)ᶜ := by
  rw [compl_eq_compl_closure_union_frontier hD.isOpen, compl_ball_eq_compl_closedBall_union_sphere]
  have h1 := exteriorConformalMap_bijOn_compl_closure hD
  have h2 := exteriorConformalMap_bijOn_frontier hD
  refine ⟨h1.mapsTo.union_union h2.mapsTo, fun x hx y hy heq ↦ ?_, h1.surjOn.union_union h2.surjOn⟩
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
  · exact h1.injOn hx1 hy1 heq
  · exact absurd (sphere_subset_closedBall (h2.mapsTo hy2)) (heq ▸ h1.mapsTo hx1)
  · exact absurd (sphere_subset_closedBall (h2.mapsTo hx2)) (heq.symm ▸ h1.mapsTo hy1)
  · exact h2.injOn hx2 hy2 heq

/-- Normalization at infinity: `exteriorConformalMap D z / z → c` for some real `c > 0`. -/
theorem exteriorConformalMap_tendsto_div_id {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun z ↦ exteriorConformalMap D z / z) (cobounded ℂ) (nhds (c : ℂ)) :=
  (exteriorConformalMap_spec hD).2.2.2.2

/-- The derivative of `Complex.exteriorConformalMap D` vanishes nowhere on `(closure D)ᶜ`. -/
theorem exteriorConformalMap_deriv_ne_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ (closure D)ᶜ) :
    deriv (exteriorConformalMap D) z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (exteriorConformalMap_differentiableOn hD)
    isClosed_closure.isOpen_compl (exteriorConformalMap_bijOn_compl_closure hD).injOn hz

/-- The canonical inverse exterior conformal mapping `ψ = (exteriorConformalMap D)⁻¹` on `Dᶜ`. -/
noncomputable def exteriorConformalInv (D : Set ℂ) : ℂ → ℂ :=
  Function.invFunOn (exteriorConformalMap D) Dᶜ

/-- Definitional unfolding of `Complex.exteriorConformalInv`. -/
theorem exteriorConformalInv_def (D : Set ℂ) :
    exteriorConformalInv D = Function.invFunOn (exteriorConformalMap D) Dᶜ := rfl

/-- Left-inverse identity: `exteriorConformalInv D (exteriorConformalMap D z) = z` for `z ∈ Dᶜ`. -/
theorem exteriorConformalInv_leftInvOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    LeftInvOn (exteriorConformalInv D) (exteriorConformalMap D) Dᶜ :=
  (exteriorConformalMap_bijOn_compl hD).injOn.leftInvOn_invFunOn

/-- Right-inverse identity: `exteriorConformalMap D (exteriorConformalInv D w) = w` for
`w ∈ (ball 0 1)ᶜ`. -/
theorem exteriorConformalInv_rightInvOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    RightInvOn (exteriorConformalInv D) (exteriorConformalMap D) (ball (0 : ℂ) 1)ᶜ :=
  (exteriorConformalMap_bijOn_compl hD).surjOn.rightInvOn_invFunOn

/-- `Complex.exteriorConformalInv D` maps `(ball 0 1)ᶜ` bijectively onto `Dᶜ`. -/
theorem exteriorConformalInv_bijOn_compl_ball {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalInv D) (ball (0 : ℂ) 1)ᶜ Dᶜ :=
  (exteriorConformalMap_bijOn_compl hD).symm
    ⟨exteriorConformalInv_rightInvOn hD, exteriorConformalInv_leftInvOn hD⟩

/-- `Complex.exteriorConformalInv D` maps `(closedBall 0 1)ᶜ` bijectively onto `(closure D)ᶜ`. -/
theorem exteriorConformalInv_bijOn_compl_closedBall {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalInv D) (closedBall (0 : ℂ) 1)ᶜ (closure D)ᶜ :=
  (exteriorConformalMap_bijOn_compl_closure hD).symm
    ⟨(exteriorConformalInv_rightInvOn hD).mono (compl_closedBall_subset_compl_ball 1),
      (exteriorConformalInv_leftInvOn hD).mono (compl_subset_compl.mpr subset_closure)⟩

/-- `Complex.exteriorConformalInv D` maps `sphere 0 1` bijectively onto `frontier D`. -/
theorem exteriorConformalInv_bijOn_sphere {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    BijOn (exteriorConformalInv D) (sphere (0 : ℂ) 1) (frontier D) :=
  (exteriorConformalMap_bijOn_frontier hD).symm
    ⟨(exteriorConformalInv_rightInvOn hD).mono (sphere_subset_compl_ball 1),
      (exteriorConformalInv_leftInvOn hD).mono fun _ hz ↦ by
        rw [frontier, hD.isOpen.interior_eq] at hz; exact hz.2⟩

/-- `Complex.exteriorConformalInv D` is holomorphic on `(closedBall 0 1)ᶜ`. -/
theorem exteriorConformalInv_differentiableOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    DifferentiableOn ℂ (exteriorConformalInv D) (closedBall (0 : ℂ) 1)ᶜ := by
  have hbij := exteriorConformalMap_bijOn_compl_closure hD
  have hinv := DifferentiableOn.invFunOn (exteriorConformalMap_differentiableOn hD)
    isClosed_closure.isOpen_compl hbij.injOn
  rw [hbij.image_eq] at hinv
  refine hinv.congr fun w hw ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
  rw [exteriorConformalInv_leftInvOn hD (compl_subset_compl.mpr subset_closure hz),
    hbij.injOn.leftInvOn_invFunOn hz]

/-- The derivative of `Complex.exteriorConformalInv D` vanishes nowhere on `(closedBall 0 1)ᶜ`. -/
theorem exteriorConformalInv_deriv_ne_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {w : ℂ} (hw : w ∈ (closedBall (0 : ℂ) 1)ᶜ) :
    deriv (exteriorConformalInv D) w ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (exteriorConformalInv_differentiableOn hD)
    isClosed_closedBall.isOpen_compl (exteriorConformalInv_bijOn_compl_closedBall hD).injOn hw

/-- `Complex.exteriorConformalInv D` is continuous on `(ball 0 1)ᶜ`. -/
theorem exteriorConformalInv_continuousOn {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ContinuousOn (exteriorConformalInv D) (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨φ₀, ψ, hφ₀, hψc, hleft, hright⟩ := exists_normalizedExteriorConformal_pair hD
  have hφ_eq := eqOn_exteriorConformalMap hD hφ₀
  refine hψc.congr fun w hw ↦ ?_
  obtain ⟨z, hz, hzw⟩ := (exteriorConformalMap_bijOn_compl hD).surjOn hw
  have hψw : ψ w ∈ Dᶜ := by
    rw [show ψ w = z by rw [← (hφ_eq hz).trans hzw]; exact hright hz]; exact hz
  have h1 : exteriorConformalMap D (ψ w) = w := (hφ_eq hψw).symm.trans (hleft hw)
  calc exteriorConformalInv D w
      = exteriorConformalInv D (exteriorConformalMap D (ψ w)) := congrArg _ h1.symm
    _ = ψ w := exteriorConformalInv_leftInvOn hD hψw

/-- The exterior conformal homeomorphism `Dᶜ ≃ₜ (ball 0 1)ᶜ` induced by
`Complex.exteriorConformalMap D` and `Complex.exteriorConformalInv D`. -/
noncomputable def exteriorConformalHomeomorph {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    (Dᶜ : Set ℂ) ≃ₜ ((ball (0 : ℂ) 1)ᶜ : Set ℂ) where
  toFun z := ⟨exteriorConformalMap D z.val, (exteriorConformalMap_bijOn_compl hD).mapsTo z.property⟩
  invFun w := ⟨exteriorConformalInv D w.val,
      (exteriorConformalInv_bijOn_compl_ball hD).mapsTo w.property⟩
  left_inv z := Subtype.ext (exteriorConformalInv_leftInvOn hD z.property)
  right_inv w := Subtype.ext (exteriorConformalInv_rightInvOn hD w.property)
  continuous_toFun :=
    (exteriorConformalMap_continuousOn hD).mapsToRestrict
      (exteriorConformalMap_bijOn_compl hD).mapsTo
  continuous_invFun :=
    (exteriorConformalInv_continuousOn hD).mapsToRestrict
      (exteriorConformalInv_bijOn_compl_ball hD).mapsTo

/-- Evaluation of `Complex.exteriorConformalHomeomorph` in `ℂ`. -/
@[simp, grind =]
theorem exteriorConformalHomeomorph_apply {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    (z : (Dᶜ : Set ℂ)) :
    ((exteriorConformalHomeomorph hD z : ((ball (0 : ℂ) 1)ᶜ : Set ℂ)) : ℂ) =
      exteriorConformalMap D z := rfl

/-- Evaluation of the inverse of `Complex.exteriorConformalHomeomorph` in `ℂ`. -/
@[simp, grind =]
theorem exteriorConformalHomeomorph_symm_apply {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    (w : ((ball (0 : ℂ) 1)ᶜ : Set ℂ)) :
    (((exteriorConformalHomeomorph hD).symm w : (Dᶜ : Set ℂ)) : ℂ) =
      exteriorConformalInv D w := rfl

/-- Normalization at infinity of the inverse exterior conformal map:
`exteriorConformalInv D w / w → a` for some real `a > 0`. -/
theorem exteriorConformalInv_tendsto_div_id {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun w ↦ exteriorConformalInv D w / w) (cobounded ℂ) (nhds (a : ℂ)) := by
  obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD
  have hψ_cb : Tendsto (exteriorConformalInv D) (cobounded ℂ) (cobounded ℂ) := by
    rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
    intro R _
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right hD.isOpen.isClosed_compl)
      |>.exists_bound_of_continuousOn
        ((exteriorConformalMap_continuousOn hD).mono inter_subset_right)
    filter_upwards [eventually_mem_compl_closedBall (max M 1)] with w hw
    have hw_gt : max M 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
    have hw_ballc : w ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (le_max_right M 1).trans hw_gt.le
    by_contra hlt; push Not at hlt
    have hleM := hM (exteriorConformalInv D w)
      ⟨mem_closedBall_zero_iff.mpr hlt.le,
        (exteriorConformalInv_bijOn_compl_ball hD).mapsTo hw_ballc⟩
    rw [exteriorConformalInv_rightInvOn hD hw_ballc] at hleM; linarith [le_max_left M 1]
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  have hcomp := (continuousAt_inv₀ (ofReal_ne_zero.mpr hc.ne')).tendsto.comp (hlim.comp hψ_cb)
  rw [← ofReal_inv] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_mem_compl_closedBall 1] with w hw
  change (exteriorConformalMap D (exteriorConformalInv D w) / exteriorConformalInv D w)⁻¹ =
    exteriorConformalInv D w / w
  rw [exteriorConformalInv_rightInvOn hD (compl_closedBall_subset_compl_ball 1 hw), inv_div]

/-- **Exterior maximum modulus principle on the complement of a Jordan domain.**
If `D` is a planar Jordan domain and `f : ℂ → ℂ` is continuous on `Dᶜ`, holomorphic on
`(closure D)ᶜ`, bounded near infinity, and satisfies `‖f z‖ ≤ M` for all `z ∈ frontier D`, then
`‖f z‖ ≤ M` for all `z ∈ Dᶜ`. -/
theorem norm_le_of_forall_frontier_norm_le_exterior {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {f : ℂ → ℂ} {M : ℝ} (hc : ContinuousOn f Dᶜ) (hd : DifferentiableOn ℂ f (closure D)ᶜ)
    (hb : IsBoundedUnder (· ≤ ·) (cobounded ℂ) fun z ↦ ‖f z‖)
    (hM : ∀ z ∈ frontier D, ‖f z‖ ≤ M) :
    ∀ z ∈ Dᶜ, ‖f z‖ ≤ M := by
  let ψ := exteriorConformalInv D
  obtain ⟨a, ha, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hD
  have hψ_cb := tendsto_cobounded_of_tendsto_div_id (ofReal_ne_zero.mpr ha.ne') hψ_lim
  obtain ⟨B, hB⟩ := hb
  have hbound := norm_le_of_forall_sphere_norm_le_exterior (f := fun w ↦ f (ψ w)) one_pos
    (hc.comp (exteriorConformalInv_continuousOn hD)
      (exteriorConformalInv_bijOn_compl_ball hD).mapsTo)
    (hd.comp (exteriorConformalInv_differentiableOn hD)
      (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo)
    ⟨B, hψ_cb.eventually hB⟩
    fun ζ hζ ↦ hM (ψ ζ) ((exteriorConformalInv_bijOn_sphere hD).mapsTo hζ)
  intro z hz
  have hnorm_ge : 1 ≤ ‖exteriorConformalMap D z‖ := by
    simpa [mem_compl_iff, mem_ball_zero_iff] using (exteriorConformalMap_bijOn_compl hD).mapsTo hz
  simpa [ψ, exteriorConformalInv_leftInvOn hD hz] using
    hbound (exteriorConformalMap D z) hnorm_ge

/-! ### Section 5: Exterior boundary univalence lemma -/

private lemma exp_mul_I_mem_sphere' (t : ℝ) : Complex.exp ((t : ℂ) * I) ∈ sphere (0 : ℂ) 1 := by
  simp [Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_pi_mul_I_eq_exp_pi_mul_I' :
    Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = Complex.exp ((Real.pi : ℂ) * I) := by
  rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma image_exp_mul_I_uIcc_eq_sphere :
    (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) '' Set.uIcc (-Real.pi) Real.pi = sphere (0 : ℂ) 1 := by
  ext z
  simp only [Set.mem_image, Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    Set.mem_Icc, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, -, rfl⟩; exact Complex.norm_exp_ofReal_mul_I t
  · intro hz
    exact ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z⟩

private lemma injOn_exp_mul_I_Ico :
    InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) (Set.Ico (-Real.pi) Real.pi) := by
  intro s hs t ht heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : s = t + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    have hrhs : ((t : ℂ) * I + (k : ℂ) * (2 * (Real.pi : ℂ) * I)).im =
        t + (k : ℝ) * (2 * Real.pi) := by
      rw [show (t : ℂ) * I + (k : ℂ) * (2 * (Real.pi : ℂ) * I) =
          (((t + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I by push_cast; ring]; simp
    rw [hrhs] at h; simpa using h
  have hk0 : k = 0 := by
    have h1 : k < 1 := by
      have : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hs.2, ht.1]
      exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
    have h2 : -1 < k := by
      have : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hs.1, ht.2]
      exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
    omega
  subst hk0; simpa using him

/-- Under `InjOn f (sphere 0 1)` and continuity on `sphere 0 1`, `f '' sphere 0 1` is a Jordan
curve. -/
theorem isJordanCurve_image_sphere_of_injOn {f : ℂ → ℂ} (hc : ContinuousOn f (sphere (0 : ℂ) 1))
    (hinj : InjOn f (sphere (0 : ℂ) 1)) :
    TauCeti.IsJordanCurve (f '' sphere (0 : ℂ) 1) :=
  (TauCeti.isJordanCurve_sphere 0 one_pos).image hc hinj

/-- Under `InjOn f (sphere 0 1)` and continuity on `sphere 0 1`, the bounded inside
`TauCeti.filledHull (f '' sphere 0 1) \ (f '' sphere 0 1)` is a planar Jordan domain. -/
theorem isJordanDomain_inside_image_sphere_of_injOn {f : ℂ → ℂ}
    (hc : ContinuousOn f (sphere (0 : ℂ) 1)) (hinj : InjOn f (sphere (0 : ℂ) 1)) :
    TauCeti.IsJordanDomain
      (TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1)) :=
  (isJordanCurve_image_sphere_of_injOn hc hinj).isJordanDomain_filledHull_sdiff

private lemma unitCircleWindingNumber_eq_one_and_zero_of_injOn {f : ℂ → ℂ} {p : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi)
    (hinj : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1) :
    (∀ w ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1),
      unitCircleWindingNumber f w = 1) ∧
    (∀ w ∈ (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ,
      unitCircleWindingNumber f w = 0) := by
  let γ : ℝ → ℂ := fun t ↦ f (Complex.exp ((t : ℂ) * I))
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hac := hγ.absolutelyContinuousOnInterval
  have hclosed : γ (-Real.pi) = γ Real.pi := congrArg f exp_neg_pi_mul_I_eq_exp_pi_mul_I'
  have htrace : γ '' Set.uIcc (-Real.pi) Real.pi = f '' sphere (0 : ℂ) 1 := by
    rw [show γ = f ∘ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) from rfl, Set.image_comp,
      image_exp_mul_I_uIcc_eq_sphere]
  have hγ_inj : InjOn γ (Set.Ico (-Real.pi) Real.pi) := fun s hs t ht heq ↦
    injOn_exp_mul_I_Ico hs ht (hinj (exp_mul_I_mem_sphere' s) (exp_mul_I_mem_sphere' t) heq)
  have hout : ∀ w ∈ (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ,
      unitCircleWindingNumber f w = 0 := fun w hw ↦ by
    rw [unitCircleWindingNumber_def]
    exact hac.windingNumber_eq_zero_of_notMem_filledHull hclosed (htrace.symm ▸ hw)
  have hp_in : p ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1) :=
    ⟨by by_contra hnot; exact one_ne_zero (hwind_p ▸ hout p hnot), hp⟩
  have hsign : TauCeti.Contour.jordanSign γ (-Real.pi) Real.pi = 1 := by
    have h1 := hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hγ_inj
      (htrace.symm ▸ hp_in)
    rw [← unitCircleWindingNumber_def, hwind_p] at h1
    exact Int.cast_inj.mp (by simpa using h1.symm :
      ((TauCeti.Contour.jordanSign γ (-Real.pi) Real.pi : ℤ) : ℂ) = (1 : ℤ))
  refine ⟨fun w hw ↦ ?_, hout⟩
  rw [unitCircleWindingNumber_def]
  have h1 := hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hγ_inj
    (htrace.symm ▸ hw)
  rwa [hsign, Int.cast_one] at h1

private lemma analyticOnNhd_inverted_sub {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M) (w : ℂ) :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦ if ζ = 0 then a else ζ * (f ζ⁻¹ - w)) (closedBall (0 : ℂ) 1) := by
  let g : ℂ → ℂ := fun ζ ↦ if ζ = 0 then a else ζ * (f ζ⁻¹ - w)
  have hopen_exists : ∃ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableOn ℂ f (closedBall (0 : ℂ) r)ᶜ := by
    obtain ⟨δ, hδ, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
      (isOpen_analyticAt ℂ f) fun z hz ↦ hf z (sphere_subset_compl_ball 1 hz)
    let r : ℝ := max (1 / 2) (1 - δ / 2)
    refine ⟨r, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩,
      fun z hz ↦ ?_⟩
    have hz_gt : r < ‖z‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
    by_cases hge : 1 ≤ ‖z‖
    · exact (hf z (by simpa [mem_compl_iff, mem_ball_zero_iff] using hge)).differentiableAt
        |>.differentiableWithinAt
    · push Not at hge
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hz_gt; linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)]
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let ζ : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hdist : dist z ζ < δ := by
        rw [dist_eq_norm, show z - ζ = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z by dsimp [ζ]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith [one_lt_inv_iff₀.mpr ⟨hnz, hge⟩]),
          show -(1 - ‖z‖⁻¹) * ‖z‖ = 1 - ‖z‖ by field_simp [hnz.ne']; ring]
        linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
      exact (hthick (Metric.mem_thickening_iff.mpr
        ⟨ζ, by simp [ζ, inv_mul_cancel₀ hnz.ne'], hdist⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hf_diff⟩ := hopen_exists
  have hr_inv_gt : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos, hr_lt⟩
  have hg_diff_punct : DifferentiableOn ℂ g (ball (0 : ℂ) r⁻¹ \ {0}) := by
    have hinv : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ⁻¹) (ball (0 : ℂ) r⁻¹ \ {0}) :=
      differentiableOn_inv.mono fun _ hζ ↦ hζ.2
    exact (differentiableOn_id.mul ((hf_diff.comp hinv
      fun _ hζ ↦ (inv_mem_compl_closedBall_iff hr_pos hζ.2).mpr hζ.1).sub
        (differentiableOn_const w))).congr fun _ hζ ↦ ite_eq_right hζ.2
  have hg_cont0 : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    obtain ⟨M, hM⟩ := hO
    have hlim_sub : Tendsto (fun z : ℂ ↦ (f z - a * z - w) / z) (cobounded ℂ) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun z : ℂ ↦ (M + ‖w‖) / ‖z‖) (cobounded ℂ) (nhds 0) := by
        have h1 : Tendsto (fun z : ℂ ↦ (M + ‖w‖) * ‖z‖⁻¹) (cobounded ℂ) (nhds ((M + ‖w‖) * 0)) :=
          (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul (M + ‖w‖)
        rw [mul_zero] at h1
        exact h1.congr fun z ↦ by simp [div_eq_mul_inv]
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [hM, eventually_ne_zero_cobounded] with z hzM _
      rw [Real.norm_eq_abs, abs_norm, norm_div]
      exact div_le_div_of_nonneg_right
        ((norm_sub_le (f z - a * z) w).trans (add_le_add_left hzM ‖w‖)) (norm_nonneg z)
    have hlim : Tendsto (fun z : ℂ ↦ (f z - w) / z) (cobounded ℂ) (nhds a) := by
      have h1 := hlim_sub.add_const a; rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ne_zero_cobounded] with z hz0; field_simp [hz0]; ring
    simpa [g] using (hlim.comp tendsto_inv₀_nhdsNE_zero).congr'
      (eventually_nhdsWithin_of_forall fun ζ (hζ : ζ ≠ 0) ↦ by
        simp [hζ, div_inv_eq_mul, mul_comm])
  have hg_diff_ball : DifferentiableOn ℂ g (ball (0 : ℂ) r⁻¹) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hr_pos)))).mp ⟨hg_diff_punct, hg_cont0⟩
  exact fun _ hζ ↦ hg_diff_ball.analyticAt
    (isOpen_ball.mem_nhds (closedBall_subset_ball hr_inv_gt hζ))

private lemma finsum_analyticOrderNatAt_inverted_eq_one_sub_winding {f : ℂ → ℂ} {a w : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M)
    (hw : w ∉ f '' sphere (0 : ℂ) 1) :
    ((∑ᶠ ζ ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (fun u : ℂ ↦ if u = 0 then a else u * (f u⁻¹ - w)) ζ : ℕ) : ℂ) =
      1 - unitCircleWindingNumber f w := by
  let g : ℂ → ℂ := fun u ↦ if u = 0 then a else u * (f u⁻¹ - w)
  have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := analyticOnNhd_inverted_sub hf hO w
  have h0_off : (0 : ℂ) ∉ g '' sphere (0 : ℂ) 1 := by
    rintro ⟨ζ, hζ, h0⟩
    have hζ0 : ζ ≠ 0 := fun hz0 ↦ by
      have := mem_sphere_zero_iff_norm.mp hζ; rw [hz0, norm_zero] at this; norm_num at this
    simp only [g, ite_eq_right hζ0, mul_eq_zero, hζ0, false_or, sub_eq_zero] at h0
    exact hw ⟨ζ⁻¹, by rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hζ,
      inv_one], h0⟩
  have harg := unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hg h0_off
  simp only [sub_zero] at harg
  rw [← harg]
  have hγ_g := isPiecewiseC1On_comp_exp_mul_I (hg.mono sphere_subset_closedBall) (-Real.pi) Real.pi
  have hγ_f := isPiecewiseC1On_comp_exp_mul_I (hf.mono (sphere_subset_compl_ball 1))
    (-Real.pi) Real.pi
  rw [unitCircleWindingNumber_eq_integral hγ_g h0_off, unitCircleWindingNumber_eq_integral hγ_f hw]
  let e : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  have he_ne : ∀ t : ℝ, e t ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have he_inv : ∀ t : ℝ, (e t)⁻¹ = e (-t) := fun _ ↦ by simp [e, Complex.exp_neg]
  have hderiv_e : ∀ t : ℝ, HasDerivAt e (I * e t) t := fun t ↦ by
    simpa [e, mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
  have hderiv_f : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ f (e s)) (deriv f (e t) * (I * e t)) t := fun t ↦ by
    have hft := (hf (e t) (sphere_subset_compl_ball 1 (exp_mul_I_mem_sphere' t))).differentiableAt
      |>.hasDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hft.scomp t (hderiv_e t)
  have hderiv_f_neg : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ f (e (-s))) (-(deriv f (e (-t)) * (I * e (-t)))) t := fun t ↦ by
    simpa [Function.comp_def, neg_smul, one_smul] using (hderiv_f (-t)).scomp t (hasDerivAt_neg t)
  have hg_eq : (fun t : ℝ ↦ g (e t)) = fun t : ℝ ↦ e t * (f (e (-t)) - w) := funext fun t ↦ by
    simp [g, he_ne t, he_inv t]
  have hlogderiv_g : ∀ t : ℝ,
      (g (e t) - 0)⁻¹ * deriv (fun s : ℝ ↦ g (e s)) t =
        I - (f (e (-t)) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) (-t) := fun t ↦ by
    have hfw : f (e (-t)) - w ≠ 0 := sub_ne_zero.mpr fun h ↦
      hw ⟨e (-t), exp_mul_I_mem_sphere' (-t), h⟩
    have hdg : deriv (fun s : ℝ ↦ g (e s)) t =
        (I * e t) * (f (e (-t)) - w) + e t * (-(deriv f (e (-t)) * (I * e (-t)))) := by
      rw [hg_eq]; exact ((hderiv_e t).mul ((hderiv_f_neg t).sub_const w)).deriv
    rw [sub_zero, congrFun hg_eq t, hdg, (hderiv_f (-t)).deriv]
    field_simp [he_ne t, hfw]; ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hlogderiv_g t]
  have hint_f_neg : IntervalIntegrable
      (fun t : ℝ ↦ (f (e (-t)) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) (-t)) MeasureTheory.volume
      (-Real.pi) Real.pi := by
    have hcont : Continuous fun t : ℝ ↦ (f (e (-t)) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) (-t) := by
      have heq_fn : (fun t : ℝ ↦ (f (e (-t)) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) (-t)) =
          fun t : ℝ ↦ (f (e (-t)) - w)⁻¹ * (deriv f (e (-t)) * (I * e (-t))) :=
        funext fun t ↦ by rw [(hderiv_f (-t)).deriv]
      rw [heq_fn]
      have hf_cont : Continuous fun t : ℝ ↦ f (e (-t)) :=
        hf.continuousOn.comp_continuous (by fun_prop) fun t ↦
          sphere_subset_compl_ball 1 (exp_mul_I_mem_sphere' (-t))
      have hdf_cont : Continuous fun t : ℝ ↦ deriv f (e (-t)) :=
        hf.deriv.continuousOn.comp_continuous (by fun_prop) fun t ↦
          sphere_subset_compl_ball 1 (exp_mul_I_mem_sphere' (-t))
      exact (hf_cont.sub continuous_const).inv₀ (fun t ↦ sub_ne_zero.mpr fun h ↦
        hw ⟨e (-t), exp_mul_I_mem_sphere' (-t), h⟩) |>.mul (hdf_cont.mul (by fun_prop))
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_f_neg,
    intervalIntegral.integral_const,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, Complex.real_smul,
    show ∫ t in (-Real.pi)..Real.pi, (f (e (-t)) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) (-t) =
      ∫ t in (-Real.pi)..Real.pi, (f (e t) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) t by
        simpa [neg_neg] using
          (intervalIntegral.integral_comp_neg
            (f := fun u : ℝ ↦ (f (e u) - w)⁻¹ * deriv (fun s : ℝ ↦ f (e s)) u)
            (a := -Real.pi) (b := Real.pi)),
    mul_sub, show (2 * (Real.pi : ℂ) * I)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) * I) = 1 by
      push_cast; exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

private lemma exterior_preimage_count {f : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hinj_sph : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1)
    (ha : a ≠ 0) (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M) :
    (∀ w ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1),
      w ∉ f '' (closedBall (0 : ℂ) 1)ᶜ) ∧
    (∀ w ∈ (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ,
      ∃! z ∈ (closedBall (0 : ℂ) 1)ᶜ, f z = w) ∧
    Disjoint (f '' (closedBall (0 : ℂ) 1)ᶜ) (f '' sphere (0 : ℂ) 1) := by
  have hγ_f := isPiecewiseC1On_comp_exp_mul_I (hf.mono (sphere_subset_compl_ball 1))
    (-Real.pi) Real.pi
  obtain ⟨hwind_in, hwind_out⟩ :=
    unitCircleWindingNumber_eq_one_and_zero_of_injOn hγ_f hinj_sph hp hwind_p
  have hno_in : ∀ w ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) \ (f '' sphere (0 : ℂ) 1),
      w ∉ f '' (closedBall (0 : ℂ) 1)ᶜ := by
    rintro w hw ⟨z, hz, rfl⟩
    let g : ℂ → ℂ := fun u ↦ if u = 0 then a else u * (f u⁻¹ - f z)
    have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := analyticOnNhd_inverted_sub hf hO (f z)
    have hsum0 : (∑ᶠ ζ ∈ ball (0 : ℂ) 1, analyticOrderNatAt g ζ) = 0 := by
      have hc := finsum_analyticOrderNatAt_inverted_eq_one_sub_winding hf hO hw.2
      rw [hwind_in (f z) hw, sub_self] at hc; exact_mod_cast hc
    have hz_ne : z ≠ 0 := fun h0 ↦ hz (h0 ▸ mem_closedBall_self zero_le_one)
    have hzinv_ball : z⁻¹ ∈ ball (0 : ℂ) 1 := by
      simpa [inv_one] using (bijOn_inv_compl_closedBall_ball_sdiff 1 one_pos).mapsTo hz |>.1
    have := (hg.finsum_analyticOrderNatAt_ball_eq_zero_iff
      ⟨0, mem_closedBall_self zero_le_one, by simpa [g] using ha⟩).mp hsum0 z⁻¹ hzinv_ball
    simp [g, inv_ne_zero hz_ne] at this
  have hex_uniq_out : ∀ w ∈ (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ,
      ∃! z ∈ (closedBall (0 : ℂ) 1)ᶜ, f z = w := by
    intro w hw
    have hw_off : w ∉ f '' sphere (0 : ℂ) 1 := fun h ↦ hw (TauCeti.subset_filledHull h)
    let g : ℂ → ℂ := fun u ↦ if u = 0 then a else u * (f u⁻¹ - w)
    have hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := analyticOnNhd_inverted_sub hf hO w
    have hsum1 : (∑ᶠ ζ ∈ ball (0 : ℂ) 1, analyticOrderNatAt g ζ) = 1 := by
      have hc := finsum_analyticOrderNatAt_inverted_eq_one_sub_winding hf hO hw_off
      rw [hwind_out w hw, sub_zero] at hc; exact_mod_cast hc
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have hg0 : g 0 ≠ 0 := by simpa [g] using ha
    obtain ⟨S, hS_iff, hS_sum⟩ := hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum h0_mem hg0
    rw [hS_sum] at hsum1
    have hord_pos : ∀ ζ ∈ S, 1 ≤ analyticOrderNatAt g ζ := fun ζ hζ ↦ by
      obtain ⟨hζb, hgζ⟩ := (hS_iff ζ).mp hζ
      have htop : analyticOrderAt g ζ ≠ ⊤ :=
        hg.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall (0 : ℂ) 1).isPreconnected
          h0_mem (ball_subset_closedBall hζb)
          (by simp [(hg 0 h0_mem).analyticOrderAt_eq_zero.mpr hg0])
      exact Nat.pos_of_ne_zero (by
        simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop,
          (hg ζ (ball_subset_closedBall hζb)).analyticOrderAt_eq_zero, hgζ])
    have hS_card : S.card = 1 := by
      have hge : S.card ≤ ∑ ζ ∈ S, analyticOrderNatAt g ζ := by
        simpa using Finset.sum_le_sum (s := S) fun ζ hζ ↦ hord_pos ζ hζ
      have hne : S.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum1; omega
      have := Finset.one_le_card.mpr hne; omega
    obtain ⟨ζ, hS_eq⟩ := Finset.card_eq_one.mp hS_card
    obtain ⟨hζb, hgζ⟩ := (hS_iff ζ).mp (hS_eq ▸ Finset.mem_singleton_self ζ)
    have hζ0 : ζ ≠ 0 := fun h0 ↦ hg0 (h0 ▸ hgζ)
    simp only [g, ite_eq_right hζ0, mul_eq_zero, hζ0, false_or, sub_eq_zero] at hgζ
    refine ⟨ζ⁻¹, ⟨(inv_mem_compl_closedBall_iff one_pos hζ0).mpr (by simpa [inv_one] using hζb),
      hgζ⟩, ?_⟩
    rintro z ⟨hz_ext, hfz'⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hz_ext (h0 ▸ mem_closedBall_self zero_le_one)
    have hzinv_ball : z⁻¹ ∈ ball (0 : ℂ) 1 := by
      simpa [inv_one] using (inv_mem_compl_closedBall_iff one_pos (inv_ne_zero hz0)).mp
        (by rwa [inv_inv])
    have hzinv_S : z⁻¹ ∈ S := (hS_iff z⁻¹).mpr ⟨hzinv_ball, by simp [g, inv_ne_zero hz0, hfz']⟩
    rw [hS_eq, Finset.mem_singleton] at hzinv_S; rw [← hzinv_S, inv_inv]
  have hdisj : Disjoint (f '' (closedBall (0 : ℂ) 1)ᶜ) (f '' sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]
    rintro w ⟨z₀, hz₀, rfl⟩ hw_sph
    have hf_ext := hf.mono (compl_closedBall_subset_compl_ball 1)
    have hconn : IsPreconnected ((closedBall (0 : ℂ) 1)ᶜ : Set ℂ) := by
      rw [← TauCeti.jordanOutside_sphere 0 zero_le_one]
      exact (TauCeti.isJordanCurve_sphere 0 one_pos).isConnected_jordanOutside.isPreconnected
    have hnc : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀ := fun hconst ↦ by
      have heq := hf_ext.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz₀ hconst
      obtain ⟨M, hM⟩ := hO
      have hcb : ∀ᶠ z in cobounded ℂ, ‖a * z‖ ≤ M + ‖f z₀‖ := by
        filter_upwards [hM, eventually_mem_compl_closedBall 1] with z hzM hz1
        have htri : ‖a * z‖ ≤ ‖f z‖ + ‖f z - a * z‖ := by
          simpa [sub_sub_cancel] using norm_sub_le (f z) (f z - a * z)
        have hfz : ‖f z‖ = ‖f z₀‖ := congrArg norm (heq hz1)
        linarith
      obtain ⟨z, hz1, hz2⟩ :=
        (hcb.and (eventually_le_norm_cobounded ((M + ‖f z₀‖ + 1) / ‖a‖))).exists
      rw [norm_mul] at hz1
      linarith [(div_le_iff₀' (norm_pos_iff.mpr ha)).mp hz2]
    have himg_nhds : f '' (closedBall (0 : ℂ) 1)ᶜ ∈ 𝓝 (f z₀) :=
      ((hf_ext z₀ hz₀).eventually_constant_or_nhds_le_map_nhds.resolve_left hnc)
        (Filter.image_mem_map (isClosed_closedBall.isOpen_compl.mem_nhds hz₀))
    have hC := isJordanCurve_image_sphere_of_injOn
      (hf.continuousOn.mono (sphere_subset_compl_ball 1)) hinj_sph
    have hmem_cl : f z₀ ∈ closure (TauCeti.jordanInside (f '' sphere (0 : ℂ) 1)) := by
      rw [hC.closure_jordanInside]; exact TauCeti.subset_filledHull hw_sph
    obtain ⟨w', hw'_img, hw'_in⟩ := (mem_closure_iff_nhds.mp hmem_cl) _ himg_nhds
    rw [TauCeti.jordanInside_def] at hw'_in
    exact hno_in w' hw'_in hw'_img
  exact ⟨hno_in, hex_uniq_out, hdisj⟩

/-- **Exterior boundary univalence lemma (image identification):** if `f` is analytic on
`(ball 0 1)ᶜ`, injective on `sphere 0 1` with winding number `1` at some point off
`f '' sphere 0 1`, and satisfies `f z = a * z + O(1)` as `z → ∞` with `a ≠ 0`, then
`f '' (closedBall 0 1)ᶜ = (TauCeti.filledHull (f '' sphere 0 1))ᶜ`. -/
theorem image_compl_closedBall_eq_compl_filledHull {f : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hinj_sph : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1)
    (ha : a ≠ 0) (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M) :
    f '' (closedBall (0 : ℂ) 1)ᶜ = (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ := by
  obtain ⟨hno_in, hex_out, hdisj⟩ := exterior_preimage_count hf hinj_sph hp hwind_p ha hO
  ext w
  refine ⟨fun hw_img hw_hull ↦ ?_, fun hw_out ↦ ?_⟩
  · by_cases hw_sph : w ∈ f '' sphere (0 : ℂ) 1
    · exact Set.disjoint_left.mp hdisj hw_img hw_sph
    · exact hno_in w ⟨hw_hull, hw_sph⟩ hw_img
  · obtain ⟨z, ⟨hz, hfz⟩, -⟩ := hex_out w hw_out; exact ⟨z, hz, hfz⟩

/-- **Exterior boundary univalence lemma (bijectivity onto the unbounded component):**
under the hypotheses of `image_compl_closedBall_eq_compl_filledHull`, `f` maps
`(closedBall 0 1)ᶜ` bijectively onto `(TauCeti.filledHull (f '' sphere 0 1))ᶜ`. -/
theorem bijOn_compl_closedBall_compl_filledHull {f : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hinj_sph : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1)
    (ha : a ≠ 0) (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M) :
    BijOn f (closedBall (0 : ℂ) 1)ᶜ (TauCeti.filledHull (f '' sphere (0 : ℂ) 1))ᶜ := by
  obtain ⟨-, hex_out, -⟩ := exterior_preimage_count hf hinj_sph hp hwind_p ha hO
  have himg := image_compl_closedBall_eq_compl_filledHull hf hinj_sph hp hwind_p ha hO
  refine ⟨fun _ hz ↦ himg ▸ mem_image_of_mem f hz, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨_, _, huniq⟩ := hex_out (f z₁) (himg ▸ mem_image_of_mem f hz₁)
    exact (huniq z₁ ⟨hz₁, rfl⟩).trans (huniq z₂ ⟨hz₂, heq.symm⟩).symm
  · obtain ⟨z, ⟨hz, hfz⟩, -⟩ := hex_out w hw; exact ⟨z, hz, hfz⟩

/-- **Exterior boundary univalence lemma (injectivity on `𝔻ᶜ`):** if `f` is analytic on
`(ball 0 1)ᶜ`, injective on `sphere 0 1` with winding number `1` at some point off
`f '' sphere 0 1`, and satisfies `f z = a * z + O(1)` as `z → ∞` with `a ≠ 0`, then `f` is
injective on `(ball 0 1)ᶜ`. -/
theorem injOn_compl_ball_of_unitCircleWindingNumber_eq_one {f : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hinj_sph : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1)
    (ha : a ≠ 0) (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M) :
    InjOn f (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨-, -, hdisj⟩ := exterior_preimage_count hf hinj_sph hp hwind_p ha hO
  have hbij := bijOn_compl_closedBall_compl_filledHull hf hinj_sph hp hwind_p ha hO
  rw [compl_ball_eq_compl_closedBall_union_sphere]
  intro z₁ hz₁ z₂ hz₂ heq
  rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2
  · exact hbij.injOn h1 h2 heq
  · exact absurd (heq ▸ mem_image_of_mem f h2) (Set.disjoint_left.mp hdisj (mem_image_of_mem f h1))
  · exact absurd (heq.symm ▸ mem_image_of_mem f h1)
      (Set.disjoint_left.mp hdisj (mem_image_of_mem f h2))
  · exact hinj_sph h1 h2 heq

/-- Under the hypotheses of the exterior boundary univalence lemma, `deriv f z ≠ 0` for every
`z ∈ (closedBall 0 1)ᶜ`. -/
theorem deriv_ne_zero_of_unitCircleWindingNumber_eq_one {f : ℂ → ℂ} {a p : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)ᶜ)
    (hinj_sph : InjOn f (sphere (0 : ℂ) 1))
    (hp : p ∉ f '' sphere (0 : ℂ) 1) (hwind_p : unitCircleWindingNumber f p = 1)
    (ha : a ≠ 0) (hO : ∃ M : ℝ, ∀ᶠ z in cobounded ℂ, ‖f z - a * z‖ ≤ M)
    {z : ℂ} (hz : z ∈ (closedBall (0 : ℂ) 1)ᶜ) :
    deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn (hf.mono (compl_closedBall_subset_compl_ball 1)).differentiableOn
    isClosed_closedBall.isOpen_compl
    (bijOn_compl_closedBall_compl_filledHull hf hinj_sph hp hwind_p ha hO).injOn hz

/-! ### Section 6: Positive orientation (winding number `+1`) of exterior conformal maps -/

/-- For any planar Jordan domain `D`, any `p ∈ D`, and any radius `r > 1`, the level curve
`z ↦ exteriorConformalInv D (r * z)` on the unit circle has winding number `+1` about `p`. -/
theorem unitCircleWindingNumber_exteriorConformalInv_mul {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {p : ℂ} (hp : p ∈ D) {r : ℝ} (hr : 1 < r) :
    unitCircleWindingNumber (fun z ↦ exteriorConformalInv D ((r : ℂ) * z)) p = 1 := by
  let ψ := exteriorConformalInv D
  obtain ⟨a, ha, hψ_lim⟩ := exteriorConformalInv_tendsto_div_id hD
  have hψ_diff := exteriorConformalInv_differentiableOn hD
  have hψ_bij := exteriorConformalInv_bijOn_compl_closedBall hD
  have hsmall : ∀ᶠ w in cobounded ℂ, ‖ψ w / w - (a : ℂ)‖ < a / 4 := by
    have h1 : Tendsto (fun w : ℂ ↦ ‖ψ w / w - (a : ℂ)‖) (cobounded ℂ) (nhds 0) := by
      simpa using (hψ_lim.sub (tendsto_const_nhds (x := (a : ℂ)))).norm
    exact h1.eventually (gt_mem_nhds (by positivity))
  rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hsmall
  obtain ⟨R₀, -, hR₀⟩ := hsmall
  let R : ℝ := max (max R₀ (r + 1)) (4 * (‖p‖ + 1) / a)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left R₀ (r + 1)).trans (le_max_left _ _)
  have hR_gt_r : r < R := by
    have h1 : r + 1 ≤ R := (le_max_right R₀ (r + 1)).trans (le_max_left _ _)
    linarith
  have hR_pos : 0 < R := lt_trans (by linarith) hR_gt_r
  have hr_pos : 0 < r := by linarith
  have hmem_ext : ∀ s ∈ Set.Icc r R, ∀ t : ℝ,
      (s : ℂ) * Complex.exp ((t : ℂ) * I) ∈ (closedBall (0 : ℂ) 1)ᶜ := fun s hs t ↦ by
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr_pos hs.1), Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact lt_of_lt_of_le hr hs.1
  have hcont_H : ContinuousOn
      (Function.uncurry fun (s : ℝ) (t : ℝ) ↦ ψ ((s : ℂ) * Complex.exp ((t : ℂ) * I)))
      (Set.Icc r R ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    hψ_diff.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun q hq ↦ hmem_ext q.1 hq.1 q.2
  have hpw_H : ∀ s ∈ Set.Icc r R,
      TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ ψ ((s : ℂ) * Complex.exp ((t : ℂ) * I)))
        (-Real.pi) Real.pi := fun s hs ↦ by
    have hs_gt : 1 < s := lt_of_lt_of_le hr hs.1
    refine isPiecewiseC1On_comp_exp_mul_I (f := fun z : ℂ ↦ ψ ((s : ℂ) * z))
      (fun z hz ↦ ?_) (-Real.pi) Real.pi
    have hsz : (s : ℂ) * z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hs_gt),
        mem_sphere_zero_iff_norm.mp hz, mul_one]
      exact hs_gt
    exact (hψ_diff.analyticAt (isClosed_closedBall.isOpen_compl.mem_nhds hsz)).comp
      (analyticAt_const.mul analyticAt_id)
  have hclosed_H : ∀ s ∈ Set.Icc r R,
      ψ ((s : ℂ) * Complex.exp (((-Real.pi : ℝ) : ℂ) * I)) =
        ψ ((s : ℂ) * Complex.exp ((Real.pi : ℂ) * I)) := fun _ _ ↦ by
    rw [exp_neg_pi_mul_I_eq_exp_pi_mul_I']
  have havoid_H : ∀ s ∈ Set.Icc r R, ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      ψ ((s : ℂ) * Complex.exp ((t : ℂ) * I)) ≠ p := fun s hs t _ heq ↦
    (hψ_bij.mapsTo (hmem_ext s hs t)) (by
      change ψ ((s : ℂ) * Complex.exp ((t : ℂ) * I)) ∈ closure D
      rw [heq]; exact subset_closure hp)
  have hhom : unitCircleWindingNumber (fun z ↦ ψ ((r : ℂ) * z)) p =
      unitCircleWindingNumber (fun z ↦ ψ ((R : ℂ) * z)) p := by
    rw [unitCircleWindingNumber_def, unitCircleWindingNumber_def]
    exact TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc hcont_H
      (fun s hs ↦ (hpw_H s hs).absolutelyContinuousOnInterval)
      hclosed_H havoid_H (Set.left_mem_Icc.mpr hR_gt_r.le) (Set.right_mem_Icc.mpr hR_gt_r.le)
  have hpw_lin : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ (a : ℂ) * ((R : ℂ) * Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi :=
    isPiecewiseC1On_comp_exp_mul_I
      (f := fun z : ℂ ↦ (a : ℂ) * ((R : ℂ) * z))
      (analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id)) (-Real.pi) Real.pi
  have hleash : unitCircleWindingNumber (fun z ↦ ψ ((R : ℂ) * z)) p =
      unitCircleWindingNumber (fun z ↦ (a : ℂ) * ((R : ℂ) * z)) p := by
    rw [unitCircleWindingNumber_def, unitCircleWindingNumber_def]
    refine hpw_lin.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
      (hpw_H R (Set.right_mem_Icc.mpr hR_gt_r.le)).absolutelyContinuousOnInterval
      (by rw [exp_neg_pi_mul_I_eq_exp_pi_mul_I']) (hclosed_H R (Set.right_mem_Icc.mpr hR_gt_r.le))
      fun t _ ↦ ?_
    let w : ℂ := (R : ℂ) * Complex.exp ((t : ℂ) * I)
    have hw_norm : ‖w‖ = R := by
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        Complex.norm_exp_ofReal_mul_I]
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; linarith
    have hclose : ‖ψ w - (a : ℂ) * w‖ < a / 4 * R := by
      have h1 := hR₀ (show R₀ ≤ ‖w‖ by rw [hw_norm]; exact hR_ge_R₀)
      rw [show ψ w - (a : ℂ) * w = (ψ w / w - (a : ℂ)) * w by field_simp [hw0], norm_mul, hw_norm]
      exact mul_lt_mul_of_pos_right h1 hR_pos
    have hfar : a / 2 * R < ‖(a : ℂ) * w - p‖ := by
      have hp_le : ‖p‖ + 1 ≤ a * R / 4 := by
        linarith [(div_le_iff₀ ha).mp (le_max_right (max R₀ (r + 1)) (4 * (‖p‖ + 1) / a))]
      have htri := norm_sub_norm_le ((a : ℂ) * w) p
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hw_norm] at htri
      linarith [mul_pos ha hR_pos]
    rw [dist_eq_norm, dist_eq_norm]; exact hclose.trans (by linarith [mul_pos ha hR_pos])
  have hlin_one : unitCircleWindingNumber (fun z ↦ (a : ℂ) * ((R : ℂ) * z)) p = 1 := by
    have haR_pos : 0 < a * R := mul_pos ha hR_pos
    have haR_ne : ((a * R : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr haR_pos.ne'
    have hp_lt : ‖p / ((a * R : ℝ) : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos haR_pos, div_lt_one haR_pos]
      linarith [(div_le_iff₀ ha).mp (le_max_right (max R₀ (r + 1)) (4 * (‖p‖ + 1) / a)),
        norm_nonneg p]
    have hscale : (fun t : ℝ ↦ (a : ℂ) * ((R : ℂ) * Complex.exp ((t : ℂ) * I))) =
        fun t : ℝ ↦ ((a * R : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I) := funext fun _ ↦ by
      push_cast; ring
    rw [unitCircleWindingNumber_def, hscale]
    have h1 := TauCeti.Contour.windingNumber_const_mul
      (γ := fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) (a := -Real.pi) (b := Real.pi)
      (z₀ := p / ((a * R : ℝ) : ℂ)) haR_ne
    rw [mul_div_cancel₀ _ haR_ne] at h1
    rw [h1]
    simpa [unitCircleWindingNumber_def] using
      unitCircleWindingNumber_id_of_mem_ball (mem_ball_zero_iff.mpr hp_lt)
  rw [hhom, hleash, hlin_one]

/-- When `Complex.exteriorConformalInv D` is piecewise `C¹` on the unit circle (e.g. for any
`C¹`-smooth Jordan domain), its boundary curve `t ↦ exteriorConformalInv D (e^{it})` has winding
number `+1` about every point `p ∈ D`. -/
theorem unitCircleWindingNumber_exteriorConformalInv {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {p : ℂ} (hp : p ∈ D)
    (hγ : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ exteriorConformalInv D (Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi) :
    unitCircleWindingNumber (exteriorConformalInv D) p = 1 := by
  let ψ := exteriorConformalInv D
  have hδ_pos : 0 < Metric.infDist p (frontier D) :=
    (isClosed_frontier.notMem_iff_infDist_pos hD.frontier_nonempty).mp fun h ↦ by
      rw [frontier, hD.isOpen.interior_eq] at h; exact h.2 hp
  have hH_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ψ ((q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * I)))
      (Set.Icc 1 2 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    (exteriorConformalInv_continuousOn hD).comp (Continuous.continuousOn (by fun_prop))
      fun q hq ↦ by
        simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hq.1.1),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hq.1.1
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε_pos, hε⟩ := huc (Metric.infDist p (frontier D)) hδ_pos
  let r : ℝ := 1 + min (ε / 2) (1 / 2)
  have hr_gt : 1 < r := by linarith [lt_min (half_pos hε_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hr_le2 : r ≤ 2 := by linarith [min_le_right (ε / 2) (1 / 2)]
  have hpw_r : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ ψ ((r : ℂ) * Complex.exp ((t : ℂ) * I))) (-Real.pi) Real.pi := by
    refine isPiecewiseC1On_comp_exp_mul_I (f := fun z : ℂ ↦ ψ ((r : ℂ) * z))
      (fun z hz ↦ ?_) (-Real.pi) Real.pi
    have hrz : (r : ℂ) * z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr_gt),
        mem_sphere_zero_iff_norm.mp hz, mul_one]
      exact hr_gt
    exact ((exteriorConformalInv_differentiableOn hD).analyticAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hrz)).comp (analyticAt_const.mul analyticAt_id)
  have hEq : unitCircleWindingNumber (fun z ↦ ψ ((r : ℂ) * z)) p =
      unitCircleWindingNumber ψ p := by
    rw [unitCircleWindingNumber_def, unitCircleWindingNumber_def]
    refine hγ.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
      hpw_r.absolutelyContinuousOnInterval
      (congrArg ψ exp_neg_pi_mul_I_eq_exp_pi_mul_I')
      (by rw [exp_neg_pi_mul_I_eq_exp_pi_mul_I']) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at ht
    have hdist_r : dist (ψ ((r : ℂ) * Complex.exp ((t : ℂ) * I)))
        (ψ (Complex.exp ((t : ℂ) * I))) < Metric.infDist p (frontier D) := by
      have hclose := hε (r, t) ⟨⟨hr_gt.le, hr_le2⟩, ht⟩ (1, t) ⟨⟨le_rfl, by norm_num⟩, ht⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show r - 1 = min (ε / 2) (1 / 2) by dsimp [r]; ring,
          abs_of_pos (lt_min (half_pos hε_pos) (by norm_num))]
        exact (min_le_left _ _).trans_lt (half_lt_self hε_pos))
      simpa only [ofReal_one, one_mul] using hclose
    have hfar : Metric.infDist p (frontier D) ≤ dist (ψ (Complex.exp ((t : ℂ) * I))) p := by
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem
        ((exteriorConformalInv_bijOn_sphere hD).mapsTo (exp_mul_I_mem_sphere' t))
    exact hdist_r.trans_le hfar
  rw [← hEq]
  exact unitCircleWindingNumber_exteriorConformalInv_mul hD hp hr_gt

end Complex
