module

public import PaperLib.Geometry.WeakFinsler.MinkowskiFun
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The Funk Weak Metric, Boundary Exit Points, and Basic Properties

This module develops Euclidean rays and boundary exit points (`Convex.euclideanRay`,
`Convex.boundaryExitPt`) on open convex domains in real normed and inner product spaces, the Funk
weak metric (`Metric.funkDist`, `Metric.funkSubDist`, `Metric.funkEDist`) with its forward and
reverse Minkowski functional formulas, Funk balls and spheres, the directed triangle inequality,
affine isometric invariance and affine subspace restriction, two-sided Euclidean ball bounds,
strong separation and forward/backward topology coincidence on bounded domains, the intersection
maximum formula, boundary blow-up and reverse boundedness, global unboundedness on proper domains,
and the closed-form formula on the open upper half-plane (`Convex.upperHalfPlane`).

## Main declarations

- `Convex.euclideanRay`, `Convex.boundaryExitPt`, `Convex.one_lt_radialExtent_sub`,
  `Convex.radialExtent_sub_lt_top`, `Convex.one_lt_toReal_radialExtent_sub`,
  `Convex.boundaryExitPt_mem_frontier`, `Convex.euclideanRay_inter_frontier_eq_singleton`,
  `Convex.norm_sub_boundaryExitPt_left`, `Convex.norm_sub_boundaryExitPt_right`: Euclidean rays,
  boundary exit points, unique ray-frontier intersection, and exit-point norm identities.
- `Metric.funkDist`, `Metric.funkSubDist`, `Metric.funkEDist`, `Metric.funkDist_nonneg`,
  `Metric.funkDist_eq_zero_iff`, `Metric.funkDist_pos_iff`, `Metric.funkDist_eq_neg_log_one_sub`,
  `Metric.funkDist_eq_log_one_add`, `Metric.funkDist_anti`, `Metric.funkDist_triangle`,
  `Metric.isQuasiPseudometric_funkSubDist`, `Metric.isWeakEMetric_funkEDist`,
  `Metric.isFinite_funkEDist`: the Funk weak metric $F_\Omega$, forward/reverse Minkowski formulas,
  inclusion antitonicity, directed triangle inequality, and weak-metric instances.
- `Metric.funkForwardOpenBall`, `Metric.funkBackwardOpenBall`, `Metric.funkForwardClosedBall`,
  `Metric.funkBackwardClosedBall`, `Metric.funkForwardSphere`, `Metric.funkBackwardSphere`:
  Funk open/closed balls and spheres in $\Omega$ with subtype-ball image bridges.
- `Metric.funkDist_univ`, `Metric.funkDist_preimage_affineIsometry`,
  `Metric.funkDist_preimage_affineIsometryEquiv`,
  `Metric.funkDist_preimage_affineSubspace_affineIsometry`,
  `Metric.funkDist_preimage_affineSubspace_equiv`: vanishing on `Set.univ`, affine isometric
  invariance, and affine subspace restriction via `AffineSubspace.subtypeₐᵢ`.
- `Metric.neg_log_one_sub_div_le_funkDist`, `Metric.funkDist_le_neg_log_one_sub_div`,
  `Metric.log_one_add_div_le_funkDist`, `Metric.funkDist_le_log_one_add_div`,
  `Metric.funkDist_bounds_of_ball_subset_of_subset_ball`, `Metric.isWeakMetric_funkSubDist`,
  `Metric.isStronglySeparating_funkEDist`, `Metric.weakMetricTopology_funkSubDist_eq`,
  `Metric.weakMetricTopology_dualPremetric_funkSubDist_eq`,
  `Metric.tendsto_funkDist_right_zero_iff`, `Metric.tendsto_funkDist_left_zero_iff`: two-sided
  ball comparisons, strong separation, and topology/convergence equivalences on bounded domains.
- `Metric.funkDist_inter`, `Metric.tendsto_funkDist_atTop_of_tendsto_frontier`,
  `Metric.bddAbove_range_funkDist_of_tendsto`,
  `Metric.funkDist_tendsto_atTop_and_bddAbove_of_tendsto_frontier`,
  `Metric.not_bddAbove_range_funkDist`, `Convex.upperHalfPlane`, `Metric.funkDist_upperHalfPlane`,
  `Metric.not_isSymmetric_funkEDist_upperHalfPlane`,
  `Metric.not_isStronglySeparating_funkEDist_upperHalfPlane`,
  `Metric.isAsymmetricWeakMetric_funkSubDist_unitDisk`: intersection maximum formula, boundary
  blow-up and reverse boundedness, unboundedness on proper domains, upper half-plane formula, and
  concrete witnesses.

## References

* Athanase Papadopoulos, Marc Troyanov, *Weak Finsler Strutures and the Funk Metric*,
  arXiv:0804.0705 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Convex

/-! ### 1. Euclidean Rays and Boundary Exit Points -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *Euclidean ray* $R(x, y) = \{x + t(y - x) \mid t \ge 0\}$ starting at $x$ through $y$. -/
def euclideanRay (x y : E) : Set E := {z : E | ∃ t : ℝ, 0 ≤ t ∧ z = x + t • (y - x)}

lemma euclideanRay_def (x y : E) :
    euclideanRay x y = {z : E | ∃ t : ℝ, 0 ≤ t ∧ z = x + t • (y - x)} := rfl

@[simp, grind =]
lemma mem_euclideanRay {x y z : E} :
    z ∈ euclideanRay x y ↔ ∃ t : ℝ, 0 ≤ t ∧ z = x + t • (y - x) := Iff.rfl

/-- At $y = x$, the ray $R(x, x)$ reduces to $\{x\}$. -/
@[simp, grind =]
theorem euclideanRay_self (x : E) : euclideanRay x x = {x} := by
  ext z; simp only [mem_euclideanRay, sub_self, smul_zero, add_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hz⟩ ↦ hz, fun hz ↦ ⟨0, le_rfl, hz⟩⟩

/-- The initial point $x$ belongs to $R(x, y)$. -/
theorem left_mem_euclideanRay (x y : E) : x ∈ euclideanRay x y := ⟨0, le_rfl, by simp⟩

/-- The target point $y$ belongs to $R(x, y)$. -/
theorem right_mem_euclideanRay (x y : E) : y ∈ euclideanRay x y := ⟨1, zero_le_one, by simp⟩

/-- The closed affine segment $[x, y]$ is contained in $R(x, y)$. -/
theorem segment_subset_euclideanRay (x y : E) : segment ℝ x y ⊆ euclideanRay x y := by
  rintro z ⟨a, b, _, hb, hab, rfl⟩
  exact ⟨b, hb, by rw [eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]; abel⟩

/-- Inclusion characterization of `euclideanRay x y ⊆ Ω` via nonnegative ray parameters. -/
theorem euclideanRay_subset_iff {Ω : Set E} {x y : E} :
    euclideanRay x y ⊆ Ω ↔ ∀ t : ℝ, 0 ≤ t → x + t • (y - x) ∈ Ω :=
  ⟨fun h t ht ↦ h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, hz⟩ ↦ hz ▸ h t ht⟩

/-- If $x \in \Omega$ and $R(x, y) \not\subseteq \Omega$, then $x \ne y$. -/
theorem ne_of_not_euclideanRay_subset {Ω : Set E} {x y : E} (hx : x ∈ Ω)
    (hray : ¬ (euclideanRay x y ⊆ Ω)) : x ≠ y := by
  rintro rfl; exact hray (by simpa using singleton_subset_iff.mpr hx)

/-- The *boundary exit point* $a^+(x, y) = x + r_{\Omega, x}(y - x)\,(y - x)$ of $R(x, y)$ from
$\Omega$. -/
noncomputable def boundaryExitPt (Ω : Set E) (x y : E) : E :=
  x + (radialExtent Ω x (y - x)).toReal • (y - x)

lemma boundaryExitPt_def (Ω : Set E) (x y : E) :
    boundaryExitPt Ω x y = x + (radialExtent Ω x (y - x)).toReal • (y - x) := rfl

/-- The exit point `boundaryExitPt Ω x y` always lies on `euclideanRay x y`. -/
theorem boundaryExitPt_mem_euclideanRay (Ω : Set E) (x y : E) :
    boundaryExitPt Ω x y ∈ euclideanRay x y :=
  ⟨(radialExtent Ω x (y - x)).toReal, ENNReal.toReal_nonneg, rfl⟩

/-- Domain inclusion reverses `minkowskiFun`. -/
theorem minkowskiFun_anti {Ω Ω' : Set E} (hsub : Ω ⊆ Ω') (x ξ : E) :
    minkowskiFun Ω' x ξ ≤ minkowskiFun Ω x ξ := by
  rw [minkowskiFun_def, minkowskiFun_def]
  exact ENNReal.inv_le_inv.mpr (sSup_le_sSup (image_mono fun _ h ↦ ⟨h.1, hsub h.2⟩))

/-- Shift identity along a ray: when $x \in \Omega$, $r_{\Omega, y}(x - y) = 1 +
r_{\Omega, x}(x - y)$. -/
theorem radialExtent_sub_eq_one_add {Ω : Set E} {x : E} (hx : x ∈ Ω) (y : E) :
    radialExtent Ω y (x - y) = 1 + radialExtent Ω x (x - y) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨t, ⟨_, htΩ⟩, rfl⟩
    rcases le_or_gt t 1 with ht1 | ht1
    · exact (ENNReal.ofReal_le_ofReal ht1).trans
        (ENNReal.ofReal_one.trans_le (self_le_add_right 1 _))
    · have hs0 : 0 ≤ t - 1 := by linarith
      have hsΩ : x + (t - 1) • (x - y) ∈ Ω := by convert htΩ using 1; rw [sub_smul, one_smul]; abel
      have hle : ENNReal.ofReal (t - 1) ≤ radialExtent Ω x (x - y) := by
        rw [radialExtent_def]; exact le_sSup ⟨t - 1, ⟨hs0, hsΩ⟩, rfl⟩
      calc
        ENNReal.ofReal t = 1 + ENNReal.ofReal (t - 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hs0]; ring_nf
        _ ≤ 1 + radialExtent Ω x (x - y) := add_le_add_right hle 1
  · have h1 : (1 : ℝ≥0∞) ≤ radialExtent Ω y (x - y) := by
      rw [← ENNReal.ofReal_one, radialExtent_def]
      exact le_sSup ⟨1, ⟨zero_le_one, by simpa using hx⟩, rfl⟩
    rw [← add_tsub_cancel_of_le h1]
    refine add_le_add_right (sSup_le ?_) 1
    rintro _ ⟨s, ⟨hs0, hsΩ⟩, rfl⟩
    refine ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top ?_
    have htΩ : y + (1 + s) • (x - y) ∈ Ω := by convert hsΩ using 1; rw [add_smul, one_smul]; abel
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hs0, radialExtent_def]
    exact le_sSup ⟨1 + s, ⟨by linarith, htΩ⟩, rfl⟩

/-- For convex $\Omega$ and $x \in \Omega$, `radialExtent Ω x (y - x) = ⊤` iff
`euclideanRay x y ⊆ Ω`. -/
theorem radialExtent_sub_eq_top_iff {Ω : Set E} (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω)
    {y : E} : radialExtent Ω x (y - x) = ⊤ ↔ euclideanRay x y ⊆ Ω := by
  rw [← ENNReal.inv_eq_zero, ← minkowskiFun_def, minkowskiFun_eq_zero_iff hconv hx,
    euclideanRay_subset_iff]

/-- If $\Omega$ is convex, $x \in \Omega$, and $R(x, y) \not\subseteq \Omega$, then
$r_{\Omega, x}(y - x) < \top$. -/
theorem radialExtent_sub_lt_top {Ω : Set E} (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω)
    (hray : ¬ (euclideanRay x y ⊆ Ω)) : radialExtent Ω x (y - x) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hray ((radialExtent_sub_eq_top_iff hconv hx).mp htop)

private lemma add_smul_mem_of_ofReal_lt_radialExtent {Ω : Set E} (hconv : Convex ℝ Ω)
    {x ξ : E} (hx : x ∈ Ω) {t : ℝ} (ht0 : 0 ≤ t) (hlt : ENNReal.ofReal t < radialExtent Ω x ξ) :
    x + t • ξ ∈ Ω := by
  obtain ⟨_, ⟨s, ⟨_, hsΩ⟩, rfl⟩, hts⟩ := lt_sSup_iff.mp hlt
  have hs_pos : 0 < s := by
    by_contra hnp; push Not at hnp; simp [ENNReal.ofReal_of_nonpos hnp] at hts
  have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hts
  have hcomb : (1 - t / s) • x + (t / s) • (x + s • ξ) = x + t • ξ := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne']; abel
  exact hcomb ▸ hconv hx hsΩ (sub_nonneg.mpr ((div_le_one hs_pos).mpr hts'.le))
    (div_nonneg ht0 hs_pos.le) (sub_add_cancel 1 (t / s))

/-- Intersection of two convex sets takes the minimum of radial extents from any common point. -/
theorem radialExtent_inter {Ω₁ Ω₂ : Set E} (hconv₁ : Convex ℝ Ω₁) (hconv₂ : Convex ℝ Ω₂)
    {x : E} (hx : x ∈ Ω₁ ∩ Ω₂) (ξ : E) :
    radialExtent (Ω₁ ∩ Ω₂) x ξ = min (radialExtent Ω₁ x ξ) (radialExtent Ω₂ x ξ) := by
  refine le_antisymm (le_min
    (sSup_le_sSup (image_mono fun _ h ↦ ⟨h.1, h.2.1⟩))
    (sSup_le_sSup (image_mono fun _ h ↦ ⟨h.1, h.2.2⟩))) ?_
  by_contra hlt
  obtain ⟨b, hb_gt, hb⟩ := exists_between (not_le.mp hlt)
  lift b to ℝ≥0 using (hb.trans_le le_top).ne
  have hb₁ : ENNReal.ofReal (b : ℝ) < radialExtent Ω₁ x ξ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hb.trans_le (min_le_left _ _)
  have hb₂ : ENNReal.ofReal (b : ℝ) < radialExtent Ω₂ x ξ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hb.trans_le (min_le_right _ _)
  have hmem : x + (b : ℝ) • ξ ∈ Ω₁ ∩ Ω₂ :=
    ⟨add_smul_mem_of_ofReal_lt_radialExtent hconv₁ hx.1 (NNReal.coe_nonneg b) hb₁,
     add_smul_mem_of_ofReal_lt_radialExtent hconv₂ hx.2 (NNReal.coe_nonneg b) hb₂⟩
  have hle : ENNReal.ofReal (b : ℝ) ≤ radialExtent (Ω₁ ∩ Ω₂) x ξ :=
    le_sSup ⟨(b : ℝ), ⟨NNReal.coe_nonneg b, hmem⟩, rfl⟩
  exact (ENNReal.ofReal_coe_nnreal ▸ hle).not_gt hb_gt

/-- Intersection of two convex sets takes the maximum of Minkowski functionals at any common
point. -/
theorem minkowskiFun_inter {Ω₁ Ω₂ : Set E} (hconv₁ : Convex ℝ Ω₁) (hconv₂ : Convex ℝ Ω₂)
    {x : E} (hx : x ∈ Ω₁ ∩ Ω₂) (ξ : E) :
    minkowskiFun (Ω₁ ∩ Ω₂) x ξ = max (minkowskiFun Ω₁ x ξ) (minkowskiFun Ω₂ x ξ) := by
  simp only [minkowskiFun_def, radialExtent_inter hconv₁ hconv₂ hx]
  rcases le_total (radialExtent Ω₁ x ξ) (radialExtent Ω₂ x ξ) with hle | hle
  · rw [min_eq_left hle, max_eq_left (ENNReal.inv_le_inv.mpr hle)]
  · rw [min_eq_right hle, max_eq_right (ENNReal.inv_le_inv.mpr hle)]

end Module

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open convex set $\Omega$, $1 < r_{\Omega, x}(y - x)$ for all $x, y \in \Omega$. -/
theorem one_lt_radialExtent_sub {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : 1 < radialExtent Ω x (y - x) := by
  have hlt : minkowskiFun Ω x (y - x) < 1 :=
    (Set.ext_iff.mp (setOf_minkowskiFun_lt_one_eq_of_isOpen hconv hopen hx) y).mpr hy
  rwa [minkowskiFun_def, ← inv_one, ENNReal.inv_lt_inv] at hlt

/-- On an open convex set $\Omega$, `(minkowskiFun Ω x (y - x)).toReal < 1` for all
$x, y \in \Omega$. -/
theorem toReal_minkowskiFun_sub_lt_one {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : (minkowskiFun Ω x (y - x)).toReal < 1 := by
  have hlt : minkowskiFun Ω x (y - x) < 1 :=
    (Set.ext_iff.mp (setOf_minkowskiFun_lt_one_eq_of_isOpen hconv hopen hx) y).mpr hy
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.one_ne_top).mpr hlt

/-- When $\Omega$ is open and convex, $x, y \in \Omega$, and $R(x, y) \not\subseteq \Omega$, the
finite radial extent `(radialExtent Ω x (y - x)).toReal` is strictly greater than $1$. -/
theorem one_lt_toReal_radialExtent_sub {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    1 < (radialExtent Ω x (y - x)).toReal :=
  (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
    (radialExtent_sub_lt_top hconv hx hray).ne).mpr (one_lt_radialExtent_sub hopen hconv hx hy)

private lemma add_smul_mem_of_lt_toReal_radialExtent {Ω : Set E} (hconv : Convex ℝ Ω)
    {x ξ : E} (hx : x ∈ Ω) (hlt_top : radialExtent Ω x ξ < ⊤) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (radialExtent Ω x ξ).toReal) : x + t • ξ ∈ Ω := by
  refine add_smul_mem_of_ofReal_lt_radialExtent hconv hx ht0 ?_
  rw [← ENNReal.ofReal_toReal hlt_top.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt ht)).mpr ht

private lemma add_smul_notMem_closure_of_toReal_radialExtent_lt {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x ξ : E} (hx : x ∈ Ω) (hlt_top : radialExtent Ω x ξ < ⊤) {t : ℝ}
    (ht : (radialExtent Ω x ξ).toReal < t) : x + t • ξ ∉ closure Ω := by
  intro hcl
  set r := (radialExtent Ω x ξ).toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have ht_pos : 0 < t := hr0.trans_lt ht
  set m := (r + t) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hm_pos : 0 < m := hr0.trans_lt hrm
  have hseg : x + m • ξ ∈ openSegment ℝ x (x + t • ξ) := by
    refine ⟨1 - m / t, m / t, sub_pos.mpr ((div_lt_one ht_pos).mpr (by dsimp [m]; linarith)),
      div_pos hm_pos ht_pos, sub_add_cancel 1 (m / t), ?_⟩
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne']; abel
  have hm_int := hconv.openSegment_interior_closure_subset_interior
    (hopen.interior_eq.symm ▸ hx) hcl hseg
  have hm_le : ENNReal.ofReal m ≤ radialExtent Ω x ξ :=
    le_sSup ⟨m, ⟨hm_pos.le, interior_subset hm_int⟩, rfl⟩
  rw [← ENNReal.ofReal_toReal hlt_top.ne] at hm_le
  have hmr : m ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0).mp hm_le
  linarith

private lemma tendsto_ray_approx (x ξ : E) (r : ℝ) :
    Tendsto (fun k : ℕ ↦ x + ((1 - ((k : ℝ) + 2)⁻¹) * r) • ξ) atTop (𝓝 (x + r • ξ)) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsc : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * r) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const r
  exact tendsto_const_nhds.add (hsc.smul_const ξ)

private lemma ray_approx_mem {Ω : Set E} (hconv : Convex ℝ Ω) {x ξ : E} (hx : x ∈ Ω)
    (hpos : 0 < (radialExtent Ω x ξ).toReal) (hlt_top : radialExtent Ω x ξ < ⊤) (k : ℕ) :
    x + ((1 - ((k : ℝ) + 2)⁻¹) * (radialExtent Ω x ξ).toReal) • ξ ∈ Ω := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlt1 : ((k : ℝ) + 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact add_smul_mem_of_lt_toReal_radialExtent hconv hx hlt_top
    (mul_nonneg (sub_nonneg.mpr hlt1.le) hpos.le)
    (mul_lt_of_lt_one_left hpos (sub_lt_self 1 (inv_pos.mpr hk2)))

private lemma exists_pos_smul_mem_of_isOpen {Ω : Set E} (hopen : IsOpen Ω) {z ξ : E}
    (hz : z ∈ Ω) (hξ : ξ ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ z + δ • ξ ∈ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set δ := ε / (2 * ‖ξ‖)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hξ_pos)
  refine ⟨δ, hδ, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
  calc
    δ * ‖ξ‖ = ε / 2 := by dsimp [δ]; field_simp [hξ_pos.ne']
    _ < ε := half_lt_self hε

private lemma add_toReal_radialExtent_smul_mem_frontier {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ≠ 0)
    (hpos : 0 < (radialExtent Ω x ξ).toReal) (hlt_top : radialExtent Ω x ξ < ⊤) :
    x + (radialExtent Ω x ξ).toReal • ξ ∈ frontier Ω := by
  set r := (radialExtent Ω x ξ).toReal
  refine ⟨mem_closure_of_tendsto (tendsto_ray_approx x ξ r)
    (Eventually.of_forall (ray_approx_mem hconv hx hpos hlt_top)),
    hopen.interior_eq.symm ▸ fun hmem ↦ ?_⟩
  obtain ⟨δ, hδ, hmem'⟩ := exists_pos_smul_mem_of_isOpen hopen hmem hξ
  have hmem'' : x + (r + δ) • ξ ∈ Ω := by convert hmem' using 1; rw [add_smul]; abel
  have hle : ENNReal.ofReal (r + δ) ≤ radialExtent Ω x ξ :=
    le_sSup ⟨r + δ, ⟨by linarith, hmem''⟩, rfl⟩
  rw [← ENNReal.ofReal_toReal hlt_top.ne] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff hpos.le).mp hle]

/-- When $\Omega$ is open and convex, $x, y \in \Omega$, and $R(x, y) \not\subseteq \Omega$, the
boundary exit point $a^+(x, y)$ belongs to $\partial\Omega$. -/
theorem boundaryExitPt_mem_frontier {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    boundaryExitPt Ω x y ∈ frontier Ω :=
  add_toReal_radialExtent_smul_mem_frontier hopen hconv hx
    (sub_ne_zero.mpr (ne_of_not_euclideanRay_subset hx hray).symm)
    (zero_lt_one.trans (one_lt_toReal_radialExtent_sub hopen hconv hx hy hray))
    (radialExtent_sub_lt_top hconv hx hray)

/-- When $\Omega$ is open and convex, $x, y \in \Omega$, and $R(x, y) \not\subseteq \Omega$, the
intersection $R(x, y) \cap \partial\Omega$ consists solely of `boundaryExitPt Ω x y`. -/
theorem euclideanRay_inter_frontier_eq_singleton {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    euclideanRay x y ∩ frontier Ω = {boundaryExitPt Ω x y} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨boundaryExitPt_mem_euclideanRay Ω x y, boundaryExitPt_mem_frontier hopen hconv hx hy hray⟩)
  rintro z ⟨⟨t, ht0, rfl⟩, hz_fr⟩
  have hlt_top := radialExtent_sub_lt_top hconv hx hray
  rcases lt_trichotomy t (radialExtent Ω x (y - x)).toReal with htr | rfl | hrt
  · exact False.elim (hz_fr.2 (hopen.interior_eq.symm ▸
      add_smul_mem_of_lt_toReal_radialExtent hconv hx hlt_top ht0 htr))
  · rfl
  · exact False.elim (add_smul_notMem_closure_of_toReal_radialExtent_lt hopen hconv hx hlt_top hrt
      hz_fr.1)

/-- Distance from $x$ to `boundaryExitPt Ω x y`:
$\|x - a^+(x, y)\| = r_{\Omega, x}(y - x)^{\mathrm{toReal}} \|y - x\|$. -/
theorem norm_sub_boundaryExitPt_left (Ω : Set E) (x y : E) :
    ‖x - boundaryExitPt Ω x y‖ = (radialExtent Ω x (y - x)).toReal * ‖y - x‖ := by
  rw [boundaryExitPt_def, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]

/-- Positivity of $\|x - a^+(x, y)\|$ when $\Omega$ is open and convex, $x, y \in \Omega$, and
$R(x, y) \not\subseteq \Omega$. -/
theorem norm_sub_boundaryExitPt_left_pos {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    0 < ‖x - boundaryExitPt Ω x y‖ := by
  rw [norm_sub_boundaryExitPt_left]
  exact mul_pos (zero_lt_one.trans (one_lt_toReal_radialExtent_sub hopen hconv hx hy hray))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_not_euclideanRay_subset hx hray).symm))

/-- Distance from $y$ to `boundaryExitPt Ω x y` when $x, y \in \Omega$ and
$R(x, y) \not\subseteq \Omega$:
$\|y - a^+(x, y)\| = (r_{\Omega, x}(y - x)^{\mathrm{toReal}} - 1) \|y - x\|$. -/
theorem norm_sub_boundaryExitPt_right {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    ‖y - boundaryExitPt Ω x y‖ = ((radialExtent Ω x (y - x)).toReal - 1) * ‖y - x‖ := by
  have hr1 := one_lt_toReal_radialExtent_sub hopen hconv hx hy hray
  have hsub : y - boundaryExitPt Ω x y =
      -(((radialExtent Ω x (y - x)).toReal - 1) • (y - x)) := by
    rw [boundaryExitPt_def, sub_smul, one_smul]; abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]

/-- Positivity of $\|y - a^+(x, y)\|$ when $\Omega$ is open and convex, $x, y \in \Omega$, and
$R(x, y) \not\subseteq \Omega$. -/
theorem norm_sub_boundaryExitPt_right_pos {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hray : ¬ (euclideanRay x y ⊆ Ω)) :
    0 < ‖y - boundaryExitPt Ω x y‖ := by
  rw [norm_sub_boundaryExitPt_right hopen hconv hx hy hray]
  exact mul_pos (sub_pos.mpr (one_lt_toReal_radialExtent_sub hopen hconv hx hy hray))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_not_euclideanRay_subset hx hray).symm))

/-- Minkowski functional of any open ball `Metric.ball c R` ($R > 0$) at its center $c$:
$\mu_{B(c, R), c}(\xi) = \|\xi\| / R$. -/
theorem minkowskiFun_ball_center (c : E) {R : ℝ} (hR : 0 < R) (ξ : E) :
    minkowskiFun (Metric.ball c R) c ξ = ENNReal.ofReal (‖ξ‖ / R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [minkowskiFun_zero (Metric.mem_ball_self hR)]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set t₀ := R / ‖ξ‖
    have ht₀ : 0 < t₀ := div_pos hR hξ_pos
    have hset : {t : ℝ | 0 ≤ t ∧ c + t • ξ ∈ Metric.ball c R} = Ico 0 t₀ := by
      ext t; rw [Set.mem_ofPred_eq, Set.mem_Ico]
      refine and_congr_right fun ht0 ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0, lt_div_iff₀ hξ_pos]
    have hsSup : sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) = ENNReal.ofReal t₀ := by
      refine le_antisymm (sSup_le fun _ ⟨t, ht, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal ht.2.le) ?_
      by_contra hlt
      obtain ⟨b, hb_gt, hb⟩ := exists_between (not_le.mp hlt)
      lift b to ℝ≥0 using (hb.trans_le le_top).ne
      have hbt : (b : ℝ) < t₀ :=
        (ENNReal.ofReal_lt_ofReal_iff ht₀).mp (ENNReal.ofReal_coe_nnreal.symm ▸ hb)
      have hle : ENNReal.ofReal (b : ℝ) ≤ sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) :=
        le_sSup ⟨(b : ℝ), ⟨NNReal.coe_nonneg b, hbt⟩, rfl⟩
      exact (ENNReal.ofReal_coe_nnreal ▸ hle).not_gt hb_gt
    rw [minkowskiFun_def, radialExtent_def, hset, hsSup, ← ENNReal.ofReal_inv_of_pos ht₀, inv_div]

end NormedSpace

/-! ### 2. The Open Upper Half-Plane in $\mathbb{R}^2$ -/

/-- The open upper half-plane $H^+ = \{x \in \mathbb{R}^2 \mid 0 < x_1\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def upperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}

lemma upperHalfPlane_def : upperHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := rfl

@[simp, grind =]
lemma mem_upperHalfPlane {x : EuclideanSpace ℝ (Fin 2)} : x ∈ upperHalfPlane ↔ 0 < x 1 := Iff.rfl

private lemma upperHalfPlane_eq_halfSpace_lt :
    upperHalfPlane =
      {z : EuclideanSpace ℝ (Fin 2) | ⟪WithLp.toLp 2 ![0, -1], z⟫ < (0 : ℝ)} := by
  ext z; rw [mem_upperHalfPlane, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_add, mul_neg, mul_one, neg_lt_zero]

/-- The open upper half-plane $H^+ \subseteq \mathbb{R}^2$ is open. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane := by
  rw [upperHalfPlane_eq_halfSpace_lt]
  exact isOpen_lt (innerSL ℝ (WithLp.toLp 2 ![0, -1])).continuous continuous_const

/-- The open upper half-plane $H^+ \subseteq \mathbb{R}^2$ is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  rw [mem_upperHalfPlane] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

end Convex

namespace Metric

/-! ### 3. Funk Weak Metric, Minkowski Formulas, and Directed Triangle Inequality -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *Funk weak metric* $F_\Omega(x, y)$ on $\Omega \subseteq E$, defined as
$\log(\|x - a^+(x, y)\| / \|y - a^+(x, y)\|)$ when $x \ne y$ and $R(x, y) \not\subseteq \Omega$,
and $0$ otherwise. -/
noncomputable def funkDist (Ω : Set E) (x y : E) : ℝ := by
  classical
  exact if x ≠ y ∧ ¬ (Convex.euclideanRay x y ⊆ Ω) then
    Real.log (‖x - Convex.boundaryExitPt Ω x y‖ / ‖y - Convex.boundaryExitPt Ω x y‖)
  else 0

lemma funkDist_def (Ω : Set E) (x y : E)
    [Decidable (x ≠ y ∧ ¬ (Convex.euclideanRay x y ⊆ Ω))] :
    funkDist Ω x y =
      if x ≠ y ∧ ¬ (Convex.euclideanRay x y ⊆ Ω) then
        Real.log (‖x - Convex.boundaryExitPt Ω x y‖ / ‖y - Convex.boundaryExitPt Ω x y‖)
      else 0 := by
  dsimp only [funkDist]; split_ifs <;> rfl

/-- Diagonal vanishing $F_\Omega(x, x) = 0$. -/
@[simp, grind =]
theorem funkDist_self (Ω : Set E) (x : E) : funkDist Ω x x = 0 := by
  classical simp [funkDist_def]

/-- When $R(x, y) \subseteq \Omega$, the Funk distance vanishes: $F_\Omega(x, y) = 0$. -/
theorem funkDist_of_euclideanRay_subset {Ω : Set E} {x y : E}
    (hray : Convex.euclideanRay x y ⊆ Ω) : funkDist Ω x y = 0 := by
  classical simp [funkDist_def, hray]

/-- When $x \ne y$ and $R(x, y) \not\subseteq \Omega$, `funkDist Ω x y` equals
$\log(\|x - a^+(x, y)\| / \|y - a^+(x, y)\|)$. -/
theorem funkDist_of_not_euclideanRay_subset {Ω : Set E} {x y : E} (hxy : x ≠ y)
    (hray : ¬ (Convex.euclideanRay x y ⊆ Ω)) :
    funkDist Ω x y =
      Real.log (‖x - Convex.boundaryExitPt Ω x y‖ / ‖y - Convex.boundaryExitPt Ω x y‖) := by
  classical simp [funkDist_def, hxy, hray]

/-- Subtype-restricted real-valued Funk distance on $\Omega$. -/
noncomputable def funkSubDist (Ω : Set E) (x y : Ω) : ℝ := funkDist Ω x.val y.val

lemma funkSubDist_def (Ω : Set E) : funkSubDist Ω = fun x y : Ω ↦ funkDist Ω x.val y.val := rfl

@[simp, grind =]
lemma funkSubDist_apply (Ω : Set E) (x y : Ω) : funkSubDist Ω x y = funkDist Ω x.val y.val := rfl

/-- Subtype-restricted $\mathbb{R}_{\ge 0}^\infty$-valued Funk distance on $\Omega$. -/
noncomputable def funkEDist (Ω : Set E) (x y : Ω) : ℝ≥0∞ := ENNReal.ofReal (funkDist Ω x.val y.val)

lemma funkEDist_def (Ω : Set E) :
    funkEDist Ω = fun x y : Ω ↦ ENNReal.ofReal (funkDist Ω x.val y.val) := rfl

@[simp, grind =]
lemma funkEDist_apply (Ω : Set E) (x y : Ω) :
    funkEDist Ω x y = ENNReal.ofReal (funkDist Ω x.val y.val) := rfl

private lemma funkDist_eq_log_radialExtent_div {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hray : ¬ (Convex.euclideanRay x y ⊆ Ω)) :
    funkDist Ω x y =
      Real.log ((Convex.radialExtent Ω x (y - x)).toReal /
        ((Convex.radialExtent Ω x (y - x)).toReal - 1)) := by
  have hxy : x ≠ y := Convex.ne_of_not_euclideanRay_subset hx hray
  rw [funkDist_of_not_euclideanRay_subset hxy hray, Convex.norm_sub_boundaryExitPt_left,
    Convex.norm_sub_boundaryExitPt_right hopen hconv hx hy hray,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))]

/-- Nonnegativity of `funkDist Ω x y` for $x, y$ in an open convex set $\Omega$. -/
theorem funkDist_nonneg {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) : 0 ≤ funkDist Ω x y := by
  by_cases hray : Convex.euclideanRay x y ⊆ Ω
  · rw [funkDist_of_euclideanRay_subset hray]
  · rw [funkDist_eq_log_radialExtent_div hopen hconv hx hy hray]
    have hr1 := Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hy hray
    exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))

/-- On an open convex set $\Omega$, $F_\Omega(x, y) > 0$ iff $x \ne y$ and
$R(x, y) \not\subseteq \Omega$. -/
theorem funkDist_pos_iff {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    0 < funkDist Ω x y ↔ x ≠ y ∧ ¬ (Convex.euclideanRay x y ⊆ Ω) := by
  refine ⟨fun hpos ↦ ?_, fun ⟨_, hray⟩ ↦ ?_⟩
  · classical
    rw [funkDist_def] at hpos; split_ifs at hpos with hcond
    · exact hcond
    · exact False.elim ((lt_irrefl 0) hpos)
  · rw [funkDist_eq_log_radialExtent_div hopen hconv hx hy hray]
    have hr1 := Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hy hray
    exact Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))

/-- On an open convex set $\Omega$, $F_\Omega(x, y) = 0$ iff $x = y$ or
$R(x, y) \subseteq \Omega$. -/
theorem funkDist_eq_zero_iff {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    funkDist Ω x y = 0 ↔ x = y ∨ Convex.euclideanRay x y ⊆ Ω := by
  have hnn := funkDist_nonneg hopen hconv hx hy
  have hpos := funkDist_pos_iff hopen hconv hx hy
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot; linarith [hpos.mpr hnot]
  · rintro (rfl | hray); exacts [funkDist_self Ω x, funkDist_of_euclideanRay_subset hray]

/-- Unified forward Minkowski representation: for $x, y$ in an open convex set $\Omega$,
$F_\Omega(x, y) = -\log(1 - \mu_{\Omega, x}(y - x)^{\mathrm{toReal}})$, with
$1 - \mu_{\Omega, x}(y - x)^{\mathrm{toReal}} > 0$. -/
theorem funkDist_eq_neg_log_one_sub {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    funkDist Ω x y = -Real.log (1 - (Convex.minkowskiFun Ω x (y - x)).toReal) := by
  by_cases hray : Convex.euclideanRay x y ⊆ Ω
  · have hm0 : Convex.minkowskiFun Ω x (y - x) = 0 :=
      (Convex.minkowskiFun_eq_zero_iff hconv hx).mpr (Convex.euclideanRay_subset_iff.mp hray)
    rw [funkDist_of_euclideanRay_subset hray, hm0]; simp
  · rw [funkDist_eq_log_radialExtent_div hopen hconv hx hy hray, Convex.minkowskiFun_def,
      ENNReal.toReal_inv]
    set r := (Convex.radialExtent Ω x (y - x)).toReal
    have hr_pos : 0 < r :=
      zero_lt_one.trans (Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hy hray)
    have h1r : 1 - r⁻¹ = (r - 1) / r := by field_simp [hr_pos.ne']
    rw [h1r, ← Real.log_inv, inv_div]

/-- Unified reverse Minkowski representation: for $x, y$ in an open convex set $\Omega$,
$F_\Omega(y, x) = \log(1 + \mu_{\Omega, x}(x - y)^{\mathrm{toReal}})$. -/
theorem funkDist_eq_log_one_add {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    funkDist Ω y x = Real.log (1 + (Convex.minkowskiFun Ω x (x - y)).toReal) := by
  have hm_lt : Convex.minkowskiFun Ω x (x - y) < ⊤ :=
    Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) (x - y)
  have hr_pos : 0 < Convex.radialExtent Ω x (x - y) := by
    rwa [Convex.minkowskiFun_def, ENNReal.inv_lt_top] at hm_lt
  rcases eq_or_ne (Convex.radialExtent Ω x (x - y)) ⊤ with htop | hne_top
  · have htop_y : Convex.radialExtent Ω y (x - y) = ⊤ := by
      rw [Convex.radialExtent_sub_eq_one_add hx y, htop, add_top]
    rw [funkDist_of_euclideanRay_subset ((Convex.radialExtent_sub_eq_top_iff hconv hy).mp htop_y),
      Convex.minkowskiFun_def, htop]; simp
  · set s := (Convex.radialExtent Ω x (x - y)).toReal
    have hs_pos : 0 < s := ENNReal.toReal_pos hr_pos.ne' hne_top
    have hry : Convex.radialExtent Ω y (x - y) = ENNReal.ofReal (1 + s) := by
      rw [Convex.radialExtent_sub_eq_one_add hx y, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_add zero_le_one hs_pos.le]
    have hray : ¬ (Convex.euclideanRay y x ⊆ Ω) := fun hsub ↦
      ENNReal.ofReal_ne_top (hry ▸ (Convex.radialExtent_sub_eq_top_iff hconv hy).mpr hsub)
    rw [funkDist_eq_log_radialExtent_div hopen hconv hy hx hray, hry,
      ENNReal.toReal_ofReal (by linarith), Convex.minkowskiFun_def, ENNReal.toReal_inv]
    congr 1; change (1 + s) / (1 + s - 1) = 1 + s⁻¹; field_simp [hs_pos.ne']; ring

/-- Domain-inclusion antitonicity: if $\Omega \subseteq \Omega'$ are open convex sets and
$x, y \in \Omega$, then $F_{\Omega'}(x, y) \le F_\Omega(x, y)$. -/
theorem funkDist_anti {Ω Ω' : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hopen' : IsOpen Ω') (hconv' : Convex ℝ Ω') (hsub : Ω ⊆ Ω')
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    funkDist Ω' x y ≤ funkDist Ω x y := by
  rw [funkDist_eq_neg_log_one_sub hopen' hconv' (hsub hx) (hsub hy),
    funkDist_eq_neg_log_one_sub hopen hconv hx hy, neg_le_neg_iff]
  have htop : Convex.minkowskiFun Ω x (y - x) ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) _).ne
  have htoReal := ENNReal.toReal_mono htop (Convex.minkowskiFun_anti hsub x (y - x))
  have hlt1 := Convex.toReal_minkowskiFun_sub_lt_one hopen hconv hx hy
  exact Real.log_le_log (by linarith) (by linarith)

private lemma log_div_le_funkDist_of_lt_on_domain {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {f : E →L[ℝ] ℝ} {s : ℝ} (hf : ∀ w ∈ Ω, f w < s)
    {u v : E} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    Real.log ((s - f u) / (s - f v)) ≤ funkDist Ω u v := by
  have hu_pos : 0 < s - f u := sub_pos.mpr (hf u hu)
  have hv_pos : 0 < s - f v := sub_pos.mpr (hf v hv)
  rcases le_or_gt (s - f u) (s - f v) with hle | hgt
  · exact (Real.log_nonpos (div_nonneg hu_pos.le hv_pos.le) ((div_le_one hv_pos).mpr hle)).trans
      (funkDist_nonneg hopen hconv hu hv)
  · have hdiff_pos : 0 < f v - f u := by linarith
    set tH : ℝ := (s - f u) / (f v - f u)
    have htH_gt1 : 1 < tH := (one_lt_div hdiff_pos).mpr (by linarith)
    have htH_notMem : u + tH • (v - u) ∉ Ω := fun hmem ↦ by
      have hlt := hf _ hmem
      rw [map_add, map_smul, map_sub, smul_eq_mul,
        div_mul_cancel₀ (s - f u) hdiff_pos.ne'] at hlt
      linarith
    have hray : ¬ (Convex.euclideanRay u v ⊆ Ω) := fun hsub ↦
      htH_notMem (hsub ⟨tH, zero_le_one.trans htH_gt1.le, rfl⟩)
    have hrad_le : Convex.radialExtent Ω u (v - u) ≤ ENNReal.ofReal tH := by
      rw [Convex.radialExtent_def]; refine sSup_le ?_
      rintro _ ⟨t, ⟨_, htΩ⟩, rfl⟩
      have hlt := hf _ htΩ
      rw [map_add, map_smul, map_sub, smul_eq_mul] at hlt
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hdiff_pos).mpr (by linarith))
    set r := (Convex.radialExtent Ω u (v - u)).toReal
    have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub hopen hconv hu hv hray
    have hrtH : r ≤ tH :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrad_le).trans_eq
        (ENNReal.toReal_ofReal (zero_le_one.trans htH_gt1.le))
    have htH_sub_pos : 0 < tH - 1 := sub_pos.mpr htH_gt1
    have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
    have hquot_eq : (s - f u) / (s - f v) = tH / (tH - 1) := by
      have hsub_eq : tH - 1 = (s - f v) / (f v - f u) := by
        dsimp only [tH]; rw [div_sub_one hdiff_pos.ne']; ring_nf
      rw [hsub_eq, div_div_div_cancel_right₀ hdiff_pos.ne']
    have hquot_le : tH / (tH - 1) ≤ r / (r - 1) := by
      have h1 : tH / (tH - 1) = 1 + (tH - 1)⁻¹ := by field_simp [htH_sub_pos.ne']; ring
      have h2 : r / (r - 1) = 1 + (r - 1)⁻¹ := by field_simp [hr_sub_pos.ne']; ring
      rw [h1, h2]; gcongr
    rw [funkDist_eq_log_radialExtent_div hopen hconv hu hv hray, hquot_eq]
    exact Real.log_le_log (div_pos (zero_lt_one.trans htH_gt1) htH_sub_pos) hquot_le

/-- Directed triangle inequality for the Funk weak metric on any open convex subset $\Omega$ of a
real normed space: $F_\Omega(x, z) \le F_\Omega(x, y) + F_\Omega(y, z)$ for all $x, y, z \in
\Omega$. -/
theorem funkDist_triangle {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y z : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) :
    funkDist Ω x z ≤ funkDist Ω x y + funkDist Ω y z := by
  by_cases hray : Convex.euclideanRay x z ⊆ Ω
  · rw [funkDist_of_euclideanRay_subset hray]
    exact add_nonneg (funkDist_nonneg hopen hconv hx hy) (funkDist_nonneg hopen hconv hy hz)
  · set a := Convex.boundaryExitPt Ω x z
    have ha_fr : a ∈ frontier Ω := Convex.boundaryExitPt_mem_frontier hopen hconv hx hz hray
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen (hopen.interior_eq ▸ ha_fr.2)
    set s := f a
    set r := (Convex.radialExtent Ω x (z - x)).toReal
    have hr1 : 1 < r := Convex.one_lt_toReal_radialExtent_sub hopen hconv hx hz hray
    have hs_eq : s = f x + r * (f z - f x) := by
      dsimp only [s, a]; rw [Convex.boundaryExitPt_def, map_add, map_smul, map_sub, smul_eq_mul]
    have hx_pos : 0 < s - f x := sub_pos.mpr (hf x hx)
    have hy_pos : 0 < s - f y := sub_pos.mpr (hf y hy)
    have hz_pos : 0 < s - f z := sub_pos.mpr (hf z hz)
    have hdiff_ne : f z - f x ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hs_eq; linarith
    have hquot : r / (r - 1) = (s - f x) / (s - f z) := by
      rw [show s - f x = r * (f z - f x) by linarith,
        show s - f z = (r - 1) * (f z - f x) by linarith, mul_div_mul_right _ _ hdiff_ne]
    calc
      funkDist Ω x z = Real.log (r / (r - 1)) :=
        funkDist_eq_log_radialExtent_div hopen hconv hx hz hray
      _ = Real.log (((s - f x) / (s - f y)) * ((s - f y) / (s - f z))) := by
        rw [hquot, div_mul_div_cancel₀ hy_pos.ne']
      _ = Real.log ((s - f x) / (s - f y)) + Real.log ((s - f y) / (s - f z)) :=
        Real.log_mul (div_pos hx_pos hy_pos).ne' (div_pos hy_pos hz_pos).ne'
      _ ≤ funkDist Ω x y + funkDist Ω y z :=
        add_le_add (log_div_le_funkDist_of_lt_on_domain hopen hconv hf hx hy)
          (log_div_le_funkDist_of_lt_on_domain hopen hconv hf hy hz)

/-- On an open convex set $\Omega$, `funkSubDist Ω` is a real-valued quasi-pseudometric. -/
theorem isQuasiPseudometric_funkSubDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    QuasiUniformity.IsQuasiPseudometric (funkSubDist Ω) :=
  QuasiUniformity.isQuasiPseudometric_iff.mpr
    ⟨QuasiUniformity.isPremetric_iff.mpr
      ⟨fun x y ↦ funkDist_nonneg hopen hconv x.property y.property,
        fun x ↦ funkDist_self Ω x.val⟩,
     fun x y z ↦ funkDist_triangle hopen hconv x.property y.property z.property⟩

/-- On an open convex set $\Omega$, `funkEDist Ω` is an extended weak metric. -/
theorem isWeakEMetric_funkEDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    IsWeakEMetric (funkEDist Ω) :=
  isWeakEMetric_ofReal_of_isQuasiPseudometric (isQuasiPseudometric_funkSubDist hopen hconv)

/-- For every subset $\Omega \subseteq E$, `funkEDist Ω` is everywhere finite (`< ⊤`). -/
theorem isFinite_funkEDist (Ω : Set E) : IsWeakEMetric.IsFinite (funkEDist Ω) :=
  isFinite_ofReal (funkSubDist Ω)

/-- On an open convex set $\Omega$, `(funkEDist Ω x y).toReal = funkSubDist Ω x y`. -/
theorem toReal_funkEDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (x y : Ω) :
    (funkEDist Ω x y).toReal = funkSubDist Ω x y :=
  ENNReal.toReal_ofReal (funkDist_nonneg hopen hconv x.property y.property)

/-! ### 4. Funk Balls and Spheres in $\Omega$ -/

/-- Forward (right) Funk open ball $B^+_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(x, y) <
\rho\}$. -/
def funkForwardOpenBall (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω x y < ρ}

lemma funkForwardOpenBall_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkForwardOpenBall Ω x ρ = {y ∈ Ω | funkDist Ω x y < ρ} := rfl

@[simp, grind =]
lemma mem_funkForwardOpenBall {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkForwardOpenBall Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω x y < ρ := Iff.rfl

/-- Backward (left) Funk open ball $B^-_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(y, x) <
\rho\}$. -/
def funkBackwardOpenBall (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω y x < ρ}

lemma funkBackwardOpenBall_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkBackwardOpenBall Ω x ρ = {y ∈ Ω | funkDist Ω y x < ρ} := rfl

@[simp, grind =]
lemma mem_funkBackwardOpenBall {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkBackwardOpenBall Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω y x < ρ := Iff.rfl

/-- Forward (right) Funk closed ball
$\overline{B}^+_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(x, y) \le \rho\}$. -/
def funkForwardClosedBall (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω x y ≤ ρ}

lemma funkForwardClosedBall_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkForwardClosedBall Ω x ρ = {y ∈ Ω | funkDist Ω x y ≤ ρ} := rfl

@[simp, grind =]
lemma mem_funkForwardClosedBall {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkForwardClosedBall Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω x y ≤ ρ := Iff.rfl

/-- Backward (left) Funk closed ball
$\overline{B}^-_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(y, x) \le \rho\}$. -/
def funkBackwardClosedBall (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω y x ≤ ρ}

lemma funkBackwardClosedBall_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkBackwardClosedBall Ω x ρ = {y ∈ Ω | funkDist Ω y x ≤ ρ} := rfl

@[simp, grind =]
lemma mem_funkBackwardClosedBall {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkBackwardClosedBall Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω y x ≤ ρ := Iff.rfl

/-- Forward (right) Funk sphere $S^+_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(x, y) =
\rho\}$. -/
def funkForwardSphere (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω x y = ρ}

lemma funkForwardSphere_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkForwardSphere Ω x ρ = {y ∈ Ω | funkDist Ω x y = ρ} := rfl

@[simp, grind =]
lemma mem_funkForwardSphere {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkForwardSphere Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω x y = ρ := Iff.rfl

/-- Backward (left) Funk sphere $S^-_\Omega(x, \rho) = \{y \in \Omega \mid F_\Omega(y, x) =
\rho\}$. -/
def funkBackwardSphere (Ω : Set E) (x : E) (ρ : ℝ) : Set E := {y ∈ Ω | funkDist Ω y x = ρ}

lemma funkBackwardSphere_def (Ω : Set E) (x : E) (ρ : ℝ) :
    funkBackwardSphere Ω x ρ = {y ∈ Ω | funkDist Ω y x = ρ} := rfl

@[simp, grind =]
lemma mem_funkBackwardSphere {Ω : Set E} {x y : E} {ρ : ℝ} :
    y ∈ funkBackwardSphere Ω x ρ ↔ y ∈ Ω ∧ funkDist Ω y x = ρ := Iff.rfl

/-- Subtype-image bridge for `funkForwardOpenBall`. -/
theorem image_val_forwardOpenBall_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val '' QuasiUniformity.forwardOpenBall (funkSubDist Ω) ⟨x, hx⟩ ρ =
      funkForwardOpenBall Ω x ρ := by ext y; simp [and_comm]

/-- Subtype-image bridge for `funkBackwardOpenBall`. -/
theorem image_val_backwardOpenBall_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val '' backwardOpenBall (funkSubDist Ω) ⟨x, hx⟩ ρ =
      funkBackwardOpenBall Ω x ρ := by ext y; simp [and_comm]

/-- Subtype-image bridge for `funkForwardClosedBall`. -/
theorem image_val_forwardClosedBall_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val '' QuasiUniformity.forwardClosedBall (funkSubDist Ω) ⟨x, hx⟩ ρ =
      funkForwardClosedBall Ω x ρ := by ext y; simp [and_comm]

/-- Subtype-image bridge for `funkBackwardClosedBall`. -/
theorem image_val_backwardClosedBall_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val ''
        QuasiUniformity.forwardClosedBall (QuasiUniformity.dualPremetric (funkSubDist Ω))
          ⟨x, hx⟩ ρ =
      funkBackwardClosedBall Ω x ρ := by ext y; simp [and_comm]

/-- Subtype-image bridge for `funkForwardSphere`. -/
theorem image_val_forwardSphere_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val '' forwardSphere (funkSubDist Ω) ⟨x, hx⟩ ρ =
      funkForwardSphere Ω x ρ := by ext y; simp [and_comm]

/-- Subtype-image bridge for `funkBackwardSphere`. -/
theorem image_val_backwardSphere_funkSubDist {Ω : Set E} {x : E} (hx : x ∈ Ω) (ρ : ℝ) :
    Subtype.val '' backwardSphere (funkSubDist Ω) ⟨x, hx⟩ ρ =
      funkBackwardSphere Ω x ρ := by ext y; simp [and_comm]

/-! ### 5. Degeneracy on `Set.univ` and Affine Isometric Invariance -/

/-- On the entire ambient space `Set.univ`, the Funk weak metric vanishes identically. -/
@[simp, grind =]
theorem funkDist_univ (x y : E) : funkDist (Set.univ : Set E) x y = 0 :=
  funkDist_of_euclideanRay_subset (Set.subset_univ _)

private lemma affineIsometry_apply_add_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : F →ᵃⁱ[ℝ] E) (u v : F) (t : ℝ) :
    Φ (u + t • (v - u)) = Φ u + t • (Φ v - Φ u) := by
  have hvadd : u + t • (v - u) = (t • (v -ᵥ u)) +ᵥ u := by simp [vsub_eq_sub, vadd_eq_add, add_comm]
  rw [hvadd, Φ.map_vadd, map_smul, Φ.map_vsub]; simp [vsub_eq_sub, vadd_eq_add, add_comm]

/-- Invariance of `funkDist` under arbitrary affine isometric embeddings $\Phi : F \to^{\mathrm{ai}}
E$: $F_{\Phi^{-1}(\Omega)}(u, v) = F_\Omega(\Phi(u), \Phi(v))$. -/
@[simp, grind =]
theorem funkDist_preimage_affineIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : F →ᵃⁱ[ℝ] E) (Ω : Set E) (u v : F) :
    funkDist (Φ ⁻¹' Ω) u v = funkDist Ω (Φ u) (Φ v) := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hray_iff : Convex.euclideanRay u v ⊆ Φ ⁻¹' Ω ↔
        Convex.euclideanRay (Φ u) (Φ v) ⊆ Ω := by
      simp only [Convex.euclideanRay_subset_iff, mem_preimage, affineIsometry_apply_add_smul_sub]
    by_cases hray : Convex.euclideanRay u v ⊆ Φ ⁻¹' Ω
    · rw [funkDist_of_euclideanRay_subset hray,
        funkDist_of_euclideanRay_subset (hray_iff.mp hray)]
    · have hrad_eq : Convex.radialExtent (Φ ⁻¹' Ω) u (v - u) =
          Convex.radialExtent Ω (Φ u) (Φ v - Φ u) := by
        simp only [Convex.radialExtent_def, mem_preimage, affineIsometry_apply_add_smul_sub]
      have hexit : Φ (Convex.boundaryExitPt (Φ ⁻¹' Ω) u v) =
          Convex.boundaryExitPt Ω (Φ u) (Φ v) := by
        rw [Convex.boundaryExitPt_def, affineIsometry_apply_add_smul_sub, hrad_eq,
          Convex.boundaryExitPt_def]
      rw [funkDist_of_not_euclideanRay_subset huv hray,
        funkDist_of_not_euclideanRay_subset (Φ.injective.ne huv) (hray ∘ hray_iff.mpr),
        ← dist_eq_norm, ← dist_eq_norm,
        ← Φ.dist_map u (Convex.boundaryExitPt (Φ ⁻¹' Ω) u v),
        ← Φ.dist_map v (Convex.boundaryExitPt (Φ ⁻¹' Ω) u v),
        hexit, dist_eq_norm, dist_eq_norm]

/-- Invariance of `funkDist` under affine isometric equivalences $\Phi : F \simeq^{\mathrm{ai}}
E$. -/
@[simp, grind =]
theorem funkDist_preimage_affineIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : F ≃ᵃⁱ[ℝ] E) (Ω : Set E) (u v : F) :
    funkDist (Φ ⁻¹' Ω) u v = funkDist Ω (Φ u) (Φ v) :=
  funkDist_preimage_affineIsometry Φ.toAffineIsometry Ω u v

/-- Affine subspace restriction via `AffineSubspace.subtypeₐᵢ` and an affine isometric embedding
$\Phi : F \to^{\mathrm{ai}} A$ into a nonempty affine subspace $A \subseteq E$. -/
theorem funkDist_preimage_affineSubspace_affineIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : AffineSubspace ℝ E) [Nonempty A] (Φ : F →ᵃⁱ[ℝ] A) (Ω : Set E)
    (u v : F) :
    funkDist (Φ ⁻¹' (A.subtypeₐᵢ ⁻¹' Ω)) u v =
      funkDist Ω (A.subtypeₐᵢ (Φ u)) (A.subtypeₐᵢ (Φ v)) :=
  funkDist_preimage_affineIsometry (A.subtypeₐᵢ.comp Φ) Ω u v

/-- Affine subspace restriction via `AffineSubspace.subtypeₐᵢ` and an affine isometric equivalence
$\Phi : F \simeq^{\mathrm{ai}} A$: the intrinsic Funk metric on $\Phi^{-1}(\Omega \cap A)$ equals
the restriction of $F_\Omega$. -/
theorem funkDist_preimage_affineSubspace_equiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : AffineSubspace ℝ E) [Nonempty A] (Φ : F ≃ᵃⁱ[ℝ] A) (Ω : Set E)
    (u v : F) :
    funkDist ((fun w : F ↦ (Φ w : E)) ⁻¹' (Ω ∩ (A : Set E))) u v =
      funkDist Ω (A.subtypeₐᵢ (Φ u)) (A.subtypeₐᵢ (Φ v)) := by
  have hpre : (fun w : F ↦ (Φ w : E)) ⁻¹' (Ω ∩ (A : Set E)) =
      Φ.toAffineIsometry ⁻¹' (A.subtypeₐᵢ ⁻¹' Ω) := by ext w; simp
  rw [hpre]
  exact funkDist_preimage_affineSubspace_affineIsometry A Φ.toAffineIsometry Ω u v

/-! ### 6. Two-Sided Euclidean Ball Comparisons, Strong Separation, and Topology Equivalence -/

private lemma div_le_toReal_minkowskiFun_of_subset_ball {Ω : Set E} (hopen : IsOpen Ω)
    {x : E} {R : ℝ} (hR : 0 < R) (hsub : Ω ⊆ Metric.ball x R) (hx : x ∈ Ω) (ξ : E) :
    ‖ξ‖ / R ≤ (Convex.minkowskiFun Ω x ξ).toReal := by
  have hmink : ENNReal.ofReal (‖ξ‖ / R) ≤ Convex.minkowskiFun Ω x ξ :=
    Convex.minkowskiFun_ball_center x hR ξ ▸ Convex.minkowskiFun_anti hsub x ξ
  have htop : Convex.minkowskiFun Ω x ξ ≠ ⊤ :=
    (Convex.minkowskiFun_lt_top_of_mem_interior (hopen.interior_eq.symm ▸ hx) ξ).ne
  exact (ENNReal.toReal_ofReal (div_nonneg (norm_nonneg ξ) hR.le)).symm.trans_le
    (ENNReal.toReal_mono htop hmink)

private lemma toReal_minkowskiFun_le_div_of_ball_subset {Ω : Set E}
    {x : E} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball x r ⊆ Ω) (ξ : E) :
    (Convex.minkowskiFun Ω x ξ).toReal ≤ ‖ξ‖ / r := by
  have hmink : Convex.minkowskiFun Ω x ξ ≤ ENNReal.ofReal (‖ξ‖ / r) :=
    Convex.minkowskiFun_ball_center x hr ξ ▸ Convex.minkowskiFun_anti hsub x ξ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmink).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (norm_nonneg ξ) hr.le))

/-- Forward lower bound: if $\Omega \subseteq B(x, R)$ is open and convex and $x, y \in \Omega$,
then $-\log(1 - \|y - x\| / R) \le F_\Omega(x, y)$. -/
theorem neg_log_one_sub_div_le_funkDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} {R : ℝ} (hsub : Ω ⊆ Metric.ball x R) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    -Real.log (1 - ‖y - x‖ / R) ≤ funkDist Ω x y := by
  have hR : 0 < R := by simpa using hsub hx
  have hle := div_le_toReal_minkowskiFun_of_subset_ball hopen hR hsub hx (y - x)
  have hlt1 := Convex.toReal_minkowskiFun_sub_lt_one hopen hconv hx hy
  rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy, neg_le_neg_iff]
  exact Real.log_le_log (by linarith) (by linarith)

/-- Forward upper bound: if $B(x, r) \subseteq \Omega$ for open convex $\Omega$, $y \in \Omega$,
and $\|y - x\| < r$, then $F_\Omega(x, y) \le -\log(1 - \|y - x\| / r)$. -/
theorem funkDist_le_neg_log_one_sub_div {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} {r : ℝ} (hsub : Metric.ball x r ⊆ Ω) (hy : y ∈ Ω) (hyr : ‖y - x‖ < r) :
    funkDist Ω x y ≤ -Real.log (1 - ‖y - x‖ / r) := by
  have hr : 0 < r := (norm_nonneg (y - x)).trans_lt hyr
  have hle := toReal_minkowskiFun_le_div_of_ball_subset hr hsub (y - x)
  have hdiv_lt : ‖y - x‖ / r < 1 := (div_lt_one hr).mpr hyr
  rw [funkDist_eq_neg_log_one_sub hopen hconv (hsub (Metric.mem_ball_self hr)) hy, neg_le_neg_iff]
  exact Real.log_le_log (by linarith) (by linarith)

/-- Backward lower bound: if $\Omega \subseteq B(x, R)$ is open and convex and $x, y \in \Omega$,
then $\log(1 + \|y - x\| / R) \le F_\Omega(y, x)$. -/
theorem log_one_add_div_le_funkDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} {R : ℝ} (hsub : Ω ⊆ Metric.ball x R) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    Real.log (1 + ‖y - x‖ / R) ≤ funkDist Ω y x := by
  have hR : 0 < R := by simpa using hsub hx
  have hle : ‖y - x‖ / R ≤ (Convex.minkowskiFun Ω x (x - y)).toReal := by
    rw [norm_sub_rev]; exact div_le_toReal_minkowskiFun_of_subset_ball hopen hR hsub hx (x - y)
  rw [funkDist_eq_log_one_add hopen hconv hx hy]
  exact Real.log_le_log (by positivity) (by linarith)

/-- Backward upper bound: if $B(x, r) \subseteq \Omega$ ($r > 0$) for open convex $\Omega$ and
$y \in \Omega$, then $F_\Omega(y, x) \le \log(1 + \|y - x\| / r)$. -/
theorem funkDist_le_log_one_add_div {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x y : E} {r : ℝ} (hr : 0 < r) (hsub : Metric.ball x r ⊆ Ω) (hy : y ∈ Ω) :
    funkDist Ω y x ≤ Real.log (1 + ‖y - x‖ / r) := by
  have hle : (Convex.minkowskiFun Ω x (x - y)).toReal ≤ ‖y - x‖ / r := by
    rw [norm_sub_rev]; exact toReal_minkowskiFun_le_div_of_ball_subset hr hsub (x - y)
  rw [funkDist_eq_log_one_add hopen hconv (hsub (Metric.mem_ball_self hr)) hy]
  exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg) (by linarith)

/-- Combined two-sided comparison bounds when $B(x, r) \subseteq \Omega \subseteq B(x, R)$
($0 < r$) for an open convex domain $\Omega$ and $y \in \Omega$. -/
theorem funkDist_bounds_of_ball_subset_of_subset_ball {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x y : E} {r R : ℝ} (hr : 0 < r) (hsub_r : Metric.ball x r ⊆ Ω)
    (hsub_R : Ω ⊆ Metric.ball x R) (hy : y ∈ Ω) :
    -Real.log (1 - ‖y - x‖ / R) ≤ funkDist Ω x y ∧
      (‖y - x‖ < r → funkDist Ω x y ≤ -Real.log (1 - ‖y - x‖ / r)) ∧
      Real.log (1 + ‖y - x‖ / R) ≤ funkDist Ω y x ∧
      funkDist Ω y x ≤ Real.log (1 + ‖y - x‖ / r) := by
  have hx : x ∈ Ω := hsub_r (Metric.mem_ball_self hr)
  exact ⟨neg_log_one_sub_div_le_funkDist hopen hconv hsub_R hx hy,
    funkDist_le_neg_log_one_sub_div hopen hconv hsub_r hy,
    log_one_add_div_le_funkDist hopen hconv hsub_R hx hy,
    funkDist_le_log_one_add_div hopen hconv hr hsub_r hy⟩

private lemma exists_ball_and_superset_ball {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (x : Ω) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.ball x.val r ⊆ Ω ∧ Ω ⊆ Metric.ball x.val R := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen x.val x.property
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall x.val
  set R := max r (|R₀| + 1)
  refine ⟨r, R, hr_pos, le_max_left _ _, hball, fun z hz ↦ ?_⟩
  exact Metric.mem_ball.mpr ((hR₀ hz).trans_lt
    ((le_abs_self R₀).trans_lt ((lt_add_one |R₀|).trans_le (le_max_right r (|R₀| + 1)))))

/-- On a bounded open convex domain $\Omega$, `funkSubDist Ω` is a real-valued weak metric
(`Metric.IsWeakMetric`). -/
theorem isWeakMetric_funkSubDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) : IsWeakMetric (funkSubDist Ω) := by
  refine ⟨isQuasiPseudometric_funkSubDist hopen hconv, fun x y h0 ↦ ?_⟩
  obtain ⟨r, R, hr_pos, hrR, _, hsub⟩ := exists_ball_and_superset_ball hopen hbdd x
  have hR_pos : 0 < R := hr_pos.trans_le hrR
  have hlow := neg_log_one_sub_div_le_funkDist hopen hconv hsub x.property y.property
  rw [funkSubDist_apply] at h0; rw [h0] at hlow
  by_contra hne
  have hyx_pos : 0 < ‖y.val - x.val‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Ne.symm hne)))
  have hyx_lt : ‖y.val - x.val‖ < R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hsub y.property
  linarith [Real.log_neg (sub_pos.mpr ((div_lt_one hR_pos).mpr hyx_lt))
    (sub_lt_self 1 (div_pos hyx_pos hR_pos))]

/-- On a bounded open convex domain $\Omega$, `funkEDist Ω` is strongly separating. -/
theorem isStronglySeparating_funkEDist {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsWeakEMetric.IsStronglySeparating (funkEDist Ω) :=
  (isWeakMetric_funkSubDist hopen hconv hbdd).isStronglySeparating_ofReal

/-- On a bounded open convex domain $\Omega$, the forward weak-metric topology
`Metric.weakMetricTopology (funkSubDist Ω)` coincides with the Euclidean subspace topology on
$\Omega$. -/
theorem weakMetricTopology_funkSubDist_eq {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    weakMetricTopology (funkSubDist Ω) = (instTopologicalSpaceSubtype : TopologicalSpace Ω) := by
  refine (weakMetricTopology_eq_of_haveEquivalentSmallBalls
    ⟨fun x η hη ↦ ?_, fun x ε hε ↦ ?_⟩).trans weakMetricTopology_dist
  · obtain ⟨r, _, hr_pos, _, hball_r, _⟩ := exists_ball_and_superset_ball hopen hbdd x
    have hexp_lt : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set δ := r * (1 - Real.exp (-η))
    refine ⟨δ, mul_pos hr_pos (sub_pos.mpr hexp_lt), fun y hy ↦ ?_⟩
    have hdist : ‖y.val - x.val‖ < δ := by
      simpa [QuasiUniformity.mem_forwardOpenBall, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        using hy
    have hδ_lt_r : δ < r := mul_lt_of_lt_one_right hr_pos (sub_lt_self 1 (Real.exp_pos (-η)))
    have hup :=
      funkDist_le_neg_log_one_sub_div hopen hconv hball_r y.property (hdist.trans hδ_lt_r)
    have hdiv : ‖y.val - x.val‖ / r < 1 - Real.exp (-η) :=
      (div_lt_iff₀' hr_pos).mpr (by dsimp [δ] at hdist; linarith)
    have hlog := Real.log_lt_log (Real.exp_pos (-η)) (by linarith : Real.exp (-η) < 1 - _)
    rw [Real.log_exp] at hlog
    exact QuasiUniformity.mem_forwardOpenBall.mpr (by rw [funkSubDist_apply]; linarith)
  · obtain ⟨_, R, hr_pos, hrR, _, hball_R⟩ := exists_ball_and_superset_ball hopen hbdd x
    have hR_pos : 0 < R := hr_pos.trans_le hrR
    set ε' := min ε (R / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos hR_pos)
    have hε'_lt_R : ε' < R := (min_le_right ε (R / 2)).trans_lt (half_lt_self hR_pos)
    have h1_pos : 0 < 1 - ε' / R := sub_pos.mpr ((div_lt_one hR_pos).mpr hε'_lt_R)
    have h1_lt : 1 - ε' / R < 1 := sub_lt_self 1 (div_pos hε'_pos hR_pos)
    set η := -Real.log (1 - ε' / R)
    refine ⟨η, by dsimp [η]; linarith [Real.log_neg h1_pos h1_lt], fun y hy ↦ ?_⟩
    have hlow := neg_log_one_sub_div_le_funkDist hopen hconv hball_R x.property y.property
    have hy' : funkDist Ω x.val y.val < η := by
      simpa [QuasiUniformity.mem_forwardOpenBall, funkSubDist_apply] using hy
    have hyR : ‖y.val - x.val‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hball_R y.property
    have hsub_lt : 1 - ε' / R < 1 - ‖y.val - x.val‖ / R :=
      (Real.log_lt_log_iff h1_pos (sub_pos.mpr ((div_lt_one hR_pos).mpr hyR))).mp
        (by dsimp [η] at hy'; linarith)
    have hnorm_lt : ‖y.val - x.val‖ < ε' := (div_lt_div_iff_of_pos_right hR_pos).mp (by linarith)
    exact QuasiUniformity.mem_forwardOpenBall.mpr (by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      exact hnorm_lt.trans_le (min_le_left ε (R / 2)))

/-- On a bounded open convex domain $\Omega$, the backward weak-metric topology
`Metric.weakMetricTopology (QuasiUniformity.dualPremetric (funkSubDist Ω))` coincides with the
Euclidean subspace topology on $\Omega$. -/
theorem weakMetricTopology_dualPremetric_funkSubDist_eq {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hbdd : Bornology.IsBounded Ω) :
    weakMetricTopology (QuasiUniformity.dualPremetric (funkSubDist Ω)) =
      (instTopologicalSpaceSubtype : TopologicalSpace Ω) := by
  refine (weakMetricTopology_eq_of_haveEquivalentSmallBalls
    ⟨fun x η hη ↦ ?_, fun x ε hε ↦ ?_⟩).trans weakMetricTopology_dist
  · obtain ⟨r, _, hr_pos, _, hball_r, _⟩ := exists_ball_and_superset_ball hopen hbdd x
    set δ := r * (Real.exp η - 1)
    refine ⟨δ, mul_pos hr_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hη)), fun y hy ↦ ?_⟩
    have hdist : ‖y.val - x.val‖ < δ := by
      simpa [QuasiUniformity.mem_forwardOpenBall, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        using hy
    have hup := funkDist_le_log_one_add_div hopen hconv hr_pos hball_r y.property
    have hdiv : ‖y.val - x.val‖ / r < Real.exp η - 1 :=
      (div_lt_iff₀' hr_pos).mpr (by dsimp [δ] at hdist; linarith)
    have hlog := Real.log_lt_log (by positivity)
      (by linarith : 1 + ‖y.val - x.val‖ / r < Real.exp η)
    rw [Real.log_exp] at hlog
    exact QuasiUniformity.mem_forwardOpenBall.mpr (by
      rw [QuasiUniformity.dualPremetric_apply, funkSubDist_apply]; exact hup.trans_lt hlog)
  · obtain ⟨_, R, hr_pos, hrR, _, hball_R⟩ := exists_ball_and_superset_ball hopen hbdd x
    have hR_pos : 0 < R := hr_pos.trans_le hrR
    set η := Real.log (1 + ε / R)
    refine ⟨η, Real.log_pos (lt_add_of_pos_right 1 (div_pos hε hR_pos)), fun y hy ↦ ?_⟩
    have hlow := log_one_add_div_le_funkDist hopen hconv hball_R x.property y.property
    have hy' : funkDist Ω y.val x.val < η := by
      simpa [QuasiUniformity.mem_forwardOpenBall, QuasiUniformity.dualPremetric_apply,
        funkSubDist_apply] using hy
    have h1_lt : 1 + ‖y.val - x.val‖ / R < 1 + ε / R :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp (hlow.trans_lt hy')
    exact QuasiUniformity.mem_forwardOpenBall.mpr (by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      exact (div_lt_div_iff_of_pos_right hR_pos).mp (by linarith))

/-- Forward sequential convergence equivalence on a bounded open convex domain $\Omega$:
$F_\Omega(x, u_k) \to 0 \iff u_k \to x$. -/
theorem tendsto_funkDist_right_zero_iff {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) {u : ℕ → E} (hu : ∀ k, u k ∈ Ω) :
    Tendsto (fun k ↦ funkDist Ω x (u k)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 x) := by
  let x' : Ω := ⟨x, hx⟩
  let u' : ℕ → Ω := fun k ↦ ⟨u k, hu k⟩
  have hqp := isQuasiPseudometric_funkSubDist hopen hconv
  have htop := (tendsto_nhds_weakMetricTopology_iff hqp (l := atTop) (f := u') (x := x')).symm
  rw [weakMetricTopology_funkSubDist_eq hopen hconv hbdd] at htop
  exact htop.trans tendsto_subtype_rng

/-- Backward sequential convergence equivalence on a bounded open convex domain $\Omega$:
$F_\Omega(u_k, x) \to 0 \iff u_k \to x$. -/
theorem tendsto_funkDist_left_zero_iff {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hbdd : Bornology.IsBounded Ω) {x : E} (hx : x ∈ Ω) {u : ℕ → E} (hu : ∀ k, u k ∈ Ω) :
    Tendsto (fun k ↦ funkDist Ω (u k) x) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 x) := by
  let x' : Ω := ⟨x, hx⟩
  let u' : ℕ → Ω := fun k ↦ ⟨u k, hu k⟩
  have hqp := QuasiUniformity.isQuasiPseudometric_dualPremetric_iff.mpr
    (isQuasiPseudometric_funkSubDist hopen hconv)
  have htop := (tendsto_nhds_weakMetricTopology_iff hqp (l := atTop) (f := u') (x := x')).symm
  rw [weakMetricTopology_dualPremetric_funkSubDist_eq hopen hconv hbdd] at htop
  exact htop.trans tendsto_subtype_rng

/-! ### 7. Intersection Formula, Boundary Blow-Up, Reverse Boundedness, and Unboundedness -/

/-- Intersection formula: for open convex subsets $\Omega_1, \Omega_2 \subseteq E$ and
$x, y \in \Omega_1 \cap \Omega_2$,
$F_{\Omega_1 \cap \Omega_2}(x, y) = \max(F_{\Omega_1}(x, y), F_{\Omega_2}(x, y))$. -/
theorem funkDist_inter {Ω₁ Ω₂ : Set E} (hopen₁ : IsOpen Ω₁) (hconv₁ : Convex ℝ Ω₁)
    (hopen₂ : IsOpen Ω₂) (hconv₂ : Convex ℝ Ω₂)
    {x y : E} (hx : x ∈ Ω₁ ∩ Ω₂) (hy : y ∈ Ω₁ ∩ Ω₂) :
    funkDist (Ω₁ ∩ Ω₂) x y = max (funkDist Ω₁ x y) (funkDist Ω₂ x y) := by
  have hopen := hopen₁.inter hopen₂
  have hconv := hconv₁.inter hconv₂
  refine le_antisymm ?_ (max_le
    (funkDist_anti hopen hconv hopen₁ hconv₁ inter_subset_left hx hy)
    (funkDist_anti hopen hconv hopen₂ hconv₂ inter_subset_right hx hy))
  rw [funkDist_eq_neg_log_one_sub hopen hconv hx hy,
    Convex.minkowskiFun_inter hconv₁ hconv₂ hx (y - x)]
  rcases le_total (Convex.minkowskiFun Ω₁ x (y - x)) (Convex.minkowskiFun Ω₂ x (y - x)) with h | h
  · rw [max_eq_right h, ← funkDist_eq_neg_log_one_sub hopen₂ hconv₂ hx.2 hy.2]
    exact le_max_right _ _
  · rw [max_eq_left h, ← funkDist_eq_neg_log_one_sub hopen₁ hconv₁ hx.1 hy.1]
    exact le_max_left _ _

/-- Forward boundary blow-up: if $x \in \Omega$ and $u_k \in \Omega$ converges in $E$ to a boundary
point $b \in \partial\Omega$ of an open convex set $\Omega$, then $F_\Omega(x, u_k) \to \infty$. -/
theorem tendsto_funkDist_atTop_of_tendsto_frontier {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x b : E} (hx : x ∈ Ω) (hb : b ∈ frontier Ω)
    {u : ℕ → E} (hu : ∀ k, u k ∈ Ω) (htend : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun k ↦ funkDist Ω x (u k)) atTop atTop := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hopen (hopen.interior_eq ▸ hb.2)
  set s := f b
  have hx_pos : 0 < s - f x := sub_pos.mpr (hf x hx)
  refine Filter.tendsto_atTop.mpr fun M ↦ ?_
  set δ := (s - f x) / Real.exp (max M 1)
  have htend_sub : Tendsto (fun k ↦ s - f (u k)) atTop (𝓝 0) := by
    simpa [s, sub_self] using
      (tendsto_const_nhds (x := s)).sub (f.continuous.tendsto b |>.comp htend)
  filter_upwards [(Metric.tendsto_nhds.mp htend_sub) δ (div_pos hx_pos (Real.exp_pos _))] with k hk
  have huk_pos : 0 < s - f (u k) := sub_pos.mpr (hf (u k) (hu k))
  rw [Real.dist_eq, sub_zero, abs_of_pos huk_pos] at hk
  have hexp_le : Real.exp (max M 1) ≤ (s - f x) / (s - f (u k)) :=
    (le_div_iff₀ huk_pos).mpr ((lt_div_iff₀' (Real.exp_pos _)).mp hk).le
  have hlog_le : max M 1 ≤ Real.log ((s - f x) / (s - f (u k))) := by
    rw [← Real.log_exp (max M 1)]; exact Real.log_le_log (Real.exp_pos _) hexp_le
  exact (le_max_left M 1).trans (hlog_le.trans
    (log_div_le_funkDist_of_lt_on_domain hopen hconv hf hx (hu k)))

/-- Reverse boundedness: if $\Omega$ is open and convex, $x \in \Omega$, and $u_k \in \Omega$
converges in $E$, then $\{F_\Omega(u_k, x) \mid k \in \mathbb{N}\}$ is bounded above. -/
theorem bddAbove_range_funkDist_of_tendsto {Ω : Set E} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    {x b : E} (hx : x ∈ Ω) {u : ℕ → E} (hu : ∀ k, u k ∈ Ω) (htend : Tendsto u atTop (𝓝 b)) :
    BddAbove (Set.range fun k ↦ funkDist Ω (u k) x) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  obtain ⟨M, hM⟩ := ((htend.sub tendsto_const_nhds).norm).bddAbove_range
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0 - x)).trans (hM ⟨0, rfl⟩)
  refine ⟨Real.log (1 + M / r), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (funkDist_le_log_one_add_div hopen hconv hr_pos hball (hu k)).trans
    (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right (hM ⟨k, rfl⟩) hr_pos.le) 1))

/-- Combined boundary behavior: as $u_k \in \Omega$ converges to $b \in \partial\Omega$,
$F_\Omega(x, u_k) \to \infty$ while $(F_\Omega(u_k, x))_{k \in \mathbb{N}}$ remains bounded
above. -/
theorem funkDist_tendsto_atTop_and_bddAbove_of_tendsto_frontier {Ω : Set E} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {x b : E} (hx : x ∈ Ω) (hb : b ∈ frontier Ω)
    {u : ℕ → E} (hu : ∀ k, u k ∈ Ω) (htend : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun k ↦ funkDist Ω x (u k)) atTop atTop ∧
      BddAbove (Set.range fun k ↦ funkDist Ω (u k) x) :=
  ⟨tendsto_funkDist_atTop_of_tendsto_frontier hopen hconv hx hb hu htend,
   bddAbove_range_funkDist_of_tendsto hopen hconv hx hu htend⟩

/-- Every nonempty proper open convex subset $\Omega \subsetneq E$ has an unbounded Funk weak
metric on $\Omega \times \Omega$. -/
theorem not_bddAbove_range_funkDist {Ω : Set E} (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (hne_univ : Ω ≠ Set.univ) :
    ¬ BddAbove (Set.range fun p : Ω × Ω ↦ funkDist Ω p.1.val p.2.val) := by
  obtain ⟨x, hx⟩ := hne
  have hex_not : ∃ z : E, z ∉ Ω := by
    by_contra hall; push Not at hall; exact hne_univ (eq_univ_of_forall hall)
  obtain ⟨z, hz_not⟩ := hex_not
  have hzx_ne : z - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hz_not (h ▸ hx)
  have hlt_top : Convex.radialExtent Ω x (z - x) < ⊤ :=
    Convex.radialExtent_sub_lt_top hconv hx
      fun hsub ↦ hz_not (hsub (Convex.right_mem_euclideanRay x z))
  obtain ⟨δ, hδ, hmem⟩ := Convex.exists_pos_smul_mem_of_isOpen hopen hx hzx_ne
  have hle : ENNReal.ofReal δ ≤ Convex.radialExtent Ω x (z - x) :=
    le_sSup ⟨δ, ⟨hδ.le, hmem⟩, rfl⟩
  have hrad_pos : 0 < (Convex.radialExtent Ω x (z - x)).toReal :=
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hδ).trans_le hle).ne' hlt_top.ne
  set r := (Convex.radialExtent Ω x (z - x)).toReal
  have hb_fr : x + r • (z - x) ∈ frontier Ω :=
    Convex.add_toReal_radialExtent_smul_mem_frontier hopen hconv hx hzx_ne hrad_pos hlt_top
  let u : ℕ → E := fun k ↦ x + ((1 - ((k : ℝ) + 2)⁻¹) * r) • (z - x)
  have hu : ∀ k, u k ∈ Ω := Convex.ray_approx_mem hconv hx hrad_pos hlt_top
  have hblow := tendsto_funkDist_atTop_of_tendsto_frontier hopen hconv hx hb_fr hu
    (Convex.tendsto_ray_approx x (z - x) r)
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hblow (M + 1)).exists
  linarith [hM ⟨(⟨x, hx⟩, ⟨u k, hu k⟩), rfl⟩]

end NormedSpace

/-! ### 8. Upper Half-Plane Formula and Concrete Benchmarks -/

section UpperHalfPlaneAndBenchmarks

/-- Closed-form Funk weak metric on the open upper half-plane $H^+ = \{x \in \mathbb{R}^2 \mid
0 < x_1\}$: $F_{H^+}(x, y) = \max(\log(x_1 / y_1), 0)$ for all $x, y \in H^+$. -/
theorem funkDist_upperHalfPlane {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Convex.upperHalfPlane) (hy : y ∈ Convex.upperHalfPlane) :
    funkDist Convex.upperHalfPlane x y = max (Real.log (x 1 / y 1)) 0 := by
  have hx1 : 0 < x 1 := Convex.mem_upperHalfPlane.mp hx
  have hy1 : 0 < y 1 := Convex.mem_upperHalfPlane.mp hy
  rw [funkDist_eq_neg_log_one_sub Convex.isOpen_upperHalfPlane Convex.convex_upperHalfPlane hx hy]
  let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hν_apply : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪ν, z⟫ = -z 1 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ν]
  have hνx : ⟪ν, x⟫ < 0 := by rw [hν_apply]; linarith
  have hmink : Convex.minkowskiFun Convex.upperHalfPlane x (y - x) =
      ENNReal.ofReal (max (1 - y 1 / x 1) 0) := by
    rw [Convex.upperHalfPlane_eq_halfSpace_lt, Convex.minkowskiFun_halfSpace_lt hνx (y - x),
      hν_apply (y - x), hν_apply x]
    simp only [PiLp.sub_apply, neg_sub, sub_neg_eq_add, zero_add]
    rw [sub_div, div_self hx1.ne']
  rw [hmink, ENNReal.toReal_ofReal (le_max_right _ _)]
  rcases le_or_gt (x 1) (y 1) with hle | hgt
  · rw [max_eq_right (by linarith [(one_le_div hx1).mpr hle]), sub_zero, Real.log_one, neg_zero,
      max_eq_right (Real.log_nonpos (div_nonneg hx1.le hy1.le) ((div_le_one hy1).mpr hle))]
  · rw [max_eq_left (by linarith [(div_lt_one hx1).mpr hgt]), sub_sub_cancel, ← Real.log_inv,
      inv_div, max_eq_left (Real.log_pos ((one_lt_div hy1).mpr hgt)).le]

/-- Negative witness: `funkEDist Convex.upperHalfPlane` is not symmetric. -/
theorem not_isSymmetric_funkEDist_upperHalfPlane :
    ¬ IsWeakEMetric.IsSymmetric (funkEDist Convex.upperHalfPlane) := by
  intro hsym
  let p : Convex.upperHalfPlane := ⟨WithLp.toLp 2 ![0, 2], by simp⟩
  let q : Convex.upperHalfPlane := ⟨WithLp.toLp 2 ![0, 1], by simp⟩
  have heq := hsym p q
  rw [funkEDist_apply, funkEDist_apply, funkDist_upperHalfPlane p.property q.property,
    funkDist_upperHalfPlane q.property p.property] at heq
  have hp1 : p.val 1 = 2 := rfl
  have hq1 : q.val 1 = 1 := rfl
  rw [hp1, hq1] at heq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_one, max_eq_left hlog2.le,
    max_eq_right (Real.log_nonpos (by norm_num) (by norm_num)), ENNReal.ofReal_zero] at heq
  exact (ENNReal.ofReal_pos.mpr hlog2).ne' heq

/-- Negative witness: `funkEDist Convex.upperHalfPlane` is not even weakly separating (and hence
not strongly separating, demonstrating sharpness of `Bornology.IsBounded Ω` in
`isStronglySeparating_funkEDist`). -/
theorem not_isWeaklySeparating_funkEDist_upperHalfPlane :
    ¬ IsWeakEMetric.IsWeaklySeparating (funkEDist Convex.upperHalfPlane) := by
  intro hsep
  let p : Convex.upperHalfPlane := ⟨WithLp.toLp 2 ![0, 1], by simp⟩
  let q : Convex.upperHalfPlane := ⟨WithLp.toLp 2 ![1, 1], by simp⟩
  have hp1 : p.val 1 = 1 := rfl
  have hq1 : q.val 1 = 1 := rfl
  have hpq : funkEDist Convex.upperHalfPlane p q = 0 := by
    rw [funkEDist_apply, funkDist_upperHalfPlane p.property q.property, hp1, hq1]; simp
  have hqp : funkEDist Convex.upperHalfPlane q p = 0 := by
    rw [funkEDist_apply, funkDist_upperHalfPlane q.property p.property, hq1, hp1]; simp
  have h0 := congr_arg (fun v : Convex.upperHalfPlane ↦ v.val 0)
    (hsep.eq_of_eq_zero_of_eq_zero hpq hqp)
  simp [p, q] at h0

/-- Negative witness: `funkEDist Convex.upperHalfPlane` fails `IsStronglySeparating`. -/
theorem not_isStronglySeparating_funkEDist_upperHalfPlane :
    ¬ IsWeakEMetric.IsStronglySeparating (funkEDist Convex.upperHalfPlane) :=
  fun hsep ↦ not_isWeaklySeparating_funkEDist_upperHalfPlane hsep.isWeaklySeparating

/-- Positive intended-domain witness: on the open unit disk $B(0, 1) \subseteq \mathbb{R}^2$,
`funkSubDist` is an asymmetric weak metric (`Metric.IsAsymmetricWeakMetric`). -/
theorem isAsymmetricWeakMetric_funkSubDist_unitDisk :
    IsAsymmetricWeakMetric (funkSubDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  refine ⟨isWeakMetric_funkSubDist Metric.isOpen_ball (convex_ball 0 1) Metric.isBounded_ball, ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hv_norm : ‖v‖ = 1 / 2 := by
    have hsq : ‖v‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg v]
  let p : D := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let q : D := ⟨v, by rw [Metric.mem_ball, dist_zero_right, hv_norm]; norm_num⟩
  refine ⟨p, q, ?_⟩
  have hmink_pq : Convex.minkowskiFun D p.val (q.val - p.val) = ENNReal.ofReal (1 / 2) := by
    rw [Convex.minkowskiFun_ball_center 0 zero_lt_one, sub_zero, div_one, hv_norm]
  have hmink_qp : Convex.minkowskiFun D p.val (p.val - q.val) = ENNReal.ofReal (1 / 2) := by
    rw [Convex.minkowskiFun_ball_center 0 zero_lt_one, zero_sub, norm_neg, div_one, hv_norm]
  have hpq : funkSubDist D p q = Real.log 2 := by
    rw [funkSubDist_apply,
      funkDist_eq_neg_log_one_sub Metric.isOpen_ball (convex_ball 0 1) p.property q.property,
      hmink_pq, ENNReal.toReal_ofReal (by norm_num),
      show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hqp : funkSubDist D q p = Real.log (3 / 2) := by
    rw [funkSubDist_apply,
      funkDist_eq_log_one_add Metric.isOpen_ball (convex_ball 0 1) p.property q.property,
      hmink_qp, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hpq, hqp]
  exact (Real.log_lt_log (by norm_num) (by norm_num : (3 / 2 : ℝ) < 2)).ne'

end UpperHalfPlaneAndBenchmarks

end Metric
