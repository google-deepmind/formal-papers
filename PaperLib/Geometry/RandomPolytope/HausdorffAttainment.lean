module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Jensen

/-!
# Polytope Hausdorff Attainment, Triangle Altitudes, and Planar Wedge Tangents

Deterministic Hausdorff vertex attainment, triangle altitude calculus, and planar wedge
ball-tangent intercepts for random polytope approximation.

## Main declarations

- **Vertex attainment of Hausdorff distance** (`Metric`):
  `Metric.convexOn_infDist`, `Metric.hausdorffDist_convexHull_eq_sup'`,
  `Metric.hausdorffDist_convexHull_eq_sSup`, `Metric.hausdorffDist_convexHull_le_iff`,
  `Metric.hausdorffDist_convexHull_lt_iff_ball`,
  `Metric.hausdorffDist_convexHull_le_iff_closedBall`,
  `Metric.hausdorffDist_polytope_eq_sSup`.
- **Triangle altitude formula** (`Metric`):
  `Metric.norm_sub_pos_of_inner_eq_cos`, `Metric.infDist_affineSpan_pair_eq`,
  `Metric.exists_orthProj_mem_segment_of_le_mul_cos`,
  `Metric.infDist_segment_eq_of_le_mul_cos`,
  `Metric.infDist_segment_eq_of_pi_div_two_le`.
- **Planar wedge threshold and ball-tangent intercept** (`Metric`):
  `Metric.wedgeThreshold`, `Metric.wedgeIntercept`, `Metric.wedgeDenom_pos`,
  `Metric.div_wedgeDenom_eq_rationalized`, `Metric.continuousOn_wedgeIntercept`,
  `Metric.antitoneOn_wedgeIntercept`, `Metric.disjoint_segment_closedBall_iff_wedge`,
  `Metric.r_lt_infDist_segment_iff_wedge`, `Metric.wedge_supportingLine_intercept_iff`,
  `Metric.existsUnique_wedge_supportingLine_intercept`.

## References

* Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner, *Random
  approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Vertex attainment of Hausdorff distance -/

namespace Metric

section VertexAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance function `x ↦ Metric.infDist x K` to any convex set `K` is convex on `E`. -/
theorem convexOn_infDist {K : Set E} (hK : Convex ℝ K) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.infDist_empty, smul_eq_mul]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hp, hxp⟩ := (Metric.infDist_lt_iff hKne).mp
      (lt_add_of_pos_right (Metric.infDist x K) hε)
    obtain ⟨q, hq, hyq⟩ := (Metric.infDist_lt_iff hKne).mp
      (lt_add_of_pos_right (Metric.infDist y K) hε)
    have hcomb : a • p + b • q ∈ K := hK hp hq ha hb hab
    have hdist : dist (a • x + b • y) (a • p + b • q) ≤ a * dist x p + b * dist y q := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      calc ‖(a • x + b • y) - (a • p + b • q)‖
          = ‖a • (x - p) + b • (y - q)‖ := by congr 1; module
        _ ≤ ‖a • (x - p)‖ + ‖b • (y - q)‖ := norm_add_le _ _
        _ = a * ‖x - p‖ + b * ‖y - q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc Metric.infDist (a • x + b • y) K
        ≤ dist (a • x + b • y) (a • p + b • q) := Metric.infDist_le_dist_of_mem hcomb
      _ ≤ a * dist x p + b * dist y q := hdist
      _ ≤ a * (Metric.infDist x K + ε) + b * (Metric.infDist y K + ε) := by gcongr
      _ = a • Metric.infDist x K + b • Metric.infDist y K + ε := by
        simp only [smul_eq_mul]; linear_combination ε * hab

/-- **Vertex attainment of Hausdorff distance (Finset form)**: for a nonempty finite set `S` and
any nonempty convex subset `K ⊆ convexHull ℝ S`, `hausdorffDist (convexHull ℝ S) K` is attained
as the maximum of `infDist v K` over `v ∈ S`. -/
theorem hausdorffDist_convexHull_eq_sup' {S : Finset E} (hSne : S.Nonempty)
    {K : Set E} (hKc : Convex ℝ K) (hKne : K.Nonempty)
    (hKS : K ⊆ convexHull ℝ (S : Set E)) :
    Metric.hausdorffDist (convexHull ℝ (S : Set E)) K =
      S.sup' hSne (fun v ↦ Metric.infDist v K) := by
  let Q : Set E := convexHull ℝ (S : Set E)
  have hQne : Q.Nonempty := hSne.to_set.convexHull
  have hQbdd : Bornology.IsBounded Q := (S.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hKbdd : Bornology.IsBounded K := hQbdd.subset hKS
  have hne_top : Metric.hausdorffEDist Q K ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hQne hKne hQbdd hKbdd
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist
      (Finset.le_sup'_of_le _ hSne.choose_spec Metric.infDist_nonneg) ?_ ?_
    · intro x hxQ
      exact (convexOn_infDist hKc).le_sup_of_mem_convexHull (subset_univ (S : Set E)) hxQ
    · intro y hyK
      rw [Metric.infDist_zero_of_mem (hKS hyK)]
      exact Finset.le_sup'_of_le _ hSne.choose_spec Metric.infDist_nonneg
  · refine Finset.sup'_le hSne _ fun v hv ↦ ?_
    exact Metric.infDist_le_hausdorffDist_of_mem (subset_convexHull ℝ (S : Set E) hv) hne_top

/-- **Vertex attainment of Hausdorff distance (finite set form)**: for a nonempty finite set `S`
and any nonempty convex `K ⊆ convexHull ℝ S`,
`hausdorffDist (convexHull ℝ S) K = sSup ((fun v ↦ infDist v K) '' S)`. -/
theorem hausdorffDist_convexHull_eq_sSup {S : Set E} (hSf : S.Finite) (hSne : S.Nonempty)
    {K : Set E} (hKc : Convex ℝ K) (hKne : K.Nonempty) (hKS : K ⊆ convexHull ℝ S) :
    Metric.hausdorffDist (convexHull ℝ S) K = sSup ((fun v ↦ infDist v K) '' S) := by
  classical
  have hfe : hSf.toFinset.Nonempty := by simpa [Set.Finite.coe_toFinset] using hSne
  have h1 := hausdorffDist_convexHull_eq_sup' hfe hKc hKne (by simpa [hSf.coe_toFinset] using hKS)
  simp only [hSf.coe_toFinset] at h1
  have h2 : hSf.toFinset.sup' hfe (fun v ↦ Metric.infDist v K) =
      sSup ((fun v ↦ Metric.infDist v K) '' (hSf.toFinset : Set E)) :=
    Finset.sup'_eq_csSup_image hSf.toFinset hfe (fun v ↦ Metric.infDist v K)
  simpa [hSf.coe_toFinset] using h1.trans h2

/-- Sublevel equivalence for vertex attainment: `hausdorffDist (convexHull ℝ S) K ≤ r` iff
every vertex `v ∈ S` satisfies `infDist v K ≤ r`. -/
theorem hausdorffDist_convexHull_le_iff {S : Set E} (hSf : S.Finite) (hSne : S.Nonempty)
    {K : Set E} (hKc : Convex ℝ K) (hKne : K.Nonempty) (hKS : K ⊆ convexHull ℝ S) (r : ℝ) :
    Metric.hausdorffDist (convexHull ℝ S) K ≤ r ↔ ∀ v ∈ S, Metric.infDist v K ≤ r := by
  rw [hausdorffDist_convexHull_eq_sSup hSf hSne hKc hKne hKS]
  have himg_ne : ((fun v ↦ Metric.infDist v K) '' S).Nonempty := hSne.image _
  have himg_bdd : BddAbove ((fun v ↦ Metric.infDist v K) '' S) := (hSf.image _).bddAbove
  simp [csSup_le_iff himg_bdd himg_ne]

/-- Strict ball-hitting equivalence: `hausdorffDist (convexHull ℝ S) K < r` iff every vertex
`v ∈ S` meets `K` within open ball `Metric.ball v r`. -/
theorem hausdorffDist_convexHull_lt_iff_ball {S : Set E} (hSf : S.Finite) (hSne : S.Nonempty)
    {K : Set E} (hKc : Convex ℝ K) (hKne : K.Nonempty) (hKS : K ⊆ convexHull ℝ S) (r : ℝ) :
    Metric.hausdorffDist (convexHull ℝ S) K < r ↔ ∀ v ∈ S, (K ∩ Metric.ball v r).Nonempty := by
  classical
  have hfe : hSf.toFinset.Nonempty := by simpa [hSf.coe_toFinset] using hSne
  rw [show Metric.hausdorffDist (convexHull ℝ S) K =
      hSf.toFinset.sup' hfe (fun v ↦ Metric.infDist v K) by
    simpa [hSf.coe_toFinset] using
      hausdorffDist_convexHull_eq_sup' hfe hKc hKne (by simpa [hSf.coe_toFinset] using hKS)]
  rw [Finset.sup'_lt_iff]
  refine forall_congr' fun v ↦ ?_
  rw [hSf.mem_toFinset]
  refine imp_congr_right fun _ ↦ ?_
  rw [Metric.infDist_lt_iff hKne]
  simp [Set.Nonempty, Metric.mem_ball, dist_comm, and_comm]

/-- Closed-ball hitting equivalence for compact convex `K ⊆ convexHull ℝ S`. -/
theorem hausdorffDist_convexHull_le_iff_closedBall {S : Set E} (hSf : S.Finite) (hSne : S.Nonempty)
    {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (hKS : K ⊆ convexHull ℝ S) (r : ℝ) :
    Metric.hausdorffDist (convexHull ℝ S) K ≤ r ↔
      ∀ v ∈ S, (K ∩ Metric.closedBall v r).Nonempty := by
  rw [hausdorffDist_convexHull_le_iff hSf hSne hKc hKne hKS r]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hle
    obtain ⟨y, hyK, hymin⟩ :=
      hKcp.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
    refine ⟨y, hyK, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    have hinf : Metric.infDist v K = dist v y := by
      refine le_antisymm (Metric.infDist_le_dist_of_mem hyK) ?_
      exact (Metric.le_infDist hKne).2 fun z hz ↦ isMinOn_iff.mp hymin z hz
    linarith
  · rintro ⟨y, hyK, hyB⟩
    rw [Metric.mem_closedBall, dist_comm] at hyB
    exact (Metric.infDist_le_dist_of_mem hyK).trans hyB

/-- **Polytope vertex attainment**: for a nonempty convex polytope `Q` and any nonempty convex
subset `K ⊆ Q`, `hausdorffDist Q K = sSup ((fun v ↦ infDist v K) '' (Q.extremePoints ℝ))`. -/
theorem hausdorffDist_polytope_eq_sSup {Q K : Set E} (hQ : Convex.IsPolytope Q)
    (hKc : Convex ℝ K) (hKne : K.Nonempty) (hKQ : K ⊆ Q) :
    Metric.hausdorffDist Q K = sSup ((fun v ↦ Metric.infDist v K) '' (Q.extremePoints ℝ)) := by
  have hQeq : Q = convexHull ℝ (Q.extremePoints ℝ) := hQ.convexHull_extremePoints
  have hVne : (Q.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hQemp : Q = ∅ := by rw [hQeq, h, convexHull_empty]
    exact (hKne.mono hKQ).ne_empty hQemp
  have h1 := hausdorffDist_convexHull_eq_sSup hQ.extremePoints_finite hVne hKc hKne
    (hQeq ▸ hKQ)
  simpa [← hQeq] using h1

end VertexAttainment

/-! ### 2. Triangle altitude formula -/

section TriangleAltitude

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Law of cosines and strict positivity of base length `‖p₂ - p₁‖` when `c > 0` and
`α ∈ (0, π)`. -/
theorem norm_sub_pos_of_inner_eq_cos {p₀ p₁ p₂ : E} {α : ℝ}
    (hc : 0 < ‖p₂ - p₀‖) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪p₁ - p₀, p₂ - p₀⟫ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) :
    ‖p₂ - p₁‖ = Real.sqrt (‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 -
      2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) ∧ 0 < ‖p₂ - p₁‖ := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsq : ‖p₂ - p₁‖ ^ 2 =
      ‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α := by
    rw [show p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) by abel, norm_sub_sq_real, real_inner_comm, hinner]
    ring
  have hpos_sq : 0 < ‖p₂ - p₁‖ ^ 2 := by
    have hdecomp : ‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α =
        (‖p₁ - p₀‖ - ‖p₂ - p₀‖ * Real.cos α) ^ 2 + (‖p₂ - p₀‖ * Real.sin α) ^ 2 := by
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      linear_combination (‖p₂ - p₀‖ ^ 2) * hsc.symm
    rw [hsq, hdecomp]
    positivity
  refine ⟨by rw [← hsq, Real.sqrt_sq (norm_nonneg _)], ?_⟩
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hpos_sq))

private lemma triangle_altitude_param_ident {b c α : ℝ}
    (hinner_sq : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α ≠ 0) :
    b ^ 2 - (b ^ 2 - b * c * Real.cos α) ^ 2 / (b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α) =
      (b * c * Real.sin α) ^ 2 / (b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α) := by
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hinner_sq]
  linear_combination -(b ^ 2 * c ^ 2) * hsc

/-- **Triangle altitude to the affine line**: in any real inner product space,
`infDist p₀ (affineSpan ℝ {p₁, p₂}) = b * c * sin α / √(b^2 + c^2 - 2 b c cos α)`. -/
theorem infDist_affineSpan_pair_eq {p₀ p₁ p₂ : E} {α : ℝ}
    (hb : 0 < ‖p₁ - p₀‖) (hc : 0 < ‖p₂ - p₀‖) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪p₁ - p₀, p₂ - p₀⟫ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) :
    Metric.infDist p₀ (affineSpan ℝ ({p₁, p₂} : Set E) : Set E) =
      ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.sin α /
        Real.sqrt (‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) := by
  set b := ‖p₁ - p₀‖
  set c := ‖p₂ - p₀‖
  set d := p₂ - p₁
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  obtain ⟨hd_eq, hd_pos⟩ := norm_sub_pos_of_inner_eq_cos hc hα hinner
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hrad_nn : 0 ≤ b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α := by
    by_contra hneg
    have h0 : Real.sqrt (b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)
    linarith [hd_pos, hd_eq]
  have hd_sq : ‖d‖ ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α := by
    rw [hd_eq, Real.sq_sqrt hrad_nn]
  have hud : ⟪p₁ - p₀, d⟫ = b * c * Real.cos α - b ^ 2 := by
    dsimp [d]
    rw [show p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) by abel, inner_sub_right, hinner,
      real_inner_self_eq_norm_sq]
  let lam : ℝ := (b ^ 2 - b * c * Real.cos α) / ‖d‖ ^ 2
  let q₀ : E := AffineMap.lineMap p₁ p₂ lam
  have hline_norm_sq (t : ℝ) :
      ‖AffineMap.lineMap p₁ p₂ t - p₀‖ ^ 2 =
        ‖d‖ ^ 2 * (t - lam) ^ 2 + (b * c * Real.sin α) ^ 2 / ‖d‖ ^ 2 := by
    have hvec : AffineMap.lineMap p₁ p₂ t - p₀ = (p₁ - p₀) + t • d := by
      rw [AffineMap.lineMap_apply_module]
      dsimp [d]; module
    rw [hvec, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hud]
    have hlam : lam * ‖d‖ ^ 2 = b ^ 2 - b * c * Real.cos α :=
      div_mul_cancel₀ (b ^ 2 - b * c * Real.cos α) hd_sq_pos.ne'
    have hident := triangle_altitude_param_ident (b := b) (c := c) (α := α) (hd_sq ▸ hd_sq_pos.ne')
    rw [← hd_sq] at hident
    have hgoal : b ^ 2 + 2 * (t * (b * c * Real.cos α - b ^ 2)) + t ^ 2 * ‖d‖ ^ 2 =
        ‖d‖ ^ 2 * (t - lam) ^ 2 +
          (b ^ 2 - (b ^ 2 - b * c * Real.cos α) ^ 2 / ‖d‖ ^ 2) := by
      have hlam2 : lam ^ 2 * ‖d‖ ^ 2 = (lam * ‖d‖ ^ 2) ^ 2 / ‖d‖ ^ 2 := by
        rw [eq_div_iff hd_sq_pos.ne']; ring
      calc b ^ 2 + 2 * (t * (b * c * Real.cos α - b ^ 2)) + t ^ 2 * ‖d‖ ^ 2
          = ‖d‖ ^ 2 * t ^ 2 - 2 * t * (lam * ‖d‖ ^ 2) + b ^ 2 := by linear_combination 2 * t * hlam
        _ = ‖d‖ ^ 2 * (t - lam) ^ 2 + (b ^ 2 - lam ^ 2 * ‖d‖ ^ 2) := by ring
        _ = ‖d‖ ^ 2 * (t - lam) ^ 2 + (b ^ 2 - (b ^ 2 - b * c * Real.cos α) ^ 2 / ‖d‖ ^ 2) := by
          rw [hlam2, hlam]
    linarith [hgoal, hident]
  have hmin_val : ‖q₀ - p₀‖ = b * c * Real.sin α / ‖d‖ := by
    have hq0 := hline_norm_sq lam
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hq0
    have hpos : 0 ≤ b * c * Real.sin α / ‖d‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg (q₀ - p₀)), hq0, ← div_pow, Real.sqrt_sq hpos]
  rw [hd_eq] at hmin_val
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem
      (AffineMap.lineMap_mem_affineSpan_pair lam p₁ p₂)).trans ?_
    rw [dist_comm, dist_eq_norm, hmin_val]
  · refine (Metric.le_infDist ⟨p₁, subset_affineSpan ℝ _ (by simp)⟩).2 fun z hz ↦ ?_
    change z ∈ line[ℝ, p₁, p₂] at hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨t, rfl⟩ := hz
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity :
      0 ≤ b * c * Real.sin α / Real.sqrt _)]
    refine Real.sqrt_le_sqrt ?_
    rw [hline_norm_sq t, div_pow, Real.sq_sqrt hrad_nn, ← hd_sq]
    exact le_add_of_nonneg_left (mul_nonneg hd_sq_pos.le (sq_nonneg _))

/-- Orthogonal projection of `p₀` onto `aff{p₁, p₂}` lies on `[p₁, p₂]` whenever
`b ≥ c cos α` and `c ≥ b cos α`. -/
theorem exists_orthProj_mem_segment_of_le_mul_cos {p₀ p₁ p₂ : E} {α : ℝ}
    (hb : 0 < ‖p₁ - p₀‖) (hc : 0 < ‖p₂ - p₀‖) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪p₁ - p₀, p₂ - p₀⟫ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α)
    (hb_ge : ‖p₂ - p₀‖ * Real.cos α ≤ ‖p₁ - p₀‖)
    (hc_ge : ‖p₁ - p₀‖ * Real.cos α ≤ ‖p₂ - p₀‖) :
    ∃ q ∈ segment ℝ p₁ p₂,
      (∀ z ∈ (affineSpan ℝ ({p₁, p₂} : Set E) : Set E), ⟪p₀ - q, z - q⟫ = 0) ∧
      ‖p₀ - q‖ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.sin α /
        Real.sqrt (‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) := by
  set b := ‖p₁ - p₀‖
  set c := ‖p₂ - p₀‖
  set d := p₂ - p₁
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  obtain ⟨hd_eq, hd_pos⟩ := norm_sub_pos_of_inner_eq_cos hc hα hinner
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have hrad_nn : 0 ≤ b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α := by
    by_contra hneg
    have h0 : Real.sqrt (b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)
    linarith [hd_pos, hd_eq]
  have hd_sq : ‖d‖ ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α := by
    rw [hd_eq, Real.sq_sqrt hrad_nn]
  let lam : ℝ := (b ^ 2 - b * c * Real.cos α) / ‖d‖ ^ 2
  have hlam0 : 0 ≤ lam := div_nonneg (by nlinarith [hb.le, hb_ge]) hd_sq_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hd_sq_pos).mpr (by rw [hd_sq]; nlinarith [hc.le, hc_ge])
  let q : E := AffineMap.lineMap p₁ p₂ lam
  refine ⟨q, lineMap_mem_segment ℝ p₁ p₂ ⟨hlam0, hlam1⟩, ?_, ?_⟩
  · intro z hz
    change z ∈ line[ℝ, p₁, p₂] at hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨t, rfl⟩ := hz
    have hzd : AffineMap.lineMap p₁ p₂ t - q = (t - lam) • d := by
      dsimp [q, d]; rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
    have hpq : p₀ - q = -(p₁ - p₀ + lam • d) := by
      dsimp [q, d]; rw [AffineMap.lineMap_apply_module]; module
    have hud : ⟪p₁ - p₀, d⟫ = b * c * Real.cos α - b ^ 2 := by
      dsimp [d]
      rw [show p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) by abel, inner_sub_right, hinner,
        real_inner_self_eq_norm_sq]
    rw [hzd, hpq, inner_neg_left, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hud]
    have hlam : lam * ‖d‖ ^ 2 = b ^ 2 - b * c * Real.cos α :=
      div_mul_cancel₀ (b ^ 2 - b * c * Real.cos α) hd_sq_pos.ne'
    have hzero : b * c * Real.cos α - b ^ 2 + lam * ‖d‖ ^ 2 = 0 := by linarith
    rw [hzero, mul_zero, neg_zero]
  · have hvec : p₀ - q = -(p₁ - p₀ + lam • d) := by
      dsimp [q, d]; rw [AffineMap.lineMap_apply_module]; module
    have hud : ⟪p₁ - p₀, d⟫ = b * c * Real.cos α - b ^ 2 := by
      dsimp [d]
      rw [show p₂ - p₁ = (p₂ - p₀) - (p₁ - p₀) by abel, inner_sub_right, hinner,
        real_inner_self_eq_norm_sq]
    have hsq_q : ‖p₀ - q‖ ^ 2 = (b * c * Real.sin α) ^ 2 / ‖d‖ ^ 2 := by
      rw [hvec, norm_neg, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hud]
      have hlam : lam * ‖d‖ ^ 2 = b ^ 2 - b * c * Real.cos α :=
        div_mul_cancel₀ (b ^ 2 - b * c * Real.cos α) hd_sq_pos.ne'
      have hlam2 : lam ^ 2 * ‖d‖ ^ 2 = (lam * ‖d‖ ^ 2) ^ 2 / ‖d‖ ^ 2 := by
        rw [eq_div_iff hd_sq_pos.ne']; ring
      have hident := triangle_altitude_param_ident (b := b) (c := c) (α := α)
        (hd_sq ▸ hd_sq_pos.ne')
      rw [← hd_sq] at hident
      calc b ^ 2 + 2 * (lam * (b * c * Real.cos α - b ^ 2)) + lam ^ 2 * ‖d‖ ^ 2
          = b ^ 2 - 2 * lam * (lam * ‖d‖ ^ 2) + lam ^ 2 * ‖d‖ ^ 2 := by
            linear_combination 2 * lam * hlam
        _ = b ^ 2 - lam ^ 2 * ‖d‖ ^ 2 := by ring
        _ = b ^ 2 - (b ^ 2 - b * c * Real.cos α) ^ 2 / ‖d‖ ^ 2 := by rw [hlam2, hlam]
        _ = (b * c * Real.sin α) ^ 2 / ‖d‖ ^ 2 := hident
    rw [← Real.sqrt_sq (norm_nonneg (p₀ - q)), hsq_q, ← div_pow, Real.sqrt_sq (by positivity),
      hd_eq]

/-- **Triangle altitude to the closed segment**: when `b ≥ c cos α` and `c ≥ b cos α`,
`infDist p₀ (segment ℝ p₁ p₂) = b * c * sin α / √(b^2 + c^2 - 2 b c cos α)`. -/
theorem infDist_segment_eq_of_le_mul_cos {p₀ p₁ p₂ : E} {α : ℝ}
    (hb : 0 < ‖p₁ - p₀‖) (hc : 0 < ‖p₂ - p₀‖) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hinner : ⟪p₁ - p₀, p₂ - p₀⟫ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α)
    (hb_ge : ‖p₂ - p₀‖ * Real.cos α ≤ ‖p₁ - p₀‖)
    (hc_ge : ‖p₁ - p₀‖ * Real.cos α ≤ ‖p₂ - p₀‖) :
    Metric.infDist p₀ (segment ℝ p₁ p₂) =
      ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.sin α /
        Real.sqrt (‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) := by
  obtain ⟨q, hq_seg, _, hq_norm⟩ :=
    exists_orthProj_mem_segment_of_le_mul_cos hb hc hα hinner hb_ge hc_ge
  have hsub : segment ℝ p₁ p₂ ⊆ (affineSpan ℝ ({p₁, p₂} : Set E) : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_subset_affineSpan _
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hq_seg).trans ?_
    rw [dist_eq_norm, hq_norm]
  · rw [← infDist_affineSpan_pair_eq hb hc hα hinner]
    exact Metric.infDist_le_infDist_of_subset hsub ⟨p₁, left_mem_segment ℝ p₁ p₂⟩

/-- For obtuse or right wedge angles `α ∈ [π/2, π)`, the segment altitude formula holds for all
`b, c > 0`. -/
theorem infDist_segment_eq_of_pi_div_two_le {p₀ p₁ p₂ : E} {α : ℝ}
    (hb : 0 < ‖p₁ - p₀‖) (hc : 0 < ‖p₂ - p₀‖) (hα : α ∈ Set.Ico (Real.pi / 2) Real.pi)
    (hinner : ⟪p₁ - p₀, p₂ - p₀⟫ = ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) :
    Metric.infDist p₀ (segment ℝ p₁ p₂) =
      ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.sin α /
        Real.sqrt (‖p₁ - p₀‖ ^ 2 + ‖p₂ - p₀‖ ^ 2 - 2 * ‖p₁ - p₀‖ * ‖p₂ - p₀‖ * Real.cos α) := by
  have hcos : Real.cos α ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hα.1 (by linarith [hα.2, Real.pi_pos])
  exact infDist_segment_eq_of_le_mul_cos hb hc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩ hinner
    (by nlinarith [hc.le, hb.le]) (by nlinarith [hc.le, hb.le])

end TriangleAltitude

/-! ### 3. Planar wedge threshold and ball-tangent intercept -/

section WedgeIntercept

/-- Lower dimensionless threshold `ℓ_α` for a planar wedge of interior angle `α ∈ (0, π)`:
`1` for acute/right angles `α < π / 2`, and `(sin α)⁻¹` for `α ≥ π / 2`. -/
noncomputable def wedgeThreshold (α : ℝ) : ℝ :=
  if α < Real.pi / 2 then 1 else (Real.sin α)⁻¹

/-- Definitional unfolding of `Metric.wedgeThreshold`. -/
theorem wedgeThreshold_def (α : ℝ) :
    wedgeThreshold α = if α < Real.pi / 2 then 1 else (Real.sin α)⁻¹ := rfl

@[simp, grind =]
theorem wedgeThreshold_of_lt {α : ℝ} (h : α < Real.pi / 2) : wedgeThreshold α = 1 :=
  ite_eq_left h

@[simp, grind =]
theorem wedgeThreshold_of_le {α : ℝ} (h : Real.pi / 2 ≤ α) : wedgeThreshold α = (Real.sin α)⁻¹ :=
  ite_eq_right (not_lt.mpr h)

@[grind =]
theorem wedgeThreshold_pi_div_two : wedgeThreshold (Real.pi / 2) = 1 := by
  simp

/-- The planar wedge threshold satisfies `1 ≤ wedgeThreshold α` for every `α ∈ (0, π)`. -/
theorem one_le_wedgeThreshold {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) : 1 ≤ wedgeThreshold α := by
  by_cases h : α < Real.pi / 2
  · simp [h]
  · simp only [wedgeThreshold_of_le (not_lt.mp h)]
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    exact (one_le_inv₀ hsin).mpr (Real.sin_le_one α)

/-- The planar wedge threshold `wedgeThreshold α` is strictly positive for every `α ∈ (0, π)`. -/
theorem wedgeThreshold_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) : 0 < wedgeThreshold α :=
  zero_lt_one.trans_le (one_le_wedgeThreshold hα)

/-- Piecewise continuous wedge ball-tangent intercept `h(y, α)` on `(ℓ_α, ∞)`: equals
`y / (sin α * √(y^2 - 1) + cos α)` for `y ≤ (cos α)⁻¹` (when `α < π/2`) or for all `y > (sin α)⁻¹`
(when `α ≥ π/2`), and clamps to `1` when `α < π/2` and `y > (cos α)⁻¹`. -/
noncomputable def wedgeIntercept (y α : ℝ) : ℝ :=
  if α < Real.pi / 2 ∧ (Real.cos α)⁻¹ < y then 1
  else y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α)

/-- Definitional unfolding of `Metric.wedgeIntercept`. -/
theorem wedgeIntercept_def (y α : ℝ) :
    wedgeIntercept y α =
      if α < Real.pi / 2 ∧ (Real.cos α)⁻¹ < y then 1
      else y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) := rfl

@[simp, grind =]
theorem wedgeIntercept_of_lt_of_gt {y α : ℝ} (hα : α < Real.pi / 2)
    (hy : (Real.cos α)⁻¹ < y) : wedgeIntercept y α = 1 :=
  ite_eq_left ⟨hα, hy⟩

@[grind =]
theorem wedgeIntercept_of_le_inv_cos {y α : ℝ} (hy : y ≤ (Real.cos α)⁻¹) :
    wedgeIntercept y α = y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) :=
  ite_eq_right (fun h ↦ (not_lt.mpr hy) h.2)

@[simp, grind =]
theorem wedgeIntercept_of_pi_div_two_le {y α : ℝ} (hα : Real.pi / 2 ≤ α) :
    wedgeIntercept y α = y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) :=
  ite_eq_right (fun h ↦ (not_lt.mpr hα) h.1)

/-- Positivity of the wedge denominator `sin α * √(y^2 - 1) + cos α` on the domain. -/
theorem wedgeDenom_pos {y α : ℝ}
    (h : (α ∈ Set.Ioo 0 (Real.pi / 2) ∧ 1 ≤ y) ∨
      (α ∈ Set.Ico (Real.pi / 2) Real.pi ∧ (Real.sin α)⁻¹ < y)) :
    0 < Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α := by
  rcases h with ⟨hα, hy⟩ | ⟨hα, hy⟩
  · have hsin : 0 ≤ Real.sin α :=
      (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])).le
    have hcos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hsq : 0 ≤ Real.sin α * Real.sqrt (y ^ 2 - 1) := mul_nonneg hsin (Real.sqrt_nonneg _)
    linarith
  · have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
    have hcos : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hα.1 (by linarith [hα.2, Real.pi_pos])
    have hy1 : 1 < y := lt_of_le_of_lt ((one_le_inv₀ hsin).mpr (Real.sin_le_one α)) hy
    have h1 : 1 < Real.sin α * y := (inv_lt_iff_one_lt_mul₀' hsin).mp hy
    have hsq_gt : Real.cos α ^ 2 < (Real.sin α * Real.sqrt (y ^ 2 - 1)) ^ 2 := by
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      have hlt : 1 < (Real.sin α * y) ^ 2 := by nlinarith
      nlinarith
    have hpos_lhs : 0 ≤ Real.sin α * Real.sqrt (y ^ 2 - 1) :=
      mul_nonneg hsin.le (Real.sqrt_nonneg _)
    have hneg_cos : -Real.cos α < Real.sin α * Real.sqrt (y ^ 2 - 1) := by
      have habs : |-Real.cos α| < |Real.sin α * Real.sqrt (y ^ 2 - 1)| :=
        sq_lt_sq.mp (by simpa using hsq_gt)
      rwa [abs_of_nonneg (neg_nonneg.mpr hcos), abs_of_nonneg hpos_lhs] at habs
    linarith

/-- Rationalized identity for the wedge denominator fraction away from `y = (sin α)⁻¹`. -/
theorem div_wedgeDenom_eq_rationalized {y α : ℝ}
    (h : (α ∈ Set.Ioo 0 (Real.pi / 2) ∧ 1 ≤ y) ∨
      (α ∈ Set.Ico (Real.pi / 2) Real.pi ∧ (Real.sin α)⁻¹ < y))
    (hne : y ≠ (Real.sin α)⁻¹) :
    y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) =
      y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) / (Real.sin α ^ 2 * y ^ 2 - 1) := by
  have hden : 0 < Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α := wedgeDenom_pos h
  have hy1 : 1 ≤ y := by
    rcases h with ⟨_, hy⟩ | ⟨hα, hy⟩
    · exact hy
    · have hsin : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
      exact ((one_le_inv₀ hsin).mpr (Real.sin_le_one α)).trans hy.le
  have hsin_pos : 0 < Real.sin α := by
    rcases h with ⟨hα, _⟩ | ⟨hα, _⟩
    · exact Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hden2 : Real.sin α ^ 2 * y ^ 2 - 1 ≠ 0 := by
    intro h0
    have hmul : (Real.sin α * y - 1) * (Real.sin α * y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hminus | hplus
    · apply hne; field_simp [hsin_pos.ne']; linarith
    · linarith [mul_pos hsin_pos (zero_lt_one.trans_le hy1)]
  have hdiff_sq :
      (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) *
        (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) = Real.sin α ^ 2 * y ^ 2 - 1 := by
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    calc (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) *
          (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α)
        = Real.sin α ^ 2 * (Real.sqrt (y ^ 2 - 1)) ^ 2 - Real.cos α ^ 2 := by ring
      _ = Real.sin α ^ 2 * (y ^ 2 - 1) - Real.cos α ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]
      _ = Real.sin α ^ 2 * y ^ 2 - (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      _ = Real.sin α ^ 2 * y ^ 2 - 1 := by rw [hsc]
  rw [div_eq_div_iff hden.ne' hden2]
  linear_combination y * hdiff_sq.symm

/-- Agreement of the two branches at `y = (cos α)⁻¹` when `α ∈ (0, π / 2)`. -/
theorem div_wedgeDenom_inv_cos {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    (Real.cos α)⁻¹ / (Real.sin α * Real.sqrt ((Real.cos α)⁻¹ ^ 2 - 1) + Real.cos α) = 1 := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsq : (Real.cos α)⁻¹ ^ 2 - 1 = (Real.sin α / Real.cos α) ^ 2 := by
    field_simp [hcos.ne']; linarith
  rw [hsq, Real.sqrt_sq (div_nonneg hsin.le hcos.le)]
  have hnum : Real.sin α * (Real.sin α / Real.cos α) + Real.cos α = (Real.cos α)⁻¹ := by
    field_simp [hcos.ne']; linarith
  rw [hnum, div_self (inv_ne_zero hcos.ne')]

@[simp, grind =]
theorem wedgeIntercept_inv_cos {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    wedgeIntercept (Real.cos α)⁻¹ α = 1 := by
  rw [wedgeIntercept_of_le_inv_cos le_rfl, div_wedgeDenom_inv_cos hα]

/-- Continuity of `y ↦ wedgeIntercept y α` on `(wedgeThreshold α, ∞)`. -/
theorem continuousOn_wedgeIntercept {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun y ↦ wedgeIntercept y α) (Set.Ioi (wedgeThreshold α)) := by
  by_cases hlt : α < Real.pi / 2
  · have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩
    have hinv_ge : 1 ≤ (Real.cos α)⁻¹ := (one_le_inv₀ hcos).mpr (Real.cos_le_one α)
    let f₁ : ℝ → ℝ := fun y ↦ y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α)
    have hf₁_cont : ContinuousOn f₁ (Set.Icc 1 (Real.cos α)⁻¹) :=
      ContinuousOn.div continuousOn_id
        ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const).sqrt).add
          continuousOn_const) fun y hy ↦ (wedgeDenom_pos (Or.inl ⟨⟨hα.1, hlt⟩, hy.1⟩)).ne'
    have h1 : ContinuousOn (fun y ↦ wedgeIntercept y α) (Set.Icc 1 (Real.cos α)⁻¹) :=
      hf₁_cont.congr fun y hy ↦ wedgeIntercept_of_le_inv_cos hy.2
    have h2 : ContinuousOn (fun y ↦ wedgeIntercept y α) (Set.Ici (Real.cos α)⁻¹) :=
      continuousOn_const.congr fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hgt
        · exact wedgeIntercept_inv_cos ⟨hα.1, hlt⟩
        · exact wedgeIntercept_of_lt_of_gt hlt hgt
    have hglue := h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
    have hIci : Set.Icc 1 (Real.cos α)⁻¹ ∪ Set.Ici (Real.cos α)⁻¹ = Set.Ici 1 := by
      ext y; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h ↦ h.elim And.left hinv_ge.trans, fun h ↦ by
        rcases le_or_gt y (Real.cos α)⁻¹ with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr h'.le⟩
    rw [hIci] at hglue
    exact hglue.mono (by rw [wedgeThreshold_of_lt hlt]; exact Set.Ioi_subset_Ici_self)
  · have hge : Real.pi / 2 ≤ α := not_lt.mp hlt
    rw [wedgeThreshold_of_le hge]
    refine (ContinuousOn.div continuousOn_id
      ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const).sqrt).add
        continuousOn_const) fun y hy ↦
        (wedgeDenom_pos (Or.inr ⟨⟨hge, hα.2⟩, hy⟩)).ne').congr fun y _ ↦ ?_
    exact wedgeIntercept_of_pi_div_two_le hge

private lemma antitoneOn_wedge_branch_acute {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) :
    AntitoneOn (fun y ↦ y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α))
      (Set.Icc 1 (Real.cos α)⁻¹) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  intro y₁ hy₁ y₂ hy₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  have hy₁_pos : 0 < y₁ := zero_lt_one.trans_le hy₁.1
  have hy₂_pos : 0 < y₂ := hy₁_pos.trans hlt
  have hd₁ : 0 < Real.sin α * Real.sqrt (y₁ ^ 2 - 1) + Real.cos α :=
    wedgeDenom_pos (Or.inl ⟨hα, hy₁.1⟩)
  have hd₂ : 0 < Real.sin α * Real.sqrt (y₂ ^ 2 - 1) + Real.cos α :=
    wedgeDenom_pos (Or.inl ⟨hα, hy₂.1⟩)
  rw [div_le_div_iff₀ hd₂ hd₁]
  set u₁ := y₁⁻¹
  set u₂ := y₂⁻¹
  have hu₂_lt : u₂ < u₁ := inv_strictAnti₀ hy₁_pos hlt
  have hu₁_le : u₁ ≤ 1 := inv_le_one_of_one_le₀ hy₁.1
  have hu₂_ge : Real.cos α ≤ u₂ := (le_inv_comm₀ hy₂_pos hcos).mp hy₂.2
  have hu₁_ge : Real.cos α ≤ u₁ := hu₂_ge.trans hu₂_lt.le
  have hsq1 : Real.sqrt (y₁ ^ 2 - 1) = y₁ * Real.sqrt (1 - u₁ ^ 2) := by
    have heq : y₁ ^ 2 - 1 = y₁ ^ 2 * (1 - u₁ ^ 2) := by dsimp [u₁]; field_simp [hy₁_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg y₁), Real.sqrt_sq hy₁_pos.le]
  have hsq2 : Real.sqrt (y₂ ^ 2 - 1) = y₂ * Real.sqrt (1 - u₂ ^ 2) := by
    have heq : y₂ ^ 2 - 1 = y₂ ^ 2 * (1 - u₂ ^ 2) := by dsimp [u₂]; field_simp [hy₂_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg y₂), Real.sqrt_sq hy₂_pos.le]
  have hs_le1 : Real.sqrt (1 - u₁ ^ 2) ≤ Real.sin α := by
    rw [← Real.sqrt_sq hsin.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hsc])
  have hs_le2 : Real.sqrt (1 - u₂ ^ 2) ≤ Real.sin α := by
    rw [← Real.sqrt_sq hsin.le]
    exact Real.sqrt_le_sqrt (by nlinarith [hsc])
  have hs2_pos : 0 < Real.sqrt (1 - u₂ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hu₂_lt, hu₁_le, hcos])
  have hsum_pos : 0 < Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - u₁ ^ 2)]
  have hdiff_sq :
      (Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) *
        (Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2)) = (u₁ - u₂) * (u₁ + u₂) := by
    have hprod : (Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) *
        (Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2)) =
        Real.sqrt (1 - u₂ ^ 2) ^ 2 - Real.sqrt (1 - u₁ ^ 2) ^ 2 := by ring
    have h1 : Real.sqrt (1 - u₂ ^ 2) ^ 2 = 1 - u₂ ^ 2 :=
      Real.sq_sqrt (by nlinarith [hu₂_lt, hu₁_le, hcos])
    have h2 : Real.sqrt (1 - u₁ ^ 2) ^ 2 = 1 - u₁ ^ 2 :=
      Real.sq_sqrt (by nlinarith [hu₁_le, hu₁_ge, hcos])
    linarith [hprod, h1, h2, show 1 - u₂ ^ 2 - (1 - u₁ ^ 2) = (u₁ - u₂) * (u₁ + u₂) by ring]
  have hkey :
      Real.cos α * (u₁ - u₂) ≤ Real.sin α * (Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) := by
    rw [← mul_le_mul_iff_left₀ hsum_pos]
    have hstep1 : Real.cos α * (u₁ - u₂) * (Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2)) ≤
        Real.cos α * (u₁ - u₂) * (2 * Real.sin α) := by gcongr; linarith
    have hstep2 : Real.cos α * (u₁ - u₂) * (2 * Real.sin α) ≤
        (u₁ + u₂) * (u₁ - u₂) * Real.sin α := by
      have hu_sum : 2 * Real.cos α ≤ u₁ + u₂ := by linarith
      have hsub_pos : 0 ≤ (u₁ - u₂) * Real.sin α := mul_nonneg (by linarith) hsin.le
      nlinarith
    calc Real.cos α * (u₁ - u₂) * (Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2))
        ≤ (u₁ + u₂) * (u₁ - u₂) * Real.sin α := hstep1.trans hstep2
      _ = Real.sin α * ((u₁ - u₂) * (u₁ + u₂)) := by ring
      _ = Real.sin α * (Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (1 - u₁ ^ 2)) *
          (Real.sqrt (1 - u₂ ^ 2) + Real.sqrt (1 - u₁ ^ 2)) := by rw [← hdiff_sq]; ring
  have hkey' : y₁ * (Real.sin α * (y₂ * Real.sqrt (1 - u₂ ^ 2)) + Real.cos α) ≥
      y₂ * (Real.sin α * (y₁ * Real.sqrt (1 - u₁ ^ 2)) + Real.cos α) := by
    have h1 : y₁ * y₂ * (Real.sin α * Real.sqrt (1 - u₁ ^ 2) + u₁ * Real.cos α) ≤
        y₁ * y₂ * (Real.sin α * Real.sqrt (1 - u₂ ^ 2) + u₂ * Real.cos α) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hy₁_pos hy₂_pos).le
    have hyu1 : y₁ * y₂ * (u₁ * Real.cos α) = y₂ * Real.cos α := by
      dsimp [u₁]; field_simp [hy₁_pos.ne']
    have hyu2 : y₁ * y₂ * (u₂ * Real.cos α) = y₁ * Real.cos α := by
      dsimp [u₂]; field_simp [hy₂_pos.ne']
    linarith
  rw [hsq1, hsq2]
  exact hkey'

/-- Monotonicity: `y ↦ wedgeIntercept y α` is nonincreasing on `(wedgeThreshold α, ∞)`. -/
theorem antitoneOn_wedgeIntercept {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    AntitoneOn (fun y ↦ wedgeIntercept y α) (Set.Ioi (wedgeThreshold α)) := by
  by_cases hlt : α < Real.pi / 2
  · have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩
    have hinv_ge : 1 ≤ (Real.cos α)⁻¹ := (one_le_inv₀ hcos).mpr (Real.cos_le_one α)
    have hacute := antitoneOn_wedge_branch_acute ⟨hα.1, hlt⟩
    intro y₁ hy₁ y₂ hy₂ h12
    rw [wedgeThreshold_of_lt hlt, Set.mem_Ioi] at hy₁ hy₂
    rcases le_or_gt y₂ (Real.cos α)⁻¹ with h2le | h2gt
    · have h1le : y₁ ≤ (Real.cos α)⁻¹ := h12.trans h2le
      change wedgeIntercept y₂ α ≤ wedgeIntercept y₁ α
      rw [wedgeIntercept_of_le_inv_cos h1le, wedgeIntercept_of_le_inv_cos h2le]
      exact hacute ⟨hy₁.le, h1le⟩ ⟨hy₂.le, h2le⟩ h12
    · change wedgeIntercept y₂ α ≤ wedgeIntercept y₁ α
      rw [wedgeIntercept_of_lt_of_gt hlt h2gt]
      rcases le_or_gt y₁ (Real.cos α)⁻¹ with h1le | h1gt
      · rw [wedgeIntercept_of_le_inv_cos h1le]
        have hstep := hacute ⟨hy₁.le, h1le⟩ ⟨hinv_ge, le_rfl⟩ h1le
        dsimp only at hstep
        rwa [div_wedgeDenom_inv_cos ⟨hα.1, hlt⟩] at hstep
      · rw [wedgeIntercept_of_lt_of_gt hlt h1gt]
  · have hge : Real.pi / 2 ≤ α := not_lt.mp hlt
    have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
    have hcos : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hα.2, Real.pi_pos])
    intro y₁ hy₁ y₂ hy₂ h12
    rw [wedgeThreshold_of_le hge, Set.mem_Ioi] at hy₁ hy₂
    change wedgeIntercept y₂ α ≤ wedgeIntercept y₁ α
    rw [wedgeIntercept_of_pi_div_two_le hge, wedgeIntercept_of_pi_div_two_le hge]
    have hd₁ : 0 < Real.sin α * Real.sqrt (y₁ ^ 2 - 1) + Real.cos α :=
      wedgeDenom_pos (Or.inr ⟨⟨hge, hα.2⟩, hy₁⟩)
    have hd₂ : 0 < Real.sin α * Real.sqrt (y₂ ^ 2 - 1) + Real.cos α :=
      wedgeDenom_pos (Or.inr ⟨⟨hge, hα.2⟩, hy₂⟩)
    rw [div_le_div_iff₀ hd₂ hd₁]
    have hy₁_ge1 : 1 ≤ y₁ := ((one_le_inv₀ hsin).mpr (Real.sin_le_one α)).trans hy₁.le
    have hy₂_ge1 : 1 ≤ y₂ := hy₁_ge1.trans h12
    have hsq_le : y₂ * Real.sqrt (y₁ ^ 2 - 1) ≤ y₁ * Real.sqrt (y₂ ^ 2 - 1) := by
      have hrad : y₂ ^ 2 * (y₁ ^ 2 - 1) ≤ y₁ ^ 2 * (y₂ ^ 2 - 1) := by
        have : y₁ ^ 2 ≤ y₂ ^ 2 := sq_le_sq' (by linarith) h12
        linarith
      calc y₂ * Real.sqrt (y₁ ^ 2 - 1)
          = Real.sqrt (y₂ ^ 2 * (y₁ ^ 2 - 1)) := by
            rw [Real.sqrt_mul (sq_nonneg y₂), Real.sqrt_sq (by linarith)]
        _ ≤ Real.sqrt (y₁ ^ 2 * (y₂ ^ 2 - 1)) := Real.sqrt_le_sqrt hrad
        _ = y₁ * Real.sqrt (y₂ ^ 2 - 1) := by
            rw [Real.sqrt_mul (sq_nonneg y₁), Real.sqrt_sq (by linarith)]
    have h1 : Real.sin α * (y₂ * Real.sqrt (y₁ ^ 2 - 1)) ≤
        Real.sin α * (y₁ * Real.sqrt (y₂ ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hsq_le hsin.le
    have h2 : y₂ * Real.cos α ≤ y₁ * Real.cos α := mul_le_mul_of_nonpos_right h12 hcos
    linarith

/-- For every `α ∈ (0, π)` and `y > wedgeThreshold α`, the ball-tangent intercept satisfies
`1 ≤ wedgeIntercept y α`. -/
theorem one_le_wedgeIntercept {α y : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (hy : wedgeThreshold α < y) : 1 ≤ wedgeIntercept y α := by
  by_cases hlt : α < Real.pi / 2
  · have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩
    have hinv_ge : 1 ≤ (Real.cos α)⁻¹ := (one_le_inv₀ hcos).mpr (Real.cos_le_one α)
    rcases le_or_gt y (Real.cos α)⁻¹ with hyle | hygt
    · rw [wedgeIntercept_of_le_inv_cos hyle]
      rw [wedgeThreshold_of_lt hlt] at hy
      have hstep := antitoneOn_wedge_branch_acute ⟨hα.1, hlt⟩ ⟨hy.le, hyle⟩ ⟨hinv_ge, le_rfl⟩ hyle
      dsimp only at hstep
      rwa [div_wedgeDenom_inv_cos ⟨hα.1, hlt⟩] at hstep
    · rw [wedgeIntercept_of_lt_of_gt hlt hygt]
  · have hge : Real.pi / 2 ≤ α := not_lt.mp hlt
    have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
    have hcos : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hα.2, Real.pi_pos])
    rw [wedgeThreshold_of_le hge] at hy
    rw [wedgeIntercept_of_pi_div_two_le hge]
    have hd : 0 < Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α :=
      wedgeDenom_pos (Or.inr ⟨⟨hge, hα.2⟩, hy⟩)
    refine (one_le_div hd).mpr ?_
    have hy1 : 1 < y := ((one_le_inv₀ hsin).mpr (Real.sin_le_one α)).trans_lt hy
    have hsq_lt : Real.sqrt (y ^ 2 - 1) < y := by
      have : Real.sqrt (y ^ 2 - 1) < Real.sqrt (y ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
      rwa [Real.sqrt_sq (by linarith : 0 ≤ y)] at this
    nlinarith [Real.sin_le_one α]

/-- For every right or obtuse angle `α ∈ [π / 2, π)` and `y > (sin α)⁻¹`, the ball-tangent
intercept satisfies `(sin α)⁻¹ < wedgeIntercept y α`. -/
theorem inv_sin_lt_wedgeIntercept {α y : ℝ} (hα : α ∈ Set.Ico (Real.pi / 2) Real.pi)
    (hy : (Real.sin α)⁻¹ < y) : (Real.sin α)⁻¹ < wedgeIntercept y α := by
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hcos : Real.cos α ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hα.1 (by linarith [hα.2, Real.pi_pos])
  rw [wedgeIntercept_of_pi_div_two_le hα.1]
  have hd : 0 < Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α :=
    wedgeDenom_pos (Or.inr ⟨hα, hy⟩)
  rw [inv_eq_one_div, div_lt_div_iff₀ hsin hd]
  have hy1 : 1 < y := ((one_le_inv₀ hsin).mpr (Real.sin_le_one α)).trans_lt hy
  have hsq_lt : Real.sqrt (y ^ 2 - 1) < y := by
    have : Real.sqrt (y ^ 2 - 1) < Real.sqrt (y ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ y)] at this
  nlinarith

section WedgeGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_wedge_tangent_normal {u v : E} {α y : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hy1 : 1 < y)
    (hcase : (α < Real.pi / 2 ∧ y ≤ (Real.cos α)⁻¹) ∨ (Real.pi / 2 ≤ α ∧ (Real.sin α)⁻¹ < y)) :
    ∃ (w n : E) (a b : ℝ),
      ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧ v = Real.cos α • u + Real.sin α • w ∧
      ‖n‖ = 1 ∧ ⟪u, n⟫ = y⁻¹ ∧ ⟪w, n⟫ = Real.sqrt (1 - y⁻¹ ^ 2) ∧
      ⟪v, n⟫ = (wedgeIntercept y α)⁻¹ ∧ 0 ≤ a ∧ 0 < b ∧ a • u + b • v = n ∧
      a / y + b / wedgeIntercept y α = 1 := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hroot : 0 < 1 - y⁻¹ ^ 2 := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    nlinarith [inv_pos.mpr hy0]
  let w : E := (Real.sin α)⁻¹ • (v - Real.cos α • u)
  have huw : ⟪u, w⟫ = 0 := by
    dsimp [w]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, huv,
      real_inner_self_eq_norm_sq, hu]
    ring
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  have hw_norm : ‖w‖ = 1 := by
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), mul_pow,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hv, one_pow, mul_one,
        real_inner_smul_right, real_inner_comm, huv]
      field_simp [hsin.ne']
      linear_combination hsc.symm
    rw [← Real.sqrt_sq (norm_nonneg w), hw_sq, Real.sqrt_one]
  have hv_eq : v = Real.cos α • u + Real.sin α • w := by
    dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel
  let n : E := y⁻¹ • u + Real.sqrt (1 - y⁻¹ ^ 2) • w
  have hn_norm : ‖n‖ = 1 := by
    have hn_sq : ‖n‖ ^ 2 = 1 := by
      dsimp [n]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy0.le),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, hw_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero, mul_zero, add_zero,
        Real.sq_sqrt hroot.le]
      ring
    rw [← Real.sqrt_sq (norm_nonneg n), hn_sq, Real.sqrt_one]
  have hun : ⟪u, n⟫ = y⁻¹ := by
    dsimp [n]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huw]
    ring
  have hwn : ⟪w, n⟫ = Real.sqrt (1 - y⁻¹ ^ 2) := by
    dsimp [n]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm, hwu]
    ring
  have hvn : ⟪v, n⟫ = (wedgeIntercept y α)⁻¹ := by
    have hbranch : wedgeIntercept y α = y / (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) := by
      rcases hcase with ⟨_, hle⟩ | ⟨hge, _⟩
      · exact wedgeIntercept_of_le_inv_cos hle
      · exact wedgeIntercept_of_pi_div_two_le hge
    rw [hbranch, hv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, hwn]
    have hsq_t : y * Real.sqrt (1 - y⁻¹ ^ 2) = Real.sqrt (y ^ 2 - 1) := by
      have heq : y ^ 2 * (1 - y⁻¹ ^ 2) = y ^ 2 - 1 := by field_simp [hy0.ne']
      rw [← heq, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0.le]
    have h1 : Real.cos α * y⁻¹ + Real.sin α * Real.sqrt (1 - y⁻¹ ^ 2) =
        (Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α) / y := by
      rw [eq_div_iff hy0.ne']
      calc (Real.cos α * y⁻¹ + Real.sin α * Real.sqrt (1 - y⁻¹ ^ 2)) * y
          = Real.cos α * (y⁻¹ * y) + Real.sin α * (y * Real.sqrt (1 - y⁻¹ ^ 2)) := by ring
        _ = Real.sin α * Real.sqrt (y ^ 2 - 1) + Real.cos α := by
          rw [inv_mul_cancel₀ hy0.ne', hsq_t]; ring
    rw [h1, inv_div]
  let b : ℝ := Real.sqrt (1 - y⁻¹ ^ 2) / Real.sin α
  let a : ℝ := y⁻¹ - b * Real.cos α
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr hroot) hsin
  have ha_nn : 0 ≤ a := by
    dsimp [a, b]
    rcases hcase with ⟨hlt, hle⟩ | ⟨hge, _⟩
    · have hcos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt⟩
      have hy_inv : Real.cos α ≤ y⁻¹ := (le_inv_comm₀ hy0 hcos).mp hle
      have hsq_le : Real.cos α ^ 2 * (1 - y⁻¹ ^ 2) ≤ (Real.sin α * y⁻¹) ^ 2 := by
        have : Real.cos α ^ 2 ≤ y⁻¹ ^ 2 := sq_le_sq' (by linarith [hcos]) hy_inv
        nlinarith [hsc]
      have hmul_le : Real.cos α * Real.sqrt (1 - y⁻¹ ^ 2) ≤ Real.sin α * y⁻¹ := by
        rw [← Real.sqrt_sq (mul_nonneg hcos.le (Real.sqrt_nonneg _)),
          ← Real.sqrt_sq (mul_nonneg hsin.le (inv_nonneg.mpr hy0.le))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt hroot.le]
        exact hsq_le
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hsin]
      linarith
    · have hcos : Real.cos α ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hα.2, Real.pi_pos])
      have : 0 ≤ -(b * Real.cos α) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb_pos.le hcos)
      linarith [inv_pos.mpr hy0]
  have hab_n : a • u + b • v = n := by
    dsimp [a, b, n]
    rw [hv_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hsin.ne']
    module
  have hsum1 : a / y + b / wedgeIntercept y α = 1 := by
    have heq : ⟪a • u + b • v, n⟫ = 1 := by rw [hab_n, real_inner_self_eq_norm_sq, hn_norm, one_pow]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, hvn] at heq
    simpa [div_eq_mul_inv] using heq
  exact ⟨w, n, a, b, hw_norm, huw, hv_eq, hn_norm, hun, hwn, hvn, ha_nn, hb_pos, hab_n, hsum1⟩

private lemma disjoint_segment_closedBall_unit_tangent {u v : E} {α t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (ht1 : 1 < t) (hs1 : 1 < s)
    (hcase : (α < Real.pi / 2 ∧ t ≤ (Real.cos α)⁻¹) ∨ (Real.pi / 2 ≤ α ∧ (Real.sin α)⁻¹ < t)) :
    (∀ z ∈ segment ℝ (t • u) (s • v), 1 < ‖z‖) ↔ wedgeIntercept t α < s := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  obtain ⟨_, n, a, b, _, _, _, hn_norm, hun, _, hvn, ha_nn, hb_pos, hab_n, hsum1⟩ :=
    exists_wedge_tangent_normal hu hv hα huv ht1 hcase
  have hwt_pos : 0 < wedgeIntercept t α := by
    refine zero_lt_one.trans_le (one_le_wedgeIntercept hα ?_)
    rcases hcase with ⟨hlt, _⟩ | ⟨hge, hgt⟩
    · rwa [wedgeThreshold_of_lt hlt]
    · rwa [wedgeThreshold_of_le hge]
  constructor
  · intro hz
    by_contra hs_not_gt
    have hs_le : s ≤ wedgeIntercept t α := not_lt.mp hs_not_gt
    have hsum_ge : 1 ≤ a / t + b / s := by
      have h2 : b / wedgeIntercept t α ≤ b / s :=
        div_le_div_of_nonneg_left hb_pos.le hs0 hs_le
      linarith
    have hsum_pos : 0 < a / t + b / s := zero_lt_one.trans_le hsum_ge
    let th : ℝ := (a / t + b / s)⁻¹
    have hth_mem : th • n ∈ segment ℝ (t • u) (s • v) := by
      rw [segment_eq_image_lineMap]
      refine ⟨th * (b / s),
        ⟨mul_nonneg (inv_nonneg.mpr hsum_pos.le) (div_nonneg hb_pos.le hs0.le), ?_⟩, ?_⟩
      · have hcoeff : th * (a / t) + th * (b / s) = 1 := by
          dsimp [th]; field_simp [hsum_pos.ne']
        have hnonneg : 0 ≤ th * (a / t) :=
          mul_nonneg (inv_nonneg.mpr hsum_pos.le) (div_nonneg ha_nn ht0.le)
        linarith
      · rw [AffineMap.lineMap_apply_module, ← hab_n, smul_add, smul_smul, smul_smul, smul_smul,
          smul_smul]
        have h1 : 1 - th * (b / s) = th * (a / t) := by
          dsimp [th]; field_simp [hsum_pos.ne']; ring
        rw [h1]
        congr 1
        · congr 1; field_simp [ht0.ne']
        · congr 1; field_simp [hs0.ne']
    have hgt := hz (th • n) hth_mem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsum_pos.le), hn_norm, mul_one] at hgt
    have hth_le : th ≤ 1 := (inv_le_one₀ hsum_pos).mpr hsum_ge
    linarith
  · intro hs_gt z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨lam, hlam, rfl⟩ := hz
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · simpa [AffineMap.lineMap_apply_module, norm_smul, Real.norm_of_nonneg ht0.le, hu] using ht1
    · have hinner_z : 1 < ⟪AffineMap.lineMap (t • u) (s • v) lam, n⟫ := by
        rw [AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hun, hvn]
        have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
        have hsv : 1 < s * (wedgeIntercept t α)⁻¹ := by
          rw [← div_eq_mul_inv, one_lt_div hwt_pos]
          exact hs_gt
        nlinarith [hlam.2]
      calc (1 : ℝ) < ⟪AffineMap.lineMap (t • u) (s • v) lam, n⟫ := hinner_z
        _ ≤ ‖AffineMap.lineMap (t • u) (s • v) lam‖ * ‖n‖ := real_inner_le_norm _ _
        _ = ‖AffineMap.lineMap (t • u) (s • v) lam‖ := by rw [hn_norm, mul_one]

private lemma disjoint_segment_closedBall_unit {u v : E} {α t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Disjoint (segment ℝ (t • u) (s • v)) (Metric.closedBall (0 : E) 1) ↔
      wedgeThreshold α < t ∧ wedgeIntercept t α < s := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hdisj_iff : Disjoint (segment ℝ (t • u) (s • v)) (Metric.closedBall (0 : E) 1) ↔
      ∀ z ∈ segment ℝ (t • u) (s • v), 1 < ‖z‖ := by
    simp only [Set.disjoint_left, Metric.mem_closedBall, dist_zero_right, not_le]
  rw [hdisj_iff]
  rcases le_or_gt t 1 with ht1 | ht1
  · constructor
    · intro h
      have htu := h (t • u) (left_mem_segment ℝ (t • u) (s • v))
      rw [norm_smul, Real.norm_of_nonneg ht, hu, mul_one] at htu
      linarith
    · rintro ⟨ht_gt, _⟩
      linarith [one_le_wedgeThreshold hα]
  rcases le_or_gt s 1 with hs1 | hs1
  · constructor
    · intro h
      have hsv := h (s • v) (right_mem_segment ℝ (t • u) (s • v))
      rw [norm_smul, Real.norm_of_nonneg hs, hv, mul_one] at hsv
      linarith
    · rintro ⟨ht_gt, hs_gt⟩
      linarith [one_le_wedgeIntercept hα ht_gt]
  by_cases hlt_pi2 : α < Real.pi / 2
  · rcases le_or_gt t (Real.cos α)⁻¹ with ht_cos | ht_cos
    · rw [wedgeThreshold_of_lt hlt_pi2, and_iff_right ht1]
      exact disjoint_segment_closedBall_unit_tangent hu hv hα huv ht1 hs1 (Or.inl ⟨hlt_pi2, ht_cos⟩)
    · have hcos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hlt_pi2⟩
      have htc : 1 < t * Real.cos α := (inv_lt_iff_one_lt_mul₀ hcos).mp ht_cos
      rw [wedgeThreshold_of_lt hlt_pi2, wedgeIntercept_of_lt_of_gt hlt_pi2 ht_cos]
      refine ⟨fun _ ↦ ⟨ht1, hs1⟩, fun _ z hz ↦ ?_⟩
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨lam, hlam, rfl⟩ := hz
      have hinner_v : 1 < ⟪AffineMap.lineMap (t • u) (s • v) lam, v⟫ := by
        rw [AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, huv,
          real_inner_self_eq_norm_sq, hv]
        rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
        · nlinarith
        · nlinarith [hlam.2]
      calc (1 : ℝ) < ⟪AffineMap.lineMap (t • u) (s • v) lam, v⟫ := hinner_v
        _ ≤ ‖AffineMap.lineMap (t • u) (s • v) lam‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖AffineMap.lineMap (t • u) (s • v) lam‖ := by rw [hv, mul_one]
  · have hge : Real.pi / 2 ≤ α := not_lt.mp hlt_pi2
    rcases lt_or_ge (Real.sin α)⁻¹ t with ht_sin | ht_sin
    · rw [wedgeThreshold_of_le hge, and_iff_right ht_sin]
      exact disjoint_segment_closedBall_unit_tangent hu hv hα huv ht1 hs1 (Or.inr ⟨hge, ht_sin⟩)
    · rw [wedgeThreshold_of_le hge]
      refine ⟨fun hz ↦ False.elim ?_, fun ⟨ht_gt, _⟩ ↦ absurd ht_gt (not_lt.mpr ht_sin)⟩
      have htu_norm : ‖t • u - 0‖ = t := by
        rw [sub_zero, norm_smul, Real.norm_of_nonneg ht, hu, mul_one]
      have hsv_norm : ‖s • v - 0‖ = s := by
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hs, hv, mul_one]
      have hinner_ts : ⟪t • u - 0, s • v - 0⟫ = ‖t • u - 0‖ * ‖s • v - 0‖ * Real.cos α := by
        rw [htu_norm, hsv_norm, sub_zero, sub_zero, real_inner_smul_left,
          real_inner_smul_right, huv]
        ring
      have hcos : Real.cos α ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hα.2, Real.pi_pos])
      obtain ⟨q, hq_seg, _, hq_norm⟩ := exists_orthProj_mem_segment_of_le_mul_cos
        (by linarith : 0 < ‖t • u - 0‖) (by linarith : 0 < ‖s • v - 0‖) hα hinner_ts
        (by rw [htu_norm, hsv_norm]; nlinarith [ht, hs])
        (by rw [htu_norm, hsv_norm]; nlinarith [ht, hs])
      have hq_gt : 1 < ‖q‖ := hz q hq_seg
      rw [htu_norm, hsv_norm, zero_sub, norm_neg] at hq_norm
      have hts_sin : t * Real.sin α ≤ 1 := by
        calc t * Real.sin α ≤ (Real.sin α)⁻¹ * Real.sin α :=
            mul_le_mul_of_nonneg_right ht_sin hsin.le
          _ = 1 := inv_mul_cancel₀ hsin.ne'
      have hterm_nn : 0 ≤ -2 * t * s * Real.cos α := by
        have hts_nn : 0 ≤ 2 * t * s := by positivity
        nlinarith
      have hden_pos : 0 < t ^ 2 + s ^ 2 - 2 * t * s * Real.cos α := by
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos (zero_lt_one.trans ht1)
        have hs2 : 0 < s ^ 2 := sq_pos_of_pos (zero_lt_one.trans hs1)
        linarith
      have hden_ge : (t * s * Real.sin α) ^ 2 ≤ t ^ 2 + s ^ 2 - 2 * t * s * Real.cos α := by
        have h1 : (t * Real.sin α) ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht hsin.le]
        have h2 : 0 ≤ s ^ 2 * (1 - (t * Real.sin α) ^ 2) := mul_nonneg (sq_nonneg s) (by linarith)
        nlinarith [sq_nonneg t]
      have hq_le : ‖q‖ ≤ 1 := by
        rw [hq_norm, div_le_one (Real.sqrt_pos.mpr hden_pos),
          ← Real.sqrt_sq (by positivity : 0 ≤ t * s * Real.sin α)]
        exact Real.sqrt_le_sqrt hden_ge
      linarith

/-- **Segment avoidance criterion for a planar wedge**: `[t • u, s • v]` avoids `closedBall 0 r`
if and only if `t > r * wedgeThreshold α` and `s > r * wedgeIntercept (t / r) α`. -/
theorem disjoint_segment_closedBall_iff_wedge {u v : E} {α r t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Disjoint (segment ℝ (t • u) (s • v)) (Metric.closedBall (0 : E) r) ↔
      r * wedgeThreshold α < t ∧ r * wedgeIntercept (t / r) α < s := by
  have hscale : Disjoint (segment ℝ (t • u) (s • v)) (Metric.closedBall (0 : E) r) ↔
      Disjoint (segment ℝ ((t / r) • u) ((s / r) • v)) (Metric.closedBall (0 : E) 1) := by
    simp only [Set.disjoint_left, Metric.mem_closedBall, dist_zero_right, not_le]
    constructor
    · intro h z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨lam, hlam, rfl⟩ := hz
      have hmem : AffineMap.lineMap (t • u) (s • v) lam ∈ segment ℝ (t • u) (s • v) :=
        lineMap_mem_segment ℝ _ _ hlam
      have h1 := h hmem
      have hlin : AffineMap.lineMap ((t / r) • u) ((s / r) • v) lam =
          r⁻¹ • AffineMap.lineMap (t • u) (s • v) lam := by
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hr.ne']
      rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (one_lt_inv_mul₀ hr).mpr h1
    · intro h z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨lam, hlam, rfl⟩ := hz
      have hmem :
          AffineMap.lineMap ((t / r) • u) ((s / r) • v) lam ∈
            segment ℝ ((t / r) • u) ((s / r) • v) :=
        lineMap_mem_segment ℝ _ _ hlam
      have h1 := h hmem
      have hlin : AffineMap.lineMap (t • u) (s • v) lam =
          r • AffineMap.lineMap ((t / r) • u) ((s / r) • v) lam := by
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hr.ne']
      rw [hlin, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  rw [hscale, disjoint_segment_closedBall_unit hu hv hα huv
    (div_nonneg ht hr.le) (div_nonneg hs hr.le)]
  rw [lt_div_iff₀ hr, lt_div_iff₀ hr, mul_comm (wedgeThreshold α) r,
    mul_comm (wedgeIntercept (t / r) α) r]

/-- Distance form of the wedge segment avoidance criterion:
`r < infDist 0 (segment ℝ (t • u) (s • v))` iff `t > r * wedgeThreshold α` and
`s > r * wedgeIntercept (t / r) α`. -/
theorem r_lt_infDist_segment_iff_wedge {u v : E} {α r t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    r < Metric.infDist (0 : E) (segment ℝ (t • u) (s • v)) ↔
      r * wedgeThreshold α < t ∧ r * wedgeIntercept (t / r) α < s := by
  rw [← disjoint_segment_closedBall_iff_wedge hu hv hα huv hr ht hs]
  have hseg_cpt : IsCompact (segment ℝ (t • u) (s • v)) := by
    rw [← convexHull_pair]
    exact (Set.finite_insert.mpr (Set.finite_singleton _)).isCompact_convexHull ℝ
  have hseg_ne : (segment ℝ (t • u) (s • v)).Nonempty := ⟨t • u, left_mem_segment _ _ _⟩
  simp only [Set.disjoint_left, Metric.mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro h z hz
    exact h.trans_le ((Metric.infDist_le_dist_of_mem hz).trans_eq (by simp [dist_zero_left]))
  · intro h
    obtain ⟨z, hz_mem, hz_min⟩ :=
      hseg_cpt.exists_isMinOn hseg_ne (continuous_const.dist continuous_id).continuousOn
    have hinf : Metric.infDist (0 : E) (segment ℝ (t • u) (s • v)) = dist 0 z :=
      le_antisymm (Metric.infDist_le_dist_of_mem hz_mem)
        ((Metric.le_infDist hseg_ne).2 fun w hw ↦ isMinOn_iff.mp hz_min w hw)
    rw [hinf, dist_zero_left]
    exact h hz_mem

private lemma inner_endpoints_eq_sq_of_min_norm_affineSpan_pair {p q z₀ : E} {r : ℝ}
    (hz₀_aff : z₀ ∈ (affineSpan ℝ ({p, q} : Set E) : Set E))
    (hz₀_norm : ‖z₀‖ = r) (hr : 0 ≤ r)
    (hmin : ∀ z ∈ (affineSpan ℝ ({p, q} : Set E) : Set E), r ≤ ‖z‖) :
    ⟪z₀, p⟫ = r ^ 2 ∧ ⟪z₀, q⟫ = r ^ 2 := by
  change z₀ ∈ line[ℝ, p, q] at hz₀_aff
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz₀_aff
  obtain ⟨lam, hlam_eq⟩ := hz₀_aff
  have hz₀_orth : ⟪z₀, q - p⟫ = 0 := by
    have hquad (mu : ℝ) : 0 ≤ 2 * mu * ⟪z₀, q - p⟫ + mu ^ 2 * ‖q - p‖ ^ 2 := by
      have hmem : z₀ + mu • (q - p) ∈ (affineSpan ℝ ({p, q} : Set E) : Set E) := by
        change z₀ + mu • (q - p) ∈ line[ℝ, p, q]
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨lam + mu, ?_⟩
        rw [AffineMap.lineMap_apply_module, ← hlam_eq, AffineMap.lineMap_apply_module]; module
      have hge := hmin _ hmem
      have hsq : r ^ 2 ≤ ‖z₀ + mu • (q - p)‖ ^ 2 := sq_le_sq' (by linarith) hge
      rw [norm_add_sq_real, hz₀_norm, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hsq
      linarith
    by_contra hne
    have hsq_pos : 0 < ‖q - p‖ ^ 2 := by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hne ?_)
      rw [h0, inner_zero_right]
    have hbad := hquad (-⟪z₀, q - p⟫ / ‖q - p‖ ^ 2)
    have hcalc : 2 * (-⟪z₀, q - p⟫ / ‖q - p‖ ^ 2) * ⟪z₀, q - p⟫ +
        (-⟪z₀, q - p⟫ / ‖q - p‖ ^ 2) ^ 2 * ‖q - p‖ ^ 2 = -(⟪z₀, q - p⟫ ^ 2 / ‖q - p‖ ^ 2) := by
      field_simp [hsq_pos.ne']; ring
    rw [hcalc] at hbad
    have hneg : 0 < ⟪z₀, q - p⟫ ^ 2 / ‖q - p‖ ^ 2 := div_pos (sq_pos_of_ne_zero hne) hsq_pos
    linarith
  have hz₀_p : ⟪z₀, p⟫ = r ^ 2 := by
    have hr2 : ⟪z₀, z₀⟫ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hz₀_norm]
    have hsub : z₀ - p = lam • (q - p) := by
      rw [← hlam_eq, AffineMap.lineMap_apply_module]; module
    have h0 : ⟪z₀, z₀ - p⟫ = 0 := by rw [hsub, real_inner_smul_right, hz₀_orth, mul_zero]
    rw [inner_sub_right] at h0
    linarith
  have hz₀_q : ⟪z₀, q⟫ = r ^ 2 := by
    have : ⟪z₀, q⟫ - ⟪z₀, p⟫ = 0 := by rw [← inner_sub_right, hz₀_orth]
    linarith
  exact ⟨hz₀_p, hz₀_q⟩

private lemma wedge_supportingLine_intercept_mpr {u v : E} {α r t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : (α < Real.pi / 2 ∧ r < t ∧ t ≤ r * (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ r * (Real.sin α)⁻¹ < t)) :
    let C : Set E := {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    let s₀ : ℝ := r * wedgeIntercept (t / r) α
    0 < s₀ ∧
      ((affineSpan ℝ ({t • u, s₀ • v} : Set E) : Set E) ∩
        Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
      ∀ z ∈ (affineSpan ℝ ({t • u, s₀ • v} : Set E) : Set E), r ≤ ‖z‖ := by
  intro C s₀
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have ht_r : r < t := by
    rcases ht with ⟨_, hrt, _⟩ | ⟨_, hsin_lt⟩
    · exact hrt
    · have h1 : 1 ≤ (Real.sin α)⁻¹ := (one_le_inv₀ hsin).mpr (Real.sin_le_one α)
      nlinarith
  let y := t / r
  have hy1 : 1 < y := (one_lt_div hr).mpr ht_r
  have hcase : (α < Real.pi / 2 ∧ y ≤ (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ (Real.sin α)⁻¹ < y) := by
    rcases ht with ⟨hlt, _, hle⟩ | ⟨hge, hgt⟩
    · exact Or.inl ⟨hlt, (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hle)⟩
    · exact Or.inr ⟨hge, (lt_div_iff₀ hr).mpr (by simpa [mul_comm] using hgt)⟩
  obtain ⟨_, n, a, b, _, _, _, hn_norm, hun, _, hvn, ha_nn, hb_pos, hab_n, hsum1⟩ :=
    exists_wedge_tangent_normal hu hv hα huv hy1 hcase
  have hwy_pos : 0 < wedgeIntercept y α := by
    refine zero_lt_one.trans_le (one_le_wedgeIntercept hα ?_)
    rcases hcase with ⟨hlt, _⟩ | ⟨hge, hgt⟩
    · rwa [wedgeThreshold_of_lt hlt]
    · rwa [wedgeThreshold_of_le hge]
  have hwy_ne : wedgeIntercept (t / r) α ≠ 0 := hwy_pos.ne'
  have hs₀_pos : 0 < s₀ := mul_pos hr hwy_pos
  have ht0 : t ≠ 0 := (hr.trans ht_r).ne'
  refine ⟨hs₀_pos, ?_, ?_⟩
  · refine ⟨r • n, ⟨?_, ?_⟩, ?_⟩
    · change r • n ∈ line[ℝ, t • u, s₀ • v]
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨b / wedgeIntercept y α, ?_⟩
      rw [AffineMap.lineMap_apply_module, ← hab_n, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul]
      have h1 : 1 - b / wedgeIntercept y α = a / y := by linarith
      rw [h1]
      congr 1
      · congr 1; dsimp [y]; field_simp [hr.ne', ht0]
      · congr 1; dsimp [s₀, y]; field_simp [hr.ne', hwy_ne]
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hn_norm,
        mul_one]
    · refine ⟨r * a, r * b, mul_nonneg hr.le ha_nn, mul_nonneg hr.le hb_pos.le, ?_⟩
      rw [← hab_n, smul_add, smul_smul, smul_smul]
  · intro z hz
    change z ∈ line[ℝ, t • u, s₀ • v] at hz
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
    obtain ⟨lam, rfl⟩ := hz
    have hzn : ⟪AffineMap.lineMap (t • u) (s₀ • v) lam, n⟫ = r := by
      rw [AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hun, hvn]
      have hty : t * y⁻¹ = r := by dsimp [y]; field_simp [hr.ne', ht0]
      have hsv : s₀ * (wedgeIntercept y α)⁻¹ = r := by dsimp [s₀, y]; field_simp [hwy_ne]
      rw [hty, hsv]; ring
    calc r = ⟪AffineMap.lineMap (t • u) (s₀ • v) lam, n⟫ := hzn.symm
      _ ≤ ‖AffineMap.lineMap (t • u) (s₀ • v) lam‖ * ‖n‖ := real_inner_le_norm _ _
      _ = ‖AffineMap.lineMap (t • u) (s₀ • v) lam‖ := by rw [hn_norm, mul_one]

private lemma wedge_supportingLine_intercept_mp {u v : E} {α r t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : (α < Real.pi / 2 ∧ r < t ∧ t ≤ r * (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ r * (Real.sin α)⁻¹ < t))
    (hs_pos : 0 < s)
    (hne : ((affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩
      Metric.closedBall (0 : E) r ∩
      {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}).Nonempty)
    (hmin : ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E) : Set E), r ≤ ‖z‖) :
    s = r * wedgeIntercept (t / r) α := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have ht_r : r < t := by
    rcases ht with ⟨_, hrt, _⟩ | ⟨_, hsin_lt⟩
    · exact hrt
    · have h1 : 1 ≤ (Real.sin α)⁻¹ := (one_le_inv₀ hsin).mpr (Real.sin_le_one α)
      nlinarith
  let y := t / r
  have hy1 : 1 < y := (one_lt_div hr).mpr ht_r
  have hcase : (α < Real.pi / 2 ∧ y ≤ (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ (Real.sin α)⁻¹ < y) := by
    rcases ht with ⟨hlt, _, hle⟩ | ⟨hge, hgt⟩
    · exact Or.inl ⟨hlt, (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hle)⟩
    · exact Or.inr ⟨hge, (lt_div_iff₀ hr).mpr (by simpa [mul_comm] using hgt)⟩
  obtain ⟨w, n, a, b, hw_norm, huw, hv_eq, _, hun, hwn, hvn, _, _, hab_n, _⟩ :=
    exists_wedge_tangent_normal hu hv hα huv hy1 hcase
  have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
  have hwy_pos : 0 < wedgeIntercept y α := by
    refine zero_lt_one.trans_le (one_le_wedgeIntercept hα ?_)
    rcases hcase with ⟨hlt, _⟩ | ⟨hge, hgt⟩
    · rwa [wedgeThreshold_of_lt hlt]
    · rwa [wedgeThreshold_of_le hge]
  have ht0 : t ≠ 0 := (hr.trans ht_r).ne'
  obtain ⟨z₀, ⟨hz₀_aff, hz₀_ball⟩, ⟨a₀, b₀, _, hb₀, hz₀_C⟩⟩ := hne
  have hz₀_norm : ‖z₀‖ = r := le_antisymm
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀_ball) (hmin z₀ hz₀_aff)
  obtain ⟨hz₀_tu, hz₀_sv⟩ :=
    inner_endpoints_eq_sq_of_min_norm_affineSpan_pair hz₀_aff hz₀_norm hr.le hmin
  let n₀ : E := r⁻¹ • z₀
  have hn₀_norm : ‖n₀‖ = 1 := by
    dsimp [n₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hz₀_norm, inv_mul_cancel₀ hr.ne']
  have hun₀ : ⟪u, n₀⟫ = y⁻¹ := by
    dsimp [n₀, y]; rw [real_inner_comm, real_inner_smul_left]
    have : ⟪z₀, u⟫ = r ^ 2 / t := by
      have := hz₀_tu; rw [real_inner_smul_right] at this
      field_simp [ht0] at this ⊢; linarith
    rw [this]; field_simp [hr.ne', ht0]
  have hwn₀_nn : 0 ≤ ⟪w, n₀⟫ := by
    dsimp [n₀]
    rw [hz₀_C, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hwu, mul_zero, zero_add, hv_eq,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hwu, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, hw_norm]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (mul_nonneg hb₀ (mul_nonneg hsin.le (by positivity)))
  obtain ⟨c₁, c₂, hc_eq⟩ : ∃ c₁ c₂ : ℝ, n₀ = c₁ • u + c₂ • w := by
    refine ⟨r⁻¹ * (a₀ + b₀ * Real.cos α), r⁻¹ * (b₀ * Real.sin α), ?_⟩
    dsimp [n₀]; rw [hz₀_C, hv_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]; module
  have hc₁ : c₁ = y⁻¹ := by
    have := hun₀
    rw [hc_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huw, mul_zero, add_zero, one_pow, mul_one] at this
    exact this
  have hc₂ : c₂ = Real.sqrt (1 - y⁻¹ ^ 2) := by
    have hc₂_eq : c₂ = ⟪w, n₀⟫ := by
      rw [hc_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hwu,
        real_inner_self_eq_norm_sq, hw_norm]; ring
    have hsq_c : c₁ ^ 2 + c₂ ^ 2 = 1 := by
      have := congrArg (fun x ↦ ‖x‖ ^ 2) hc_eq
      rw [hn₀_norm, one_pow, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hu, hw_norm, one_pow, mul_one,
        mul_one, real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero, mul_zero,
        add_zero] at this
      exact this.symm
    rw [hc₁] at hsq_c
    have hc₂_nn : 0 ≤ c₂ := hc₂_eq ▸ hwn₀_nn
    rw [← Real.sqrt_sq hc₂_nn, show c₂ ^ 2 = 1 - y⁻¹ ^ 2 by linarith]
  have hn_eq : n = y⁻¹ • u + Real.sqrt (1 - y⁻¹ ^ 2) • w := by
    obtain ⟨d₁, d₂, hd_eq⟩ : ∃ d₁ d₂ : ℝ, n = d₁ • u + d₂ • w :=
      ⟨a + b * Real.cos α, b * Real.sin α, by rw [← hab_n, hv_eq, smul_add, smul_smul]; module⟩
    have hd₁ : d₁ = y⁻¹ := by
      have := hun
      rw [hd_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, huw, mul_zero, add_zero, one_pow, mul_one] at this
      exact this
    have hd₂ : d₂ = Real.sqrt (1 - y⁻¹ ^ 2) := by
      have := hwn
      rw [hd_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hwu,
        real_inner_self_eq_norm_sq, hw_norm, mul_zero, zero_add, one_pow, mul_one] at this
      exact this
    rw [hd_eq, hd₁, hd₂]
  have hn₀_eq : n₀ = n := by rw [hc_eq, hc₁, hc₂, ← hn_eq]
  have hvn₀ : ⟪v, n₀⟫ = r / s := by
    dsimp [n₀]; rw [real_inner_comm, real_inner_smul_left]
    have : ⟪z₀, v⟫ = r ^ 2 / s := by
      have := hz₀_sv; rw [real_inner_smul_right] at this
      field_simp [hs_pos.ne'] at this ⊢; linarith
    rw [this]; field_simp [hr.ne', hs_pos.ne']
  rw [hn₀_eq, hvn] at hvn₀
  have : (wedgeIntercept y α)⁻¹ = r / s := hvn₀
  change s = r * wedgeIntercept y α
  field_simp [hwy_pos.ne', hs_pos.ne'] at this ⊢
  linarith

/-- **Explicit characterization of the tangent supporting line intercept**: when
`r < t ≤ r * (cos α)⁻¹` (for `α ∈ (0, π / 2)`) or `r * (sin α)⁻¹ < t` (for `α ∈ [π / 2, π)`),
a scalar `s : ℝ` is positive and makes `aff{t • u, s • v}` support `closedBall 0 r ∩ C` if and
only if `s = r * wedgeIntercept (t / r) α`. -/
theorem wedge_supportingLine_intercept_iff {u v : E} {α r t s : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : (α < Real.pi / 2 ∧ r < t ∧ t ≤ r * (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ r * (Real.sin α)⁻¹ < t)) :
    let C : Set E := {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    (0 < s ∧
      ((affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩
        Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
      ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E) : Set E), r ≤ ‖z‖) ↔
      s = r * wedgeIntercept (t / r) α :=
  ⟨fun ⟨hs_pos, hne, hmin⟩ ↦
      wedge_supportingLine_intercept_mp hu hv hα huv hr ht hs_pos hne hmin,
    fun hs ↦ hs ▸ wedge_supportingLine_intercept_mpr hu hv hα huv hr ht⟩

/-- **Uniqueness of the tangent supporting line intercept**: when `r < t ≤ r * (cos α)⁻¹` (for
`α ∈ (0, π / 2)`) or `r * (sin α)⁻¹ < t` (for `α ∈ [π / 2, π)`), `s = r * wedgeIntercept (t / r) α`
is the unique positive scalar on the ray `{s • v | 0 < s}` whose affine line `aff{t • u, s • v}`
supports `closedBall 0 r ∩ C`. -/
theorem existsUnique_wedge_supportingLine_intercept {u v : E} {α r t : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hα : α ∈ Set.Ioo 0 Real.pi)
    (huv : ⟪u, v⟫ = Real.cos α) (hr : 0 < r)
    (ht : (α < Real.pi / 2 ∧ r < t ∧ t ≤ r * (Real.cos α)⁻¹) ∨
      (Real.pi / 2 ≤ α ∧ r * (Real.sin α)⁻¹ < t)) :
    let C : Set E := {z : E | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}
    ∃! s : ℝ, 0 < s ∧
      ((affineSpan ℝ ({t • u, s • v} : Set E) : Set E) ∩
        Metric.closedBall (0 : E) r ∩ C).Nonempty ∧
      ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E) : Set E), r ≤ ‖z‖ := by
  intro C
  refine ⟨r * wedgeIntercept (t / r) α,
    (wedge_supportingLine_intercept_iff hu hv hα huv hr ht).mpr rfl,
    fun s hs ↦ (wedge_supportingLine_intercept_iff hu hv hα huv hr ht).mp hs⟩

end WedgeGeometry

section Witnesses

/-- Positive witness in `ℝ²`: for orthogonal unit vectors `(1, 0)` and `(0, 1)` (`α = π / 2`),
`wedgeThreshold (π / 2) = 1`, `wedgeIntercept 2 (π / 2) = 2 / √3`, and the segment from
`(2, 0)` to `(0, 2)` avoids `closedBall 0 1` since `2 / √3 < 2`. -/
theorem disjoint_segment_closedBall_orthogonal_witness :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Disjoint (segment ℝ ((2 : ℝ) • u) ((2 : ℝ) • v))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro u v
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hα : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have huv : ⟪u, v⟫ = Real.cos (Real.pi / 2) := by
    simp [u, v, EuclideanSpace.inner_single_left, Real.cos_pi_div_two]
  refine (disjoint_segment_closedBall_iff_wedge hu hv hα huv one_pos
    (by norm_num) (by norm_num)).mpr ?_
  rw [wedgeThreshold_pi_div_two, wedgeIntercept_of_pi_div_two_le le_rfl]
  simp only [one_mul, div_one, Real.sin_pi_div_two, Real.cos_pi_div_two, add_zero]
  refine ⟨by norm_num, ?_⟩
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  norm_num [mul_comm]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Negative witness in `ℝ²`: at `t = 1, s = 2`, the segment from `(1, 0)` to `(0, 2)` meets
`closedBall 0 1` at its endpoint `(1, 0)`. -/
theorem not_disjoint_segment_closedBall_boundary_witness :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ¬ Disjoint (segment ℝ ((1 : ℝ) • u) ((2 : ℝ) • v))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro u v hdisj
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  exact Set.disjoint_left.mp hdisj (left_mem_segment ℝ ((1 : ℝ) • u) ((2 : ℝ) • v)) (by
    simp [Metric.mem_closedBall, dist_zero_right, hu])

end Witnesses

end WedgeIntercept

end Metric

