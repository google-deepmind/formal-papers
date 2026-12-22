module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient

/-!
# Inscribed/Circumscribed Radii, Differentiable Boundaries, and Level-Surface Mean Curvature

Reusable Euclidean domain geometry for $C^1$ and $C^2$ bounded domains in finite-dimensional real
inner product spaces (`EuclideanGeometry` namespace), together with the canonical planar open
ellipse model in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Inscribed and circumscribed boundary radii: `minBoundaryDist`, `maxBoundaryDist`,
  `isCompact_frontier_of_isBounded`, `eq_ball_iff_minBoundaryDist_eq_maxBoundaryDist`,
  `minBoundaryDist_ball`, `maxBoundaryDist_ball`.
- Differentiable ($C^1$, $C^2$) boundaries and canonical outer unit normal: `IsLocalDefiningFun`,
  `HasSmoothBoundaryAt`, `HasSmoothBoundary`, `boundaryOuterNormal`, `boundaryOuterNormal_ball`,
  `boundaryOuterNormal_eq_of_subset`, `gradient_eq_neg_norm_smul_boundaryOuterNormal`,
  `gradient_eq_of_eqOn_closure`, `exists_isLocalDefiningFun_neg_of_contDiffAt_two`.
- Level-surface and boundary normalized mean curvature: `levelSetMeanCurvature`,
  `boundaryMeanCurvature`, `boundaryMeanCurvature_le_of_subset`, `boundaryMeanCurvature_ball`,
  `boundaryMeanCurvature_le_inv_minBoundaryDist`, `inv_maxBoundaryDist_le_boundaryMeanCurvature`,
  `mul_norm_gradient_mul_boundaryMeanCurvature`.
- Planar open ellipses, reflections, and witnesses: `openEllipse`, `reflectAxis0`, `reflectAxis1`,
  `minBoundaryDist_openEllipse_zero`, `maxBoundaryDist_openEllipse_zero`, `openEllipse_ne_ball`,
  `exists_mem_frontier_openEllipse_norm_eq`, `abs_apply_eq_of_mem_frontier_openEllipse_of_norm_eq`,
  `unitBall_fin_two_witness`, `openEllipse_one_two_not_ball_witness`.

## References

* Lucio Cadeddu, Antonio Greco, Benyam Mebrate, *Non-autonomous overdetermined problems for the
  normalized p-Laplacian*, arXiv:2209.04625 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace Metric Set TauCeti
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### 1. Inscribed and Circumscribed Boundary Radii -/

section BoundaryRadiiDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Inscribed boundary radius $R_1(\Omega, \bar x) = \inf_{x \in \partial\Omega} \|x - \bar x\|$. -/
noncomputable def minBoundaryDist (Ω : Set E) (xb : E) : ℝ :=
  sInf ((fun x ↦ ‖x - xb‖) '' frontier Ω)

lemma minBoundaryDist_def (Ω : Set E) (xb : E) :
    minBoundaryDist Ω xb = sInf ((fun x ↦ ‖x - xb‖) '' frontier Ω) := rfl

/-- Circumscribed boundary radius
$R_2(\Omega, \bar x) = \sup_{x \in \partial\Omega} \|x - \bar x\|$. -/
noncomputable def maxBoundaryDist (Ω : Set E) (xb : E) : ℝ :=
  sSup ((fun x ↦ ‖x - xb‖) '' frontier Ω)

lemma maxBoundaryDist_def (Ω : Set E) (xb : E) :
    maxBoundaryDist Ω xb = sSup ((fun x ↦ ‖x - xb‖) '' frontier Ω) := rfl

/-- Every frontier point $x \in \partial\Omega$ satisfies `minBoundaryDist Ω xb ≤ ‖x - xb‖`. -/
theorem minBoundaryDist_le_norm_sub {Ω : Set E} {xb x : E} (hx : x ∈ frontier Ω) :
    minBoundaryDist Ω xb ≤ ‖x - xb‖ :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx, rfl⟩

end BoundaryRadiiDefs

section BoundaryRadiiNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma not_isBounded_univ_aux [Nontrivial E] :
    ¬ Bornology.IsBounded (Set.univ : Set E) := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmem := hR (Set.mem_univ (((max R 0 + 1) / ‖v‖) • v))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hvpos.ne'] at hmem; linarith [le_max_left R 0]

private lemma exists_mem_segment_frontier {Ω : Set E} {p q : E} (hp : p ∈ Ω) (hq : q ∉ Ω) :
    ∃ z ∈ segment ℝ p q, z ∈ frontier Ω := by
  by_contra hdisj; push Not at hdisj
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • p + t • q ∈ Ω}; let t₀ : ℝ := sSup S
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hp⟩
  have hbS : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hbS h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  let z : E := (1 - t₀) • p + t₀ • q
  refine hdisj z ((segment_eq_image ℝ p q).symm ▸ ⟨t₀, ht₀_Icc, rfl⟩)
    ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hz_int ↦ ?_⟩
  · by_cases ht₀_zero : t₀ = 0
    · exact ⟨p, hp, by simp [z, ht₀_zero, hε]⟩
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 (Ne.symm ht₀_zero)
      let δ : ℝ := min t₀ (ε / (‖q - p‖ + 1))
      have hδ_pos : 0 < δ := lt_min ht₀_pos (div_pos hε (by positivity))
      obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hδ_pos)
      refine ⟨(1 - t) • p + t • q, htS.2, ?_⟩
      rw [dist_eq_norm, show z - ((1 - t) • p + t • q) = (t₀ - t) • (q - p) by simp [z]; module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hbS htS))]
      calc (t₀ - t) * ‖q - p‖ ≤ (ε / (‖q - p‖ + 1)) * ‖q - p‖ := mul_le_mul_of_nonneg_right
            ((by linarith : t₀ - t < δ).le.trans (min_le_right _ _)) (norm_nonneg _)
        _ < (ε / (‖q - p‖ + 1)) * (‖q - p‖ + 1) := by gcongr; exact lt_add_one _
        _ = ε := div_mul_cancel₀ ε (by positivity)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_Icc.2 fun h1 ↦
      hq ((show z = q by simp [z, h1]) ▸ interior_subset hz_int)
    let δ : ℝ := min ((1 - t₀) / 2) (r / (2 * (‖q - p‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by positivity))
    have hpt_ball : (1 - (t₀ + δ)) • p + (t₀ + δ) • q ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (1 - (t₀ + δ)) • p + (t₀ + δ) • q - z = δ • (q - p) by simp [z]; module,
        norm_smul, Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖q - p‖ ≤ (r / (2 * (‖q - p‖ + 1))) * (‖q - p‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr
    linarith [le_csSup hbS (⟨⟨by linarith [ht₀_Icc.1], by
      linarith [min_le_left ((1 - t₀) / 2) (r / (2 * (‖q - p‖ + 1)))]⟩, interior_subset
      (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hpt_ball) hball))⟩ : t₀ + δ ∈ S)]

/-- The open ball of radius `minBoundaryDist Ω xb` centered at $\bar x \in \Omega$ is contained in
$\Omega$. -/
theorem ball_minBoundaryDist_subset {Ω : Set E} {xb : E} (hxb : xb ∈ Ω) :
    Metric.ball xb (minBoundaryDist Ω xb) ⊆ Ω := by
  intro y hy; by_contra hyΩ
  obtain ⟨z, hzseg, hzfr⟩ := exists_mem_segment_frontier hxb hyΩ
  rw [segment_eq_image] at hzseg; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hzseg
  have hzy : ‖(1 - t) • xb + t • y - xb‖ ≤ ‖y - xb‖ := by
    rw [show (1 - t) • xb + t • y - xb = t • (y - xb) by module,
      norm_smul, Real.norm_of_nonneg ht0]; exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hlt : ‖y - xb‖ < minBoundaryDist Ω xb := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  linarith [minBoundaryDist_le_norm_sub (xb := xb) hzfr]

private lemma image_norm_sub_frontier_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    (fun x ↦ ‖x - c‖) '' frontier (Metric.ball c R) = {R} := by
  rw [frontier_ball c hR.ne']; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine Subset.antisymm (fun _ ⟨x, hx, hfx⟩ ↦ by simpa [← hfx, ← dist_eq_norm] using hx)
    fun r hr ↦ ?_
  rw [mem_singleton_iff.mp hr]
  have hnorm_pt : ‖(R / ‖v‖) • v‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR hv_pos).le, div_mul_cancel₀ _ hv_pos.ne']
  exact ⟨c + (R / ‖v‖) • v, by rw [Metric.mem_sphere, dist_self_add_left, hnorm_pt],
    by dsimp; rw [add_sub_cancel_left, hnorm_pt]⟩

/-- Inscribed radius of an open ball `Metric.ball c R` (`R > 0`) from its center `c` is `R`. -/
@[simp] theorem minBoundaryDist_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    minBoundaryDist (Metric.ball c R) c = R := by
  rw [minBoundaryDist_def, image_norm_sub_frontier_ball c hR, csInf_singleton]

/-- Circumscribed radius of an open ball `Metric.ball c R` (`R > 0`) from its center `c` is `R`. -/
@[simp] theorem maxBoundaryDist_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    maxBoundaryDist (Metric.ball c R) c = R := by
  rw [maxBoundaryDist_def, image_norm_sub_frontier_ball c hR, csSup_singleton]

/-- A nonempty bounded open set in a nontrivial real normed space has nonempty frontier. -/
theorem nonempty_frontier_of_isOpen_isBounded [Nontrivial E] {Ω : Set E}
    (_hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty :=
  nonempty_frontier_iff.mpr ⟨hne, fun huniv ↦ not_isBounded_univ_aux (huniv ▸ hbdd)⟩

end BoundaryRadiiNormed

section BoundaryRadii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The frontier of a bounded set in a finite-dimensional real inner product space is compact. -/
theorem isCompact_frontier_of_isBounded {Ω : Set E} (hbdd : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
  (hbdd.closure.subset frontier_subset_closure)

/-- Attainment of `minBoundaryDist Ω xb` on $\partial\Omega$ for bounded open domains. -/
theorem exists_mem_frontier_norm_sub_eq_minBoundaryDist [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hxb : xb ∈ Ω) :
    ∃ x ∈ frontier Ω, ‖x - xb‖ = minBoundaryDist Ω xb := by
  simpa [minBoundaryDist_def] using ((isCompact_frontier_of_isBounded hbdd).image
    (by fun_prop)).sInf_mem ((nonempty_frontier_of_isOpen_isBounded hopen hbdd ⟨xb, hxb⟩).image _)

/-- Attainment of `maxBoundaryDist Ω xb` on $\partial\Omega$ for bounded open domains. -/
theorem exists_mem_frontier_norm_sub_eq_maxBoundaryDist [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hxb : xb ∈ Ω) :
    ∃ x ∈ frontier Ω, ‖x - xb‖ = maxBoundaryDist Ω xb := by
  simpa [maxBoundaryDist_def] using ((isCompact_frontier_of_isBounded hbdd).image
    (by fun_prop)).sSup_mem ((nonempty_frontier_of_isOpen_isBounded hopen hbdd ⟨xb, hxb⟩).image _)

/-- The inscribed radius `minBoundaryDist Ω xb` around $\bar x \in \Omega$ is positive. -/
theorem minBoundaryDist_pos [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hxb : xb ∈ Ω) :
    0 < minBoundaryDist Ω xb := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_frontier_norm_sub_eq_minBoundaryDist hopen hbdd hxb
  rw [← hxeq, norm_pos_iff, sub_ne_zero]; rintro rfl; exact hx.2 (hopen.interior_eq.symm ▸ hxb)

/-- Every frontier point $x \in \partial\Omega$ satisfies `‖x - xb‖ ≤ maxBoundaryDist Ω xb`. -/
theorem norm_sub_le_maxBoundaryDist {Ω : Set E} {xb x : E}
    (hbdd : Bornology.IsBounded Ω) (hx : x ∈ frontier Ω) : ‖x - xb‖ ≤ maxBoundaryDist Ω xb :=
  le_csSup ((isCompact_frontier_of_isBounded hbdd).image (by fun_prop)).bddAbove ⟨x, hx, rfl⟩

/-- `minBoundaryDist Ω xb ≤ maxBoundaryDist Ω xb` for bounded open domains containing $\bar x$. -/
theorem minBoundaryDist_le_maxBoundaryDist [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hxb : xb ∈ Ω) :
    minBoundaryDist Ω xb ≤ maxBoundaryDist Ω xb := by
  obtain ⟨x, hx, _⟩ := exists_mem_frontier_norm_sub_eq_minBoundaryDist hopen hbdd hxb
  exact (minBoundaryDist_le_norm_sub hx).trans (norm_sub_le_maxBoundaryDist hbdd hx)

/-- A bounded open domain $\Omega$ is contained in `Metric.ball xb (maxBoundaryDist Ω xb)`. -/
theorem subset_ball_maxBoundaryDist [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    Ω ⊆ Metric.ball xb (maxBoundaryDist Ω xb) := by classical
  intro x hx; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨R, hR⟩ := hbdd.subset_ball x; have hRpos : 0 < R := pos_of_mem_ball (hR hx)
  let d : E := if x = xb then ‖v‖⁻¹ • v else ‖x - xb‖⁻¹ • (x - xb)
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]; split_ifs with hxx
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxx))]
  let q : E := x + (R + 1) • d
  have hq_not : q ∉ Ω := fun hqΩ ↦ by
    have hqb : dist q x < R := hR hqΩ
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by linarith), hd_norm, mul_one] at hqb
    linarith
  obtain ⟨z, hzseg, hzfr⟩ := exists_mem_segment_frontier hx hq_not
  have hzx : z ≠ x := by rintro rfl; exact hzfr.2 (hopen.interior_eq.symm ▸ hx)
  rw [segment_eq_image] at hzseg; obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hzseg
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; simp at hzx)
  have hs_pos : 0 < t * (R + 1) := mul_pos ht_pos (by linarith)
  have hlt_norm : ‖x - xb‖ < ‖(1 - t) • x + t • q - xb‖ := by
    rw [show (1 - t) • x + t • q - xb = (x - xb) + (t * (R + 1)) • d by simp only [q]; module]
    by_cases hxx : x = xb
    · simp [hxx, norm_smul, Real.norm_of_nonneg hs_pos.le, hd_norm, hs_pos]
    · rw [show (x - xb) + (t * (R + 1)) • d = (1 + t * (R + 1) * ‖x - xb‖⁻¹) • (x - xb) by
        simp [d, hxx, smul_smul, add_smul], norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpos_xx : 0 < ‖x - xb‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
      nlinarith [show 0 < t * (R + 1) * ‖x - xb‖⁻¹ * ‖x - xb‖ by positivity]
  rw [Metric.mem_ball, dist_eq_norm]
  exact hlt_norm.trans_le (norm_sub_le_maxBoundaryDist hbdd hzfr)

/-- **Ball characterization by inscribed and circumscribed radii**:
$R_1(\Omega, \bar x) = R_2(\Omega, \bar x) \iff \Omega = B(\bar x, R_1(\Omega, \bar x))$. -/
theorem eq_ball_iff_minBoundaryDist_eq_maxBoundaryDist [Nontrivial E] {Ω : Set E} {xb : E}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hxb : xb ∈ Ω) :
    minBoundaryDist Ω xb = maxBoundaryDist Ω xb ↔ Ω = Metric.ball xb (minBoundaryDist Ω xb) := by
  refine ⟨fun heq ↦ Subset.antisymm (heq ▸ subset_ball_maxBoundaryDist hopen hbdd)
      (ball_minBoundaryDist_subset hxb), fun hball ↦ ?_⟩
  have hR : 0 < minBoundaryDist Ω xb := minBoundaryDist_pos hopen hbdd hxb
  conv_rhs => rw [hball, maxBoundaryDist_ball xb hR]

end BoundaryRadii

/-! ### 2. Differentiable Boundaries and Canonical Outer Unit Normal -/

section SmoothBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A function $\rho \colon E \to \mathbb{R}$ is a $C^k$ local defining function for $\Omega$ on an
open neighborhood $U$ of $x_0$ (Gilbarg--Trudinger §14.6). -/
def IsLocalDefiningFun (k : WithTop ℕ∞) (Ω U : Set E) (ρ : E → ℝ) (x₀ : E) : Prop :=
  IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ k ρ U ∧ ∇ ρ x₀ ≠ 0 ∧ ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0

lemma isLocalDefiningFun_def (k : WithTop ℕ∞) (Ω U : Set E) (ρ : E → ℝ) (x₀ : E) :
    IsLocalDefiningFun k Ω U ρ x₀ =
      (IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ k ρ U ∧ ∇ ρ x₀ ≠ 0 ∧ ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) := rfl

@[simp, grind =] lemma isLocalDefiningFun_iff {k : WithTop ℕ∞} {Ω U : Set E} {ρ : E → ℝ}
    {x₀ : E} : IsLocalDefiningFun k Ω U ρ x₀ ↔
      IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ k ρ U ∧ ∇ ρ x₀ ≠ 0 ∧ ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0 := Iff.rfl

lemma IsLocalDefiningFun.of_le {k₁ k₂ : WithTop ℕ∞} {Ω U : Set E} {ρ : E → ℝ} {x₀ : E}
    (h : IsLocalDefiningFun k₂ Ω U ρ x₀) (hk : k₁ ≤ k₂) :
    IsLocalDefiningFun k₁ Ω U ρ x₀ := ⟨h.1, h.2.1, h.2.2.1.of_le hk, h.2.2.2.1, h.2.2.2.2⟩

/-- Pointwise $C^k$ boundary regularity of $\Omega$ at $x_0 \in \partial\Omega$. -/
def HasSmoothBoundaryAt (k : WithTop ℕ∞) (Ω : Set E) (x₀ : E) : Prop :=
  x₀ ∈ frontier Ω ∧ ∃ U ρ, IsLocalDefiningFun k Ω U ρ x₀

lemma hasSmoothBoundaryAt_def (k : WithTop ℕ∞) (Ω : Set E) (x₀ : E) :
    HasSmoothBoundaryAt k Ω x₀ = (x₀ ∈ frontier Ω ∧ ∃ U ρ, IsLocalDefiningFun k Ω U ρ x₀) := rfl

@[simp, grind =] lemma hasSmoothBoundaryAt_iff {k : WithTop ℕ∞} {Ω : Set E} {x₀ : E} :
    HasSmoothBoundaryAt k Ω x₀ ↔ x₀ ∈ frontier Ω ∧ ∃ U ρ, IsLocalDefiningFun k Ω U ρ x₀ := Iff.rfl

lemma HasSmoothBoundaryAt.of_le {k₁ k₂ : WithTop ℕ∞} {Ω : Set E} {x₀ : E}
    (h : HasSmoothBoundaryAt k₂ Ω x₀) (hk : k₁ ≤ k₂) :
    HasSmoothBoundaryAt k₁ Ω x₀ := ⟨h.1, let ⟨U, ρ, hρ⟩ := h.2; ⟨U, ρ, hρ.of_le hk⟩⟩

/-- Global $C^k$ boundary regularity of an open domain $\Omega$. -/
def HasSmoothBoundary (k : WithTop ℕ∞) (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, HasSmoothBoundaryAt k Ω x₀

lemma hasSmoothBoundary_def (k : WithTop ℕ∞) (Ω : Set E) :
    HasSmoothBoundary k Ω = (IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, HasSmoothBoundaryAt k Ω x₀) := rfl

@[simp, grind =] lemma hasSmoothBoundary_iff {k : WithTop ℕ∞} {Ω : Set E} :
    HasSmoothBoundary k Ω ↔ IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, HasSmoothBoundaryAt k Ω x₀ := Iff.rfl

lemma HasSmoothBoundary.of_le {k₁ k₂ : WithTop ℕ∞} {Ω : Set E}
    (h : HasSmoothBoundary k₂ Ω) (hk : k₁ ≤ k₂) :
    HasSmoothBoundary k₁ Ω := ⟨h.1, fun x₀ hx₀ ↦ (h.2 x₀ hx₀).of_le hk⟩

/-- Canonical outer unit normal $\nu_\Omega(x_0)$ of $\Omega$ at $x_0$ (defaulting to $0$ when
not $C^1$-smooth at $x_0$). -/
noncomputable def boundaryOuterNormal (Ω : Set E) (x₀ : E) : E := by classical
  exact if h : HasSmoothBoundaryAt 1 Ω x₀ then
    let ρ := Classical.choose (Classical.choose_spec h.2); ‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀ else 0

lemma boundaryOuterNormal_def (Ω : Set E) (x₀ : E) :
    boundaryOuterNormal Ω x₀ =
      @dite E (HasSmoothBoundaryAt 1 Ω x₀) (Classical.propDecidable _)
        (fun h ↦ let ρ := Classical.choose (Classical.choose_spec h.2); ‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)
        (fun _ ↦ 0) := by classical rfl

/-- Any $C^k$ ($k \ge 1$) local defining function for an open set vanishes on $\partial\Omega$. -/
theorem IsLocalDefiningFun.eq_zero_at {k : WithTop ℕ∞} {Ω U : Set E} {ρ : E → ℝ} {x₀ : E}
    (hρ : IsLocalDefiningFun k Ω U ρ x₀) (hk : 1 ≤ k) (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω) :
    ρ x₀ = 0 := by
  obtain ⟨hU, hxU, hC, _, hiff⟩ := hρ
  have hcont : ContinuousAt ρ x₀ := (hC.of_le hk).continuousOn.continuousAt (hU.mem_nhds hxU)
  refine le_antisymm (by_contra fun hpos ↦ ?_) (by_contra fun hneg ↦ ?_)
  · push Not at hpos
    obtain ⟨V, hVsub, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem (hU.mem_nhds hxU) (hcont.eventually (isOpen_Ioi.mem_nhds hpos)))
    obtain ⟨y, hyV, hyΩ⟩ := mem_closure_iff.mp hx₀.1 V hVopen hxV
    exact not_lt_of_gt (hVsub hyV).2 ((hiff y (hVsub hyV).1).mp hyΩ)
  · push Not at hneg; exact hx₀.2 (hopen.interior_eq.symm ▸ (hiff x₀ hxU).mpr hneg)

private lemma contDiffAt_of_isLocalDefiningFun {k : WithTop ℕ∞} {Ω U : Set E} {ρ : E → ℝ} {x₀ : E}
    (hρ : IsLocalDefiningFun k Ω U ρ x₀) : ContDiffAt ℝ k ρ x₀ :=
  hρ.2.2.1.contDiffAt (hρ.1.mem_nhds hρ.2.1)

private lemma differentiableAt_of_isLocalDefiningFun {k : WithTop ℕ∞} {Ω U : Set E} {ρ : E → ℝ}
    {x₀ : E} (hρ : IsLocalDefiningFun k Ω U ρ x₀) (hk : 1 ≤ k) : DifferentiableAt ℝ ρ x₀ :=
  (contDiffAt_of_isLocalDefiningFun (hρ.of_le hk)).differentiableAt one_ne_zero

private lemma eventually_neg_along_ray {ρ : E → ℝ} {x₀ v : E}
    (hdiff : DifferentiableAt ℝ ρ x₀) (h0 : ρ x₀ = 0) (hv : ⟪∇ ρ x₀, v⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ρ (x₀ + t • v) < 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) 0
    (by simpa using hdiff.hasFDerivAt : HasFDerivAt ρ (fderiv ℝ ρ x₀) (x₀ + (0 : ℝ) • v)) hcurve
  rw [← inner_gradient_left] at hd
  filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg
    (by rwa [hd.deriv]) (by simp [h0])), self_mem_nhdsWithin] with t hs htpos
  rw [mem_Ioi] at htpos; rwa [sign_eq_neg_one_iff.mpr (by linarith : (0 : ℝ) - t < 0),
    sign_eq_neg_one_iff] at hs

private lemma eventually_pos_along_ray {ρ : E → ℝ} {x₀ v : E}
    (hdiff : DifferentiableAt ℝ ρ x₀) (h0 : ρ x₀ = 0) (hv : 0 < ⟪∇ ρ x₀, v⟫_ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ρ (x₀ + t • v) :=
  (eventually_neg_along_ray hdiff.neg (by simp [h0])
    (by rw [TauCeti.gradient_neg, inner_neg_left]; linarith)).mono fun _ ht ↦ by simpa using ht

private lemma inner_gradient_le_zero_of_mem_posTangentConeAt {Ω U : Set E} {ρ : E → ℝ} {x₀ w : E}
    (hρ : IsLocalDefiningFun 1 Ω U ρ x₀) (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hw : w ∈ posTangentConeAt Ω x₀) : ⟪∇ ρ x₀, w⟫_ℝ ≤ 0 := by
  have hmax : IsLocalMaxOn ρ Ω x₀ := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [hρ.1.mem_nhds hρ.2.1] with x hxU hxΩ
    rw [hρ.eq_zero_at le_rfl hopen hx₀]; exact ((hρ.2.2.2.2 x hxU).mp hxΩ).le
  simpa [← inner_gradient_left] using hmax.hasFDerivWithinAt_nonpos
    (differentiableAt_of_isLocalDefiningFun hρ le_rfl).hasFDerivAt.hasFDerivWithinAt hw

private lemma inner_gradient_nonneg_of_mem_posTangentConeAt_compl {Ω U : Set E} {ρ : E → ℝ}
    {x₀ w : E} (hρ : IsLocalDefiningFun 1 Ω U ρ x₀) (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hw : w ∈ posTangentConeAt Ωᶜ x₀) : 0 ≤ ⟪∇ ρ x₀, w⟫_ℝ := by
  have hmin : IsLocalMinOn ρ Ωᶜ x₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hρ.1.mem_nhds hρ.2.1] with x hxU hxΩc; rw [hρ.eq_zero_at le_rfl hopen hx₀]
    by_contra hlt; push Not at hlt; exact hxΩc ((hρ.2.2.2.2 x hxU).mpr hlt)
  simpa [← inner_gradient_left] using hmin.hasFDerivWithinAt_nonneg
    (differentiableAt_of_isLocalDefiningFun hρ le_rfl).hasFDerivAt.hasFDerivWithinAt hw

private lemma mem_posTangentConeAt_of_inner_gradient_neg {Ω U : Set E} {ρ : E → ℝ} {x₀ v : E}
    (hρ : IsLocalDefiningFun 1 Ω U ρ x₀) (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hv : ⟪∇ ρ x₀, v⟫_ℝ < 0) : v ∈ posTangentConeAt Ω x₀ :=
  mem_posTangentConeAt_of_frequently_mem (Eventually.frequently
    (((eventually_neg_along_ray (differentiableAt_of_isLocalDefiningFun hρ le_rfl)
      (hρ.eq_zero_at le_rfl hopen hx₀) hv).and (nhdsWithin_le_nhds <|
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).eventually
          (by simpa using hρ.1.mem_nhds hρ.2.1))).mono fun _ ⟨htneg, htU⟩ ↦
      (hρ.2.2.2.2 _ htU).mpr htneg))

omit [CompleteSpace E] in
private lemma eq_inner_smul_of_orthogonal {ν g : E} (hν : ‖ν‖ = 1)
    (horth : ∀ w : E, ⟪ν, w⟫_ℝ = 0 → ⟪g, w⟫_ℝ = 0) : g = ⟪ν, g⟫_ℝ • ν := by
  have hw : ⟪ν, g - ⟪ν, g⟫_ℝ • ν⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
  have hz : ‖g - ⟪ν, g⟫_ℝ • ν‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, horth _ hw, inner_smul_left,
      conj_trivial, hw, mul_zero, sub_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

/-- **Domain-inclusion normal invariance on defining functions**: if $\Omega_1 \subseteq \Omega_2$
are open sets sharing $x_0 \in \partial\Omega_1 \cap \partial\Omega_2$ with $C^1$ local defining
functions $\rho_1, \rho_2$, their normalized gradients at $x_0$ coincide. -/
theorem unitGradient_eq_of_subset_isLocalDefiningFun {Ω₁ Ω₂ U₁ U₂ : Set E} {ρ₁ ρ₂ : E → ℝ}
    {x₀ : E} (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    (hx₁ : x₀ ∈ frontier Ω₁) (hx₂ : x₀ ∈ frontier Ω₂)
    (hρ₁ : IsLocalDefiningFun 1 Ω₁ U₁ ρ₁ x₀) (hρ₂ : IsLocalDefiningFun 1 Ω₂ U₂ ρ₂ x₀) :
    ‖∇ ρ₁ x₀‖⁻¹ • ∇ ρ₁ x₀ = ‖∇ ρ₂ x₀‖⁻¹ • ∇ ρ₂ x₀ := by
  set g₁ := ∇ ρ₁ x₀; set g₂ := ∇ ρ₂ x₀
  have hg₁ : g₁ ≠ 0 := hρ₁.2.2.2.1; have hg₂ : g₂ ≠ 0 := hρ₂.2.2.2.1
  have hg₁_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁; have hg₂_pos : 0 < ‖g₂‖ := norm_pos_iff.mpr hg₂
  set ν := ‖g₁‖⁻¹ • g₁
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₁_pos.le), inv_mul_cancel₀ hg₁_pos.ne']
  have horth : ∀ w : E, ⟪ν, w⟫_ℝ = 0 → ⟪g₂, w⟫_ℝ = 0 := by
    have hle : ∀ u : E, ⟪g₁, u⟫_ℝ = 0 → ⟪g₂, u⟫_ℝ ≤ 0 := fun u hu ↦ by
      by_contra hpos; push Not at hpos
      let ε : ℝ := ⟪g₂, u⟫_ℝ / (2 * (‖g₂‖ * ‖g₁‖ + 1))
      have hε : 0 < ε := div_pos hpos (by positivity)
      have hv₁ : ⟪∇ ρ₁ x₀, u - ε • g₁⟫_ℝ < 0 := by
        change ⟪g₁, u - ε • g₁⟫_ℝ < 0
        rw [inner_sub_right, hu, zero_sub, inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith [sq_pos_of_pos hg₁_pos]
      have hv₂ := inner_gradient_le_zero_of_mem_posTangentConeAt hρ₂ hopen₂ hx₂
        (posTangentConeAt_mono hsub (mem_posTangentConeAt_of_inner_gradient_neg hρ₁ hopen₁ hx₁ hv₁))
      change ⟪g₂, u - ε • g₁⟫_ℝ ≤ 0 at hv₂; rw [inner_sub_right, inner_smul_right] at hv₂
      have hε_mul : ε * ⟪g₂, g₁⟫_ℝ ≤ ε * (‖g₂‖ * ‖g₁‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm g₂ g₁) hε.le
      have hε_bound : ε * (‖g₂‖ * ‖g₁‖) < ⟪g₂, u⟫_ℝ := by
        dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hg₂_pos.le hg₁_pos.le]
      linarith
    intro w hw
    have hw' : ⟪g₁, w⟫_ℝ = 0 := by
      have h0 : ‖g₁‖⁻¹ * ⟪g₁, w⟫_ℝ = 0 := by simpa [ν, inner_smul_left, conj_trivial] using hw
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hg₁_pos.ne')
    have h1 := hle w hw'; have h2 := hle (-w) (by simp [hw']); rw [inner_neg_right] at h2; linarith
  have hg₂_eq := eq_inner_smul_of_orthogonal hν horth
  have hc_pos : 0 < ⟪ν, g₂⟫_ℝ := by
    have hv₁ : ⟪∇ ρ₁ x₀, -ν⟫_ℝ < 0 := by
      change ⟪g₁, -(‖g₁‖⁻¹ • g₁)⟫_ℝ < 0
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [inv_pos.mpr hg₁_pos, sq_pos_of_pos hg₁_pos]
    have hv₂ := inner_gradient_le_zero_of_mem_posTangentConeAt hρ₂ hopen₂ hx₂
      (posTangentConeAt_mono hsub (mem_posTangentConeAt_of_inner_gradient_neg hρ₁ hopen₁ hx₁ hv₁))
    change ⟪g₂, -ν⟫_ℝ ≤ 0 at hv₂
    rw [hg₂_eq, inner_smul_left, conj_trivial, inner_neg_right, real_inner_self_eq_norm_sq,
      hν] at hv₂
    exact lt_of_le_of_ne (by linarith) fun h0 ↦ hg₂ (by rw [hg₂_eq, h0.symm, zero_smul])
  rw [hg₂_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul, hν, mul_one,
    inv_mul_cancel₀ hc_pos.ne', one_smul]

/-- **Independence of defining function for the outer unit normal**. -/
theorem unitGradient_eq_of_isLocalDefiningFun {Ω U₁ U₂ : Set E} {ρ₁ ρ₂ : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hρ₁ : IsLocalDefiningFun 1 Ω U₁ ρ₁ x₀) (hρ₂ : IsLocalDefiningFun 1 Ω U₂ ρ₂ x₀) :
    ‖∇ ρ₁ x₀‖⁻¹ • ∇ ρ₁ x₀ = ‖∇ ρ₂ x₀‖⁻¹ • ∇ ρ₂ x₀ :=
  unitGradient_eq_of_subset_isLocalDefiningFun hopen hopen Subset.rfl hx₀ hx₀ hρ₁ hρ₂

/-- Evaluation of `boundaryOuterNormal` via any $C^1$ local defining function $\rho$. -/
theorem boundaryOuterNormal_eq_of_isLocalDefiningFun {Ω U : Set E} {ρ : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω) (hρ : IsLocalDefiningFun 1 Ω U ρ x₀) :
    boundaryOuterNormal Ω x₀ = ‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀ := by classical
  have hsm : HasSmoothBoundaryAt 1 Ω x₀ := ⟨hx₀, U, ρ, hρ⟩
  rw [boundaryOuterNormal_def, dite_eq_left_of_eq_true (eq_true hsm)]
  exact unitGradient_eq_of_isLocalDefiningFun hopen hx₀
    (Classical.choose_spec (Classical.choose_spec hsm.2)) hρ

/-- `boundaryOuterNormal Ω x₀` has unit norm under `HasSmoothBoundaryAt 1 Ω x₀`. -/
theorem norm_boundaryOuterNormal {Ω : Set E} {x₀ : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) :
    ‖boundaryOuterNormal Ω x₀‖ = 1 := by
  obtain ⟨hx₀, U, ρ, hρ⟩ := hsm
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hx₀ hρ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hρ.2.2.2.1)]

/-- **Normal equality for touching domains**: if $\Omega_1 \subseteq \Omega_2$ share a $C^1$
boundary point $P$, their outer unit normals at $P$ coincide. -/
theorem boundaryOuterNormal_eq_of_subset {Ω₁ Ω₂ : Set E} {P : E}
    (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    (hsm₁ : HasSmoothBoundaryAt 1 Ω₁ P) (hsm₂ : HasSmoothBoundaryAt 1 Ω₂ P) :
    boundaryOuterNormal Ω₁ P = boundaryOuterNormal Ω₂ P := by
  obtain ⟨hP₁, U₁, ρ₁, hρ₁⟩ := hsm₁; obtain ⟨hP₂, U₂, ρ₂, hρ₂⟩ := hsm₂
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun hopen₁ hP₁ hρ₁,
    boundaryOuterNormal_eq_of_isLocalDefiningFun hopen₂ hP₂ hρ₂]
  exact unitGradient_eq_of_subset_isLocalDefiningFun hopen₁ hopen₂ hsub hP₁ hP₂ hρ₁ hρ₂

private lemma gradient_norm_sq_sub_const (c x : E) (C : ℝ) :
    ∇ (fun y : E ↦ ‖y - c‖ ^ 2 - C) x = (2 : ℝ) • (x - c) := (hasGradientAt_iff_hasFDerivAt.mpr
  ((hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub c x)).sub_const C)).gradient

private lemma isLocalDefiningFun_ball {k : WithTop ℕ∞} (c : E) {R : ℝ} (hR : 0 < R)
    {x₀ : E} (hx₀ : x₀ ∈ frontier (Metric.ball c R)) :
    IsLocalDefiningFun k (Metric.ball c R) Set.univ (fun x ↦ ‖x - c‖ ^ 2 - R ^ 2) x₀ := by
  have hsph : ‖x₀ - c‖ = R := by
    rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm] at hx₀
  refine ⟨isOpen_univ, mem_univ x₀,
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn, ?_,
    fun x _ ↦ by rw [Metric.mem_ball, dist_eq_norm, sub_lt_zero, sq_lt_sq₀ (norm_nonneg _) hR.le]⟩
  rw [gradient_norm_sq_sub_const]; intro hzero
  have hnorm0 : ‖(2 : ℝ) • (x₀ - c)‖ = 0 := by rw [hzero, norm_zero]
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, hsph] at hnorm0; linarith

/-- Every open ball `Metric.ball c R` ($R > 0$) has $C^\infty$ boundary. -/
theorem hasSmoothBoundary_ball (c : E) {R : ℝ} (hR : 0 < R) :
    HasSmoothBoundary ⊤ (Metric.ball c R) :=
  ⟨isOpen_ball, fun _ hx₀ ↦ ⟨hx₀, Set.univ, _, isLocalDefiningFun_ball c hR hx₀⟩⟩

/-- Pointwise $C^k$ smoothness of `Metric.ball c R` ($R > 0$) at any frontier point. -/
theorem hasSmoothBoundaryAt_ball (k : WithTop ℕ∞) (c : E) {R : ℝ} (hR : 0 < R)
    {x₀ : E} (hx₀ : x₀ ∈ frontier (Metric.ball c R)) : HasSmoothBoundaryAt k (Metric.ball c R) x₀ :=
  ⟨hx₀, Set.univ, _, isLocalDefiningFun_ball c hR hx₀⟩

/-- The outer unit normal of `Metric.ball c R` ($R > 0$) at $x_0$ is $R^{-1}(x_0 - c)$. -/
theorem boundaryOuterNormal_ball (c : E) {R : ℝ} (hR : 0 < R)
    {x₀ : E} (hx₀ : x₀ ∈ frontier (Metric.ball c R)) :
    boundaryOuterNormal (Metric.ball c R) x₀ = R⁻¹ • (x₀ - c) := by
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun isOpen_ball hx₀
    (isLocalDefiningFun_ball c hR hx₀), gradient_norm_sq_sub_const, norm_smul,
    Real.norm_of_nonneg zero_le_two,
    show ‖x₀ - c‖ = R by rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm] at hx₀,
    smul_smul]
  congr 1; field_simp [hR.ne']

/-- **Interior touching-ball normal formula**. -/
theorem boundaryOuterNormal_eq_of_ball_subset {Ω : Set E} {c P₁ : E} {R : ℝ}
    (hopen : IsOpen Ω) (hR : 0 < R) (hsub : Metric.ball c R ⊆ Ω)
    (hsm : HasSmoothBoundaryAt 1 Ω P₁) (hdist : ‖P₁ - c‖ = R) :
    boundaryOuterNormal Ω P₁ = R⁻¹ • (P₁ - c) := by
  have hP : P₁ ∈ frontier (Metric.ball c R) := by
    rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm]
  rw [← boundaryOuterNormal_eq_of_subset isOpen_ball hopen hsub
    (hasSmoothBoundaryAt_ball 1 c hR hP) hsm, boundaryOuterNormal_ball c hR hP]

/-- **Exterior touching-ball normal formula**. -/
theorem boundaryOuterNormal_eq_of_subset_ball {Ω : Set E} {c P₂ : E} {R : ℝ}
    (hopen : IsOpen Ω) (hR : 0 < R) (hsub : Ω ⊆ Metric.ball c R)
    (hsm : HasSmoothBoundaryAt 1 Ω P₂) (hdist : ‖P₂ - c‖ = R) :
    boundaryOuterNormal Ω P₂ = R⁻¹ • (P₂ - c) := by
  have hP : P₂ ∈ frontier (Metric.ball c R) := by
    rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm]
  rw [boundaryOuterNormal_eq_of_subset hopen isOpen_ball hsub hsm
    (hasSmoothBoundaryAt_ball 1 c hR hP), boundaryOuterNormal_ball c hR hP]

/-- **Interior tangent half-space property** at a $C^1$ boundary point. -/
theorem inner_boundaryOuterNormal_nonpos_of_mem_posTangentConeAt {Ω : Set E} {x₀ w : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) :
    (w ∈ posTangentConeAt Ω x₀ → ⟪boundaryOuterNormal Ω x₀, w⟫_ℝ ≤ 0) ∧
      (⟪boundaryOuterNormal Ω x₀, w⟫_ℝ < 0 → w ∈ posTangentConeAt Ω x₀) := by
  obtain ⟨hx₀, U, ρ, hρ⟩ := hsm
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hx₀ hρ, inner_smul_left, conj_trivial]
  have hg_pos : 0 < ‖∇ ρ x₀‖ := norm_pos_iff.mpr hρ.2.2.2.1
  refine ⟨fun hw ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hg_pos.le)
    (inner_gradient_le_zero_of_mem_posTangentConeAt hρ hopen hx₀ hw), fun hw ↦
    mem_posTangentConeAt_of_inner_gradient_neg hρ hopen hx₀ (by
      by_contra hge; push Not at hge; linarith [mul_nonneg (inv_nonneg.mpr hg_pos.le) hge])⟩

/-- **Exterior tangent half-space property** at a $C^1$ boundary point. -/
theorem inner_boundaryOuterNormal_nonneg_of_mem_posTangentConeAt_compl {Ω : Set E} {x₀ w : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) (hw : w ∈ posTangentConeAt Ωᶜ x₀) :
    0 ≤ ⟪boundaryOuterNormal Ω x₀, w⟫_ℝ := by
  obtain ⟨hx₀, U, ρ, hρ⟩ := hsm
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hx₀ hρ, inner_smul_left, conj_trivial]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (inner_gradient_nonneg_of_mem_posTangentConeAt_compl hρ hopen hx₀ hw)

/-- Negating a $C^k$ positive-interior map gives a $C^k$ local defining function. -/
theorem isLocalDefiningFun_neg_of_pos_on_domain {k : WithTop ℕ∞} {Ω U : Set E} {u : E → ℝ}
    {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hu : ContDiffOn ℝ k u U) (hgrad : ∇ u x₀ ≠ 0)
    (hsign : ∀ x ∈ U, x ∈ Ω ↔ 0 < u x) :
    IsLocalDefiningFun k Ω U (-u) x₀ :=
  ⟨hU, hx₀, hu.neg, by rwa [TauCeti.gradient_neg, neg_ne_zero], fun x hx ↦ by simp [hsign x hx]⟩

private lemma gradient_eq_neg_norm_smul_boundaryOuterNormal_of_nonneg {Ω U : Set E} {u : E → ℝ}
    {x₀ : E} (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) (hU : U ∈ 𝓝 x₀)
    (hdiff : DifferentiableAt ℝ u x₀) (hgrad : ∇ u x₀ ≠ 0)
    (hzero : ∀ x ∈ U ∩ frontier Ω, u x = 0) (hnonneg : ∀ x ∈ U ∩ Ω, 0 ≤ u x) :
    ∇ u x₀ = -‖∇ u x₀‖ • boundaryOuterNormal Ω x₀ := by
  obtain ⟨hx₀_fr, U₀, ρ, hρ⟩ := hsm
  have hν := boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hx₀_fr hρ
  set ν := boundaryOuterNormal Ω x₀
  have hν_norm : ‖ν‖ = 1 := norm_boundaryOuterNormal hopen ⟨hx₀_fr, U₀, ρ, hρ⟩
  have hux₀ : u x₀ = 0 := hzero x₀ ⟨mem_of_mem_nhds hU, hx₀_fr⟩
  have hρ_dir : ∇ ρ x₀ = ‖∇ ρ x₀‖ • ν := by
    rw [hν, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hρ.2.2.2.1), one_smul]
  have hρ0 : ρ x₀ = 0 := hρ.eq_zero_at le_rfl hopen hx₀_fr
  have hρdiff : DifferentiableAt ℝ ρ x₀ := differentiableAt_of_isLocalDefiningFun hρ le_rfl
  have horth : ∀ w : E, ⟪ν, w⟫_ℝ = 0 → ⟪∇ u x₀, w⟫_ℝ = 0 := by
    have hle : ∀ z : E, ⟪ν, z⟫_ℝ = 0 → ⟪∇ u x₀, z⟫_ℝ ≤ 0 := fun z hz ↦ by
      by_contra hgt; push Not at hgt
      let ε : ℝ := ⟪∇ u x₀, z⟫_ℝ / (2 * (‖∇ u x₀‖ + 1))
      have hε : 0 < ε := div_pos hgt (by positivity)
      have hdir_mul : ∀ s : ℝ, ⟪∇ ρ x₀, z + s • ν⟫_ℝ = s * ‖∇ ρ x₀‖ := fun s ↦ by
        conv_lhs => rw [hρ_dir]
        rw [inner_smul_left, conj_trivial, inner_add_right, hz, zero_add,
          inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]; ring
      let δ : ℝ := ⟪∇ u x₀, z⟫_ℝ / (4 * (‖z‖ + ε + 1))
      have hδ : 0 < δ := div_pos hgt (by positivity)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
        (Filter.inter_mem hU (hρ.1.mem_nhds hρ.2.1))
        ((by simpa [inner_gradient_left] using hdiff.hasFDerivAt.isLittleO :
          (fun y ↦ u y - u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ) =o[𝓝 x₀] (fun y ↦ y - x₀)).bound hδ))
      have hlt_r : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (‖z‖ + ε + 1) < r := nhdsWithin_le_nhds <|
        ((continuous_id.mul (continuous_const : Continuous fun _ : ℝ ↦ ‖z‖ + ε + 1)).tendsto
          0).eventually (isOpen_Iio.mem_nhds (by simp [hr_pos]))
      have hin_neg : ⟪∇ ρ x₀, z - ε • ν⟫_ℝ < 0 := by
        rw [sub_eq_add_neg, ← neg_smul, hdir_mul (-ε)]; nlinarith [norm_pos_iff.mpr hρ.2.2.2.1]
      have hout_pos : 0 < ⟪∇ ρ x₀, z + ε • ν⟫_ℝ := by
        rw [hdir_mul ε]; exact mul_pos hε (norm_pos_iff.mpr hρ.2.2.2.1)
      obtain ⟨t, ⟨⟨htr, hsin⟩, hsout⟩, ht_pos⟩ :=
        (((hlt_r.and (eventually_neg_along_ray hρdiff hρ0 hin_neg)).and
          (eventually_pos_along_ray hρdiff hρ0 hout_pos)).and self_mem_nhdsWithin).exists
      have hnorm_c : ∀ c : ℝ, |c| ≤ 1 → ‖z + c • (ε • ν)‖ ≤ ‖z‖ + ε := fun c hc ↦
        (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hε.le, hν_norm, mul_one]
          nlinarith
      have hball_pt : ∀ c : ℝ, |c| ≤ 1 → x₀ + t • (z + c • (ε • ν)) ∈ Metric.ball x₀ r :=
        fun c hc ↦ by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          nlinarith [hnorm_c c hc]
      have hp_in : x₀ + t • (z - ε • ν) ∈ Metric.ball x₀ r := by
        simpa [sub_eq_add_neg, neg_smul] using hball_pt (-1) (by norm_num)
      have hp_out : x₀ + t • (z + ε • ν) ∈ Metric.ball x₀ r := by
        simpa using hball_pt 1 (by norm_num)
      obtain ⟨q, hq_seg, hq_fr⟩ := exists_mem_segment_frontier
        ((hρ.2.2.2.2 _ (hr_sub hp_in).1.2).mpr hsin)
        (fun hm ↦ not_lt_of_gt hsout ((hρ.2.2.2.2 _ (hr_sub hp_out).1.2).mp hm))
      obtain ⟨⟨hq_U, _⟩, (hq_tay' : ‖u q - u x₀ - ⟪∇ u x₀, q - x₀⟫_ℝ‖ ≤ δ * ‖q - x₀‖)⟩ :=
        hr_sub ((convex_ball x₀ r).segment_subset hp_in hp_out hq_seg)
      rw [segment_eq_image] at hq_seg; obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq_seg
      rw [hzero _ ⟨hq_U, hq_fr⟩, hux₀, sub_zero, zero_sub, Real.norm_eq_abs, abs_neg, show
        ((1 - s) • (x₀ + t • (z - ε • ν)) + s • (x₀ + t • (z + ε • ν))) - x₀ =
          t • (z + ((2 * s - 1) * ε) • ν) by module] at hq_tay'
      have h2s : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnorm_q : ‖t • (z + ((2 * s - 1) * ε) • ν)‖ ≤ t * (‖z‖ + ε) := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_smul]
        exact mul_le_mul_of_nonneg_left (hnorm_c _ h2s) ht_pos.le
      have hcs : |(2 * s - 1) * ε * ⟪∇ u x₀, ν⟫_ℝ| ≤ ε * ‖∇ u x₀‖ := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right h2s hε.le)
          (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq
          (by rw [hν_norm, mul_one, one_mul])
      have hinner_q : t * (⟪∇ u x₀, z⟫_ℝ - ε * ‖∇ u x₀‖) ≤
          ⟪∇ u x₀, t • (z + ((2 * s - 1) * ε) • ν)⟫_ℝ := by
        rw [inner_smul_right, inner_add_right, inner_smul_right]; nlinarith [(abs_le.mp hcs).1]
      have hε_small : ε * ‖∇ u x₀‖ ≤ ⟪∇ u x₀, z⟫_ℝ / 2 := by
        dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (∇ u x₀)]
      have hδ_small : δ * (‖z‖ + ε) < ⟪∇ u x₀, z⟫_ℝ / 4 := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg z]
      rw [abs_of_pos (by nlinarith : 0 < ⟪∇ u x₀, t • (z + ((2 * s - 1) * ε) • ν)⟫_ℝ)] at hq_tay'
      nlinarith [mul_le_mul_of_nonneg_left hnorm_q hδ.le]
    intro w hw; have h1 := hle w hw; have h2 := hle (-w) (by simp [hw])
    rw [inner_neg_right] at h2; linarith
  have hu_eq := eq_inner_smul_of_orthogonal hν_norm horth; set c : ℝ := ⟪ν, ∇ u x₀⟫_ℝ
  have hc_nonpos : c ≤ 0 := by
    have hin : ⟪∇ ρ x₀, -ν⟫_ℝ < 0 := by
      rw [hρ_dir, inner_smul_left, conj_trivial, inner_neg_right, real_inner_self_eq_norm_sq,
        hν_norm]; linarith [norm_pos_iff.mpr hρ.2.2.2.1]
    have hev_UU₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • (-ν) ∈ U ∩ U₀ := nhdsWithin_le_nhds <|
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).eventually
        (by simpa using Filter.inter_mem hU (hρ.1.mem_nhds hρ.2.1))
    have hρ_in : -ν ∈ posTangentConeAt (insert x₀ (U ∩ Ω)) x₀ :=
      mem_posTangentConeAt_of_frequently_mem (Eventually.frequently
        ((eventually_neg_along_ray hρdiff hρ0 hin).and hev_UU₀ |>.mono fun t ⟨htneg, htU, htU₀⟩ ↦
          mem_insert_of_mem x₀ ⟨htU, (hρ.2.2.2.2 _ htU₀).mpr htneg⟩))
    have hmin_ins : IsLocalMinOn u (insert x₀ (U ∩ Ω)) x₀ := eventually_nhdsWithin_iff.mpr <|
      Eventually.of_forall fun x hx ↦ (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ le_rfl)
        fun hxUΩ ↦ by rw [hux₀]; exact hnonneg x hxUΩ
    have hge := hmin_ins.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hρ_in
    rw [← inner_gradient_left, hu_eq, inner_smul_left, conj_trivial, inner_neg_right,
      real_inner_self_eq_norm_sq, hν_norm] at hge; linarith
  have hnorm_u : ‖∇ u x₀‖ = -c := by
    rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_neg (lt_of_le_of_ne hc_nonpos
      fun hc0 ↦ hgrad (by rw [hu_eq, hc0, zero_smul])), hν_norm, mul_one]
  rw [hnorm_u, hu_eq, neg_neg]

/-- **Dirichlet boundary gradient alignment**: $\nabla u(x_0) = -\|\nabla u(x_0)\|\,\nu_\Omega(x_0)$
when $u = 0$ on $\partial\Omega$ and $u > 0$ on $\Omega$ near $x_0$. -/
theorem gradient_eq_neg_norm_smul_boundaryOuterNormal {Ω U : Set E} {u : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) (hU : U ∈ 𝓝 x₀)
    (hdiff : DifferentiableAt ℝ u x₀) (hgrad : ∇ u x₀ ≠ 0)
    (hzero : ∀ x ∈ U ∩ frontier Ω, u x = 0) (hpos : ∀ x ∈ U ∩ Ω, 0 < u x) :
    ∇ u x₀ = -‖∇ u x₀‖ • boundaryOuterNormal Ω x₀ :=
  gradient_eq_neg_norm_smul_boundaryOuterNormal_of_nonneg hopen hsm hU hdiff hgrad hzero
    fun x hx ↦ (hpos x hx).le

/-- Normal derivative alignment $-\langle \nabla u(x_0), \nu_\Omega(x_0)\rangle = \|\nabla u(x_0)\|$
for any function differentiable at $x_0 \in \partial\Omega$ vanishing on $\partial\Omega$ and
nonnegative on $\Omega$ near $x_0$ (including critical points $\nabla u(x_0) = 0$). -/
theorem neg_inner_gradient_boundaryOuterNormal_of_nonneg {Ω U : Set E} {u : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) (hU : U ∈ 𝓝 x₀)
    (hdiff : DifferentiableAt ℝ u x₀)
    (hzero : ∀ x ∈ U ∩ frontier Ω, u x = 0) (hnonneg : ∀ x ∈ U ∩ Ω, 0 ≤ u x) :
    -⟪∇ u x₀, boundaryOuterNormal Ω x₀⟫_ℝ = ‖∇ u x₀‖ := by
  by_cases hgrad : ∇ u x₀ = 0
  · simp [hgrad]
  · have halign := gradient_eq_neg_norm_smul_boundaryOuterNormal_of_nonneg hopen hsm hU hdiff hgrad
      hzero hnonneg
    have hnorm := norm_boundaryOuterNormal hopen hsm; conv_lhs => rw [halign]
    rw [neg_smul, inner_neg_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hnorm,
      one_pow, mul_one, neg_neg]

/-- Normal derivative formula
$-\langle \nabla u(x_0), \nu_\Omega(x_0)\rangle = \|\nabla u(x_0)\|$. -/
theorem neg_inner_gradient_boundaryOuterNormal {Ω U : Set E} {u : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 1 Ω x₀) (hU : U ∈ 𝓝 x₀)
    (hdiff : DifferentiableAt ℝ u x₀) (hgrad : ∇ u x₀ ≠ 0)
    (hzero : ∀ x ∈ U ∩ frontier Ω, u x = 0) (hpos : ∀ x ∈ U ∩ Ω, 0 < u x) :
    -⟪∇ u x₀, boundaryOuterNormal Ω x₀⟫_ℝ = ‖∇ u x₀‖ := by
  have halign := gradient_eq_neg_norm_smul_boundaryOuterNormal hopen hsm hU hdiff hgrad hzero hpos
  have hnorm := norm_boundaryOuterNormal hopen hsm; conv_lhs => rw [halign]
  rw [neg_smul, inner_neg_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hnorm,
    one_pow, mul_one, neg_neg]

/-- Two functions differentiable at $x_0$ ($x_0 \in \Omega$ or $C^1$ boundary point
$x_0 \in \partial\Omega$) that agree on $\overline{\Omega}$ have equal gradients at $x_0$. -/
theorem gradient_eq_of_eqOn_closure {Ω : Set E} {u₁ u₂ : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hx₀ : x₀ ∈ Ω ∨ HasSmoothBoundaryAt 1 Ω x₀)
    (hd₁ : DifferentiableAt ℝ u₁ x₀) (hd₂ : DifferentiableAt ℝ u₂ x₀)
    (heq : Set.EqOn u₁ u₂ (closure Ω)) :
    ∇ u₁ x₀ = ∇ u₂ x₀ := by
  set w : E → ℝ := u₁ - u₂; have hdw : DifferentiableAt ℝ w x₀ := hd₁.sub hd₂
  have hw_cl : ∀ x ∈ closure Ω, w x = 0 := fun x hx ↦ sub_eq_zero.mpr (heq hx)
  have hw_grad : ∇ w x₀ = 0 := by
    rcases hx₀ with hx₀Ω | hsm
    · have hev : w =ᶠ[𝓝 x₀] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hx₀Ω) fun x hx ↦ hw_cl x (subset_closure hx)
      rw [TauCeti.gradient_eq_zero_iff, hev.fderiv_eq]; simp
    · set ν := boundaryOuterNormal Ω x₀
      have hν_norm : ‖ν‖ = 1 := norm_boundaryOuterNormal hopen hsm
      have hw₀ : w x₀ = 0 := hw_cl x₀ hsm.1.1
      have hmax : IsLocalMaxOn w Ω x₀ := eventually_nhdsWithin_iff.mpr <|
        Eventually.of_forall fun x hx ↦ by rw [hw_cl x (subset_closure hx), hw₀]
      have hmin : IsLocalMinOn w Ω x₀ := eventually_nhdsWithin_iff.mpr <|
        Eventually.of_forall fun x hx ↦ by rw [hw_cl x (subset_closure hx), hw₀]
      have horth : ∀ v : E, ⟪ν, v⟫_ℝ < 0 → ⟪∇ w x₀, v⟫_ℝ = 0 := fun v hv ↦ by
        have hv_c := (inner_boundaryOuterNormal_nonpos_of_mem_posTangentConeAt hopen hsm).2 hv
        have hle := hmax.hasFDerivWithinAt_nonpos hdw.hasFDerivAt.hasFDerivWithinAt hv_c
        have hge := hmin.hasFDerivWithinAt_nonneg hdw.hasFDerivAt.hasFDerivWithinAt hv_c
        rw [← inner_gradient_left] at hle hge; exact le_antisymm hle hge
      have hν_orth : ⟪∇ w x₀, ν⟫_ℝ = 0 := by
        simpa using horth (-ν)
          (by rw [inner_neg_right, real_inner_self_eq_norm_sq, hν_norm]; norm_num)
      refine ext_inner_right ℝ fun z ↦ ?_
      have hz := horth (z - (⟪ν, z⟫_ℝ + 1) • ν) (by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm]; linarith)
      rw [inner_sub_right, inner_smul_right, hν_orth, mul_zero, sub_zero] at hz; simpa using hz
  exact sub_eq_zero.mp ((TauCeti.gradient_sub hd₁ hd₂).symm.trans hw_grad)

/-- If $\Omega$ has $C^2$ boundary at $x_0 \in \partial\Omega$ and $u$ is $C^2$ near $x_0$ with
$\nabla u(x_0) \ne 0$, $u = 0$ on $\partial\Omega$ near $x_0$, and $u > 0$ on $\Omega$ near $x_0$,
then $-u$ is a $C^2$ local defining function for $\Omega$ on some open neighborhood $W$ of $x_0$. -/
theorem exists_isLocalDefiningFun_neg_of_contDiffAt_two {Ω U : Set E} {u : E → ℝ} {x₀ : E}
    (hopen : IsOpen Ω) (hsm : HasSmoothBoundaryAt 2 Ω x₀) (hU : U ∈ 𝓝 x₀)
    (hu : ContDiffAt ℝ 2 u x₀) (hgrad : ∇ u x₀ ≠ 0)
    (hzero : ∀ x ∈ U ∩ frontier Ω, u x = 0) (hpos : ∀ x ∈ U ∩ Ω, 0 < u x) :
    ∃ W, IsLocalDefiningFun 2 Ω W (-u) x₀ := by
  obtain ⟨hx₀_fr, U₀, ρ, hρ⟩ := hsm
  have hsm₁ : HasSmoothBoundaryAt 1 Ω x₀ := ⟨hx₀_fr, U₀, ρ, hρ.of_le one_le_two⟩
  set ν := boundaryOuterNormal Ω x₀; have hν_norm : ‖ν‖ = 1 := norm_boundaryOuterNormal hopen hsm₁
  have hρC2 : ContDiffAt ℝ 2 ρ x₀ := contDiffAt_of_isLocalDefiningFun hρ
  have hρ_dir : ∇ ρ x₀ = ‖∇ ρ x₀‖ • ν := by
    dsimp [ν]; rw [boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hx₀_fr (hρ.of_le one_le_two),
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hρ.2.2.2.1), one_smul]
  have hu_dir : ∇ u x₀ = -‖∇ u x₀‖ • ν := gradient_eq_neg_norm_smul_boundaryOuterNormal
    hopen hsm₁ hU (hu.differentiableAt (by norm_num)) hgrad hzero hpos
  set gρ : ℝ := ‖∇ ρ x₀‖; set gu : ℝ := ‖∇ u x₀‖
  have hgρ_pos : 0 < gρ := norm_pos_iff.mpr hρ.2.2.2.1
  obtain ⟨V_c2, hV_c2, hu_c2⟩ := hu.contDiffOn le_rfl (by simp)
  have hρ_ev : ∀ᶠ y in 𝓝 x₀, gρ / 2 ≤ ⟪∇ ρ y, ν⟫_ℝ :=
    (((hρC2.gradient_right (m := 0) (by norm_num)).continuousAt.inner continuousAt_const).eventually
      (isOpen_Ioi.mem_nhds (by
        change gρ / 2 < ⟪∇ ρ x₀, ν⟫_ℝ
        rw [hρ_dir, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hν_norm]
        nlinarith))).mono fun _ h ↦ h.le
  have hu_ev : ∀ᶠ y in 𝓝 x₀, ⟪∇ u y, ν⟫_ℝ ≤ -(gu / 2) :=
    (((hu.gradient_right (m := 0) (by norm_num)).continuousAt.inner continuousAt_const).eventually
      (isOpen_Iio.mem_nhds (by
        change ⟪∇ u x₀, ν⟫_ℝ < -(gu / 2)
        rw [hu_dir, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hν_norm]
        nlinarith [norm_pos_iff.mpr hgrad]))).mono fun _ h ↦ h.le
  have hUV : ∀ᶠ y in 𝓝 x₀, y ∈ U ∩ U₀ ∩ V_c2 :=
    Filter.inter_mem (Filter.inter_mem hU (hρ.1.mem_nhds hρ.2.1)) hV_c2
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hUV.and
    ((hu.eventually_differentiableAt (by norm_num)).and
      ((hρC2.eventually_differentiableAt (by norm_num)).and (hρ_ev.and hu_ev))))
  set δ : ℝ := r / 3; have hδ_pos : 0 < δ := by positivity
  have hρ0 : ρ x₀ = 0 := hρ.eq_zero_at one_le_two hopen hx₀_fr
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp (hρC2.continuousAt.eventually
    (isOpen_Iio.mem_nhds (by change ρ x₀ < δ * gρ; rw [hρ0]; positivity)))
  set δ' : ℝ := min δ r₁; have hδ'_pos : 0 < δ' := lt_min hδ_pos hr₁_pos
  have hsub_r : Metric.ball x₀ δ' ⊆ Metric.ball x₀ r :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by dsimp [δ]; linarith))
  refine ⟨Metric.ball x₀ δ', isLocalDefiningFun_neg_of_pos_on_domain isOpen_ball
    (Metric.mem_ball_self hδ'_pos) (hu_c2.mono fun y hy ↦ (hr_ball (hsub_r hy)).1.2) hgrad
    fun x hxW ↦ ⟨fun hxΩ ↦ hpos x ⟨(hr_ball (hsub_r hxW)).1.1.1, hxΩ⟩, fun hu_pos ↦ ?_⟩⟩
  by_contra hx_not
  have hseg : ∀ t ∈ Icc (0 : ℝ) (2 * δ), x - t • ν ∈ Metric.ball x₀ r := fun t ht ↦ by
    have hx_δ : ‖x - x₀‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hxW
    have hn : ‖x - t • ν - x₀‖ ≤ ‖x - x₀‖ + t := by
      simpa [sub_right_comm, norm_smul, Real.norm_of_nonneg ht.1, hν_norm] using
        norm_sub_le (x - x₀) (t • ν)
    rw [Metric.mem_ball, dist_eq_norm]; linarith [ht.2, show 3 * δ = r by dsimp [δ]; ring]
  have hmvt : ∀ (f : E → ℝ) (b C : ℝ), 0 ≤ b →
      (∀ t ∈ Icc (0 : ℝ) b, DifferentiableAt ℝ f (x - t • ν)) →
      (∀ t ∈ Icc (0 : ℝ) b, C ≤ -⟪∇ f (x - t • ν), ν⟫_ℝ) → C * b ≤ f (x - b • ν) - f x :=
    fun f b C hb0 hfd hbd ↦ by
      have hda : ∀ t ∈ Icc (0 : ℝ) b,
          HasDerivAt (fun s : ℝ ↦ f (x - s • ν)) (-⟪∇ f (x - t • ν), ν⟫_ℝ) t := fun t ht ↦ by
        have hl : HasDerivAt (fun s : ℝ ↦ x - s • ν) (-ν) t := by
          simpa using ((hasDerivAt_id t).smul_const ν).const_sub x
        have h := (hfd t ht).hasFDerivAt.comp_hasDerivAt t hl
        rwa [map_neg, ← inner_gradient_left] at h
      simpa using (convex_Icc (0 : ℝ) b).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hda t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hda t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hda t (interior_subset ht)).deriv]; exact hbd t (interior_subset ht))
        0 ⟨le_rfl, hb0⟩ b ⟨hb0, le_rfl⟩ hb0
  have hmvt_ρ := hmvt (-ρ) (2 * δ) (gρ / 2) (by positivity)
    (fun t ht ↦ (hr_ball (hseg t ht)).2.2.1.neg) fun t ht ↦ by
      rw [TauCeti.gradient_neg, inner_neg_left, neg_neg]; exact (hr_ball (hseg t ht)).2.2.2.1
  have hqΩ : x - (2 * δ) • ν ∈ Ω :=
    (hρ.2.2.2.2 _ (hr_ball (hseg (2 * δ) ⟨by positivity, le_rfl⟩)).1.1.2).mpr (by
      have hρ_lt : ρ x < δ * gρ := hr₁_ball (Metric.ball_subset_ball (min_le_right _ _) hxW)
      simp only [Pi.neg_apply] at hmvt_ρ; linarith)
  obtain ⟨y, hy_seg, hy_fr⟩ := exists_mem_segment_frontier hqΩ hx_not
  rw [segment_eq_image] at hy_seg; obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hy_seg
  set t1 : ℝ := (1 - s) * (2 * δ)
  have ht1 : t1 ∈ Icc (0 : ℝ) (2 * δ) := ⟨by positivity, by nlinarith⟩
  dsimp only at hy_fr
  rw [show (1 - s) • (x - (2 * δ) • ν) + s • x = x - t1 • ν by dsimp [t1]; module] at hy_fr
  have hmvt_u := hmvt u t1 0 ht1.1
    (fun τ hτ ↦ (hr_ball (hseg τ (Icc_subset_Icc_right ht1.2 hτ))).2.1) fun τ hτ ↦ by
      linarith [(hr_ball (hseg τ (Icc_subset_Icc_right ht1.2 hτ))).2.2.2.2, norm_nonneg (∇ u x₀)]
  linarith [hmvt_u, hzero _ ⟨(hr_ball (hseg t1 ht1)).1.1.1, hy_fr⟩]

end SmoothBoundary

/-! ### 3. Level-Surface and Boundary Normalized Mean Curvature -/

section MeanCurvature

private lemma nontrivial_of_two_le_finrank {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) : Nontrivial E := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E); omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma finrank_sub_one_ne_zero (hdim : 2 ≤ Module.finrank ℝ E) :
    ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  linarith

/-- Normalized level-surface mean curvature (Gilbarg--Trudinger (14.102)). -/
noncomputable def levelSetMeanCurvature (ρ : E → ℝ) (x : E) : ℝ :=
  (1 / (((Module.finrank ℝ E : ℝ) - 1) * ‖∇ ρ x‖)) *
    (LinearMap.trace ℝ E (hessianOperator ρ x).toLinearMap -
      ⟪hessianOperator ρ x (∇ ρ x), ∇ ρ x⟫_ℝ / ‖∇ ρ x‖ ^ 2)

lemma levelSetMeanCurvature_def (ρ : E → ℝ) (x : E) : levelSetMeanCurvature ρ x =
    (1 / (((Module.finrank ℝ E : ℝ) - 1) * ‖∇ ρ x‖)) *
      (LinearMap.trace ℝ E (hessianOperator ρ x).toLinearMap -
        ⟪hessianOperator ρ x (∇ ρ x), ∇ ρ x⟫_ℝ / ‖∇ ρ x‖ ^ 2) := rfl

private lemma eventually_neg_of_iteratedDeriv_two_neg {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) (hf2 : iteratedDeriv 2 f 0 < 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f t < 0 := by
  have hf2' : deriv (deriv f) 0 < 0 := by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf2
  let ε : ℝ := -deriv (deriv f) 0 / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  let g : ℝ → ℝ := fun t ↦ f t + ε * t ^ 2
  have hderiv_g_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv f t + 2 * ε * t := by
    filter_upwards [hf.eventually_differentiableAt (by norm_num)] with t hft
    exact (hft.hasDerivAt.add (by convert (hasDerivAt_pow 2 t).const_mul ε using 1; ring)).deriv
  have hg1 : deriv g 0 = 0 := by rw [hderiv_g_ev.eq_of_nhds, hf1, mul_zero, add_zero]
  have hg2 : deriv (deriv g) 0 < 0 := by
    have hdg : HasDerivAt (fun t : ℝ ↦ deriv f t + 2 * ε * t) (deriv (deriv f) 0 + 2 * ε) 0 :=
      hf.differentiableAt_deriv_two.hasDerivAt.add
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ε))
    rw [hderiv_g_ev.deriv_eq, hdg.deriv]; dsimp [ε]; linarith
  have hmax : IsLocalMax g 0 := isLocalMax_of_deriv_deriv_neg hg2 hg1
    (hf.continuousAt.add (continuous_const.mul (continuous_id.pow 2)).continuousAt)
  filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t hle hne
  simp only [g, hf0, pow_two, mul_zero, add_zero] at hle
  have ht2 : 0 < ε * t ^ 2 := mul_pos hε (sq_pos_of_ne_zero hne); linarith

private lemma iteratedDeriv_two_nonpos_of_isLocalMax {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) (hmax : IsLocalMax f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hf2_neg : iteratedDeriv 2 (-f) 0 < 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (-f) = -deriv f from funext fun _ ↦
      deriv.neg]
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hpos; simpa [deriv.neg] using hpos
  obtain ⟨t, hneg, hle⟩ := ((eventually_neg_of_iteratedDeriv_two_neg hf.neg (by simp [hf0])
    (by simp [hf1]) hf2_neg).and (nhdsWithin_le_nhds hmax)).exists
  change -f t < 0 at hneg; linarith [show f t ≤ 0 by simpa [hf0] using hle]

/-- **Parabola comparison lemma**: for $\Omega_1 \subseteq \Omega_2$ sharing $P$ and
$v \perp \nu_{\Omega_1}(P)$, $\langle D^2\rho_2(P)v, v\rangle / \|\nabla\rho_2(P)\| \le
\langle D^2\rho_1(P)v, v\rangle / \|\nabla\rho_1(P)\|$. -/
theorem hessianOperator_div_norm_gradient_le_of_subset {Ω₁ Ω₂ U₁ U₂ : Set E} {ρ₁ ρ₂ : E → ℝ}
    {P v : E} (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    (hP : P ∈ frontier Ω₁ ∩ frontier Ω₂)
    (hρ₁ : IsLocalDefiningFun 2 Ω₁ U₁ ρ₁ P) (hρ₂ : IsLocalDefiningFun 2 Ω₂ U₂ ρ₂ P)
    (hv : ⟪boundaryOuterNormal Ω₁ P, v⟫_ℝ = 0) :
    ⟪hessianOperator ρ₂ P v, v⟫_ℝ / ‖∇ ρ₂ P‖ ≤ ⟪hessianOperator ρ₁ P v, v⟫_ℝ / ‖∇ ρ₁ P‖ := by
  set ν := boundaryOuterNormal Ω₁ P
  have hν₁ : ν = ‖∇ ρ₁ P‖⁻¹ • ∇ ρ₁ P :=
    boundaryOuterNormal_eq_of_isLocalDefiningFun hopen₁ hP.1 (hρ₁.of_le one_le_two)
  have hν₂ : ν = ‖∇ ρ₂ P‖⁻¹ • ∇ ρ₂ P :=
    hν₁.trans (unitGradient_eq_of_subset_isLocalDefiningFun hopen₁ hopen₂ hsub hP.1 hP.2
      (hρ₁.of_le one_le_two) (hρ₂.of_le one_le_two))
  have hg₁_pos : 0 < ‖∇ ρ₁ P‖ := norm_pos_iff.mpr hρ₁.2.2.2.1
  have hg₂_pos : 0 < ‖∇ ρ₂ P‖ := norm_pos_iff.mpr hρ₂.2.2.2.1
  have hρ₁0 : ρ₁ P = 0 := hρ₁.eq_zero_at one_le_two hopen₁ hP.1
  have hρ₂0 : ρ₂ P = 0 := hρ₂.eq_zero_at one_le_two hopen₂ hP.2
  have hC₂₁ := contDiffAt_of_isLocalDefiningFun hρ₁
  have hC₂₂ := contDiffAt_of_isLocalDefiningFun hρ₂
  have hν_norm : ‖ν‖ = 1 := norm_boundaryOuterNormal hopen₁ ⟨hP.1, U₁, ρ₁, hρ₁.of_le one_le_two⟩
  have h_quad : ∀ c : ℝ, c < -⟪hessianOperator ρ₁ P v, v⟫_ℝ / ‖∇ ρ₁ P‖ →
      c ≤ -⟪hessianOperator ρ₂ P v, v⟫_ℝ / ‖∇ ρ₂ P‖ := fun c hc ↦ by
    let γ : ℝ → E := fun t ↦ P + t • v + ((c / 2) * t ^ 2) • ν
    have hγC2 : ContDiff ℝ 2 γ := (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_const (c := c / 2)).mul (contDiff_id.pow 2)).smul contDiff_const)
    have hγ0 : γ 0 = P := by simp [γ]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v + (c * t) • ν) t := fun t ↦
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add P :
        HasDerivAt (fun s : ℝ ↦ P + s • v) v t).add ((by
          convert (hasDerivAt_pow 2 t).const_mul (c / 2) using 1; ring :
          HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * t) t).smul_const ν)
    have hder1 : ∀ (ρ : E → ℝ), ContDiffAt ℝ 2 ρ P → ⟪∇ ρ P, v⟫_ℝ = 0 →
        deriv (ρ ∘ γ) 0 = 0 := fun ρ hC2 horth ↦ by
      have hd := ((hγ0.symm ▸ hC2).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
        (hγ_deriv 0)
      rw [hd.deriv, hγ0, mul_zero, zero_smul, add_zero, ← inner_gradient_left, horth]
    have hder2 : ∀ (ρ : E → ℝ), ContDiffAt ℝ 2 ρ P → ν = ‖∇ ρ P‖⁻¹ • ∇ ρ P →
        iteratedDeriv 2 (ρ ∘ γ) 0 = ⟪hessianOperator ρ P v, v⟫_ℝ + c * ‖∇ ρ P‖ :=
      fun ρ hC2 hνρ ↦ by
        have hγ''0 : iteratedDeriv 2 γ 0 = c • ν := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv γ = fun t ↦ v + (c * t) • ν from
            funext fun t ↦ (hγ_deriv t).deriv]
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const ν).const_add v |>.deriv
        rw [TauCeti.iteratedDeriv_two_comp (hγ0.symm ▸ hC2) hγC2.contDiffAt, hγ0,
          (by simpa using (hγ_deriv 0).deriv : deriv γ 0 = v), hγ''0, inner_hessianOperator_left,
          ← inner_gradient_left, inner_smul_right]
        have hne : ‖∇ ρ P‖ ≠ 0 := fun h0 ↦ by
          have h0' := hν_norm; rw [hνρ, h0, inv_zero, zero_smul, norm_zero] at h0'; norm_num at h0'
        rw [show ⟪∇ ρ P, ν⟫_ℝ = ‖∇ ρ P‖ by
          rw [hνρ, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hne]]
    have hv_orth : ∀ ρ : E → ℝ, ν = ‖∇ ρ P‖⁻¹ • ∇ ρ P → 0 < ‖∇ ρ P‖ → ⟪∇ ρ P, v⟫_ℝ = 0 :=
      fun ρ hνρ hg_pos ↦ by
        rw [show ∇ ρ P = ‖∇ ρ P‖ • ν by
          rw [hνρ, smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul],
          inner_smul_left, conj_trivial, hv, mul_zero]
    have hev_neg := eventually_neg_of_iteratedDeriv_two_neg
      ((hγ0.symm ▸ hC₂₁).comp 0 hγC2.contDiffAt) (by simp [hγ0, hρ₁0])
      (hder1 ρ₁ hC₂₁ (hv_orth ρ₁ hν₁ hg₁_pos))
      (by rw [hder2 ρ₁ hC₂₁ hν₁]; rw [lt_div_iff₀ hg₁_pos] at hc; linarith)
    have hmax₂ : IsLocalMax (ρ₂ ∘ γ) 0 := by
      have hne_le : ∀ᶠ t : ℝ in 𝓝[≠] 0, (ρ₂ ∘ γ) t ≤ (ρ₂ ∘ γ) 0 := by
        filter_upwards [hev_neg,
          nhdsWithin_le_nhds (hγC2.continuous.continuousAt.eventually
            (hγ0.symm ▸ hρ₁.1.mem_nhds hρ₁.2.1)),
          nhdsWithin_le_nhds (hγC2.continuous.continuousAt.eventually
            (hγ0.symm ▸ hρ₂.1.mem_nhds hρ₂.2.1))] with t htneg htU₁ htU₂
        simpa [hγ0, hρ₂0] using ((hρ₂.2.2.2.2 _ htU₂).mp (hsub ((hρ₁.2.2.2.2 _ htU₁).mpr htneg))).le
      filter_upwards [eventually_nhdsWithin_iff.mp hne_le] with t ht
      exact (eq_or_ne t 0).elim (fun h ↦ h ▸ le_rfl) ht
    have h2_nonpos := iteratedDeriv_two_nonpos_of_isLocalMax
      ((hγ0.symm ▸ hC₂₂).comp 0 hγC2.contDiffAt) (by simp [hγ0, hρ₂0])
      (hder1 ρ₂ hC₂₂ (hv_orth ρ₂ hν₂ hg₂_pos)) hmax₂
    rw [hder2 ρ₂ hC₂₂ hν₂] at h2_nonpos; rw [le_div_iff₀ hg₂_pos]; linarith
  have hle_neg : -⟪hessianOperator ρ₁ P v, v⟫_ℝ / ‖∇ ρ₁ P‖ ≤
      -⟪hessianOperator ρ₂ P v, v⟫_ℝ / ‖∇ ρ₂ P‖ := by
    by_contra hlt; push Not at hlt
    linarith [h_quad ((-⟪hessianOperator ρ₁ P v, v⟫_ℝ / ‖∇ ρ₁ P‖ +
      -⟪hessianOperator ρ₂ P v, v⟫_ℝ / ‖∇ ρ₂ P‖) / 2) (by linarith)]
  rw [neg_div, neg_div] at hle_neg; linarith

private lemma levelSetMeanCurvature_eq_sum_orth {ι : Type*} [Fintype ι]
    (hdim : 2 ≤ Module.finrank ℝ E) {ρ : E → ℝ} {P : E} (hgrad : ∇ ρ P ≠ 0)
    (b : OrthonormalBasis ι ℝ (ℝ ∙ (‖∇ ρ P‖⁻¹ • ∇ ρ P))ᗮ) :
    levelSetMeanCurvature ρ P =
      (1 / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∑ i : ι, ⟪hessianOperator ρ P (b i : E), (b i : E)⟫_ℝ / ‖∇ ρ P‖ := by classical
  let ν : E := ‖∇ ρ P‖⁻¹ • ∇ ρ P; have hg_pos : 0 < ‖∇ ρ P‖ := norm_pos_iff.mpr hgrad
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have h_orth : ∀ i : ι, ⟪ν, (b i : E)⟫_ℝ = 0 := fun i ↦
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (b i).property
  let vfam : ι ⊕ Unit → E := Sum.elim (fun i ↦ (b i : E)) (fun _ ↦ ν)
  have hon : Orthonormal ℝ vfam := by
    rw [orthonormal_iff_ite]; rintro (i | _) (j | _)
    · simpa [vfam] using orthonormal_iff_ite.mp b.orthonormal i j
    · simp [vfam, real_inner_comm, h_orth i]
    · simp [vfam, h_orth j]
    · simp [vfam, hν_norm]
  have hsp : (Submodule.span ℝ (Set.range vfam))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_orthogonal] at hw
    have hw_orth : w ∈ (ℝ ∙ ν)ᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      (hw ν (Submodule.subset_span ⟨Sum.inr (), rfl⟩))
    exact congrArg Subtype.val (by
      rw [← b.sum_repr ⟨w, hw_orth⟩]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [OrthonormalBasis.repr_apply_apply,
          hw (b i : E) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)] : (⟨w, hw_orth⟩ : (ℝ ∙ ν)ᗮ) = 0)
  let B : OrthonormalBasis (ι ⊕ Unit) ℝ E := OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  have hB_inl : ∀ i : ι, B (Sum.inl i) = (b i : E) := fun i ↦ by
    simp [B, vfam, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  have htr : LinearMap.trace ℝ E (hessianOperator ρ P).toLinearMap =
      (∑ i : ι, ⟪hessianOperator ρ P (b i : E), (b i : E)⟫_ℝ) +
        ⟪hessianOperator ρ P (∇ ρ P), ∇ ρ P⟫_ℝ / ‖∇ ρ P‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner (hessianOperator ρ P).toLinearMap B, Fintype.sum_sum_type]
    have htan : (∑ i : ι, ⟪B (Sum.inl i), (hessianOperator ρ P).toLinearMap (B (Sum.inl i))⟫_ℝ) =
        ∑ i : ι, ⟪hessianOperator ρ P (b i : E), (b i : E)⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hB_inl, real_inner_comm]; rfl
    have hnorm : (∑ _u : Unit, ⟪B (Sum.inr _u),
        (hessianOperator ρ P).toLinearMap (B (Sum.inr _u))⟫_ℝ) =
        ⟪hessianOperator ρ P (∇ ρ P), ∇ ρ P⟫_ℝ / ‖∇ ρ P‖ ^ 2 := by
      simp only [Fintype.sum_unique, B, vfam, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk,
        Sum.elim_inr, ContinuousLinearMap.coe_coe]
      rw [real_inner_comm]; dsimp [ν]
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; field_simp [hg_pos.ne']
    rw [htan, hnorm]
  rw [levelSetMeanCurvature_def, htr, add_sub_cancel_right, ← Finset.sum_div]
  field_simp [finrank_sub_one_ne_zero hdim, hg_pos.ne']

private lemma levelSetMeanCurvature_le_of_subset_aux {Ω₁ Ω₂ U₁ U₂ : Set E} {ρ₁ ρ₂ : E → ℝ}
    {P : E} (hdim : 2 ≤ Module.finrank ℝ E) (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) (hP : P ∈ frontier Ω₁ ∩ frontier Ω₂)
    (hρ₁ : IsLocalDefiningFun 2 Ω₁ U₁ ρ₁ P) (hρ₂ : IsLocalDefiningFun 2 Ω₂ U₂ ρ₂ P) :
    levelSetMeanCurvature ρ₂ P ≤ levelSetMeanCurvature ρ₁ P := by
  let ν : E := boundaryOuterNormal Ω₁ P
  have hν₁ : ν = ‖∇ ρ₁ P‖⁻¹ • ∇ ρ₁ P :=
    boundaryOuterNormal_eq_of_isLocalDefiningFun hopen₁ hP.1 (hρ₁.of_le one_le_two)
  have hν₂ : ν = ‖∇ ρ₂ P‖⁻¹ • ∇ ρ₂ P :=
    hν₁.trans (unitGradient_eq_of_subset_isLocalDefiningFun hopen₁ hopen₂ hsub hP.1 hP.2
      (hρ₁.of_le one_le_two) (hρ₂.of_le one_le_two))
  let b := stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ
  let b₁ := b.map (LinearIsometryEquiv.ofEq (ℝ ∙ ν)ᗮ (ℝ ∙ (‖∇ ρ₁ P‖⁻¹ • ∇ ρ₁ P))ᗮ (by rw [← hν₁]))
  let b₂ := b.map (LinearIsometryEquiv.ofEq (ℝ ∙ ν)ᗮ (ℝ ∙ (‖∇ ρ₂ P‖⁻¹ • ∇ ρ₂ P))ᗮ (by rw [← hν₂]))
  rw [levelSetMeanCurvature_eq_sum_orth hdim hρ₁.2.2.2.1 b₁,
    levelSetMeanCurvature_eq_sum_orth hdim hρ₂.2.2.2.1 b₂]
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (div_nonneg zero_le_one (by linarith))
  simpa [b₁, b₂] using hessianOperator_div_norm_gradient_le_of_subset hopen₁ hopen₂ hsub hP hρ₁ hρ₂
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp (b i).property)

/-- **Independence of defining function for level-set mean curvature**. -/
theorem levelSetMeanCurvature_eq_of_isLocalDefiningFun {Ω U₁ U₂ : Set E} {ρ₁ ρ₂ : E → ℝ} {P : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen : IsOpen Ω) (hP : P ∈ frontier Ω)
    (hρ₁ : IsLocalDefiningFun 2 Ω U₁ ρ₁ P) (hρ₂ : IsLocalDefiningFun 2 Ω U₂ ρ₂ P) :
    levelSetMeanCurvature ρ₁ P = levelSetMeanCurvature ρ₂ P := le_antisymm
  (levelSetMeanCurvature_le_of_subset_aux hdim hopen hopen Subset.rfl ⟨hP, hP⟩ hρ₂ hρ₁)
  (levelSetMeanCurvature_le_of_subset_aux hdim hopen hopen Subset.rfl ⟨hP, hP⟩ hρ₁ hρ₂)

/-- Canonical boundary normalized mean curvature $H_\Omega(P)$ (defaulting to $0$ off $C^2$
frontier points). -/
noncomputable def boundaryMeanCurvature (Ω : Set E) (P : E) : ℝ := by classical
  exact if h : HasSmoothBoundaryAt 2 Ω P then
    let ρ := Classical.choose (Classical.choose_spec h.2); levelSetMeanCurvature ρ P else 0

lemma boundaryMeanCurvature_def (Ω : Set E) (P : E) : boundaryMeanCurvature Ω P =
    @dite ℝ (HasSmoothBoundaryAt 2 Ω P) (Classical.propDecidable _)
      (fun h ↦ let ρ := Classical.choose (Classical.choose_spec h.2); levelSetMeanCurvature ρ P)
      (fun _ ↦ 0) := by classical rfl

/-- Evaluation of `boundaryMeanCurvature Ω P` via any $C^2$ local defining function. -/
theorem boundaryMeanCurvature_eq_levelSetMeanCurvature {Ω U : Set E} {ρ : E → ℝ} {P : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen : IsOpen Ω) (hP : P ∈ frontier Ω)
    (hρ : IsLocalDefiningFun 2 Ω U ρ P) :
    boundaryMeanCurvature Ω P = levelSetMeanCurvature ρ P := by classical
  have hsm : HasSmoothBoundaryAt 2 Ω P := ⟨hP, U, ρ, hρ⟩
  rw [boundaryMeanCurvature_def, dite_eq_left_of_eq_true (eq_true hsm)]
  exact levelSetMeanCurvature_eq_of_isLocalDefiningFun hdim hopen hP
    (Classical.choose_spec (Classical.choose_spec hsm.2)) hρ

/-- **Mean curvature comparison at touching domains**: $H_{\Omega_2}(P) \le H_{\Omega_1}(P)$ for
$\Omega_1 \subseteq \Omega_2$ sharing a $C^2$ boundary point $P$. -/
theorem boundaryMeanCurvature_le_of_subset {Ω₁ Ω₂ : Set E} {P : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    (hsm₁ : HasSmoothBoundaryAt 2 Ω₁ P) (hsm₂ : HasSmoothBoundaryAt 2 Ω₂ P) :
    boundaryMeanCurvature Ω₂ P ≤ boundaryMeanCurvature Ω₁ P := by
  obtain ⟨hP₁, U₁, ρ₁, hρ₁⟩ := hsm₁; obtain ⟨hP₂, U₂, ρ₂, hρ₂⟩ := hsm₂
  rw [boundaryMeanCurvature_eq_levelSetMeanCurvature hdim hopen₁ hP₁ hρ₁,
    boundaryMeanCurvature_eq_levelSetMeanCurvature hdim hopen₂ hP₂ hρ₂]
  exact levelSetMeanCurvature_le_of_subset_aux hdim hopen₁ hopen₂ hsub ⟨hP₁, hP₂⟩ hρ₁ hρ₂

/-- Boundary mean curvature of `Metric.ball c R` ($R > 0$) in dimension $\ge 2$ equals $1 / R$. -/
theorem boundaryMeanCurvature_ball (hdim : 2 ≤ Module.finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R)
    {P : E} (hP : P ∈ frontier (Metric.ball c R)) :
    boundaryMeanCurvature (Metric.ball c R) P = 1 / R := by
  let ρ : E → ℝ := fun x ↦ ‖x - c‖ ^ 2 - R ^ 2
  rw [boundaryMeanCurvature_eq_levelSetMeanCurvature hdim isOpen_ball hP
    (isLocalDefiningFun_ball c hR hP)]
  have hgrad_fun : ∇ ρ = fun x : E ↦ (2 : ℝ) • (x - c) :=
    funext fun x ↦ gradient_norm_sq_sub_const c x (R ^ 2)
  have hhess : hessianOperator ρ P = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [← TauCeti.fderiv_gradient, hgrad_fun]
    exact (((hasFDerivAt_id P).sub_const c).const_smul (2 : ℝ)).fderiv
  have hgrad_norm : ‖∇ ρ P‖ = 2 * R := by
    rw [hgrad_fun, norm_smul, Real.norm_of_nonneg zero_le_two,
      show ‖P - c‖ = R by rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm] at hP]
  have htr : LinearMap.trace ℝ E (hessianOperator ρ P).toLinearMap =
      2 * (Module.finrank ℝ E : ℝ) := by
    rw [hhess, show ((2 : ℝ) • ContinuousLinearMap.id ℝ E).toLinearMap =
      (2 : ℝ) • LinearMap.id from rfl, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hrad : ⟪hessianOperator ρ P (∇ ρ P), ∇ ρ P⟫_ℝ / ‖∇ ρ P‖ ^ 2 = 2 := by
    rw [hhess]; change ⟪(2 : ℝ) • ∇ ρ P, ∇ ρ P⟫_ℝ / ‖∇ ρ P‖ ^ 2 = 2
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    field_simp [show ‖∇ ρ P‖ ≠ 0 by rw [hgrad_norm]; positivity]
  rw [levelSetMeanCurvature_def, htr, hrad, hgrad_norm]
  field_simp [finrank_sub_one_ne_zero hdim, hR.ne']

/-- **Inscribed-ball mean curvature upper bound**: $H_\Omega(P_1) \le 1 / R_1$. -/
theorem boundaryMeanCurvature_le_inv_minBoundaryDist {Ω : Set E} {xb P₁ : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hxb : xb ∈ Ω) (hsm : HasSmoothBoundaryAt 2 Ω P₁) (hP₁ : ‖P₁ - xb‖ = minBoundaryDist Ω xb) :
    boundaryMeanCurvature Ω P₁ ≤ 1 / minBoundaryDist Ω xb := by
  have : Nontrivial E := nontrivial_of_two_le_finrank hdim
  have hR : 0 < minBoundaryDist Ω xb := minBoundaryDist_pos hopen hbdd hxb
  have hP : P₁ ∈ frontier (Metric.ball xb (minBoundaryDist Ω xb)) := by
    rwa [frontier_ball xb hR.ne', Metric.mem_sphere, dist_eq_norm]
  rw [← boundaryMeanCurvature_ball hdim xb hR hP]
  exact boundaryMeanCurvature_le_of_subset hdim isOpen_ball hopen
    (ball_minBoundaryDist_subset hxb) (hasSmoothBoundaryAt_ball 2 xb hR hP) hsm

/-- **Circumscribed-ball mean curvature lower bound**: $1 / R_2 \le H_\Omega(P_2)$. -/
theorem inv_maxBoundaryDist_le_boundaryMeanCurvature {Ω : Set E} {xb P₂ : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hxb : xb ∈ Ω) (hsm : HasSmoothBoundaryAt 2 Ω P₂) (hP₂ : ‖P₂ - xb‖ = maxBoundaryDist Ω xb) :
    1 / maxBoundaryDist Ω xb ≤ boundaryMeanCurvature Ω P₂ := by
  have : Nontrivial E := nontrivial_of_two_le_finrank hdim
  have hR : 0 < maxBoundaryDist Ω xb := (minBoundaryDist_pos hopen hbdd hxb).trans_le
    (minBoundaryDist_le_maxBoundaryDist hopen hbdd hxb)
  have hP : P₂ ∈ frontier (Metric.ball xb (maxBoundaryDist Ω xb)) := by
    rwa [frontier_ball xb hR.ne', Metric.mem_sphere, dist_eq_norm]
  rw [← boundaryMeanCurvature_ball hdim xb hR hP]
  exact boundaryMeanCurvature_le_of_subset hdim hopen isOpen_ball
    (subset_ball_maxBoundaryDist hopen hbdd) hsm (hasSmoothBoundaryAt_ball 2 xb hR hP)

/-- **Level-surface mean curvature PDE identity** for `-u`. -/
theorem mul_norm_gradient_mul_levelSetMeanCurvature_neg (hdim : 2 ≤ Module.finrank ℝ E)
    {u : E → ℝ} {x : E} (hgrad : ∇ u x ≠ 0) :
    (((Module.finrank ℝ E : ℝ) - 1) * ‖∇ u x‖) * levelSetMeanCurvature (-u) x =
      -(LinearMap.trace ℝ E (hessianOperator u x).toLinearMap -
        ⟪hessianOperator u x (∇ u x), ∇ u x⟫_ℝ / ‖∇ u x‖ ^ 2) := by
  have hhess_neg : hessianOperator (-u) x = -hessianOperator u x := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (-u) = -∇ u from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
  rw [levelSetMeanCurvature_def, hhess_neg,
    show (-hessianOperator u x).toLinearMap = -(hessianOperator u x).toLinearMap from rfl,
    map_neg, TauCeti.gradient_neg, neg_apply, inner_neg_left, map_neg, inner_neg_left,
    inner_neg_right, neg_neg, norm_neg, neg_div]
  field_simp [finrank_sub_one_ne_zero hdim, norm_ne_zero_iff.mpr hgrad]; ring

/-- **Boundary mean curvature PDE identity** when `-u` is a $C^2$ local defining function. -/
theorem mul_norm_gradient_mul_boundaryMeanCurvature {Ω U : Set E} {u : E → ℝ} {x : E}
    (hdim : 2 ≤ Module.finrank ℝ E) (hopen : IsOpen Ω) (hx : x ∈ frontier Ω)
    (hdef : IsLocalDefiningFun 2 Ω U (-u) x) :
    ((Module.finrank ℝ E : ℝ) - 1) * ‖∇ u x‖ * boundaryMeanCurvature Ω x =
      -(LinearMap.trace ℝ E (hessianOperator u x).toLinearMap -
        ⟪hessianOperator u x (∇ u x), ∇ u x⟫_ℝ / ‖∇ u x‖ ^ 2) := by
  have hgrad : ∇ u x ≠ 0 := by have h := hdef.2.2.2.1; rwa [TauCeti.gradient_neg, neg_ne_zero] at h
  rw [boundaryMeanCurvature_eq_levelSetMeanCurvature hdim hopen hx hdef]
  exact mul_norm_gradient_mul_levelSetMeanCurvature_neg hdim hgrad

end MeanCurvature

/-! ### 4. Canonical Open Ellipses and Radial Boundary Fibers in `ℝ²` -/

section OpenEllipse

/-- The open axis-aligned ellipse $\{x \in \mathbb{R}^2 \mid (x_0/a)^2 + (x_1/b)^2 < 1\}$. -/
def openEllipse (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1}

lemma openEllipse_def (a b : ℝ) :
    openEllipse a b = {x | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1} := rfl

@[simp, grind =] lemma mem_openEllipse_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openEllipse a b ↔ (x 0 / a) ^ 2 + (x 1 / b) ^ 2 < 1 := Iff.rfl

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

/-- Coordinate sign-flip reflection $(x_0, x_1) \mapsto (-x_0, x_1)$. -/
noncomputable def reflectAxis0 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 ![-x 0, x 1]‖ ^ 2 = ‖x‖ ^ 2; simp [norm_sq_fin_two])

/-- Coordinate sign-flip reflection $(x_0, x_1) \mapsto (x_0, -x_1)$. -/
noncomputable def reflectAxis1 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖WithLp.toLp 2 ![x 0, -x 1]‖ ^ 2 = ‖x‖ ^ 2; simp [norm_sq_fin_two])

lemma reflectAxis0_def (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x = WithLp.toLp 2 ![-x 0, x 1] := rfl

lemma reflectAxis1_def (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x = WithLp.toLp 2 ![x 0, -x 1] := rfl

@[simp, grind =] lemma reflectAxis0_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x 0 = -x 0 := rfl

@[simp, grind =] lemma reflectAxis0_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x 1 = x 1 := rfl

@[simp, grind =] lemma reflectAxis1_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x 0 = x 0 := rfl

@[simp, grind =] lemma reflectAxis1_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x 1 = -x 1 := rfl

@[simp] lemma reflectAxis0_symm : reflectAxis0.symm = reflectAxis0 := rfl

@[simp] lemma reflectAxis1_symm : reflectAxis1.symm = reflectAxis1 := rfl

theorem zero_mem_openEllipse (a b : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openEllipse a b := by
  simp [mem_openEllipse_iff]

private lemma continuous_ellipse_quad (a b : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 / a) ^ 2 + (x 1 / b) ^ 2) :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.div_const a).pow 2).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.div_const b).pow 2))

/-- Every `openEllipse a b` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openEllipse (a b : ℝ) : IsOpen (openEllipse a b) :=
  isOpen_lt (continuous_ellipse_quad a b) continuous_const

/-- For $a > 0, b > 0$, `openEllipse a b` is bounded. -/
theorem isBounded_openEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (openEllipse a b) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := max a b)).subset
    fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]; have hM : 0 < max a b := lt_max_of_lt_left ha
  refine (sq_lt_sq₀ (norm_nonneg _) hM.le).mp ?_; rw [norm_sq_fin_two]
  have h0 : x 0 ^ 2 ≤ (max a b) ^ 2 * (x 0 / a) ^ 2 :=
    (by field_simp [ha.ne'] : x 0 ^ 2 = a ^ 2 * (x 0 / a) ^ 2) ▸
      mul_le_mul_of_nonneg_right (by nlinarith [le_max_left a b]) (sq_nonneg _)
  have h1 : x 1 ^ 2 ≤ (max a b) ^ 2 * (x 1 / b) ^ 2 :=
    (by field_simp [hb.ne'] : x 1 ^ 2 = b ^ 2 * (x 1 / b) ^ 2) ▸
      mul_le_mul_of_nonneg_right (by nlinarith [le_max_right a b]) (sq_nonneg _)
  have hlt := (mem_openEllipse_iff).mp hx; nlinarith [sq_pos_of_pos hM]

/-- Topological frontier of `openEllipse a b` for $a > 0, b > 0$. -/
theorem frontier_openEllipse {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    frontier (openEllipse a b) =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 = 1} := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 / a) ^ 2 + (x 1 / b) ^ 2; ext x
  rw [frontier, (isOpen_openEllipse a b).interior_eq, Set.mem_sdiff, mem_openEllipse_iff, not_lt]
  refine ⟨fun ⟨hx_cl, hx_ge⟩ ↦ le_antisymm (closure_minimal (fun _ hy ↦ le_of_lt hy)
      (isClosed_le (continuous_ellipse_quad a b) continuous_const) hx_cl) hx_ge,
    fun hqx ↦ ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hqx.ge⟩⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hqx
  let t : ℝ := max 0 (1 - ε / (2 * ‖x‖)); have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < 1 := max_lt zero_lt_one (by linarith [div_pos hε (by positivity : 0 < 2 * ‖x‖)])
  refine ⟨t • x, ?_, ?_⟩
  · change (t * x 0 / a) ^ 2 + (t * x 1 / b) ^ 2 < 1
    rw [show (t * x 0 / a) ^ 2 + (t * x 1 / b) ^ 2 = t ^ 2 * q x by dsimp [q]; ring,
      show q x = 1 from hqx, mul_one, sq_lt_one_iff_abs_lt_one, abs_of_nonneg ht0]; exact ht1
  · rw [dist_eq_norm, show x - t • x = (1 - t) • x by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)]
    calc (1 - t) * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right
          (by linarith [le_max_right (0 : ℝ) (1 - ε / (2 * ‖x‖))]) hx_pos.le
      _ = ε / 2 := by field_simp [hx_pos.ne']
      _ < ε := half_lt_self hε

private lemma hasFDerivAt_coord_div_sq (i : Fin 2) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i / c) ^ 2)
      ((2 * (x₀ i / c) / c) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x₀ := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i / c)
      ((1 / c) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x₀ := by
    simpa [div_eq_mul_inv, smul_eq_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.mul_const (c⁻¹ : ℝ))
  convert h1.pow 2 using 1; ext v; simp only [smul_apply, smul_eq_mul, Nat.reduceSub, pow_one]; ring

/-- Every open ellipse `openEllipse a b` ($a > 0, b > 0$) has $C^\infty$ boundary. -/
theorem hasSmoothBoundary_openEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasSmoothBoundary ⊤ (openEllipse a b) := by
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 / a) ^ 2 + (x 1 / b) ^ 2 - 1
  refine ⟨isOpen_openEllipse a b, fun x₀ hx₀ ↦ ⟨hx₀, Set.univ, ρ, isOpen_univ, mem_univ x₀,
    ?_, ?_, fun x _ ↦ by simp [ρ, mem_openEllipse_iff]⟩⟩
  · exact (((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff (n := (⊤ : ℕ∞ω)).div_const
      a).pow 2).add (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
        (n := (⊤ : ℕ∞ω)).div_const b).pow 2)).sub contDiff_const).contDiffOn
  · have hfd : HasFDerivAt ρ ((2 * (x₀ 0 / a) / a) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (2 * (x₀ 1 / b) / b) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x₀ :=
      ((hasFDerivAt_coord_div_sq 0 a x₀).add (hasFDerivAt_coord_div_sq 1 b x₀)).sub_const 1
    intro hgrad0; have hf0 := (TauCeti.gradient_eq_zero_iff).mp hgrad0
    have heval : fderiv ℝ ρ x₀ x₀ = 2 := by
      rw [hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [frontier_openEllipse ha hb] at hx₀
      have hx₀' : (x₀ 0 / a) ^ 2 + (x₀ 1 / b) ^ 2 = 1 := hx₀
      change 2 * (x₀ 0 / a) / a * x₀ 0 + 2 * (x₀ 1 / b) / b * x₀ 1 = 2; linear_combination 2 * hx₀'
    rw [hf0, zero_apply] at heval; norm_num at heval

theorem reflectAxis0_mem_openEllipse_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x ∈ openEllipse a b ↔ x ∈ openEllipse a b := by simp [mem_openEllipse_iff, neg_div]

theorem reflectAxis1_mem_openEllipse_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x ∈ openEllipse a b ↔ x ∈ openEllipse a b := by simp [mem_openEllipse_iff, neg_div]

@[simp] theorem preimage_reflectAxis0_openEllipse (a b : ℝ) :
    reflectAxis0 ⁻¹' openEllipse a b = openEllipse a b := by
  ext x; exact reflectAxis0_mem_openEllipse_iff a b x

@[simp] theorem preimage_reflectAxis1_openEllipse (a b : ℝ) :
    reflectAxis1 ⁻¹' openEllipse a b = openEllipse a b := by
  ext x; exact reflectAxis1_mem_openEllipse_iff a b x

@[simp] theorem reflectAxis0_mem_frontier_openEllipse_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis0 x ∈ frontier (openEllipse a b) ↔ x ∈ frontier (openEllipse a b) := by
  simp [frontier_openEllipse ha hb, neg_div]

@[simp] theorem reflectAxis1_mem_frontier_openEllipse_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1 x ∈ frontier (openEllipse a b) ↔ x ∈ frontier (openEllipse a b) := by
  simp [frontier_openEllipse ha hb, neg_div]

/-- Inscribed radius of `openEllipse a b` around $0$ for $0 < a \le b$ is $a$. -/
theorem minBoundaryDist_openEllipse_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    minBoundaryDist (openEllipse a b) 0 = a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab; apply le_antisymm
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, 0]
    exact (minBoundaryDist_le_norm_sub (by
      rw [frontier_openEllipse ha hb]; simp [p, div_self ha.ne'] :
        p ∈ frontier (openEllipse a b))).trans_eq
      (by rw [sub_zero, ← sq_eq_sq₀ (norm_nonneg _) ha.le, norm_sq_fin_two]; simp [p])
  · refine le_csInf ((nonempty_frontier_of_isOpen_isBounded (isOpen_openEllipse a b)
        (isBounded_openEllipse ha hb) ⟨0, zero_mem_openEllipse a b⟩).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [frontier_openEllipse ha hb] at hx
    refine (sq_le_sq₀ ha.le (norm_nonneg _)).mp ?_; rw [sub_zero, norm_sq_fin_two]
    have hx' : (x 0 / a) ^ 2 + (x 1 / b) ^ 2 = 1 := hx; have ha_le : a ^ 2 ≤ b ^ 2 := by nlinarith
    calc a ^ 2 = a ^ 2 * ((x 0 / a) ^ 2 + (x 1 / b) ^ 2) := by rw [hx', mul_one]
      _ ≤ a ^ 2 * (x 0 / a) ^ 2 + b ^ 2 * (x 1 / b) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right ha_le (sq_nonneg (x 1 / b))]
      _ = x 0 ^ 2 + x 1 ^ 2 := by field_simp [ha.ne', hb.ne']

/-- Circumscribed radius of `openEllipse a b` around $0$ for $0 < a \le b$ is $b$. -/
theorem maxBoundaryDist_openEllipse_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    maxBoundaryDist (openEllipse a b) 0 = b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab; apply le_antisymm
  · refine csSup_le ((nonempty_frontier_of_isOpen_isBounded (isOpen_openEllipse a b)
        (isBounded_openEllipse ha hb) ⟨0, zero_mem_openEllipse a b⟩).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [frontier_openEllipse ha hb] at hx
    refine (sq_le_sq₀ (norm_nonneg _) hb.le).mp ?_; rw [sub_zero, norm_sq_fin_two]
    have hx' : (x 0 / a) ^ 2 + (x 1 / b) ^ 2 = 1 := hx; have ha_le : a ^ 2 ≤ b ^ 2 := by nlinarith
    calc x 0 ^ 2 + x 1 ^ 2 = a ^ 2 * (x 0 / a) ^ 2 + b ^ 2 * (x 1 / b) ^ 2 := by
          field_simp [ha.ne', hb.ne']
      _ ≤ b ^ 2 * ((x 0 / a) ^ 2 + (x 1 / b) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_right ha_le (sq_nonneg (x 0 / a))]
      _ = b ^ 2 := by rw [hx', mul_one]
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, b]
    exact (by rw [sub_zero, ← sq_eq_sq₀ (norm_nonneg _) hb.le, norm_sq_fin_two]; simp [p] :
      ‖p - 0‖ = b).symm.trans_le (norm_sub_le_maxBoundaryDist (isBounded_openEllipse ha hb)
      (by rw [frontier_openEllipse ha hb]; simp [p, div_self hb.ne']))

/-- For $0 < a < b$, `openEllipse a b` is not equal to any Euclidean ball `Metric.ball x₀ R`. -/
theorem openEllipse_ne_ball {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : openEllipse a b ≠ Metric.ball x₀ R := by
  have hb : 0 < b := lt_trans ha hab; intro heq
  have hR : 0 < R := pos_of_mem_ball (heq ▸ zero_mem_openEllipse a b)
  have hfr : frontier (openEllipse a b) = Metric.sphere x₀ R := heq ▸ frontier_ball x₀ hR.ne'
  have hsph : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 / a) ^ 2 + (p 1 / b) ^ 2 = 1 →
      (p 0 - x₀ 0) ^ 2 + (p 1 - x₀ 1) ^ 2 = R ^ 2 := fun p hp ↦ by
    have hps : p ∈ Metric.sphere x₀ R := hfr ▸ (frontier_openEllipse ha hb).symm ▸ hp
    rwa [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR.le, norm_sq_fin_two] at hps
  have h1 := hsph (WithLp.toLp 2 ![a, 0]) (by simp [div_self ha.ne'])
  have h2 := hsph (WithLp.toLp 2 ![-a, 0]) (by simp [neg_div, div_self ha.ne'])
  have h3 := hsph (WithLp.toLp 2 ![0, b]) (by simp [div_self hb.ne'])
  have h4 := hsph (WithLp.toLp 2 ![0, -b]) (by simp [neg_div, div_self hb.ne'])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  have hx0 : x₀ 0 = 0 :=
    (mul_eq_zero.mp (by linarith : 4 * a * x₀ 0 = 0)).resolve_left (by positivity)
  have hx1 : x₀ 1 = 0 :=
    (mul_eq_zero.mp (by linarith : 4 * b * x₀ 1 = 0)).resolve_left (by positivity)
  rw [hx0, hx1] at h1 h3; nlinarith

/-- Every radius $r \in [a, b]$ ($0 < a < b$) is realized as $\|x\|$ on
`frontier (openEllipse a b)`. -/
theorem exists_mem_frontier_openEllipse_norm_eq {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : r ∈ Set.Icc a b) : ∃ x ∈ frontier (openEllipse a b), ‖x‖ = r := by
  have hb : 0 < b := lt_trans ha hab; have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith
  let u : ℝ := (b ^ 2 - r ^ 2) / (b ^ 2 - a ^ 2); let v : ℝ := (r ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)
  have hu0 : 0 ≤ u := div_nonneg (by nlinarith [hr.2]) hba_pos.le
  have hv0 : 0 ≤ v := div_nonneg (by nlinarith [hr.1]) hba_pos.le
  refine ⟨WithLp.toLp 2 ![a * Real.sqrt u, b * Real.sqrt v], ?_, ?_⟩
  · rw [frontier_openEllipse ha hb]
    change (a * Real.sqrt u / a) ^ 2 + (b * Real.sqrt v / b) ^ 2 = 1
    rw [mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne', Real.sq_sqrt hu0,
      Real.sq_sqrt hv0]; dsimp [u, v]; field_simp [hba_pos.ne']; ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) hr_pos.le, norm_sq_fin_two]
    change (a * Real.sqrt u) ^ 2 + (b * Real.sqrt v) ^ 2 = r ^ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]; dsimp [u, v]
    field_simp [hba_pos.ne']; ring

/-- **Radial boundary fiber rigidity**: equal norms on `frontier (openEllipse a b)` ($0 < a < b$)
force equal coordinate absolute values. -/
theorem abs_apply_eq_of_mem_frontier_openEllipse_of_norm_eq {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (openEllipse a b))
    (hy : y ∈ frontier (openEllipse a b)) (hnorm : ‖x‖ = ‖y‖) : |x 0| = |y 0| ∧ |x 1| = |y 1| := by
  have hb : 0 < b := lt_trans ha hab; rw [frontier_openEllipse ha hb] at hx hy
  have hnsq : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← norm_sq_fin_two, ← norm_sq_fin_two, hnorm]
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hmul : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 / a) ^ 2 + (p 1 / b) ^ 2 = 1 →
      b ^ 2 * p 0 ^ 2 + a ^ 2 * p 1 ^ 2 = a ^ 2 * b ^ 2 := fun p hp ↦ by
    have h1 := congrArg (· * (a ^ 2 * b ^ 2)) hp; rw [one_mul, add_mul] at h1
    linarith [show (p 0 / a) ^ 2 * (a ^ 2 * b ^ 2) = b ^ 2 * p 0 ^ 2 by field_simp [ha.ne'],
      show (p 1 / b) ^ 2 * (a ^ 2 * b ^ 2) = a ^ 2 * p 1 ^ 2 by field_simp [hb.ne']]
  have hx_mul := hmul x hx; have hy_mul := hmul y hy
  have h0_sq : x 0 ^ 2 = y 0 ^ 2 := mul_left_cancel₀ hba_pos.ne' (by nlinarith)
  have h1_sq : x 1 ^ 2 = y 1 ^ 2 := by linarith
  exact ⟨(sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa [sq_abs] using h0_sq),
    (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa [sq_abs] using h1_sq)⟩

/-- Orbit form of radial fiber rigidity on `frontier (openEllipse a b)`. -/
theorem mem_reflection_orbit_of_mem_frontier_openEllipse_of_norm_eq {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (openEllipse a b)) (hy : y ∈ frontier (openEllipse a b))
    (hnorm : ‖x‖ = ‖y‖) :
    y = x ∨ y = reflectAxis0 x ∨ y = reflectAxis1 x ∨ y = reflectAxis0 (reflectAxis1 x) := by
  obtain ⟨h0, h1⟩ := abs_apply_eq_of_mem_frontier_openEllipse_of_norm_eq ha hab hx hy hnorm
  rcases abs_eq_abs.mp h0 with hy0 | hy0 <;> rcases abs_eq_abs.mp h1 with hy1 | hy1
  · left; ext i; fin_cases i <;> simp [hy0, hy1]
  · right; right; left; ext i; fin_cases i <;> simp [hy0, hy1]
  · right; left; ext i; fin_cases i <;> simp [hy0, hy1]
  · right; right; right; ext i; fin_cases i <;> simp [hy0, hy1]

end OpenEllipse

/-! ### 5. Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Positive witness: the planar unit ball has $C^\infty$ boundary, $R_1 = R_2 = 1$,
and $H \equiv 1$. -/
theorem unitBall_fin_two_witness :
    HasSmoothBoundary ⊤ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      minBoundaryDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 ∧
      maxBoundaryDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 ∧
      ∀ P ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        boundaryMeanCurvature (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) P = 1 :=
  ⟨hasSmoothBoundary_ball 0 one_pos, minBoundaryDist_ball 0 one_pos, maxBoundaryDist_ball 0 one_pos,
    fun P hP ↦ by rw [boundaryMeanCurvature_ball (by simp) 0 one_pos hP, div_one]⟩

/-- Negative witness: `openEllipse 1 2` has $C^\infty$ boundary, $R_1 = 1, R_2 = 2$,
and is not a ball. -/
theorem openEllipse_one_two_not_ball_witness :
    HasSmoothBoundary ⊤ (openEllipse 1 2) ∧
      minBoundaryDist (openEllipse 1 2) 0 = 1 ∧ maxBoundaryDist (openEllipse 1 2) 0 = 2 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ), openEllipse 1 2 ≠ Metric.ball x₀ R :=
  ⟨hasSmoothBoundary_openEllipse one_pos (by norm_num),
    minBoundaryDist_openEllipse_zero one_pos (by norm_num),
    maxBoundaryDist_openEllipse_zero one_pos (by norm_num),
    fun x₀ R ↦ openEllipse_ne_ball one_pos (by norm_num) x₀ R⟩

end Witnesses

end EuclideanGeometry
